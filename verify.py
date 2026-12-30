"""Check the inventory, the comparison declarations and the axiom reports."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess as sp
import sys

allowed = {"Classical.choice", "propext", "Quot.sound"}
names = ["Erdos338.Four.Pair.Shift.translates", "Erdos338.Four.Pair.Shift.periodic_test", "Erdos338.Four.Pair.Shift.four_queries", "Erdos338.Four.Pair.Shift.three_fail", "Erdos338.Four.Pair.Shift.no_bound", "Erdos338.Four.Pair.Shift.negative_prefix", "Erdos338.Four.Pair.Shift.nine_labels", "Erdos338.Four.Pair.Shift.cover_exists"]


def require(ok, reason):
    if not ok:
        raise SystemExit(str(reason))


def check_sources():
    src = {}
    seen = set()
    for row in Path("SHA256SUMS").read_text().splitlines():
        digest, name = row.split("  ", 1)
        p = Path(name)
        require(not p.is_absolute() and ".." not in p.parts and not p.is_symlink(), name)
        require(name not in seen and sha256(p.read_bytes()).hexdigest() == digest, name)
        seen.add(name)
        if p.suffix == ".lean":
            src[name] = p.read_text()
    actual = {str(f) for f in Path(".").rglob("*.lean")
              if ".lake" not in f.parts and ".git" not in f.parts}
    require(len(src) == 33 and set(src) == actual, "Lean source inventory mismatch")
    cfg = json.loads(Path("comparator.json").read_text())
    require(cfg["theorem_names"] == names and not cfg["definition_names"]
            and cfg["challenge_module"] == "Challenge" and cfg["solution_module"] == "Solution"
            and set(cfg["permitted_axioms"]) == allowed, "Unexpected comparison")
    challenge = src["Challenge.lean"]
    solution = src["Solution.lean"]
    require(len(challenge.splitlines()) <= 300 and len(challenge.encode()) <= 32768,
            "Challenge size")
    require(challenge.count("sorry") == 8 and challenge.count("\n  sorry\n") == 8,
            "Expected one statement placeholder per compared theorem")
    for name in names:
        start = "theorem " + name.split(".")[-1] + " "
        def heading(text):
            require(text.count(start) == 1, start)
            return text.split(start)[1].split(" := by\n")[0]
        require(heading(challenge) == heading(solution), "Changed theorem " + name)
    for source_name, data in src.items():
        require(re.search(r"^module$", data, re.M), source_name)
        require(len(data.splitlines()) <= 10000, source_name)
    require(not re.search(r"^(?:public )?import (?!Mathlib\.)", challenge, re.M),
            "Challenge imports an implementation")
    # Definitions share their types through the independently compiled
    # challenge and proof. Comparator checks them transitively.
    visited = set()

    def visit(name):
        if name.startswith("Mathlib."):
            return
        path = name.replace(".", "/") + ".lean"
        if path in visited:
            return
        require(path in src and path != "Challenge.lean", path)
        visited.add(path)
        code = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", src[path], flags=re.S))
        require(not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|run_cmd)\b", code), path)
        for dep in re.findall(r"^(?:public )?import ([\w.]+)$", code, re.M):
            visit(dep)

    visit("AuditShift")
    require(visited == set(src) - {"Challenge.lean"}, "Disconnected proof source")
    print("PASS inventory, headers, eight comparison headings and proof imports")


def check_reports():
    source = Path("AuditShift.lean").read_text()
    expected = re.findall(r"^#print axioms ([\w.]+)$", source, re.M)
    require(len(expected) == 120 and expected[:8] == names, "Changed report list")
    result = sp.run(["lean", "-j1", "-s65520", "-DwarningAsError=true", "-E", "hasSorry",
                     "-Dformat.width=1000000", "AuditShift.lean"], check=True,
                    text=True, stdout=sp.PIPE)
    print(result.stdout, end="")
    rows = result.stdout.splitlines()
    require(len(rows) == len(expected), "Wrong report count")
    for name, row in zip(expected, rows):
        if row == f"'{name}' does not depend on any axioms":
            continue
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", row)
        require(m and m[1] == name and set(m[2].split(", ")) <= allowed, row)
    print("PASS 120 axiom reports")


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--sources"]), "Optional flag: --sources")
    check_sources()
    if not sys.argv[1:]:
        check_reports()
