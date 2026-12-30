/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/-
Adapted for the sparse translates comparison from the definitions for Erdős problem 338.
Copyright (c) 2026 Javi Lopez. Released under Apache 2.0. See NOTICE.
-/
module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Multiset.Sum
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.NormNum

/-!
# Sparse translates and the restricted order

A basis of order three can have restricted order three or four in this
family. The first column P is fixed by its first slot. D consists of all
sums of distinct indices in a second column Q. Counts on translates
of P against D determine the order. The decision tree must actually
produce four vertices, with all completions at a leaf sharing its answer.
-/

@[expose] public section
set_option autoImplicit false

namespace Erdos338
open Filter

/-- `HasOrder A h` means that every sufficiently large natural number is a sum of at most
`h` elements of `A`, with repetition allowed. -/
def HasOrder (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Multiset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ h ∧ S.sum = m

/-- `HasRestrictedOrder A t` means that every sufficiently large natural number is a sum of
at most `t` distinct elements of `A`. -/
def HasRestrictedOrder (A : Set ℕ) (t : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ t ∧ ∑ x ∈ S, x = m

/-- The order of `A`: the least `h` with `HasOrder A h`, or `⊤` if `A` is not a basis. -/
noncomputable def basisOrder (A : Set ℕ) : ℕ∞ :=
  ⨅ (h : ℕ) (_ : HasOrder A h), (h : ℕ∞)

/-- The restricted order of `A`: the least `t` with `HasRestrictedOrder A t`, or `⊤` if none. -/
noncomputable def restrictedOrder (A : Set ℕ) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : HasRestrictedOrder A t), (t : ℕ∞)


/-- All sums of at most h distinct summands, including zero. -/
def resSumset (A : Set ℕ) (h : ℕ) : Set ℕ :=
  {n | ∃ S : Finset ℕ, (∀ a ∈ S, a ∈ A) ∧ S.card ≤ h ∧ ∑ a ∈ S, a = n}

namespace Four
/-- A total submitted to the test must come from a positive word with a repetition. -/
def collision (A : Set ℕ) (h n : ℕ) : Prop :=
  ∃ R : Multiset ℕ, (∀ a ∈ R, a ∈ A ∧ 0 < a) ∧ R.card ≤ h ∧ ¬ R.Nodup ∧ R.sum = n

/-- Only the pair-sum support of the input is visible. -/
def edge (x : ℕ → ℕ) (m u v : ℕ) : Prop :=
  ∃ i j : ℕ, i < j ∧ j < m ∧ x i + x j = u + v

/-- Four distinct restricted sums with all six edges supported by the input pairs. -/
def tetrahedron (A : Set ℕ) (h : ℕ) (x : ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧
    a ∈ resSumset A h ∧ b ∈ resSumset A h ∧ c ∈ resSumset A h ∧ d ∈ resSumset A h ∧
    edge x m a b ∧ edge x m a c ∧ edge x m b c ∧
    edge x m a d ∧ edge x m b d ∧ edge x m c d

namespace Pair
open Finset
open scoped Classical
noncomputable section

/-- Sums of two different indices of a column. -/
def pairs (P : ℕ → Prop) (s : ℕ) : Prop :=
  ∃ x y, P x ∧ P y ∧ x ≠ y ∧ x + y = s
/-- Collision total belonging to index n. -/
def line (n : ℕ) := 120 * n + 14
/-- Allowed quotients for multiples of three. W will be empty. -/
def column (P Q W : ℕ → Prop) (b : ℕ) : Prop :=
  0 < b ∧ b%40 ≠ 31 ∧ b%40 ≠ 33 ∧ b%40 ≠ 34 ∧
  (b%40 = 0 → ¬ P (b/40)) ∧ (b%40 = 1 → 40 ≤ b → ¬ Q (b/40)) ∧
  (b%40 = 3 → b < 40) ∧ (b%40 = 24 → W (b/40))
/-- Three tags and selected multiples of three. E and W will be empty. -/
def basis (P Q E W : ℕ → Prop) : Set ℕ :=
  {a | a = 1 ∨ a = 4 ∨ a = 10 ∨
    (∃ t, E t ∧ a = 120*t + 31) ∨ (∃ b, column P Q W b ∧ a = 3*b)}
/-- Positive indices missing at residue zero modulo 120. -/
def readP (A : Set ℕ) (n : ℕ) : Prop := 0 < n ∧ 120*n ∉ A
/-- Positive indices missing at residue three modulo 120. -/
def readQ (A : Set ℕ) (n : ℕ) : Prop := 0 < n ∧ 120*n+3 ∉ A

namespace Shift
/-- Slot k of cell i, where k ranges from zero to i+1. -/
def pp (i k : ℕ) : ℕ :=
  17 * (32^(4*((i+2)^2+i+2)+2) + 32^(4*((i+2)^2+k)+3))
/-- A digit in a position disjoint from the slot digits, plus one. -/
def offs (t : ℕ) : ℕ := 17 * 32^(4*t+1)+1
/-- First column of slots from cell N onward. -/
def source (N n : ℕ) : Prop := ∃ i k, N ≤ i ∧ k ≤ i+1 ∧ n = pp i k
/-- Six scaled nonzero classes modulo 17. -/
def Fill (b n : ℕ) : Prop := 0 < n ∧
  (n%17 = (b*4)%17 ∨ n%17 = (b*6)%17 ∨ n%17 = (b*9)%17 ∨
   n%17 = (b*10)%17 ∨ n%17 = (b*12)%17 ∨ n%17 = (b*14)%17)
/-- Basis with fixed first column and variable second column Q. -/
def family (N : ℕ) (Q : ℕ → Prop) := basis (source N) Q (fun _ => False) (fun _ => False)
/-- Integer intervals with upper endpoint in [1,i+1] at index i. -/
structure Network where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  lt : ∀ i, lo i < hi i
  cap : ∀ i, hi i ≤ i+1
/-- Identical cells or one interval ending where the other begins. -/
def Touch (g : Network) (i j : ℕ) : Prop :=
  i = j ∨ g.hi i = g.lo j ∨ g.hi j = g.lo i
/-- Indices of positive translates, private and upper endpoint. -/
def Plus (g : Network) (i t : ℕ) : Prop := t = 2*i+1 ∨ t = 2*g.hi i
/-- Indices of negative translates, private, lower endpoint and zero. -/
def Minus (g : Network) (i t : ℕ) : Prop := t = 2*i+1 ∨ t = 2*g.lo i ∨ t = 0
/-- Union of positive translates of active slots. -/
def Up (g : Network) (N b n : ℕ) : Prop :=
  ∃ i k t, N ≤ i ∧ k ≤ i+1 ∧ Plus g i t ∧ n = pp i k + b*offs t
/-- Union of negative translates of active slots. -/
def Down (g : Network) (N b n : ℕ) : Prop :=
  ∃ i k t, N ≤ i ∧ k ≤ i+1 ∧ Minus g i t ∧ n + b*offs t = pp i k
/-- Residue classes together with both sorts of translates. -/
def core (g : Network) (N b n : ℕ) : Prop :=
  Fill b n ∨ Up g N b n ∨ Down g N b n
/-- Complete three-term progressions at the marked cells Z. -/
def hub (g : Network) (N b : ℕ) (Z : ℕ → Prop) (n : ℕ) : Prop :=
  core g N b n ∨
    ∃ i k, N ≤ i ∧ k ≤ i+1 ∧ Z i ∧ (n = pp i k ∨ n = pp i k + b*offs 0)
/-- Positive extensions of this hub preserving its distinct pair sums. -/
structure Layout (g : Network) (N b : ℕ) (Z Q : ℕ → Prop) : Prop where
  positive : 0 < b
  small : b < 17
  pos : ¬Q 0
  contains : ∀ n, hub g N b Z n → Q n
  fixed : pairs Q = pairs (hub g N b Z)
/-- Earlier first slots counted by the translate at j. -/
def neighbours (U Q : ℕ → Prop) (j : ℕ) : Finset ℕ :=
  (range j).filter fun i => U (pp i 0) ∧ pairs Q (pp i 0 + pp j 0)
/-- Arbitrarily late active translates have count at most r. -/
def Light (U Q : ℕ → Prop) (r : ℕ) : Prop :=
  ∀ M, ∃ j, M ≤ j ∧ U (pp j 0) ∧ (neighbours U Q j).card ≤ r
/-- Arbitrarily late cells have no earlier contacts. -/
def Clear (g : Network) : Prop :=
  ∀ M, ∃ j, M ≤ j ∧ ∀ i, i < j → ¬ Touch g i j
/-- The count bound expressed solely through membership in A. -/
def rate (A : Set ℕ) (r : ℕ) : Prop := Light (readP A) (readQ A) r
/-- Intervals starting at zero for even i and at i for odd i. -/
def comb : Network where
  lo i := if i%2 = 0 then 0 else i
  hi i := i+1
  lt i := by split <;> first | exact Nat.zero_lt_succ i | exact Nat.lt_succ_self i
  cap _ := le_rfl
/-- First active cell detected in the first column. -/
def start (A : Set ℕ) (s : ℕ) : Prop :=
  readP A (pp s 0) ∧ ∀ i < s, ¬readP A (pp i 0)
/-- One zero-count test after finding the starting index. -/
def probe (A : Set ℕ) (T : ℕ) : Prop :=
  ∃ s, start A s ∧ (neighbours (readP A) (readQ A) (2*(s+T))).card = 0
/-- A single numerical quartet for every second column allowed by W. -/
def fixedClique (N : ℕ) (x : ℕ → ℕ) (m : ℕ) (W : (ℕ → Prop) → Prop) : Prop :=
  ∃ a b c e, a < b ∧ b < c ∧ c < e ∧
    edge x m a b ∧ edge x m a c ∧ edge x m b c ∧
    edge x m a e ∧ edge x m b e ∧ edge x m c e ∧
    ∀ R, W R → a ∈ resSumset (family N R) 3 ∧ b ∈ resSumset (family N R) 3 ∧
      c ∈ resSumset (family N R) 3 ∧ e ∈ resSumset (family N R) 3
/-- Decision tree of depth at most d using one membership query per split. -/
inductive Tree (N : ℕ) (x : ℕ → ℕ) (m : ℕ) : ℕ → ((ℕ → Prop) → Prop) → Prop
  | leaf {r W} : fixedClique N x m W → Tree N x m r W
  | split {r W} (z : ℕ) :
      Tree N x m r (fun R => W R ∧ z ∈ family N R) →
      Tree N x m r (fun R => W R ∧ z ∉ family N R) → Tree N x m (r+1) W

/-- Equality is equivalent to finite lower limit of the counts.
A single small count works locally, even without the clear-cell hypothesis. -/
theorem translates {g : Network} {N b : ℕ} {Z Q : ℕ → Prop} (hq : Layout g N b Z Q) :
    basisOrder (family N Q) = 3 ∧
    (Clear g → ((restrictedOrder (family N Q) = 3 ↔ ∃ r, rate (family N Q) r) ∧
      (restrictedOrder (family N Q) = 4 ↔ ¬∃ r, rate (family N Q) r))) ∧
    ∀ r j, N ≤ j → (neighbours (source N) Q j).card ≤ r →
      ∀ x : ℕ → ℕ, StrictMono x → (∀ i < 2*r+9, x i < line (pp j 0)) →
        tetrahedron (family N Q) 3 x (2*r+9) := by
  sorry

/-- Known period, with no supplied starting index. Both outcomes occur
at every starting index already with period one. -/
theorem periodic_test (T : ℕ) (ht : 0 < T) :
    (∀ N b Z Q, Layout comb N b Z Q → (∀ i ≥ N, Z (i+T) ↔ Z i) →
      start (family N Q) N ∧
      (restrictedOrder (family N Q) = 3 ↔ probe (family N Q) T) ∧
      (restrictedOrder (family N Q) = 4 ↔ ¬probe (family N Q) T) ∧
      (probe (family N Q) T → ∀ x : ℕ → ℕ, StrictMono x → tetrahedron (family N Q) 3 x 9)) ∧
    ∀ n : ℕ, ∃ U V, Layout comb n 1 (fun _ => False) U ∧ Layout comb n 1 (fun _ => True) V ∧
      start (family n U) n ∧ start (family n V) n ∧
      restrictedOrder (family n U) = 3 ∧ restrictedOrder (family n V) = 4 := by
  sorry

/-- Four membership bits return vertices with P and the pair support free.
Only the choice of a valid quartet is measured, not its representations. -/
theorem four_queries {g : Network} {N b r : ℕ} {Z Q : ℕ → Prop}
    (hq : Layout g N b Z Q) (h : rate (family N Q) r) :
    ∀ x : ℕ → ℕ, StrictMono x →
      Tree N x (2*r+9) 4 (fun R => ¬R 0 ∧ pairs R = pairs Q) := by
  sorry

/-- Matching lower bound with all positive completions of the unmarked core.
For each L the input is a strictly increasing sequence of collision totals. -/
theorem three_fail {g : Network} (clear : Clear g) (N : ℕ) {b : ℕ} (hb : 0 < b) (bb : b < 17) :
    (∀ Q, Layout g N b (fun _ => False) Q → rate (family N Q) 0 ∧
      restrictedOrder (family N Q) = 3) ∧
    ∀ L ≥ N, ∃ x : ℕ → ℕ, StrictMono x ∧ (∀ i, L ≤ x i) ∧
      (∀ Q i, collision (family N Q) 3 (x i)) ∧
      ∀ m, ¬Tree N x m 3 (fun R => Layout g N b (fun _ => False) R) := by
  sorry

/-- A bound determined at the hub by any finite membership prefix
underestimates both the number and the last position of failures somewhere. -/
theorem no_bound {g : Network} {N b K : ℕ} {Z : ℕ → Prop}
    (hb : 0 < b) (bb : b < 17) (clear : Clear g)
    (tail : ∀ i ≥ K, ¬Z i) (bound : Set ℕ → ℕ)
    (finite : ∃ M, ∀ Q, Layout g N b Z Q →
      (∀ m ≤ M, m ∈ family N Q ↔ m ∈ family N (hub g N b Z)) →
      bound (family N Q) = bound (family N (hub g N b Z))) :
    ∃ Q, Layout g N b Z Q ∧
      readP (family N Q) = source N ∧ pairs (readQ (family N Q)) = pairs (hub g N b Z) ∧
      restrictedOrder (family N Q) = 3 ∧ rate (family N Q) K ∧
      ∃ x : Fin (bound (family N Q)+1) → ℕ, StrictMono x ∧
        ∀ i, bound (family N Q) < x i ∧ collision (family N Q) 3 (x i) ∧
          x i ∉ resSumset (family N Q) 3 := by
  sorry

/-- The same local win occurs arbitrarily late at restricted order four. -/
theorem negative_prefix {g : Network} (clear : Clear g) (N : ℕ) {b : ℕ}
    (hb : 0 < b) (bb : b < 17) (M : ℕ) :
    ∃ t ≥ N+M, ∃ Z Q, Layout g N b Z Q ∧
      (neighbours (source N) Q t).card = 0 ∧
      restrictedOrder (family N Q) = 4 ∧
      (∀ n ≤ M, n ∈ family N Q ↔ n ∈ family N (core g N b)) ∧
      ∀ x : ℕ → ℕ, StrictMono x → (∀ i < 9, x i < line (pp t 0)) →
        tetrahedron (family N Q) 3 x 9 := by
  sorry

/-- The nine-label bound at level zero is optimal, even on collisions. -/
theorem nine_labels : ∃ Q, ∃ x : ℕ → ℕ, Layout comb 0 1 (fun _ => False) Q ∧
    rate (family 0 Q) 0 ∧ restrictedOrder (family 0 Q) = 3 ∧
    StrictMono x ∧ (∀ i < 8, collision (family 0 Q) 3 (x i)) ∧
    (∀ m ≤ 8, ¬ tetrahedron (family 0 Q) 3 x m) ∧
    (∀ y : ℕ → ℕ, StrictMono y → tetrahedron (family 0 Q) 3 y 9) := by
  sorry

/-- For arbitrary A a win always implies some cover by fewer than m
short multiplicative intervals. The theorem supplies no finite search for it. -/
theorem cover_exists {A : Set ℕ} {h m : ℕ} (force : ∀ x : ℕ → ℕ, StrictMono x →
    (∀ i < m, collision A h (x i)) → tetrahedron A h x m) :
    ∃ S : Finset ℕ, S.card < m ∧
      (∀ s ∈ S, collision A h s ∧ s ∉ resSumset A h) ∧
      (∀ s ∈ S, ∀ t ∈ S, s < t → 4*s < t) ∧
      ∀ n, collision A h n → n ∉ resSumset A h → ∃ s ∈ S, s ≤ n ∧ n ≤ 4*s := by
  sorry

end Shift
end
end Pair
end Four
end Erdos338
