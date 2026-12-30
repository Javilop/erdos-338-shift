/-
Copyright 2026 Javi Lopez. Released under Apache 2.0. See NOTICE.
Proofs and formalization by OpenAI Codex (Astra).
-/
module

public import Ambiguity
public import SparseOrder
public import Transfers
public import Translate

@[expose] public section

/- ShiftStrategy.lean -/
/-!
One fixed challenge has a four-clique for every completion of the same
two observations. No proposed four vertices work simultaneously, even
if the completions are restricted to layouts with a fixed basis prefix.
It suffices to vary the row corresponding to the largest vertex.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift.Strategy

variable {g : Network} {N b L M m i j : ℕ} {Q : ℕ → Prop}

/-- Launching at L=N gives the list starting at the first cell. A later
start lets the completions agree on an arbitrarily prescribed prefix. -/
def x (L i : ℕ) := line (pp (L+i) 0)

private def top (i : ℕ) := 4*((i+2)^2+i+2)+2
private def slot (i : ℕ) := 4*((i+2)^2+0)+3

private theorem next {s t : ℕ} (st : s < t) : 4*line (pp s 0) < line (pp t 0) := by
  have sq : (s+2)^2 ≤ (t+2)^2 := by
    rw [Nat.pow_two,Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have step : 32^(top s+1) ≤ 32^top t :=
    Nat.pow_le_pow_right (by decide) (by unfold top; omega)
  rw [Nat.pow_succ] at step
  have small : 32^slot s < 32^top s :=
    Nat.pow_lt_pow_right (by decide) (by unfold slot top; omega)
  have positive : 0 < 32^slot t := Nat.pow_pos (by decide)
  have first : 0 < 32^slot s := Nat.pow_pos (by decide)
  change 4*(120*(17*(32^top s+32^slot s))+14) <
    120*(17*(32^top t+32^slot t))+14
  omega

theorem gap (L : ℕ) (i j : ℕ) (ij : i < j) : 4*x L i < x L j :=
  next (Nat.add_lt_add_left ij L)

theorem strict (L : ℕ) : StrictMono (x L) := by
  intro i j ij
  have := gap L i j ij
  omega

theorem collisions (N L : ℕ) (Q : ℕ → Prop) (i : ℕ) :
    collision (family N Q) 3 (x L i) := repeated_line _ _ _

/-- The first observation is individual membership in the first column.
The second is the full support of restricted sums in the other column. -/
def data (g : Network) (N b : ℕ) (Q : ℕ → Prop) : Prop :=
  readP (family N Q) = source N ∧
  pairs (readQ (family N Q)) = pairs (hub g N b (fun _ => False))

theorem observations (hq : Layout g N b (fun _ => False) Q) : data g N b Q := by
  obtain ⟨left,right⟩ := columns (N:=N) hq.pos
  exact ⟨left,by rw [right,hq.fixed]⟩

/-- With no universal cells, a clear translate has no earlier neighbours. -/
theorem win (hq : Layout g N b (fun _ => False) Q) (clear : Clear g) (L : ℕ) :
    tetrahedron (family N Q) 3 (x L) 9 :=
  game hq (sparse hq clear (K:=0) (fun _ _ h => h)) (strict L)

/-- The only new omission above 2 can be any specified label. Even this
single change preserves the full observations and the specified prefix. -/
theorem disable (g : Network) (hb : 0 < b) (bb : b < 17)
    (start : N ≤ L) (late : M ≤ L) (i : ℕ) :
    ∃ Q, Layout g N b (fun _ => False) Q ∧ data g N b Q ∧
      (∀ m ≤ M, m ∈ family N Q ↔ m ∈ family N (hub g N b (fun _ => False))) ∧
      x L i ∉ resSumset (family N Q) 3 ∧
      ∀ m ≥ 3, m ∉ resSumset (family N Q) 3 ↔ m = x L i := by
  let D (n : ℕ) := n = pp (L+i) 0
  let Q := Ambiguity.add g N b (fun _ => False) D
  have ni : N ≤ L+i := by omega
  have sub (n : ℕ) (h : D n) : source N n := ⟨L+i,0,ni,Nat.zero_le _,h⟩
  have lay : Layout g N b (fun _ => False) Q := by
    apply (Ambiguity.two_cells (D:=D) (Z:=fun _ => False) hb bb id id
      (show Touch g (L+i) (L+i) from Or.inl rfl) ?_).1
    exact fun _ h => ⟨L+i,0,ni,Nat.zero_le _,Or.inl rfl,h⟩
  refine ⟨Q,lay,observations lay,?_,?_,?_⟩
  · intro m hm
    apply Ambiguity.same_prefix (D:=D) _ hm
    intro n hn
    have := pp_large (L+i) 0
    unfold D at hn
    omega
  · exact (Ambiguity.row_failure (g:=g) (Z:=fun _ => False) (D:=D)
      hb bb ni (Nat.zero_le _)).mpr (Or.inr rfl)
  · intro m hm
    refine (Ambiguity.failures (g:=g) (Z:=fun _ => False) hb bb sub hm).trans ?_
    simp [D,x]

/-- A proposed quadruple, before checking membership in the vertex set. -/
def fits (L m a c d e : ℕ) : Prop :=
  a < c ∧ c < d ∧ d < e ∧
  edge (x L) m a c ∧ edge (x L) m a d ∧ edge (x L) m c d ∧
  edge (x L) m a e ∧ edge (x L) m c e ∧ edge (x L) m d e

/-- For any proposed quadruple there is a compatible completion missing
precisely its largest vertex among all integers from three onwards. -/
theorem refute (g : Network) (hb : 0 < b) (bb : b < 17)
    (start : N ≤ L) (late : M ≤ L) {a c d e : ℕ} (h : fits L m a c d e) :
    ∃ Q, Layout g N b (fun _ => False) Q ∧ data g N b Q ∧
      (∀ t ≤ M, t ∈ family N Q ↔ t ∈ family N (hub g N b (fun _ => False))) ∧
      e ∉ resSumset (family N Q) 3 ∧
      ∀ t ≥ 3, t ∉ resSumset (family N Q) 3 ↔ t = e := by
  obtain ⟨ac,cd,de,u,v,w,p,q,r⟩ := h
  obtain ⟨i,_,rfl⟩ := Four.recover (gap L) ac cd de u v w p q r
  exact disable g hb bb start late i

/-- Membership shared by all layouts with the indicated observations
and the indicated basis prefix. -/
def common (g : Network) (N b M e : ℕ) : Prop :=
  ∀ Q, Layout g N b (fun _ => False) Q → data g N b Q →
    (∀ t ≤ M, t ∈ family N Q ↔ t ∈ family N (hub g N b (fun _ => False))) →
    e ∈ resSumset (family N Q) 3

theorem no_common (g : Network) (hb : 0 < b) (bb : b < 17)
    (start : N ≤ L) (late : M ≤ L) (m : ℕ) :
    ¬ ∃ a c d e, fits L m a c d e ∧ common g N b M e := by
  rintro ⟨a,c,d,e,h,all⟩
  obtain ⟨Q,lay,same,pref,bad,_⟩ := refute g hb bb start late h
  exact bad (all Q lay same pref)

/-- All the layouts share the observations and each has a four-clique on
nine fixed collisions. No four vertices work for all compatible layouts,
even after prescribing a finite prefix and allowing more inputs. -/
theorem separation (hb : 0 < b) (bb : b < 17) (clear : Clear g)
    (start : N ≤ L) (late : M ≤ L) :
    StrictMono (x L) ∧ (∀ i j, i < j → 4*x L i < x L j) ∧
    (∀ Q i, collision (family N Q) 3 (x L i)) ∧
    (∀ Q, Layout g N b (fun _ => False) Q →
      data g N b Q ∧ tetrahedron (family N Q) 3 (x L) 9) ∧
    (∀ m, ¬ ∃ a c d e, fits L m a c d e ∧ common g N b M e) :=
  ⟨strict L,gap L,collisions N L,fun _ hq => ⟨observations hq,win hq clear L⟩,
    no_common g hb bb start late⟩

/-- In particular, launch in the very first source cell. -/
theorem first (N : ℕ) (hb : 0 < b) (bb : b < 17) (clear : Clear g) :
    StrictMono (x N) ∧ (∀ i j, i < j → 4*x N i < x N j) ∧
    (∀ Q, Layout g N b (fun _ => False) Q →
      data g N b Q ∧ (∀ i, collision (family N Q) 3 (x N i)) ∧
      tetrahedron (family N Q) 3 (x N) 9) ∧
    (∀ m, ¬ ∃ a c d e, fits N m a c d e ∧
      ∀ Q, Layout g N b (fun _ => False) Q → e ∈ resSumset (family N Q) 3) := by
  refine ⟨strict N,gap N,?_,?_⟩
  · intro Q hq
    exact ⟨observations hq,collisions N N Q,win hq clear N⟩
  · rintro m ⟨a,c,d,e,h,all⟩
    exact no_common g hb bb (N:=N) le_rfl (M:=N) le_rfl m
      ⟨a,c,d,e,h,fun Q lay _ _ => all Q lay⟩

end Erdos338.Four.Pair.Shift.Strategy

/- ShiftLocal.lean -/
/-!
A single successful translate can occur arbitrarily late at restricted
order four. The entire sequence of earlier neighbour sets and all basis
membership bits needed by these tests are preserved.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift
open Finset
open scoped Classical

variable {g : Network} {N b t i k : ℕ}

/-- Every change to the second column is made in a cell strictly after t. -/
def delayed (g : Network) (N b t : ℕ) : ℕ → Prop :=
  hub g N b (fun i => t < i)

private theorem beyond (hi : t < i) (k : ℕ) : 2*pp t 0 < pp i k := by
  have sq : (t+2)^2 ≤ (i+2)^2 := by
    rw [Nat.pow_two,Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  let a := 4*((t+2)^2+t+2)+2
  have low : 32^(4*((t+2)^2+0)+3) ≤ (32 : ℕ)^a :=
    Nat.pow_le_pow_right (by decide) (by unfold a; omega)
  have jump : 32^(a+1) ≤ (32 : ℕ)^(4*((i+2)^2+i+2)+2) :=
    Nat.pow_le_pow_right (by decide) (by unfold a; omega)
  rw [Nat.pow_succ] at jump
  have pos : 0 < (32 : ℕ)^a := Nat.pow_pos (by decide)
  have tail : 0 < (32 : ℕ)^(4*((i+2)^2+k)+3) := Nat.pow_pos (by decide)
  unfold pp
  unfold a at low jump pos
  omega

private theorem initial {n : ℕ} (hn : n ≤ 2*pp t 0) :
    delayed g N b t n ↔ core g N b n := by
  refine ⟨?_,Or.inl⟩
  rintro (good | ⟨i,k,_,_,hi,eq⟩)
  · exact good
  · have := beyond hi k
    rcases eq with eq | eq <;> omega

/-- Even the full basis prefix through the last possible query of the
test at t agrees with the unmodified core. -/
theorem delayed_prefix {n : ℕ} (hn : n ≤ 120*(2*pp t 0)+3) :
    n ∈ family N (delayed g N b t) ↔ n ∈ family N (core g N b) := by
  unfold family basis
  simp only [Set.mem_ofPred_eq]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl ?_)))
  apply exists_congr
  intro z
  by_cases eq : n = 3*z
  · have same := initial (g:=g) (N:=N) (b:=b) (t:=t) (n:=z/40) (by omega)
    simp only [column,same]
  · simp [eq]

private theorem initialPairs {n : ℕ} (hn : n ≤ 2*pp t 0) :
    pairs (delayed g N b t) n ↔ pairs (core g N b) n := by
  constructor
  · rintro ⟨u,v,hu,hv,ne,eq⟩
    exact ⟨u,v,(initial (by omega)).mp hu,(initial (by omega)).mp hv,ne,eq⟩
  · rintro ⟨u,v,hu,hv,ne,eq⟩
    exact ⟨u,v,Or.inl hu,Or.inl hv,ne,eq⟩

/-- The two columns give exactly the same neighbour sets through t. -/
theorem delayed_neighbours {j : ℕ} (hj : j ≤ t) :
    neighbours (source N) (delayed g N b t) j =
      neighbours (source N) (core g N b) j := by
  have le : pp j 0 ≤ pp t 0 := by
    rcases hj.eq_or_lt with rfl | lt
    · exact le_rfl
    · exact (pp_cross lt (Nat.zero_le _) 0).le
  ext i
  simp only [neighbours,mem_filter,mem_range]
  by_cases ij : i < j
  · have := pp_cross ij (Nat.zero_le _) 0
    rw [initialPairs (by omega)]
  · simp [ij]

/-- A prescribed cell having no earlier contacts passes the local test
with count zero. All later cells may still force order four. -/
theorem decoy_at (hb : 0 < b) (bb : b < 17) (nt : N ≤ t)
    (free : ∀ i, i < t → ¬ Touch g i t) :
    Layout g N b (fun i => t < i) (delayed g N b t) ∧
      (neighbours (source N) (delayed g N b t) t).card = 0 ∧
      restrictedOrder (family N (delayed g N b t)) = 4 := by
  have layout := hub_minimal g N (fun i => t < i) hb bb
  refine ⟨layout,?_,four layout ?_⟩
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨before,⟨a,k,na,hk,eq⟩,edge⟩ := mem_filter.mp hi
    have it := mem_range.mp before
    have ni : N ≤ i := (locate_cell (Nat.zero_le _) hk eq).symm ▸ na
    rcases (hub_edge layout ni nt (Nat.zero_le _) (Nat.zero_le _)).mp edge with
      late | late | touch
    · exact (Nat.not_lt_of_ge it.le) late
    · exact Nat.lt_irrefl _ late
    · exact free i it touch
  · exact fun M => ⟨t+M+1,by omega,by omega⟩

/-- Neither one late count nor any prescribed membership prefix
certifies the eventual order. -/
theorem decoy {g : Network} (clear : Clear g) (N : ℕ) {b : ℕ}
    (hb : 0 < b) (bb : b < 17) (M : ℕ) :
    ∃ t ≥ N+M, ∃ Z Q, Layout g N b Z Q ∧
      (neighbours (source N) Q t).card = 0 ∧
      restrictedOrder (family N Q) = 4 ∧
      (∀ n ≤ M, n ∈ family N Q ↔ n ∈ family N (core g N b)) := by
  obtain ⟨t,late,free⟩ := clear (N+M)
  obtain ⟨layout,zero,fourth⟩ := decoy_at hb bb (show N ≤ t by omega) free
  refine ⟨t,late,_,_,layout,zero,fourth,?_⟩
  intro n hn
  have := pp_large t 0
  exact delayed_prefix (by omega)

end Erdos338.Four.Pair.Shift
