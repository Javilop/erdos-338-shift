/-
Copyright 2026 Javi Lopez. Released under Apache 2.0. See NOTICE.
Proofs and formalization by OpenAI Codex (Astra).
-/
module

public import Transfers
public import Translate
public import SparseOrder

@[expose] public section

/- ShiftPeriod.lean -/
/-!
For the comb, every earlier contact at an even column comes from
one of the two selected cells. Periodicity transports that contact
to the fixed test column. No classification of the selected cells,
or of missing totals, is needed for the forward test.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift
open Finset
open scoped Classical

def comb : Network where
  lo i := if i%2 = 0 then 0 else i
  hi i := i+1
  lt i := by split <;> first | exact Nat.zero_lt_succ i | exact Nat.lt_succ_self i
  cap _ := le_rfl

variable {N T i j : ℕ}

theorem comb_gap (ij : i < j) (even : j%2 = 0) : ¬Touch comb i j := by
  simp only [Touch, comb, ite_eq_left even]
  split <;> omega

theorem comb_clear : Clear comb := by
  intro M
  exact ⟨2*M,by omega,fun _ ij => comb_gap ij (by omega)⟩

private theorem cell_zero : source N (pp i 0) ↔ N ≤ i := by
  constructor
  · rintro ⟨a,k,na,hk,eq⟩
    have := locate_cell (by omega : 0 ≤ i+1) hk eq
    omega
  · exact fun ni => ⟨i,0,ni,by omega,rfl⟩

variable {b : ℕ} {Z Q : ℕ → Prop}

/-- Exact local description of an incidence in an even column. -/
theorem comb_even (hq : Layout comb N b Z Q)
    (ni : N ≤ i) (ij : i < j) (even : j%2 = 0) :
    pairs Q (pp i 0 + pp j 0) ↔ Z i ∨ Z j := by
  rw [hub_edge hq ni (by omega) (by omega) (by omega), or_iff_left (comb_gap ij even)]

private theorem phase (ht : 0 < T) (per : ∀ i ≥ N, Z (i+T) ↔ Z i)
    (ni : N ≤ i) (zi : Z i) : ∃ t, N ≤ t ∧ t < N+T ∧ Z t := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases small : i < N+T
    · exact ⟨i,ni,small,zi⟩
    have earlier : Z (i-T) := (per (i-T) (by omega)).mp (by rwa [show i-T+T=i by omega])
    exact ih (i-T) (by omega) (by omega) earlier

private theorem repeat_point (ht : 0 < T) (per : ∀ i ≥ N, Z (i+T) ↔ Z i)
    (ni : N ≤ i) (zi : Z i) (M : ℕ) : ∃ t, N ≤ t ∧ M ≤ t ∧ Z t := by
  induction M with
  | zero => exact ⟨i,ni,by omega,zi⟩
  | succ M ih =>
    obtain ⟨t,nt,mt,zt⟩ := ih
    exact ⟨t+T,by omega,by omega,(per t nt).mpr zt⟩

private theorem edge_of_mark (hq : Layout comb N b Z Q)
    (ni : N ≤ i) (ij : i < j) (zi : Z i) :
    i ∈ neighbours (source N) Q j := by
  refine mem_filter.mpr ⟨mem_range.mpr ij,cell_zero.mpr ni,?_⟩
  exact (hub_edge hq ni (by omega) (by omega) (by omega)).mpr (Or.inl zi)

/-- An incidence from any even column transfers to the test column,
with the new row index in the first period. -/
theorem even_transport (hq : Layout comb N b Z Q) (ht : 0 < T)
    (per : ∀ i ≥ N, Z (i+T) ↔ Z i) (nj : N ≤ j) (even : j%2 = 0)
    (hit : (neighbours (source N) Q j).Nonempty) :
    ∃ t, N ≤ t ∧ t < N+T ∧ t ∈ neighbours (source N) Q (2*(N+T)) := by
  obtain ⟨i,hi⟩ := hit
  obtain ⟨small,src,pair⟩ := mem_filter.mp hi
  have ij := mem_range.mp small
  have ni := cell_zero.mp src
  have localPoint : ∃ t, N ≤ t ∧ t < N+T ∧ Z t := by
    rcases (comb_even hq ni ij even).mp pair with zi|zj
    · exact phase ht per ni zi
    · exact phase ht per nj zj
  obtain ⟨t,nt,lt,zt⟩ := localPoint
  exact ⟨t,nt,lt,edge_of_mark hq nt (by omega) zt⟩

theorem periodic_bad (hq : Layout comb N b Z Q) (ht : 0 < T)
    (per : ∀ i ≥ N, Z (i+T) ↔ Z i)
    (bad : (neighbours (source N) Q (2*(N+T))).card ≠ 0) :
    ∀ M, ∃ i, M ≤ i ∧ Z i := by
  intro M
  obtain ⟨t,mem⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
  obtain ⟨lt,src,pair⟩ := mem_filter.mp mem
  have nt := cell_zero.mp src
  have pts : ∃ x, N ≤ x ∧ M ≤ x ∧ Z x := by
    rcases (comb_even hq nt (mem_range.mp lt) (by omega)).mp pair with zt|zj
    · exact repeat_point ht per nt zt M
    · exact repeat_point ht per (by omega) zj M
  obtain ⟨x,_,mx,zx⟩ := pts
  exact ⟨x,mx,zx⟩

/-- A single finite column detects the existence of arbitrarily late
empty columns. The forward implication uses only incidence transport. -/
theorem periodic (hq : Layout comb N b Z Q) (ht : 0 < T)
    (per : ∀ i ≥ N, Z (i+T) ↔ Z i) :
    (neighbours (source N) Q (2*(N+T))).card = 0 ↔ Light (source N) Q 0 := by
  constructor
  · intro test M
    refine ⟨2*(N+M),by omega,cell_zero.mpr (by omega),?_⟩
    by_contra! hit
    obtain ⟨t,_,_,mem⟩ := even_transport hq ht per
      (j:=2*(N+M)) (by omega) (by omega) (card_pos.mp hit)
    have pos := card_pos.mpr (show (neighbours (source N) Q (2*(N+T))).Nonempty from ⟨t,mem⟩)
    omega
  · intro light
    by_contra bad
    obtain ⟨i,ni,zi⟩ := periodic_bad hq ht per bad N
    obtain ⟨j,ij,_,empty⟩ := light (i+1)
    have mem := edge_of_mark hq ni (j:=j) (by omega) zi
    have pos := card_pos.mpr (show (neighbours (source N) Q j).Nonempty from ⟨i,mem⟩)
    omega

end Erdos338.Four.Pair.Shift

/- ShiftFinite.lean -/
/-!
For periodic input, one finite translate suffices. The starting index
is read from the first column by inspecting successive first slots.
The period bound can also be fixed for the subclass, for instance one.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

variable {N b T : ℕ} {Z Q : ℕ → Prop}

def start (A : Set ℕ) (s : ℕ) : Prop :=
  readP A (pp s 0) ∧ ∀ i < s, ¬readP A (pp i 0)

def probe (A : Set ℕ) (T : ℕ) : Prop :=
  ∃ s, start A s ∧ (neighbours (readP A) (readQ A) (2*(s+T))).card = 0

theorem start_iff (h : ¬Q 0) {s : ℕ} : start (family N Q) s ↔ s = N := by
  have slot (i : ℕ) : readP (family N Q) (pp i 0) ↔ N ≤ i := by
    rw [(columns (N:=N) h).1]
    constructor
    · rintro ⟨j,l,nj,hl,eq⟩
      exact (locate_cell (Nat.zero_le _) hl eq).symm ▸ nj
    · exact fun ni => ⟨i,0,ni,Nat.zero_le _,rfl⟩
  simp only [start,slot]
  constructor
  · rintro ⟨ns,hmin⟩
    exact le_antisymm (le_of_not_gt (fun lt => hmin N lt le_rfl)) ns
  · rintro rfl
    exact ⟨le_rfl,fun _ lt => not_le.mpr lt⟩

theorem read_probe (h : ¬Q 0) : probe (family N Q) T ↔
    (neighbours (source N) Q (2*(N+T))).card = 0 := by
  obtain ⟨p,q⟩ := columns (N:=N) h
  simp only [probe,start_iff h,p,q,exists_eq_left]

theorem finite_decision (hq : Layout comb N b Z Q) (ht : 0 < T)
    (per : ∀ i ≥ N, Z (i+T) ↔ Z i) :
    basisOrder (family N Q) = 3 ∧
    (restrictedOrder (family N Q) = 3 ↔ probe (family N Q) T) ∧
    (restrictedOrder (family N Q) = 4 ↔ ¬probe (family N Q) T) ∧
    (probe (family N Q) T → ∀ x : ℕ → ℕ, StrictMono x → tetrahedron (family N Q) 3 x 9) := by
  have rate0 (yes : probe (family N Q) T) : rate (family N Q) 0 :=
    (read_rate hq.pos).mpr ((periodic hq ht per).mp ((read_probe hq.pos).mp yes))
  have small (yes : probe (family N Q) T) := positive hq (rate0 yes)
  have large (no : ¬probe (family N Q) T) : restrictedOrder (family N Q) = 4 :=
    four hq (periodic_bad hq ht per (fun ok => no ((read_probe hq.pos).mpr ok)))
  refine ⟨(decision hq comb_clear).1,⟨?_,small⟩,⟨?_,large⟩,fun h _ inc => game hq (rate0 h) inc⟩
  · intro yes
    by_contra no
    rw [large no] at yes
    contradiction
  · intro no yes
    rw [small yes] at no
    contradiction

/-- Each starting index gives two bases, even at the fixed period one.
Within each sequence the first-column reading separates all indices. -/
theorem both :
    ∃ U V : ℕ → Set ℕ, Function.Injective U ∧ Function.Injective V ∧
      ∀ n, start (U n) n ∧ start (V n) n ∧
        basisOrder (U n) = 3 ∧ basisOrder (V n) = 3 ∧
        restrictedOrder (U n) = 3 ∧ restrictedOrder (V n) = 4 ∧
        probe (U n) 1 ∧ ¬probe (V n) 1 ∧
        (∀ x : ℕ → ℕ, StrictMono x → tetrahedron (U n) 3 x 9) := by
  let A := fun (W : ℕ → Prop) n => family n (hub comb n 1 W)
  have lay (W : ℕ → Prop) n :=
    hub_minimal comb n (b:=1) W (by decide) (by decide)
  have first (W) (n s : ℕ) : start (A W n) s ↔ s = n :=
    start_iff (N:=n) (lay W n).pos
  have inj (W) : Function.Injective (A W) := by
    intro i j eq
    apply (first W j i).mp
    rw [← eq]
    exact (first W i i).mpr rfl
  let off := fun _ : ℕ => False
  let on' := fun _ : ℕ => True
  refine ⟨A off,A on',inj _,inj _,?_⟩
  intro n
  have yes := finite_decision (lay off n) (T:=1) (by decide) (by simp [off])
  have no := finite_decision (lay on' n) (T:=1) (by decide) (by simp [on'])
  have small := positive (lay off n) (sparse (lay off n) comb_clear (K:=0) (by simp [off]))
  have large := four (lay on' n) (fun m => ⟨m,le_rfl,True.intro⟩)
  have test := yes.2.1.mp small
  exact ⟨(first off n n).mpr rfl, (first on' n n).mpr rfl,yes.1,no.1,small,large,
    test,no.2.2.1.mp large,yes.2.2.2 test⟩

end Erdos338.Four.Pair.Shift
