/-
Copyright 2026 Javi Lopez. Released under Apache 2.0. See NOTICE.
Proofs and formalization by OpenAI Codex (Astra).
-/
module

public import Moves
public import PairDecision
public import Transfers

@[expose] public section

/- ShiftOrders.lean -/
/-!
The four-vertex theorem is applied to an arbitrary second column. Only
the converse, in a separate lemma, needs an obstruction to membership.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

variable {g : Network} {N b n d : ℕ} {Z Q : ℕ → Prop}

theorem source_pos (h : source N n) : 0 < n := by
  obtain ⟨i,k,_,_,rfl⟩ := h
  have := pp_large i k
  omega

theorem columns (h : ¬Q 0) :
    readP (family N Q) = source N ∧ readQ (family N Q) = Q := by
  have p0 : ¬source N 0 := fun h => (Nat.lt_irrefl 0) (source_pos h)
  have both := readBack (E:=fun _ => False) (W:=fun _ => False) p0 h
  exact ⟨both.1,both.2.1⟩

theorem three (ok : test (family N Q) 3) : restrictedOrder (family N Q) = 3 := by
  have ho : HasOrder (family N Q) 3 :=
    ordinary (source N) Q (fun _ => False) (fun _ => False)
  have least := leastThree (source N) Q (fun _ => False) (fun _ => False)
  exact ((Four.eq_order _ ⟨3,ho⟩).mpr ⟨3,ho,least,ok⟩).trans
    (orderValue (source N) Q (fun _ => False) (fun _ => False))

private theorem missing (hq : Layout g N b Z Q)
    (unbounded : ∀ M, ∃ i, M ≤ i ∧ Z i) (M : ℕ) :
    ∃ n, M ≤ n ∧ n ∉ resSumset (family N Q) 3 := by
  obtain ⟨i,hi,zi⟩ := unbounded (N+M)
  have hp : source N (pp i 0) := ⟨i,0,by omega,by omega,rfl⟩
  have pos := source_pos hp
  have hit : Q (pp i 0) :=
    hq.contains _ (Or.inr ⟨i,0,by omega,by omega,zi,Or.inl rfl⟩)
  have bad : Fail (source N) Q (fun _ => False) (fun _ => False) (pp i 0) := by
    refine ⟨hp,hit,?_⟩
    rintro ⟨_,_,_,falseTag,_⟩
    exact falseTag
  refine ⟨_,?_,obstruction pos bad⟩
  have := pp_large i 0
  unfold line
  omega

theorem four (hq : Layout g N b Z Q)
    (unbounded : ∀ M, ∃ i, M ≤ i ∧ Z i) :
    restrictedOrder (family N Q) = 4 := by
  have up : restrictedOrder (family N Q) ≤ ((4 : ℕ) : ℕ∞) :=
    restrictedOrder_le (fourTerms (source N) Q (fun _ => False) (fun _ => False))
  have dn : ((4 : ℕ) : ℕ∞) ≤ restrictedOrder (family N Q) := by
    refine le_iInf fun t => le_iInf fun h => ENat.natCast_le_natCast.mpr ?_
    by_contra! less
    obtain ⟨M,tail⟩ := Filter.eventually_atTop.mp h
    obtain ⟨n,hn,bad⟩ := missing hq unbounded M
    obtain ⟨s,sub,sz,eq⟩ := tail n hn
    exact bad ⟨s,sub,by omega,eq⟩
  simpa using le_antisymm up dn

end Erdos338.Four.Pair.Shift

/- ShiftDecision.lean -/
/-!
For arbitrarily late translates count the previous first slots hit
by a sum of two different entries in the second column. The scalar
bound forces a clique on any challenge, with no exception search.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift
open Finset
open scoped Classical

variable {g : Network} {N b r : ℕ} {Z Q : ℕ → Prop}

/-- Only membership in the given set occurs in this condition. -/
def rate (A : Set ℕ) (r : ℕ) : Prop := Light (readP A) (readQ A) r

theorem read_rate (h : ¬Q 0) : rate (family N Q) r ↔ Light (source N) Q r := by
  obtain ⟨left,right⟩ := columns (N:=N) h
  rw [rate,left,right]

/-- One observed column works on its entire prefix. There is no assumption
at all on subsequent columns, or even on the eventual answer. -/
theorem local_game (hq : Layout g N b Z Q) {t : ℕ}
    (nt : N ≤ t) (small : (neighbours (source N) Q t).card ≤ r)
    {x : ℕ → ℕ} (inc : StrictMono x)
    (bound : ∀ i < 2*r+9, x i < line (pp t 0)) :
    tetrahedron (family N Q) 3 x (2*r+9) := by
  rw [show 2*r+9 = 2*(r+2)+5 by omega] at bound ⊢
  exact force (transfer hq nt small) inc bound

/-- Each challenge can use a different translate. -/
theorem game (hq : Layout g N b Z Q) (h : rate (family N Q) r)
    {x : ℕ → ℕ} (inc : StrictMono x) : tetrahedron (family N Q) 3 x (2*r+9) := by
  obtain ⟨t,late,_,small⟩ := (read_rate hq.pos).mp h (N+x (2*r+9))
  apply local_game hq (show N ≤ t by omega) small inc
  intro i hi
  have := inc hi
  have := pp_large t 0
  unfold line
  omega

theorem positive (hq : Layout g N b Z Q) (h : rate (family N Q) r) :
    restrictedOrder (family N Q) = 3 :=
  three ⟨2*r+9,fun _ inc _ => game hq h inc⟩

/-- The converse uses the supply of columns with no earlier contacts. -/
theorem sparse (hq : Layout g N b Z Q) (clear : Clear g)
    {K : ℕ} (tail : ∀ i, K ≤ i → ¬Z i) : rate (family N Q) K := by
  rw [read_rate hq.pos]
  intro M
  obtain ⟨j,hj,free⟩ := clear (N+K+M)
  have nj : N ≤ j := by omega
  refine ⟨j,by omega,⟨j,0,nj,Nat.zero_le _,rfl⟩,?_⟩
  have sub : neighbours (source N) Q j ⊆ range K := by
    intro i hi
    obtain ⟨before,⟨src,edge⟩⟩ := mem_filter.mp hi
    obtain ⟨a,k,na,hk,eq⟩ := src
    have ni : N ≤ i := (locate_cell (Nat.zero_le _) hk eq).symm ▸ na
    rcases (hub_edge hq ni nj (Nat.zero_le _) (Nat.zero_le _)).mp edge with zi|zj|hit
    · exact mem_range.mpr (lt_of_not_ge (fun ge => tail i ge zi))
    · exact (tail j (by omega) zj).elim
    · exact (free i (mem_range.mp before) hit).elim
  exact (card_le_card sub).trans (card_range _).le

theorem negative (hq : Layout g N b Z Q) (clear : Clear g)
    (h : ¬∃ r, rate (family N Q) r) : restrictedOrder (family N Q) = 4 := by
  apply four hq
  by_contra! bounded
  obtain ⟨K,tail⟩ := bounded
  exact h ⟨K,sparse hq clear tail⟩

theorem decision (hq : Layout g N b Z Q) (clear : Clear g) :
    basisOrder (family N Q) = 3 ∧
    (restrictedOrder (family N Q) = basisOrder (family N Q) ↔
      ∃ r, rate (family N Q) r) ∧
    (restrictedOrder (family N Q) = 4 ↔ ¬∃ r, rate (family N Q) r) := by
  have low : basisOrder (family N Q) = 3 :=
    orderValue (source N) Q (fun _ => False) (fun _ => False)
  refine ⟨low,?_,?_⟩
  · rw [low]
    constructor
    · intro yes
      by_contra no
      rw [negative hq clear no] at yes
      contradiction
    · rintro ⟨r,h⟩
      exact positive hq h
  · refine ⟨?_,negative hq clear⟩
    rintro no ⟨r,h⟩
    rw [positive hq h] at no
    contradiction

end Erdos338.Four.Pair.Shift
