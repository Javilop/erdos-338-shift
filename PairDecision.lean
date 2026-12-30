/-
Copyright 2026 Javi Lopez. Released under Apache 2.0. See NOTICE.
Proofs and formalization by OpenAI Codex (Astra).
-/
module

public import PairSource
public import PairPositive

@[expose] public section

/- PairOrders.lean -/
/-!
A missing primary pair can be repaired only by two distinct extra tags.
A separate residue obstruction gives the lower bound on ordinary order
without any sparsity or positivity assumption on the four predicates.
-/

set_option autoImplicit false
namespace Erdos338.Four.Pair
open Finset

variable {P Q E W : ℕ → Prop}

def Fail (P Q E W : ℕ → Prop) (n : ℕ) : Prop :=
  P n ∧ Q n ∧ ¬ ∃ t, Word E W n t

private def tag (E : ℕ → Prop) (x : ℕ) : Prop :=
  x = 1 ∨ x = 4 ∨ x = 10 ∨ ∃ t, E t ∧ x = 120*t + 31

private theorem splitBasis {x : ℕ} (hx : x ∈ basis P Q E W) :
    tag E x ∨ ∃ k, column P Q W k ∧ x = 3*k := by
  rcases hx with h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr h

private theorem tagMod {x : ℕ} (hx : tag E x) : x % 3 = 1 := by
  rcases hx with rfl | rfl | rfl | ⟨t, _, rfl⟩ <;> omega

/-- Two ordered tags, with a possible multiple of three as a third term.
The value k = 0 accounts for the case of just two summands. -/
private theorem impossiblePair {i x y k : ℕ} (hi : 0 < i)
    (bad : Fail P Q E W i) (hx : tag E x) (hy : tag E y) (lt : x < y)
    (hk : k = 0 ∨ column P Q W k) (total : x + y + 3*k = line i) : False := by
  unfold line at total
  rcases hk with rfl | hk
  · rcases hx with rfl | rfl | rfl | ⟨t, _, rfl⟩ <;>
      rcases hy with rfl | rfl | rfl | ⟨u, _, rfl⟩ <;> omega
  obtain ⟨_, h31, h33, h34, h0, h1, h3, h24⟩ := hk
  obtain ⟨hp, hq, noWord⟩ := bad
  rcases hx with rfl | rfl | rfl | ⟨t, ht, rfl⟩
  · rcases hy with rfl | rfl | rfl | ⟨u, _, rfl⟩
    · omega
    · have small := h3 (by omega)
      omega
    · exact h1 (by omega) (by omega) ((show i = k/40 by omega) ▸ hq)
    · exact h34 (by omega)
  · rcases hy with rfl | rfl | rfl | ⟨u, _, rfl⟩
    · omega
    · omega
    · exact h0 (by omega) ((show i = k/40 by omega) ▸ hp)
    · exact h33 (by omega)
  · rcases hy with rfl | rfl | rfl | ⟨u, _, rfl⟩
    · omega
    · omega
    · omega
    · exact h31 (by omega)
  · rcases hy with rfl | rfl | rfl | ⟨u, hu, rfl⟩
    · omega
    · omega
    · omega
    · exact noWord ⟨t, u, k/40, ht, hu, by omega, h24 (by omega), by omega⟩

/-- A positive failed index produces a genuinely missing restricted total. -/
theorem obstruction {i : ℕ} (hi : 0 < i) (bad : Fail P Q E W i) :
    line i ∉ resSumset (basis P Q E W) 3 := by
  rintro ⟨S, sub, sz, total⟩
  let T := S.filter (fun x => x % 3 = 1)
  let R := S \ T
  have tin : T ⊆ S := filter_subset _ _
  have tagged : ∀ x ∈ T, tag E x := by
    intro x h
    obtain ⟨hs, mod⟩ := mem_filter.mp h
    rcases splitBasis (sub x hs) with ht | ⟨k, _, eq⟩
    · exact ht
    · omega
  have rest : ∀ x ∈ R, ∃ k, column P Q W k ∧ x = 3*k := by
    intro x h
    obtain ⟨hs, ht⟩ := mem_sdiff.mp h
    rcases splitBasis (sub x hs) with hx | hx
    · exact (ht (mem_filter.mpr ⟨hs, tagMod hx⟩)).elim
    · exact hx
  have modT : (∑ x ∈ T, x) % 3 = T.card % 3 := by
    have ones : (∑ x ∈ T, x % 3) = ∑ _x ∈ T, (1 : ℕ) :=
      sum_congr rfl (fun x h => tagMod (tagged x h))
    rw [sum_nat_mod, ones]
    simp
  have modR : (∑ x ∈ R, x) % 3 = 0 := by
    have zeros : ∀ x ∈ R, x % 3 = 0 := by
      intro x hx
      obtain ⟨k, _, eq⟩ := rest x hx
      omega
    rw [sum_nat_mod, sum_eq_zero zeros, Nat.zero_mod]
  have sums : (∑ x ∈ R, x) + (∑ x ∈ T, x) = line i :=
    (sum_sdiff (f := fun x => x) tin).trans total
  have cards : R.card + T.card = S.card := card_sdiff_add_card_eq_card tin
  have two : T.card = 2 := by unfold line at sums; omega
  have rem : ∃ k, (k = 0 ∨ column P Q W k) ∧ (∑ x ∈ R, x) = 3*k := by
    by_cases empty : R.card = 0
    · exact ⟨0, Or.inl rfl, by rw [card_eq_zero.mp empty, sum_empty, Nat.mul_zero]⟩
    obtain ⟨x, ex⟩ := card_eq_one.mp (show R.card = 1 by omega)
    obtain ⟨k, hk, eq⟩ := rest x (by rw [ex]; simp)
    exact ⟨k, Or.inr hk, by rw [ex, sum_singleton, eq]⟩
  obtain ⟨k, hk, rk⟩ := rem
  obtain ⟨x, y, ne, te⟩ := card_eq_two.mp two
  have hx := tagged x (by rw [te]; simp)
  have hy := tagged y (by rw [te]; simp)
  rw [rk, te, sum_pair ne] at sums
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact impossiblePair hi bad hx hy lt hk (by omega)
  · exact impossiblePair hi bad hy hx gt hk (by omega)

/-- The progression 120*n+23 is missed at budget two, even with repetitions. -/
theorem leastThree (P Q E W : ℕ → Prop) (t : ℕ)
    (ho : HasOrder (basis P Q E W) t) : 3 ≤ t := by
  obtain ⟨N, all⟩ := Filter.eventually_atTop.mp ho
  obtain ⟨S, sub, sz, total⟩ := all (3*(40*N+7)+2) (by omega)
  by_contra small
  have sizes : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases sizes with h0 | h1 | h2
  · rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at total
    omega
  · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp h1
    rw [Multiset.sum_singleton] at total
    rcases sub x (by simp) with eq | eq | eq | ⟨u, _, eq⟩ | ⟨u, _, eq⟩ <;> omega
  · obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp h2
    have hx := sub x (by simp)
    have hy := sub y (by simp)
    simp at total
    rcases hx with ex | ex | ex | ⟨u, _, ex⟩ | ⟨u, _, ex⟩ <;>
      rcases hy with ey | ey | ey | ⟨v, _, ey⟩ | ⟨v, _, ey⟩ <;> omega

end Erdos338.Four.Pair

/- PairDecision.lean -/
/-!
The converse. Two disjoint links identify common anchors in both
columns. The last three positions of a long run cannot all admit
words, since two such words would agree in parity.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair
noncomputable section

variable {P Q E W : ℕ → Prop}

/-- Long runs give obstructions arbitrarily far out. This is the only
direction that needs the inverse description of a missing row. -/
theorem inverse (hp : B4 P) (hq : B4 Q) (N : ℕ)
    (run : Run (shadow P Q E W) (N+4)) :
    ∃ n, N ≤ n ∧ n ∉ resSumset (basis P Q E W) 3 := by
  obtain ⟨w,d,u,hw,hd,cols,grow,links⟩ := run
  obtain ⟨p,hp0,px⟩ := align hp (D:=shadow P Q E W) (fun _ a => a.1)
    (by omega) hw hd cols grow links
  obtain ⟨q,hq0,qx⟩ := align hq (D:=shadow P Q E W) (fun _ a => a.2.1)
    (by omega) hw hd cols grow links
  have pq : p = q := by omega
  subst q
  let z := fun i => u i - p
  have high (i : ℕ) (hi : i < N+4) : i ≤ z i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have ip := (px i (by omega)).1
      have := ih (by omega)
      have := grow i (i+1) (by omega) hi
      dsimp [z] at *
      omega
  by_contra miss
  have get (i : ℕ) (hi : N < i) (ik : i < N+4) : ∃ t, Word E W (z i) t := by
    by_contra fail
    have := high i ik
    have b : Fail P Q E W (z i) := ⟨(px i ik).2,(qx i ik).2,fail⟩
    exact miss ⟨line (z i), by unfold line; omega, obstruction (by omega) b⟩
  have different {i j t r : ℕ} (a : Word E W (z i) t) (b : Word E W (z j) r)
      (ij : i < j) (jk : j < N+4) (near : j ≤ i+2) : t%2 ≠ r%2 := by
    intro same
    obtain ⟨s,hs,e⟩ := links i j ij jk near
    obtain ⟨le1,v1⟩ := px i (by omega)
    obtain ⟨le2,v2⟩ := px j jk
    have := grow i j ij jk
    exact hs.2.2 ⟨z i,z j,t,r,v1,v2,by dsimp [z]; omega,by dsimp [z]; omega,a,b,same⟩
  obtain ⟨t,a⟩ := get (N+1) (by omega) (by omega)
  obtain ⟨r,b⟩ := get (N+2) (by omega) (by omega)
  obtain ⟨s,c⟩ := get (N+3) (by omega) (by omega)
  have := different a b (by omega) (by omega) (by omega)
  have := different a c (by omega) (by omega) (by omega)
  have := different b c (by omega) (by omega) (by omega)
  omega

/-- A criterion on four sets read from individual progressions of A. -/
def criterion (P Q E W : ℕ → Prop) : Prop :=
  ∃ k, 0 < k ∧ ¬ Run (shadow P Q E W) k

theorem decision (hp : B4 P) (hq : B4 Q) :
    restrictedOrder (basis P Q E W) = basisOrder (basis P Q E W) ↔
      criterion P Q E W := by
  have ho := ordinary P Q E W
  constructor
  · intro eq
    have hr := attained_restricted (eq.le.trans (basisOrder_le ho))
    obtain ⟨N,tail⟩ := Filter.eventually_atTop.mp hr
    refine ⟨N+4,by omega,?_⟩
    intro run
    obtain ⟨n,hn,bad⟩ := inverse hp hq N run
    exact bad (tail n hn)
  · rintro ⟨k,hk,stop⟩
    exact (Four.eq_order _ ⟨3,ho⟩).mpr
      ⟨3,ho,leastThree P Q E W,_,fun _ inc _ => force hp hk stop inc⟩

end
end Erdos338.Four.Pair

/- PairRead.lean -/
/-!
The four predicates are determined by the basis itself. The criterion
uses no extra presentation or parameter. The two possible exact
restricted orders on this class are three and four.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair
open Finset
noncomputable section

def readP (A : Set ℕ) (n : ℕ) : Prop := 0 < n ∧ 120*n ∉ A
def readQ (A : Set ℕ) (n : ℕ) : Prop := 0 < n ∧ 120*n+3 ∉ A
def readE (A : Set ℕ) (n : ℕ) : Prop := 120*n+31 ∈ A
def readW (A : Set ℕ) (n : ℕ) : Prop := 120*n+72 ∈ A

def fromSet (A : Set ℕ) : Prop := criterion (readP A) (readQ A) (readE A) (readW A)

variable {P Q E W : ℕ → Prop}

/-- Only the two primary columns start at index one. -/
theorem readBack (p0 : ¬P 0) (q0 : ¬Q 0) :
    readP (basis P Q E W) = P ∧ readQ (basis P Q E W) = Q ∧
    readE (basis P Q E W) = E ∧ readW (basis P Q E W) = W := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext n <;> apply propext
  · constructor
    · rintro ⟨hn,miss⟩
      by_contra pn
      have c : column P Q W (40*n) := by
        unfold column
        rw [show 40*n/40=n by omega]
        exact ⟨by omega,by omega,by omega,by omega,fun _ => pn,
          by intros; omega,by intros; omega,by intros; omega⟩
      exact miss (Or.inr (Or.inr (Or.inr (Or.inr ⟨_,c,by omega⟩))))
    · intro pn
      have hn : n ≠ 0 := fun e => p0 (e ▸ pn)
      refine ⟨by omega,?_⟩
      rintro (t|t|t|⟨_,_,t⟩|⟨b,h,e⟩) <;> try omega
      have first := h.2.2.2.2.1 (by omega)
      exact first ((show n = b/40 by omega) ▸ pn)
  · constructor
    · rintro ⟨hn,miss⟩
      by_contra qn
      have c : column P Q W (40*n+1) := by
        unfold column
        rw [show (40*n+1)/40=n by omega]
        exact ⟨by omega,by omega,by omega,by omega,by intros; omega,
          fun _ _ => qn,by intros; omega,by intros; omega⟩
      exact miss (Or.inr (Or.inr (Or.inr (Or.inr ⟨_,c,by omega⟩))))
    · intro qn
      have hn : n ≠ 0 := fun e => q0 (e ▸ qn)
      refine ⟨by omega,?_⟩
      rintro (t|t|t|⟨_,_,t⟩|⟨b,h,e⟩) <;> try omega
      have second := h.2.2.2.2.2.1 (by omega) (by omega)
      exact second ((show n = b/40 by omega) ▸ qn)
  · constructor
    · rintro (t|t|t|⟨u,eu,t⟩|⟨_,_,t⟩) <;> try omega
      exact (show u=n by omega) ▸ eu
    · intro h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_,h,rfl⟩)))
  · constructor
    · rintro (t|t|t|⟨_,_,t⟩|⟨b,h,e⟩) <;> try omega
      have := h.2.2.2.2.2.2.2 (by omega)
      exact (show b/40=n by omega) ▸ this
    · intro wn
      have c : column P Q W (40*n+24) := by
        unfold column
        rw [show (40*n+24)/40=n by omega]
        exact ⟨by omega,by omega,by omega,by omega,by intros; omega,
          by intros; omega,by intros; omega,fun _ => wn⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_,c,by omega⟩)))

theorem fromSet_iff (hp : B4 P) (hq : B4 Q) (p0 : ¬P 0) (q0 : ¬Q 0) :
    restrictedOrder (basis P Q E W) = basisOrder (basis P Q E W) ↔
      fromSet (basis P Q E W) := by
  obtain ⟨a,b,c,d⟩ := readBack (E:=E) (W:=W) p0 q0
  unfold fromSet
  rw [a,b,c,d]
  exact decision hp hq

theorem orderValue (P Q E W : ℕ → Prop) :
    basisOrder (basis P Q E W) = 3 := by
  have up : basisOrder (basis P Q E W) ≤ ((3 : ℕ) : ℕ∞) :=
    basisOrder_le (ordinary P Q E W)
  have dn : ((3 : ℕ) : ℕ∞) ≤ basisOrder (basis P Q E W) :=
    le_iInf fun t => le_iInf fun h =>
      ENat.natCast_le_natCast.mpr (leastThree P Q E W t h)
  simpa using le_antisymm up dn

/-- Four distinct terms cover the extra progression even when no
word is available. The proof of the budget-three bound is separate. -/
theorem fourTerms (P Q E W : ℕ → Prop) : HasRestrictedOrder (basis P Q E W) 4 := by
  apply Filter.eventually_atTop.mpr
  refine ⟨3,?_⟩
  intro n hn
  rcases rows P Q E W n hn with ⟨s,a,b,c⟩|⟨i,hi,rfl⟩
  · exact ⟨s,a,by omega,c⟩
  have a : 3 ∈ basis P Q E W := by
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨1,?_,rfl⟩)))
    unfold column
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> omega
  have b : 4 ∈ basis P Q E W := Or.inr (Or.inl rfl)
  have c : 10 ∈ basis P Q E W := Or.inr (Or.inr (Or.inl rfl))
  let v := 3*(40*i-1)
  have d : v ∈ basis P Q E W := by
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨40*i-1,?_,rfl⟩)))
    unfold column
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> omega
  have va : 3 ≠ v := by unfold v; omega
  have vb : 4 ≠ v := by unfold v; omega
  have vc : 10 ≠ v := by unfold v; omega
  refine ⟨{3,4,10,v},by simp [a,b,c,d],by simp [va,vb,vc],?_⟩
  rw [sum_insert (show 3 ∉ ({4,10,v} : Finset ℕ) by simp [va]),
      sum_insert (show 4 ∉ ({10,v} : Finset ℕ) by simp [vb]),sum_pair vc]
  unfold v line
  omega

theorem exactOrders (hp : B4 P) (hq : B4 Q) (p0 : ¬P 0) (q0 : ¬Q 0) :
    basisOrder (basis P Q E W) = 3 ∧
    (restrictedOrder (basis P Q E W) = 3 ↔ fromSet (basis P Q E W)) ∧
    (restrictedOrder (basis P Q E W) = 4 ↔ ¬fromSet (basis P Q E W)) := by
  have eq := fromSet_iff (E:=E) (W:=W) hp hq p0 q0
  rw [orderValue] at eq
  refine ⟨orderValue _ _ _ _,eq,?_,?_⟩
  · intro four yes
    have := eq.mpr yes
    rw [four] at this
    contradiction
  · intro no
    have up := restrictedOrder_le (fourTerms P Q E W)
    have dn : ((4 : ℕ) : ℕ∞) ≤ restrictedOrder (basis P Q E W) := by
      refine le_iInf fun t => le_iInf fun h => ENat.natCast_le_natCast.mpr ?_
      by_contra! less
      have small := (restrictedOrder_le h).trans (ENat.natCast_le_natCast.mpr (show t ≤ 3 by omega))
      have low := ordinary_le_restricted (basis P Q E W)
      rw [orderValue] at low
      apply no
      apply eq.mp
      exact le_antisymm (by simpa using small) low
    simpa using le_antisymm up dn

end
end Erdos338.Four.Pair
