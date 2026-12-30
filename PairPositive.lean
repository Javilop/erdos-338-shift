/-
Copyright 2026 Javi Lopez. Released under Apache 2.0. See NOTICE.
Proofs and formalization by OpenAI Codex (Astra).
-/
module

public import PairSource
public import PairGame

@[expose] public section

/- PairRows.lean -/
/-!
Positive certificates for the three columns of the comparison argument.
The first construction either supplies a distinct sum or returns a row
index. Two further constructions accept the primary slots and the words.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair
open Finset

variable {P Q E W : ℕ → Prop} {a b c n : ℕ}

private theorem oneTag : 1 ∈ basis P Q E W := Or.inl rfl
private theorem fourTag : 4 ∈ basis P Q E W := Or.inr (Or.inl rfl)
private theorem tenTag : 10 ∈ basis P Q E W := Or.inr (Or.inr (Or.inl rfl))

private theorem extraTag {t : ℕ} (ok : E t) : 120*t+31 ∈ basis P Q E W :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨t,ok,rfl⟩)))

private theorem multipleTag (ok : column P Q W b) : 3*b ∈ basis P Q E W :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨b,ok,rfl⟩)))

private theorem pairSum (ha : a ∈ basis P Q E W) (hb : b ∈ basis P Q E W)
    (diff : a ≠ b) (eq : a+b = n) : n ∈ resSumset (basis P Q E W) 3 := by
  exact ⟨{a,b}, by simp [ha,hb], by simp [diff], by rw [sum_pair diff, eq]⟩

private theorem tripleSum (ha : a ∈ basis P Q E W) (hb : b ∈ basis P Q E W)
    (hc : c ∈ basis P Q E W) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (eq : a+(b+c) = n) : n ∈ resSumset (basis P Q E W) 3 := by
  refine ⟨{a,b,c}, by simp [ha,hb,hc], by simp [ab,ac,bc], ?_⟩
  rw [sum_insert (show a ∉ ({b,c} : Finset ℕ) by simp [ab,ac]), sum_pair bc, eq]

private theorem prefixSlot (pos : 0 < b) (small : b ≤ 10) : column P Q W b := by
  unfold column
  refine ⟨pos, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  all_goals intros; omega

private theorem fixedSlot (pos : 0 < b) (r0 : b%40 ≠ 0) (r1 : b%40 ≠ 1)
    (r3 : b%40 ≠ 3) (r24 : b%40 ≠ 24) (r31 : b%40 ≠ 31)
    (r33 : b%40 ≠ 33) (r34 : b%40 ≠ 34) : column P Q W b := by
  exact ⟨pos,r31,r33,r34,fun e => (r0 e).elim,fun e => (r1 e).elim,
    fun e => (r3 e).elim,fun e => (r24 e).elim⟩

private theorem slotChoice (P Q W : ℕ → Prop) (b : ℕ) (pos : 0 < b) :
    column P Q W b ∨ column P Q W (b+1) ∨ b%40 = 0 ∨ b%40 = 33 := by
  by_cases first : b%40 ≠ 0 ∧ b%40 ≠ 1 ∧ b%40 ≠ 3 ∧ b%40 ≠ 24 ∧
      b%40 ≠ 31 ∧ b%40 ≠ 33 ∧ b%40 ≠ 34
  · exact Or.inl (fixedSlot pos first.1 first.2.1 first.2.2.1 first.2.2.2.1
      first.2.2.2.2.1 first.2.2.2.2.2.1 first.2.2.2.2.2.2)
  by_cases special : b%40 = 0 ∨ b%40 = 33
  · exact Or.inr (Or.inr special)
  right
  left
  apply fixedSlot <;> omega

private theorem threeSlots (P Q W : ℕ → Prop) (b : ℕ) (pos : 0 < b) :
    ∃ c, b ≤ c ∧ c ≤ b+2 ∧ column P Q W c := by
  rcases slotChoice P Q W b pos with h|h|h
  · exact ⟨b, le_rfl, by omega, h⟩
  · exact ⟨b+1, by omega, by omega, h⟩
  · refine ⟨b+2, by omega, le_rfl, ?_⟩
    apply fixedSlot <;> omega

private theorem twoResidues (P Q E W : ℕ → Prop) (b : ℕ) (pos : 0 < b) :
    3*b ∈ resSumset (basis P Q E W) 3 ∧
    3*b+1 ∈ resSumset (basis P Q E W) 3 := by
  by_cases small : b ≤ 6
  · have mem : 3*b ∈ basis P Q E W := multipleTag (prefixSlot pos (by omega))
    exact ⟨⟨{3*b},by simp [mem],by simp,by simp⟩, pairSum mem oneTag (by omega) rfl⟩
  obtain ⟨c,lo,hi,hc⟩ := threeSlots P Q W (b-3) (by omega)
  have hc' : 3*c ∈ basis P Q E W := multipleTag hc
  have hd : 3*(b-c) ∈ basis P Q E W := multipleTag (prefixSlot (by omega) (by omega))
  exact ⟨pairSum hc' hd (by omega) (by omega),
    tripleSum oneTag hc' hd (by omega) (by omega) (by omega) (by omega)⟩

/-- Produce a vertex or one index on the fixed progression. -/
theorem rows (P Q E W : ℕ → Prop) (n : ℕ) (hn : 3 ≤ n) :
    n ∈ resSumset (basis P Q E W) 3 ∨ ∃ i, 0 < i ∧ n = line i := by
  have good := twoResidues P Q E W (n/3) (by omega)
  by_cases r0 : n%3 = 0
  · left
    convert good.1 using 1
    omega
  by_cases r1 : n%3 = 1
  · left
    convert good.2 using 1
    omega
  by_cases tiny : n = 5
  · exact Or.inl (pairSum oneTag fourTag (by decide) (by omega))
  by_cases small : n ≤ 14
  · have h : column P Q W (n/3-1) := prefixSlot (by omega) (by omega)
    exact Or.inl (tripleSum oneTag fourTag (multipleTag h) (by omega) (by omega)
      (by omega) (by omega))
  let b := n/3-4
  have eq : n = 3*b+14 := by unfold b; omega
  rcases slotChoice P Q W b (by omega) with hb | hb | hb | hb
  · exact Or.inl (tripleSum fourTag tenTag (multipleTag hb) (by omega) (by omega)
      (by omega) (by omega))
  · exact Or.inl (tripleSum oneTag tenTag (multipleTag hb) (by omega) (by omega)
      (by omega) (by omega))
  · exact Or.inr ⟨b/40, by omega, by unfold line; omega⟩
  · have h : column P Q W (b+3) := by apply fixedSlot <;> omega
    exact Or.inl (tripleSum oneTag fourTag (multipleTag h) (by omega) (by omega)
      (by omega) (by omega))

/-- The two primary columns use the tag pairs of totals 14 and 11. -/
theorem primary {i : ℕ} (hi : 0 < i) (hp : ¬ P i ∨ ¬ Q i) :
    line i ∈ resSumset (basis P Q E W) 3 := by
  unfold line
  rcases hp with hp | hq
  · have h : column P Q W (40*i) := by
      unfold column
      rw [show 40*i/40 = i by omega]
      refine ⟨by omega, by omega, by omega, by omega, fun _ => hp, ?_, ?_, ?_⟩
      all_goals intros; omega
    exact tripleSum fourTag tenTag (multipleTag h) (by omega) (by omega)
      (by omega) (by omega)
  · have h : column P Q W (40*i+1) := by
      unfold column
      rw [show (40*i+1)/40 = i by omega]
      refine ⟨by omega, by omega, by omega, by omega, ?_, fun _ _ => hq, ?_, ?_⟩
      all_goals intros; omega
    exact tripleSum oneTag tenTag (multipleTag h) (by omega) (by omega)
      (by omega) (by omega)

/-- A word uses its two different extra tags and the slot of residue 24. -/
theorem wordRow {i t : ℕ} (good : Word E W i t) :
    line i ∈ resSumset (basis P Q E W) 3 := by
  obtain ⟨u,v,ht,hu,lt,hv,eq⟩ := good
  have h : column P Q W (40*v+24) := by
    unfold column
    rw [show (40*v+24)/40 = v by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, fun _ => hv⟩
    all_goals intros; omega
  unfold line
  exact tripleSum (extraTag ht) (extraTag hu) (multipleTag h) (by omega) (by omega)
    (by omega) (by omega)

end Erdos338.Four.Pair

/- PairPositive.lean -/
/-!
The forward proof only uses the two-term uniqueness in the first
column and its progression-free restricted pair sums. No inverse
description of which totals are missing is imported.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair
open scoped Classical
noncomputable section

variable {P Q E W D : ℕ → Prop}

/-- Match two words by the parity of their smaller tags. They need
not use the same tags or the same element of the last column. -/
def joint (P E W : ℕ → Prop) (s : ℕ) : Prop :=
  ∃ x y t r, P x ∧ P y ∧ x ≠ y ∧ x+y=s ∧
    Word E W x t ∧ Word E W y r ∧ t%2=r%2

/-- This set of pair sums can be infinite on either side of the decision. -/
def shadow (P Q E W : ℕ → Prop) (s : ℕ) : Prop :=
  pairs P s ∧ pairs Q s ∧ ¬ joint P E W s

/-- The shift by 22 accounts for subtracting the prefix length 3 from
each of the two totals 120n+14. -/
def scaled (D : ℕ → Prop) (s : ℕ) : Prop := ∃ v, D v ∧ s = 120*v+22

theorem certificate (hp : B4 P) :
    Cert (basis P Q E W) 3 3 (scaled (shadow P Q E W)) := by
  intro a b ab absent
  rcases rows P Q E W (3+a) (by omega) with va|⟨i,hi,ai⟩
  · exact Or.inl va
  rcases rows P Q E W (3+b) (by omega) with vb|⟨j,hj,bj⟩
  · exact Or.inr vb
  rw [ai,bj]
  have ij : i ≠ j := by unfold line at ai bj; omega
  by_cases pi : P i
  case neg => exact Or.inl (primary hi (Or.inl pi))
  by_cases pj : P j
  case neg => exact Or.inr (primary hj (Or.inl pj))
  by_cases qi : Q i
  case neg => exact Or.inl (primary hi (Or.inr qi))
  by_cases qj : Q j
  case neg => exact Or.inr (primary hj (Or.inr qj))
  have link : joint P E W (i+j) := by
    by_contra fail
    exact absent ⟨i+j,⟨⟨i,j,pi,pj,ij,rfl⟩,⟨i,j,qi,qj,ij,rfl⟩,fail⟩,
      by unfold line at ai bj; omega⟩
  obtain ⟨x,y,t,r,px,py,_,e,vx,_,_⟩ := link
  rcases uniquePair hp px py pi pj e with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact Or.inl (wordRow vx)
  · exact Or.inr (wordRow vx)

private theorem free (hp : B4 P) : NoAP (scaled (shadow P Q E W)) := by
  rintro a b c ⟨i,pi,hi⟩ ⟨j,pj,hj⟩ ⟨l,pl,hl⟩ eq
  have := noAP hp i j l pi.1 pj.1 pl.1 (by omega)
  omega

private theorem unscale {k : ℕ} (hk : 0 < k) (run : Run (scaled D) k) : Run D k := by
  obtain ⟨w,d,u,⟨b,hb,w0⟩,hd,cols,grow,links⟩ := run
  let v := fun i => u i / 120
  have scale (i : ℕ) (hi : i < k) : D (v i) ∧ u i = 120*v i+22 := by
    obtain ⟨a,ha,e⟩ := (cols i hi).1
    have ne : v i = a := by unfold v; omega
    rw [ne]
    exact ⟨ha,e⟩
  have d0 : d = 120*(d/120) := by
    obtain ⟨a,_,e⟩ := (cols 0 hk).2
    have := (scale 0 hk).2
    omega
  refine ⟨b,d/120,v,hb,by omega,?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,ha,e⟩ := (cols i hi).2
    obtain ⟨first,s⟩ := scale i hi
    exact ⟨first,(show a=v i+d/120 by omega) ▸ ha⟩
  · intro i j ij jk
    have := grow i j ij jk
    have := (scale i (by omega)).2
    have := (scale j jk).2
    omega
  · intro i j ij jk near
    obtain ⟨z,⟨a,ha,e⟩,link⟩ := links i j ij jk near
    have := (scale i (by omega)).2
    have := (scale j jk).2
    exact ⟨a,ha,by omega⟩

/-- A missing run forces a clique on any challenge, with no restriction
on whether the labels themselves have repeated representations. -/
theorem force (hp : B4 P) {k : ℕ} (hk : 0 < k)
    (stop : ¬ Run (shadow P Q E W) k) {x : ℕ → ℕ} (inc : StrictMono x) :
    tetrahedron (basis P Q E W) 3 x (8*k+9) := by
  rw [show 8*k+9 = 3+8*k+6 by omega]
  exact Game.clique (certificate hp) (free hp) (fun run => stop (unscale hk run)) inc

theorem ordinary (P Q E W : ℕ → Prop) : HasOrder (basis P Q E W) 3 := by
  apply Filter.eventually_atTop.mpr
  refine ⟨3,?_⟩
  intro n hn
  rcases rows P Q E W n hn with ⟨s,sub,c,e⟩|⟨i,_,rfl⟩
  · exact ⟨s.val,fun a ha => sub a ha,c,(Finset.sum_val _).trans e⟩
  have f : 4 ∈ basis P Q E W := Or.inr (Or.inl rfl)
  have col : column P Q W (40*i+2) := by unfold column; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> omega
  have mul : 3*(40*i+2) ∈ basis P Q E W :=
    Or.inr (Or.inr (Or.inr (Or.inr ⟨_,col,rfl⟩)))
  refine ⟨{4,4,3*(40*i+2)},?_,?_,?_⟩
  · intro y hy
    simp at hy
    rcases hy with rfl|rfl
    · exact f
    · exact mul
  · simp
  · simp [line]; omega

/-- This implication uses the four-vertex theorem. The file proving
obstructions plays no role in the derivation. -/
theorem coverage (hp : B4 P) {k : ℕ} (hk : 0 < k)
    (stop : ¬Run (shadow P Q E W) k) : HasRestrictedOrder (basis P Q E W) 3 :=
  backward (ordinary P Q E W) ⟨_, fun _ inc _ => force hp hk stop inc⟩

end
end Erdos338.Four.Pair
