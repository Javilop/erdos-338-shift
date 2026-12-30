/-
Copyright 2026 Javi Lopez. Released under Apache 2.0. See NOTICE.
Proofs and formalization by OpenAI Codex (Astra).
-/
module

public import Queries

/-! No dependency on Challenge.lean. The named comparisons use the proof
modules for the definitions as well as the proofs. -/
@[expose] public section
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

/-- Equality is equivalent to finite lower limit of the counts.
A single small count works locally, even without the clear-cell hypothesis. -/
theorem translates {g : Network} {N b : ℕ} {Z Q : ℕ → Prop} (hq : Layout g N b Z Q) :
    basisOrder (family N Q) = 3 ∧
    (Clear g → ((restrictedOrder (family N Q) = 3 ↔ ∃ r, rate (family N Q) r) ∧
      (restrictedOrder (family N Q) = 4 ↔ ¬∃ r, rate (family N Q) r))) ∧
    ∀ r j, N ≤ j → (neighbours (source N) Q j).card ≤ r →
      ∀ x : ℕ → ℕ, StrictMono x → (∀ i < 2*r+9, x i < line (pp j 0)) →
        tetrahedron (family N Q) 3 x (2*r+9) := by
  refine ⟨orderValue _ _ _ _,?_,fun _ _ start small _ inc h => local_game hq start small inc h⟩
  intro clear
  obtain ⟨three,yes,no⟩ := decision hq clear
  rw [three] at yes
  exact ⟨yes,no⟩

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
  constructor
  · intro N b Z Q hq per
    exact ⟨(start_iff hq.pos).mpr rfl,(finite_decision hq ht per).2⟩
  intro n
  have off := hub_minimal comb n (b:=1) (fun _ => False) (by decide) (by decide)
  have on_ := hub_minimal comb n (b:=1) (fun _ => True) (by decide) (by decide)
  exact ⟨_,_,off,on_,(start_iff off.pos).mpr rfl,(start_iff on_.pos).mpr rfl,
    positive off (sparse off comb_clear (K:=0) (by simp)),
    four on_ (fun m => ⟨m,le_rfl,True.intro⟩)⟩

/-- Four membership bits return vertices with P and the pair support free.
Only the choice of a valid quartet is measured, not its representations. -/
theorem four_queries {g : Network} {N b r : ℕ} {Z Q : ℕ → Prop}
    (hq : Layout g N b Z Q) (h : rate (family N Q) r) :
    ∀ x : ℕ → ℕ, StrictMono x →
      Tree N x (2*r+9) 4 (fun R => ¬R 0 ∧ pairs R = pairs Q) := by
  exact fun _ inc => four_bits hq h inc

/-- Matching lower bound with all positive completions of the unmarked core.
For each L the input is a strictly increasing sequence of collision totals. -/
theorem three_fail {g : Network} (clear : Clear g) (N : ℕ) {b : ℕ} (hb : 0 < b) (bb : b < 17) :
    (∀ Q, Layout g N b (fun _ => False) Q → rate (family N Q) 0 ∧
      restrictedOrder (family N Q) = 3) ∧
    ∀ L ≥ N, ∃ x : ℕ → ℕ, StrictMono x ∧ (∀ i, L ≤ x i) ∧
      (∀ Q i, collision (family N Q) 3 (x i)) ∧
      ∀ m, ¬Tree N x m 3 (fun R => Layout g N b (fun _ => False) R) := by
  constructor
  · intro Q layout
    have low := sparse layout clear (K:=0) (by simp)
    exact ⟨low,positive layout low⟩
  intro L hl
  refine ⟨Strategy.x L,Strategy.strict L,?_,Strategy.collisions N L,
    (optimal clear N hb bb).2 L hl⟩
  intro i
  have := pp_large (L+i) 0
  unfold Strategy.x line
  omega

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
  exact beyond hb bb clear tail bound finite

/-- The same local win occurs arbitrarily late at restricted order four. -/
theorem negative_prefix {g : Network} (clear : Clear g) (N : ℕ) {b : ℕ}
    (hb : 0 < b) (bb : b < 17) (M : ℕ) :
    ∃ t ≥ N+M, ∃ Z Q, Layout g N b Z Q ∧
      (neighbours (source N) Q t).card = 0 ∧
      restrictedOrder (family N Q) = 4 ∧
      (∀ n ≤ M, n ∈ family N Q ↔ n ∈ family N (core g N b)) ∧
      ∀ x : ℕ → ℕ, StrictMono x → (∀ i < 9, x i < line (pp t 0)) →
        tetrahedron (family N Q) 3 x 9 := by
  exact other_order clear N hb bb M

/-- The nine-label bound at level zero is optimal, even on collisions. -/
theorem nine_labels : ∃ Q, ∃ x : ℕ → ℕ, Layout comb 0 1 (fun _ => False) Q ∧
    rate (family 0 Q) 0 ∧ restrictedOrder (family 0 Q) = 3 ∧
    StrictMono x ∧ (∀ i < 8, collision (family 0 Q) 3 (x i)) ∧
    (∀ m ≤ 8, ¬ tetrahedron (family 0 Q) 3 x m) ∧
    (∀ y : ℕ → ℕ, StrictMono y → tetrahedron (family 0 Q) 3 y 9) := by
  obtain ⟨hq,h,_,three,inc,c,bad⟩ := sharp
  exact ⟨_,_,hq,h,three,inc,c,bad,fun _ mono => game hq h mono⟩

/-- For arbitrary A a win always implies some cover by fewer than m
short multiplicative intervals. The theorem supplies no finite search for it. -/
theorem cover_exists {A : Set ℕ} {h m : ℕ} (force : ∀ x : ℕ → ℕ, StrictMono x →
    (∀ i < m, collision A h (x i)) → tetrahedron A h x m) :
    ∃ S : Finset ℕ, S.card < m ∧
      (∀ s ∈ S, collision A h s ∧ s ∉ resSumset A h) ∧
      (∀ s ∈ S, ∀ t ∈ S, s < t → 4*s < t) ∧
      ∀ n, collision A h n → n ∉ resSumset A h → ∃ s ∈ S, s ≤ n ∧ n ≤ 4*s := by
  exact bandsStrict force

end Erdos338.Four.Pair.Shift
