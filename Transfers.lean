/-
Copyright 2026 Javi Lopez. Released under Apache 2.0. See NOTICE.
Proofs and formalization by OpenAI Codex (Astra).
-/
module

public import Translate
public import Digits

@[expose] public section

/- ShiftCore.lean -/
/-!
For a nonzero multiplier the core has three sorts of residues. At a
multiple of 17 the two inputs must have opposite signs. Their keys
then coincide by the digit calculation.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift
variable {g : Network} {N b n m i j t k l : ℕ} {Q : ℕ → Prop}

theorem pp_mod (i k : ℕ) : pp i k % 17 = 0 := by
  unfold pp
  omega

theorem offs_mod (b t : ℕ) : b*offs t % 17 = b%17 := by
  unfold offs
  rw [Nat.mul_add, Nat.mul_one, show b*(17*32^(4*t+1)) = 17*(b*32^(4*t+1)) by
    exact Nat.mul_left_comm _ _ _]
  omega

theorem Plus.bound (h : Plus g i t) : t ≤ 2*i+2 := by
  have := g.cap i
  rcases h with rfl|rfl <;> omega

theorem Minus.bound (h : Minus g i t) : t ≤ 2*i+2 := by
  have := g.cap i
  have := g.lt i
  rcases h with rfl|rfl|rfl <;> omega

theorem Up.mod (bb : b < 17) (u : Up g N b n) : n%17 = b := by
  obtain ⟨i,k,t,_,_,_,h⟩ := u
  have := pp_mod i k
  have := offs_mod b t
  omega

theorem Down.mod (hb : 0 < b) (bb : b < 17) (d : Down g N b n) : n%17+b=17 := by
  obtain ⟨i,k,t,_,_,_,h⟩ := d
  have := pp_mod i k
  have := offs_mod b t
  omega

theorem core_pos (bb : b < 17) (h : core g N b n) : 0 < n := by
  rcases h with f|u|d
  · exact f.1
  · obtain ⟨i,k,t,_,_,_,e⟩ := u
    have := pp_large i k
    omega
  · obtain ⟨i,k,t,_,_,a,e⟩ := d
    have := shift_small a.bound k
    have m := Nat.mul_le_mul_right (offs t) (show b ≤ 16 by omega)
    omega

theorem minimal (g : Network) (N : ℕ) (bb : b < 17) :
    Admissible g N b (core g N b) :=
  ⟨bb,fun h => (Nat.lt_irrefl 0) (core_pos bb h),fun _ h => h,rfl⟩

private theorem residue (hb : 0 < b) (bb : b < 17) (h : core g N b n) :
    Fill b n ∨ n%17=b ∨ n%17+b=17 ∨ n%17=0 := by
  rcases h with f|u|d
  · exact Or.inl f
  · exact Or.inr (Or.inl (u.mod bb))
  · exact Or.inr (Or.inr (Or.inl (d.mod hb bb)))

theorem core_away (hb : 0 < b) (bb : b < 17) (h : core g N b n) :
    n%17 ≠ 0 := by
  rcases h with f|u|d
  · exact fill_nonzero hb bb f
  · have := u.mod bb
    omega
  · have := d.mod hb bb
    omega

private theorem signed (hb : 0 < b) (bb : b < 17)
    (x : core g N b n) (y : core g N b m) (e : (n+m)%17=0) :
    (Up g N b n ∧ Down g N b m) ∨ (Up g N b m ∧ Down g N b n) := by
  have x0 : ¬Fill b n := fun f => fill_avoids hb bb f (residue hb bb y) e
  have y0 : ¬Fill b m := fun f => fill_avoids hb bb f (residue hb bb x) (by rwa [Nat.add_comm])
  rcases x.resolve_left x0 with p|p <;> rcases y.resolve_left y0 with q|q
  · have := p.mod bb
    have := q.mod bb
    omega
  · exact Or.inl ⟨p,q⟩
  · exact Or.inr ⟨q,p⟩
  · have := p.mod hb bb
    have := q.mod hb bb
    omega

theorem locate_cell {i j k l : ℕ} (a : k ≤ i+1) (c : l ≤ j+1)
    (eq : pp i k = pp j l) : i = j := by
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact False.elim ((pp_cross h a l).ne eq)
  · exact h
  · exact False.elim ((pp_cross h c k).ne eq.symm)

theorem matched (p : Plus g i t) (q : Minus g j t) : Touch g i j := by
  unfold Touch
  have := g.lt i
  rcases p with p|p <;> rcases q with q|q|q <;> omega

theorem Touch.symm (p : Touch g i j) : Touch g j i := by
  unfold Touch at *
  tauto

private theorem signed_touch (hb : 0 < b) (bb : b < 17)
    (hk : k ≤ i+1) (hl : l ≤ j+1)
    (x : Up g N b n) (y : Down g N b m) (e : n+m = pp i k + pp j l) :
    Touch g i j := by
  obtain ⟨c,a,t,_,ha,u,w⟩ := x
  obtain ⟨d,f,v,_,hf,z,w'⟩ := y
  have ca : P (pp c a) := ⟨c,a,ha,rfl⟩
  have df : P (pp d f) := ⟨d,f,hf,rfl⟩
  have ik : P (pp i k) := ⟨i,k,hk,rfl⟩
  have jl : P (pp j l) := ⟨j,l,hl,rfl⟩
  have tv := shifted_eq (t:=t) (u:=v) hb bb ca df ik jl (by omega)
  subst v
  have cd := matched u z
  rcases uniquePair pp_b4 ca df ik jl (by omega) with ⟨e₁,e₂⟩|⟨e₁,e₂⟩
  · rwa [← locate_cell ha hk e₁, ← locate_cell hf hl e₂]
  · rw [← locate_cell hf hk e₂, ← locate_cell ha hl e₁]
    exact cd.symm

/-- Only the support of the pair sums is used in this implication. -/
theorem filtered (hb : 0 < b) (bb : b < 17)
    (fixed : pairs Q = pairs (core g N b)) : Filtered g N Q := by
  intro i j k l _ _ hk hl entry
  rw [fixed] at entry
  obtain ⟨n,m,x,y,_,e⟩ := entry
  have h : (n+m)%17 = 0 := by
    have := pp_mod i k
    have := pp_mod j l
    omega
  rcases signed hb bb x y h with ⟨u,d⟩|⟨u,d⟩
  · exact signed_touch hb bb hk hl u d e
  · exact signed_touch hb bb hk hl u d (by rwa [Nat.add_comm])

private theorem opposite (hb : 0 < b) (bb : b < 17)
    (ni : N ≤ i) (nj : N ≤ j) (hk : k ≤ i+1) (hl : l ≤ j+1)
    (up : Plus g i t) (dn : Minus g j t) :
    pairs (core g N b) (pp i k + pp j l) := by
  let u := pp i k + b*offs t
  let v := pp j l - b*offs t
  have big := shift_small dn.bound l
  have small := Nat.mul_le_mul_right (offs t) (show b ≤ 16 by omega)
  have plus : Up g N b u := ⟨i,k,t,ni,hk,up,rfl⟩
  have minus : Down g N b v := ⟨j,l,t,nj,hl,dn,by unfold v; omega⟩
  have := plus.mod bb
  have := minus.mod hb bb
  exact ⟨u,v,Or.inr (Or.inl plus),Or.inr (Or.inr minus),by omega,by unfold u v; omega⟩

theorem realised (hb : 0 < b) (bb : b < 17)
    (ni : N ≤ i) (nj : N ≤ j) (hk : k ≤ i+1) (hl : l ≤ j+1)
    (hit : Touch g i j) :
    pairs (core g N b) (pp i k + pp j l) := by
  rcases hit with h|h|h
  · subst j
    exact opposite hb bb ni nj hk hl (Or.inl rfl) (Or.inl rfl)
  · exact opposite hb bb ni nj hk hl (Or.inr rfl) (Or.inr (Or.inl (by rw [h])))
  · rw [Nat.add_comm]
    exact opposite hb bb nj ni hl hk (Or.inr rfl) (Or.inr (Or.inl (by rw [h])))

theorem exact_edge (hq : Admissible g N b Q) (hb : 0 < b)
    (ni : N ≤ i) (nj : N ≤ j) (hk : k ≤ i+1) (hl : l ≤ j+1) :
    pairs Q (pp i k + pp j l) ↔ Touch g i j := by
  refine ⟨filtered hb hq.small hq.fixed i j k l ni nj hk hl,?_⟩
  rw [hq.fixed]
  exact realised hb hq.small ni nj hk hl

end Erdos338.Four.Pair.Shift

/- ShiftHub.lean -/
/-!
Every cell has the lower translate with key zero.  Cells selected by Z
also supply the centre and the upper translate for that key.  Consequently
a selected cell gives an edge to every other cell, while old edges
between the unselected cells are the only ones there.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

variable {g : Network} {N b n m i j k l : ℕ} {Z Q : ℕ → Prop}

theorem hub_minimal (g : Network) (N : ℕ) {b : ℕ} (Z : ℕ → Prop)
    (hb : 0 < b) (bb : b < 17) : Layout g N b Z (hub g N b Z) := by
  refine ⟨hb,bb,?_,fun _ h => h,rfl⟩
  rintro (hc | ⟨i,k,_,_,_,eq⟩)
  · exact Nat.lt_irrefl 0 (core_pos bb hc)
  · have := pp_large i k
    rcases eq with eq|eq <;> omega

theorem hub_empty (g : Network) (N b : ℕ) :
    hub g N b (fun _ => False) = core g N b := by
  funext n
  simp [hub]

theorem asLayout (hq : Admissible g N b Q) (hb : 0 < b) :
    Layout g N b (fun _ => False) Q := by
  refine ⟨hb,hq.small,hq.pos,?_,?_⟩
  · rw [hub_empty]
    exact hq.contains
  · rw [hub_empty]
    exact hq.fixed

private theorem recover_mark {c d a f : ℕ}
    (hk : k ≤ i+1) (hl : l ≤ j+1) (ha : a ≤ c+1) (hf : f ≤ d+1) (zc : Z c)
    (eq : pp c a + pp d f = pp i k + pp j l) : Z i ∨ Z j := by
  have ca : P (pp c a) := ⟨c,a,ha,rfl⟩
  have df : P (pp d f) := ⟨d,f,hf,rfl⟩
  have ik : P (pp i k) := ⟨i,k,hk,rfl⟩
  have jl : P (pp j l) := ⟨j,l,hl,rfl⟩
  rcases uniquePair pp_b4 ca df ik jl eq with ⟨e,_⟩|⟨e,_⟩
  · exact Or.inl (locate_cell ha hk e ▸ zc)
  · exact Or.inr (locate_cell ha hl e ▸ zc)

/-- As soon as one of the two entries is an addition to the core,
at least one of the two cells in the target sum is selected. -/
private theorem extra_hit {c a : ℕ} (hb : 0 < b) (bb : b < 17)
    (hk : k ≤ i+1) (hl : l ≤ j+1) (ha : a ≤ c+1) (zc : Z c)
    (choice : n = pp c a ∨ n = pp c a + b*offs 0)
    (other : hub g N b Z m) (eq : n + m = pp i k + pp j l) : Z i ∨ Z j := by
  have ca0 := pp_mod c a
  have delta := offs_mod b 0
  have zero : (n+m)%17 = 0 := by
    have := pp_mod i k
    have := pp_mod j l
    omega
  rcases other with hc|⟨d,f,_,hf,_,other⟩
  · have nonzero := core_away hb bb hc
    rcases choice with centre|up
    · omega
    have nu : n%17 = b := by omega
    rcases hc with fill|raised|lowered
    · exact (fill_avoids hb bb fill (Or.inr (Or.inl nu)) (by rwa [Nat.add_comm])).elim
    · have := raised.mod bb
      omega
    · obtain ⟨d,f,t,_,hf,_,down⟩ := lowered
      have ca : P (pp c a) := ⟨c,a,ha,rfl⟩
      have df : P (pp d f) := ⟨d,f,hf,rfl⟩
      have ik : P (pp i k) := ⟨i,k,hk,rfl⟩
      have jl : P (pp j l) := ⟨j,l,hl,rfl⟩
      have key := shifted_eq (t:=0) (u:=t) hb bb ca df ik jl (by omega)
      subst t
      exact recover_mark hk hl ha hf zc (by omega)
  · have df0 := pp_mod d f
    apply recover_mark hk hl ha hf zc
    rcases choice with h|h <;> rcases other with h'|h' <;> omega

/-- A selected first cell supplies the upper translate at key zero.
The lower translate in the second cell is already in the core. -/
private theorem hub_key (g : Network) (hb : 0 < b) (bb : b < 17)
    (ni : N ≤ i) (nj : N ≤ j) (hk : k ≤ i+1) (hl : l ≤ j+1) (zi : Z i) :
    pairs (hub g N b Z) (pp i k + pp j l) := by
  let u := pp i k + b*offs 0
  let v := pp j l - b*offs 0
  have big := shift_small (i:=j) (t:=0) (by omega) l
  have small := Nat.mul_le_mul_right (offs 0) (show b ≤ 16 by omega)
  have plus : hub g N b Z u := Or.inr ⟨i,k,ni,hk,zi,Or.inr rfl⟩
  have minus : Down g N b v :=
    ⟨j,l,0,nj,hl,Or.inr (Or.inr rfl),by unfold v; omega⟩
  have vp := minus.mod hb bb
  have up : u%17 = b := by
    have := pp_mod i k
    have := offs_mod b 0
    unfold u
    omega
  exact ⟨u,v,plus,Or.inl (Or.inr (Or.inr minus)),by omega,by unfold u v; omega⟩

/-- This also holds for a repeated target point. The two entries
realizing its double are distinct because their residues are opposite. -/
theorem hub_edge (hq : Layout g N b Z Q)
    (ni : N ≤ i) (nj : N ≤ j) (hk : k ≤ i+1) (hl : l ≤ j+1) :
    pairs Q (pp i k + pp j l) ↔ Z i ∨ Z j ∨ Touch g i j := by
  have hb := hq.positive
  have bb := hq.small
  rw [hq.fixed]
  constructor
  · rintro ⟨n,m,x,y,ne,eq⟩
    rcases x with cx | ⟨c,a,_,ha,zc,choice⟩
    · rcases y with cy | ⟨c,a,_,ha,zc,choice⟩
      · have pair : pairs (core g N b) (pp i k + pp j l) := ⟨n,m,cx,cy,ne,eq⟩
        exact Or.inr (Or.inr (filtered hb bb (minimal g N bb).fixed i j k l ni nj hk hl pair))
      · have mark := extra_hit hb bb hk hl ha zc choice
          (show hub g N b Z n from Or.inl cx) (by rwa [Nat.add_comm])
        exact mark.imp_right Or.inl
    · have mark := extra_hit hb bb hk hl ha zc choice y eq
      exact mark.imp_right Or.inl
  · rintro (zi|zj|hit)
    · exact hub_key g hb bb ni nj hk hl zi
    · rw [Nat.add_comm]
      exact hub_key g hb bb nj ni hl hk zj
    · obtain ⟨x,y,hx,hy,ne,eq⟩ := realised hb bb ni nj hk hl hit
      exact ⟨x,y,Or.inl hx,Or.inl hy,ne,eq⟩

end Erdos338.Four.Pair.Shift

/- ShiftTransfer.lean -/
/-!
Use a single later translate to test the cells of a proposed transverse
family. Among three cells missed by the translate, at least one of the
three internal pair sums must be absent, for every choice of slots.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift
open Finset
open scoped Classical

variable {g : Network} {N b r : ℕ} {Z Q : ℕ → Prop}

private theorem lower {i k : ℕ} (hk : k ≤ i+1) (h : source N (pp i k)) :
    N ≤ i := by
  obtain ⟨j,l,nj,hl,eq⟩ := h
  exact (locate_cell hk hl eq).symm ▸ nj

/-- In a strictly increasing list with three more entries than the
available neighbours, pick three missed positions in order. -/
private theorem threeOutside {f : Fin (r+3) → ℕ} (inc : StrictMono f)
    {S : Finset ℕ} (small : S.card ≤ r) :
    ∃ u v w, u < v ∧ v < w ∧ f u ∉ S ∧ f v ∉ S ∧ f w ∉ S := by
  let hit := fun i => f i ∈ S
  let A := univ.filter hit
  let B := univ.filter fun i => ¬hit i
  have sub : A.image f ⊆ S := by
    intro n h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hi).2
  have size := card_le_card sub
  rw [card_image_of_injective A inc.injective] at size
  have both : A.card + B.card = r+3 := by
    rw [show A.card + B.card = (univ : Finset (Fin (r+3))).card from
      card_filter_add_card_filter_not hit]
    simp
  obtain ⟨t,tB,ht⟩ := exists_subset_card_eq (show 3 ≤ B.card by omega)
  let e := t.orderEmbOfFin ht
  have missed (i : Fin 3) : f (e i) ∉ S :=
    (mem_filter.mp (tB (t.orderEmbOfFin_mem ht i))).2
  exact ⟨e 0,e 1,e 2,e.strictMono (by decide),e.strictMono (by decide),
    missed _,missed _,missed _⟩

private theorem contact (hq : Layout g N b Z Q) {i j t k l : ℕ}
    (ni : N ≤ i) (nj : N ≤ j) (nt : N ≤ t) (hk : k ≤ i+1) (hl : l ≤ j+1)
    (missI : ¬ pairs Q (pp i 0 + pp t 0)) (missJ : ¬ pairs Q (pp j 0 + pp t 0))
    (edgeIJ : pairs Q (pp i k + pp j l)) : Touch g i j := by
  rcases (hub_edge hq ni nj hk hl).mp edgeIJ with a | b | touch
  · exact (missI ((hub_edge hq ni nt (Nat.zero_le _) (Nat.zero_le _)).mpr (Or.inl a))).elim
  · exact (missJ ((hub_edge hq nj nt (Nat.zero_le _) (Nat.zero_le _)).mpr (Or.inl b))).elim
  · exact touch

/-- Three non-neighbours of a common translate cannot form a triangle,
even when the internal edges use different slots from those tested. -/
theorem threeAway (hq : Layout g N b Z Q) {i j k t a c e : ℕ}
    (ni : N ≤ i) (nj : N ≤ j) (nk : N ≤ k) (nt : N ≤ t)
    (ha : a ≤ i+1) (hc : c ≤ j+1) (he : e ≤ k+1) (ij : i < j) (jk : j < k)
    (missI : ¬ pairs Q (pp i 0 + pp t 0)) (missJ : ¬ pairs Q (pp j 0 + pp t 0))
    (missK : ¬ pairs Q (pp k 0 + pp t 0))
    (edgeIJ : pairs Q (pp i a + pp j c)) (edgeJK : pairs Q (pp j c + pp k e))
    (edgeIK : pairs Q (pp i a + pp k e)) : False := by
  have u := contact hq ni nj nt ha hc missI missJ edgeIJ
  have v := contact hq nj nk nt hc he missJ missK edgeJK
  have w := contact hq ni nk nt ha he missI missK edgeIK
  have := g.lt i
  have := g.lt j
  have := g.lt k
  unfold Touch at u v w
  omega

/-- Use a single observation. This works even if the global order is four. -/
theorem transfer (hq : Layout g N b Z Q) {t : ℕ}
    (nt : N ≤ t) (small : (neighbours (source N) Q t).card ≤ r) :
    Offer (source N) Q (r+2) t := by
  intro f k inc valid before
  have low (s) := lower (valid s).1 (valid s).2
  have miss {s : Fin (r+3)} (off : f s ∉ neighbours (source N) Q t) :
      ¬ pairs Q (pp (f s) 0 + pp t 0) := by
    intro hit
    have row : source N (pp (f s) 0) := ⟨f s,0,low s,Nat.zero_le _,rfl⟩
    exact off (mem_filter.mpr ⟨mem_range.mpr (before s),row,hit⟩)
  obtain ⟨u,v,w,uv,vw,ou,ov,ow⟩ := threeOutside inc small
  by_cases a : pairs Q (pp (f u) (k u) + pp (f v) (k v))
  case neg => exact ⟨u,v,uv,a⟩
  by_cases b : pairs Q (pp (f v) (k v) + pp (f w) (k w))
  case neg => exact ⟨v,w,vw,b⟩
  refine ⟨u,w,uv.trans vw,?_⟩
  exact threeAway hq (low u) (low v) (low w) nt
    (valid u).1 (valid v).1 (valid w).1 (inc uv) (inc vw)
    (miss ou) (miss ov) (miss ow) a b

end Erdos338.Four.Pair.Shift
