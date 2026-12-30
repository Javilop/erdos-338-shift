/-
Copyright 2026 Javi Lopez. Released under Apache 2.0. See NOTICE.
Proofs and formalization by OpenAI Codex (Astra).
-/
module

public import Translate
public import Digits

@[expose] public section

/- ShiftReflect.lean -/
/-!
The three upper rows make every complementary reflection positive.
For four rows, a reflected primary obstruction would express the sum
of four different indices as two copies of a pair. With initial label
two, the residue of the reflected value already suffices.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

variable {R Q : ℕ → Prop} {x : ℕ → ℕ} {i j k l m p q r s : ℕ}

private theorem notTwicePair (hR : B4 R)
    (hp : R p) (hq : R q) (hr : R r) (hs : R s)
    (pq : p < q) (qr : q < r) {u v : ℕ} (hu : R u) (hv : R v) :
    p + q + (r + s) ≠ u + v + (u + v) := by
  intro eq
  have hit (t : ℕ) (ht : t ∈ [p,q,r,s]) : t = u ∨ t = v := by
    have pos := List.count_pos_iff.mpr ht
    rw [hR hp hq hr hs hu hv hu hv eq t] at pos
    have mem : t = u ∨ t = v ∨ t = u ∨ t = v := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using
        List.count_pos_iff.mp pos
    omega
  have a := hit p (by simp)
  have b := hit q (by simp)
  have c := hit r (by simp)
  omega

private theorem served {n : ℕ} (lo : 3 ≤ n)
    (avoid : ∀ t, R t → n ≠ line t) :
    n ∈ resSumset (basis R Q (fun _ => False) (fun _ => False)) 3 := by
  rcases rows R Q (fun _ => False) (fun _ => False) n lo with ok | ⟨t,ht,eq⟩
  · exact ok
  · rw [eq]
    exact primary ht (Or.inl (fun h => avoid t h eq))

private theorem complementary {A : Set ℕ} {z : ℕ} (inc : StrictMono x)
    (ij : i < j) (jk : j < k) (kl : k < l) (lm : l < m)
    (sum : 2*z = x i + x j + x k + x l) (lo : x l + 3 ≤ z)
    (good : ∀ n, n ≤ x l → (n = x i ∨ n = x j ∨ n = x k ∨ n = x l) →
      z-n ∈ resSumset A 3) : tetrahedron A 3 x m := by
  have a := inc ij
  have b := inc jk
  have c := inc kl
  refine ⟨z-x l,z-x k,z-x j,z-x i,by omega,by omega,by omega,
    good _ le_rfl (by omega),good _ (by omega) (by omega),
    good _ (by omega) (by omega),good _ (by omega) (by omega),
    ⟨i,j,ij,by omega,by omega⟩,⟨i,k,by omega,by omega,by omega⟩,
    ⟨i,l,by omega,lm,by omega⟩,⟨j,k,jk,by omega,by omega⟩,
    ⟨j,l,by omega,lm,by omega⟩,⟨k,l,kl,lm,by omega⟩⟩

/-- Reflect the four labels, allowing either two or another row at the bottom. -/
theorem reflect {R Q : ℕ → Prop} (hp : B4 R) {x : ℕ → ℕ} (inc : StrictMono x)
    {i j k l m p q r : ℕ}
    (ij : i < j) (jk : j < k) (kl : k < l) (lm : l < m)
    (first : x i = 2 ∨ ∃ s, R s ∧ x i = line s)
    (pj : R p) (qk : R q) (rl : R r)
    (ej : x j = line p) (ek : x k = line q) (el : x l = line r)
    (close : r ≤ p+q) :
    tetrahedron (basis R Q (fun _ => False) (fun _ => False)) 3 x m := by
  have inc₁ := inc jk
  have inc₂ := inc kl
  unfold line at ej ek el
  rcases first with hi | ⟨s,hs,hi⟩
  · let z := 60*(p+q+r)+22
    have sum : 2*z = x i + x j + x k + x l := by unfold z; omega
    have lo : x l + 3 ≤ z := by omega
    apply complementary inc ij jk kl lm sum lo
    intro n bound which
    apply served (by omega)
    intro t _
    unfold line
    omega
  · unfold line at hi
    let z := 60*(p+q+r+s)+28
    have sum : 2*z = x i + x j + x k + x l := by unfold z; omega
    have lo : x l + 3 ≤ z := by omega
    apply complementary inc ij jk kl lm sum lo
    intro n bound which
    apply served (by omega)
    intro t ht bad
    unfold line at bad
    have no {v : ℕ} (hv : R v) := notTwicePair hp pj qk rl hs (by omega) (by omega) ht hv
    rcases which with h|h|h|h
    · exact no hs (by omega)
    · exact no pj (by omega)
    · exact no qk (by omega)
    · exact no rl (by omega)

end Erdos338.Four.Pair.Shift

/- ShiftPlay.lean -/
/-!
One move on 2d+2 increasing labels. Look at alternate positions above
the bottom label. A repeated cell gives a reflection. Otherwise a single
comparison outside the second pair sumset determines a query and both
possible replies. The same move works for all second columns with
the given pair sums.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

variable {N a b c : ℕ} {Q : ℕ → Prop}

/-- Removing every optional second-column entry gives certificates
valid for any second column, with no membership queries. -/
theorem lift_vertex {N z : ℕ} {R : ℕ → Prop}
    (h : z ∈ resSumset (family N (fun _ => True)) 3) :
    z ∈ resSumset (family N R) 3 := by
  obtain ⟨s,sub,sz,eq⟩ := h
  refine ⟨s,?_,sz,eq⟩
  intro n hn
  rcases sub n hn with a | a | a | a | ⟨k,hk,e⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr (Or.inl a))
  · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
  · obtain ⟨p,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hk
    have slot : column (source N) R (fun _ => False) k :=
      ⟨p,h₁,h₂,h₃,h₄,fun a b _ => h₅ a b trivial,h₆,h₇⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k,slot,e⟩)))

theorem lift_tetrahedron {N m : ℕ} {R : ℕ → Prop} {x : ℕ → ℕ}
    (h : tetrahedron (family N (fun _ => True)) 3 x m) :
    tetrahedron (family N R) 3 x m := by
  obtain ⟨u,v,w,z,uv,vw,wz,hu,hv,hw,hz,edges⟩ := h
  exact ⟨u,v,w,z,uv,vw,wz,lift_vertex hu,lift_vertex hv,lift_vertex hw,
    lift_vertex hz,edges⟩

private theorem sourceUnique (N : ℕ) : B4 (source N) := by
  have sub {t : ℕ} (ht : source N t) : P t := by
    obtain ⟨i,k,_,hk,eq⟩ := ht
    exact ⟨i,k,hk,eq⟩
  intro u v w z i j k l hu hv hw hz hi hj hk hl
  exact pp_b4 (sub hu) (sub hv) (sub hw) (sub hz) (sub hi) (sub hj) (sub hk) (sub hl)

/-- A row of the first column, with no restriction on the second column. -/
private structure Entry (N n : ℕ) where
  cell : ℕ
  digit : ℕ
  start : N ≤ cell
  slot : digit ≤ cell+1
  pos : 0 < pp cell digit
  label : n = line (pp cell digit)

private theorem Entry.src (u : Entry N a) : source N (pp u.cell u.digit) :=
  ⟨u.cell,u.digit,u.start,u.slot,rfl⟩

private theorem atLabel (N : ℕ) (Q : ℕ → Prop) (n : ℕ) :
    n ∈ resSumset (family N Q) 3 ∨ n = 2 ∨ Nonempty (Entry N n) := by
  by_cases lo : n < 3
  · have cases : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases cases with rfl | rfl | h
    · exact Or.inl ⟨∅,by simp,by simp,by simp⟩
    · have h : 1 ∈ family N Q := Or.inl rfl
      exact Or.inl ⟨{1},by simp [h],by simp,by simp⟩
    · exact Or.inr (Or.inl h)
  rcases rows (source N) Q (fun _ => False) (fun _ => False) n (by omega) with
    good | ⟨p,hp,e⟩
  · exact Or.inl good
  by_cases h : source N p
  · obtain ⟨i,k,hi,hk,rfl⟩ := h
    exact Or.inr (Or.inr ⟨⟨i,k,hi,hk,hp,e⟩⟩)
  · left
    rw [e]
    exact primary hp (Or.inl h)

private theorem Entry.ordered (u : Entry N a) (v : Entry N b) (ab : a < b) :
    u.cell ≤ v.cell := by
  by_contra! h
  have := pp_cross h v.slot u.digit
  rw [u.label,v.label] at ab
  unfold line at ab
  omega

private theorem inCell (u : Entry N a) (v : Entry N b) (w : Entry N c)
    (ab : a < b) (bc : b < c) (same : u.cell = w.cell) :
    pp w.cell w.digit ≤ pp u.cell u.digit + pp v.cell v.digit := by
  have := u.ordered v ab
  have := v.ordered w bc
  have mid : v.cell = w.cell := by omega
  rw [same,mid]
  exact pp_close w.slot _ _

private theorem gather {n : ℕ} (H : Prop) (E : Fin n → Type)
    (step : ∀ i, H ∨ Nonempty (E i)) : H ∨ Nonempty (∀ i, E i) := by
  induction n with
  | zero => exact Or.inr ⟨fun i => Fin.elim0 i⟩
  | succ n ih =>
    rcases step 0 with hit | ⟨⟨u⟩⟩
    · exact Or.inl hit
    rcases ih (fun i => E i.succ) (fun i => step i.succ) with hit | ⟨⟨f⟩⟩
    · exact Or.inl hit
    exact Or.inr ⟨Fin.cons u f⟩

private theorem point (u : Entry N a) (v : Entry N b) (ab : a < b)
    (outside : ¬ pairs Q (pp u.cell u.digit + pp v.cell v.digit)) :
    ∀ R : ℕ → Prop, pairs R = pairs Q →
      (¬ R (pp u.cell u.digit) → a ∈ resSumset (family N R) 3) ∧
      (R (pp u.cell u.digit) → b ∈ resSumset (family N R) 3) := by
  intro R same
  rw [← same] at outside
  have diff : pp u.cell u.digit ≠ pp v.cell v.digit := by
    rw [u.label,v.label] at ab
    unfold line at ab
    omega
  constructor
  · intro h
    rw [u.label]
    exact primary u.pos (Or.inr h)
  · intro h
    rw [v.label]
    exact primary v.pos (Or.inr (fun q => outside ⟨_,_,h,q,diff,rfl⟩))

private theorem earlier {t : ℕ} (u : Entry N a) (lt : a < line (pp t 0)) :
    u.cell < t := by
  rw [u.label] at lt
  unfold line at lt
  rcases Nat.lt_trichotomy t u.cell with h|h|h
  · have := pp_cross h (Nat.zero_le _) u.digit
    omega
  · rw [h] at lt
    have := (pp_strict u.cell).monotone (Nat.zero_le u.digit)
    omega
  · exact h

/-- A move is specified before the second column is known. A reflection
gives four common vertices. Otherwise one bit chooses between two
preassigned labels. A certified original may be used for both replies. -/
theorem ask {N d t : ℕ} {Q : ℕ → Prop}
    (offer : Offer (source N) Q d t) {x : ℕ → ℕ}
    (inc : StrictMono x) {m : ℕ} (bound : ∀ i < m, x i < line (pp t 0))
    (f : Fin (2*d+2) → ℕ)
    (mono : StrictMono f) (small : ∀ i, f i < m) :
    tetrahedron (family N (fun _ => True)) 3 x m ∨
      ∃ a c : Fin (2*d+2), ∃ p : ℕ, ∀ R : ℕ → Prop, pairs R = pairs Q →
        (¬ R p → x (f a) ∈ resSumset (family N R) 3) ∧
        (R p → x (f c) ∈ resSumset (family N R) 3) := by
  rcases atLabel N (fun _ => True) (x (f 0)) with win | bottom
  · exact Or.inr ⟨0,0,0,fun _ _ => ⟨fun _ => lift_vertex win,fun _ => lift_vertex win⟩⟩
  have first : x (f 0) = 2 ∨ ∃ s, source N s ∧ x (f 0) = line s := by
    rcases bottom with h | ⟨⟨u⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨_,u.src,u.label⟩
  have base : 2 ≤ x (f 0) := by
    rcases first with h | ⟨s,_,h⟩
    · omega
    · unfold line at h
      omega
  let hit := ∃ i : Fin (2*d+2), x (f i) ∈ resSumset (family N (fun _ => True)) 3
  let E := fun i : Fin (2*d+1) => Entry N (x (f i.succ))
  have above (i : Fin (2*d+1)) : hit ∨ Nonempty (E i) := by
    rcases atLabel N (fun _ => True) (x (f i.succ)) with win | two | row
    · exact Or.inl ⟨i.succ,win⟩
    · have := inc (mono (show 0 < i.succ by simp))
      omega
    · exact Or.inr row
  rcases gather hit E above with win | ⟨⟨e⟩⟩
  · obtain ⟨i,h⟩ := win
    exact Or.inr ⟨i,i,0,fun _ _ => ⟨fun _ => lift_vertex h,fun _ => lift_vertex h⟩⟩
  let j := fun s : Fin (d+1) => (⟨2*s.val,by omega⟩ : Fin (2*d+1))
  let row := fun s => e (j s)
  let cell := fun s => (row s).cell
  let digit := fun s => (row s).digit
  have order {s t : Fin (d+1)} (st : s < t) : (j s).succ < (j t).succ := by
    simp only [j, Fin.lt_def, Fin.val_succ]
    omega
  by_cases distinct : StrictMono cell
  · have before (s : Fin (d+1)) : cell s < t :=
      earlier (row s) (bound _ (small _))
    obtain ⟨s,t,st,bad⟩ := offer cell digit distinct
      (fun i => ⟨(row i).slot,(row i).src⟩) before
    exact Or.inr ⟨(j s).succ,(j t).succ,pp (row s).cell (row s).digit,
      point (row s) (row t) (inc (mono (order st))) bad⟩
  have twice : ∃ s t, s < t ∧ cell s = cell t := by
    by_contra! h
    apply distinct
    intro s t st
    exact lt_of_le_of_ne (Entry.ordered (row s) (row t) (inc (mono (order st)))) (h s t st)
  obtain ⟨s,t,st,eq⟩ := twice
  let u : Fin (2*d+1) := ⟨2*s.val+1,by omega⟩
  have left : (j s).succ < u.succ := by simp [j,u]
  have right : u.succ < (j t).succ := by
    simp only [j,u,Fin.lt_def,Fin.val_succ]
    omega
  have lt := inc (mono left)
  have rt := inc (mono right)
  exact Or.inl (reflect (sourceUnique N) inc (mono (show 0 < (j s).succ by simp))
    (mono left) (mono right) (small _) first (row s).src (e u).src (row t).src
    (row s).label (e u).label (row t).label (inCell (row s) (e u) (row t) lt rt eq))

/-- Work on alternate rows until a comparison produces an endpoint,
or three rows in a cell can be reflected with the first label. -/
theorem play {d limit : ℕ} (offer : Offer (source N) Q d limit) {x : ℕ → ℕ}
    (inc : StrictMono x) {m : ℕ} (bound : ∀ i < m, x i < line (pp limit 0))
    (f : Fin (2*d+2) → ℕ)
    (mono : StrictMono f) (small : ∀ i, f i < m) :
    tetrahedron (family N Q) 3 x m ∨
      ∃ i : Fin (2*d+2), x (f i) ∈ resSumset (family N Q) 3 := by
  rcases ask offer inc bound f mono small with win | ⟨i,j,p,replies⟩
  · exact Or.inl (lift_tetrahedron win)
  · obtain ⟨no,yes⟩ := replies Q rfl
    by_cases h : Q p
    · exact Or.inr ⟨j,yes h⟩
    · exact Or.inr ⟨i,no h⟩

end Erdos338.Four.Pair.Shift

/- ShiftForce.lean -/
/-!
A finite game below a specified cell. Keep each certified vertex and remove only its
index from the pool. At no stage do we form the set of missing rows.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift
open Finset

variable {N m h d t : ℕ} {Q : ℕ → Prop} {x : ℕ → ℕ} {I : Finset ℕ}
  {A : Set ℕ}

private theorem collect (hq : Offer (source N) Q d t) (inc : StrictMono x)
    (bound : ∀ i < m, x i < line (pp t 0)) (r : ℕ)
    (eligible : ∀ i ∈ I, i < m) (sz : 2*d+1+r ≤ I.card) :
    tetrahedron (family N Q) 3 x m ∨ ∃ U : Finset ℕ, U ⊆ I ∧ U.card = r ∧
      ∀ i ∈ U, x i ∈ resSumset (family N Q) 3 := by
  induction r generalizing I with
  | zero => exact Or.inr ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ r ih =>
    obtain ⟨t,tI,eq⟩ := exists_subset_card_eq (show 2*d+2 ≤ I.card by omega)
    let f := t.orderEmbOfFin eq
    have mem (j : Fin (2*d+2)) : f j ∈ I := tI (t.orderEmbOfFin_mem eq j)
    rcases play hq inc bound f f.strictMono (fun j => eligible _ (mem j)) with hit | ⟨j,vi⟩
    · exact Or.inl hit
    let i := f j
    have hi : i ∈ I := mem j
    have next (l : ℕ) (hl : l ∈ I.erase i) := eligible l (mem_erase.mp hl).2
    have left := card_erase_of_mem hi
    rcases ih next (by omega) with hit | ⟨U,sub,eq,good⟩
    · exact Or.inl hit
    have fresh : i ∉ U := fun hmem => (mem_erase.mp (sub hmem)).1 rfl
    refine Or.inr ⟨insert i U,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | belongs
      · exact hi
      · exact (mem_erase.mp (sub belongs)).2
    · rw [card_insert_of_notMem fresh,eq]
    · intro j hj
      rcases mem_insert.mp hj with rfl | belongs
      · exact vi
      · exact good j belongs

private theorem direct (inc : StrictMono x) {U : Finset ℕ}
    (hu : ∀ i ∈ U, i < m ∧ x i ∈ resSumset A h) (sz : 4 ≤ U.card) :
    tetrahedron A h x m := by
  obtain ⟨t,sub,eq⟩ := exists_subset_card_eq sz
  let f := t.orderEmbOfFin eq
  have p (i : Fin 4) := hu _ (sub (t.orderEmbOfFin_mem eq i))
  have a : f 0 < f 1 := f.strictMono (by decide)
  have b : f 1 < f 2 := f.strictMono (by decide)
  have c : f 2 < f 3 := f.strictMono (by decide)
  exact ⟨x (f 0), x (f 1), x (f 2), x (f 3), inc a, inc b, inc c,
    (p 0).2, (p 1).2, (p 2).2, (p 3).2,
    ⟨_,_,a,(p 1).1,rfl⟩, ⟨_,_,a.trans b,(p 2).1,rfl⟩, ⟨_,_,b,(p 2).1,rfl⟩,
    ⟨_,_,a.trans (b.trans c),(p 3).1,rfl⟩, ⟨_,_,b.trans c,(p 3).1,rfl⟩,
    ⟨_,_,c,(p 3).1,rfl⟩⟩

/-- A bound purely on pair data forces a clique on arbitrary inputs. -/
theorem force (hq : Offer (source N) Q d t) (inc : StrictMono x)
    (bound : ∀ i < 2*d+5, x i < line (pp t 0)) :
    tetrahedron (family N Q) 3 x (2*d+5) := by
  have eligible (i : ℕ) (hi : i ∈ range (2*d+5)) := mem_range.mp hi
  rcases collect hq inc bound 4 eligible (by simp) with hit | ⟨F,sub,eq,good⟩
  · exact hit
  exact direct inc (U:=F) (fun i hi => ⟨eligible i (sub hi),good i hi⟩) eq.ge

end Erdos338.Four.Pair.Shift
