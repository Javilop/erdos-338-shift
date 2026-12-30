/-
Copyright 2026 Javi Lopez. Released under Apache 2.0. See NOTICE.
Proofs and formalization by OpenAI Codex (Astra).
-/
module

public import SparseOrder
public import LocalInput
public import Separation

@[expose] public section

/- ShiftTree.lean -/
/-!
A deterministic depth bound with the first column and all second-column
pair sums supplied. Each internal node tests just one membership bit of
the basis. A leaf must give the same four numerical vertices for every
completion consistent with its path.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

open Finset
variable {N m d t r : ℕ} {x : ℕ → ℕ} {Q : ℕ → Prop}

/-- At a leaf the edge witnesses and the four vertices are fixed. -/
def fixedClique (N : ℕ) (x : ℕ → ℕ) (m : ℕ) (W : (ℕ → Prop) → Prop) : Prop :=
  ∃ a b c e, a < b ∧ b < c ∧ c < e ∧
    edge x m a b ∧ edge x m a c ∧ edge x m b c ∧
    edge x m a e ∧ edge x m b e ∧ edge x m c e ∧
    ∀ R, W R → a ∈ resSumset (family N R) 3 ∧ b ∈ resSumset (family N R) 3 ∧
      c ∈ resSumset (family N R) 3 ∧ e ∈ resSumset (family N R) 3

/-- An adaptive membership decision tree of depth at most the specified
natural number, with a set of possible second columns at the root. -/
inductive Tree (N : ℕ) (x : ℕ → ℕ) (m : ℕ) : ℕ → ((ℕ → Prop) → Prop) → Prop
  | leaf {r W} : fixedClique N x m W → Tree N x m r W
  | split {r W} (z : ℕ) :
      Tree N x m r (fun R => W R ∧ z ∈ family N R) →
      Tree N x m r (fun R => W R ∧ z ∉ family N R) → Tree N x m (r+1) W

private theorem read_bit {R : ℕ → Prop} (p : ℕ) (h : ¬R 0) :
    120*p+3 ∉ family N R ↔ R p := by
  by_cases hp : p = 0
  · subst p
    have mem : 3 ∈ family N R :=
      Or.inr (Or.inr (Or.inr (Or.inr ⟨1,by
        unfold column
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> omega,by omega⟩)))
    simp [h,mem]
  have eq := congrFun (columns (N:=N) h).2 p
  have pos : 0 < p := by omega
  simpa only [readQ,pos,true_and] using Iff.of_eq eq

private theorem common_four {C : Finset ℕ} {W : (ℕ → Prop) → Prop} (inc : StrictMono x)
    (card : C.card = 4) (good : ∀ i ∈ C, i < m ∧ ∀ R, W R → x i ∈ resSumset (family N R) 3) :
    fixedClique N x m W := by
  let f := C.orderEmbOfFin card
  have p (i : Fin 4) := good _ (C.orderEmbOfFin_mem card i)
  have a : f 0 < f 1 := f.strictMono (by decide)
  have b : f 1 < f 2 := f.strictMono (by decide)
  have c : f 2 < f 3 := f.strictMono (by decide)
  exact ⟨x (f 0), x (f 1), x (f 2), x (f 3), inc a, inc b, inc c,
    ⟨_,_,a,(p 1).1,rfl⟩, ⟨_,_,a.trans b,(p 2).1,rfl⟩, ⟨_,_,b,(p 2).1,rfl⟩,
    ⟨_,_,a.trans (b.trans c),(p 3).1,rfl⟩, ⟨_,_,b.trans c,(p 3).1,rfl⟩,
    ⟨_,_,c,(p 3).1,rfl⟩,fun R h => ⟨(p 0).2 R h,(p 1).2 R h,(p 2).2 R h,(p 3).2 R h⟩⟩

private theorem build_tree (offer : Offer (source N) Q d t) (inc : StrictMono x)
    (bound : ∀ i < m, x i < line (pp t 0)) {W : (ℕ → Prop) → Prop}
    (comp : ∀ R, W R → ¬ R 0 ∧ pairs R = pairs Q)
    {C : Finset ℕ} (num : C.card + r = 4)
    (good : ∀ i ∈ C, i < m ∧ ∀ R, W R → x i ∈ resSumset (family N R) 3)
    (sz : m = 2*d+5) : Tree N x m r W := by
  induction r generalizing C W with
  | zero => exact Tree.leaf (common_four inc (by omega : C.card = 4) good)
  | succ r ih =>
    let U := range m \ C
    have remain : 2*d+2 ≤ U.card := by
      have sub : C ⊆ range m := fun i hi => mem_range.mpr (good i hi).1
      rw [show U = range m \ C from rfl,card_sdiff_of_subset sub,card_range]
      omega
    obtain ⟨V,sub,eq⟩ := exists_subset_card_eq remain
    let f := V.orderEmbOfFin eq
    have mem (i : Fin (2*d+2)) : f i ∈ U := sub (V.orderEmbOfFin_mem eq i)
    have early (i) := mem_range.mp (mem_sdiff.mp (mem i)).1
    rcases ask offer inc bound f f.strictMono early with hit | ⟨a,c,p,point⟩
    · obtain ⟨a,b,c,e,ab,bc,ce,va,vb,vc,ve,u,v,w,i,j,k⟩ := hit
      exact Tree.leaf ⟨a,b,c,e,ab,bc,ce,u,v,w,i,j,k,
        fun _ _ => ⟨lift_vertex va,lift_vertex vb,lift_vertex vc,lift_vertex ve⟩⟩
    have advance (i) (B : (ℕ → Prop) → Prop) (sub : ∀ R, B R → W R)
        (cert : ∀ R, B R → x (f i) ∈ resSumset (family N R) 3) : Tree N x m r B := by
      apply ih (C:=insert (f i) C) (fun R h => comp R (sub R h))
      · rw [card_insert_of_notMem (mem_sdiff.mp (mem i)).2]
        omega
      · intro j hj
        rcases mem_insert.mp hj with rfl | old
        · exact ⟨early i,cert⟩
        · exact ⟨(good j old).1,fun R h => (good j old).2 R (sub R h)⟩
    apply Tree.split (120*p+3)
    · apply advance a _ (fun _ h => h.1)
      intro R h
      have inv := comp R h.1
      exact (point R inv.2).1 (fun on' => ((read_bit (N:=N) p inv.1).mpr on') h.2)
    · apply advance c _ (fun _ h => h.1)
      intro R h
      have inv := comp R h.1
      exact (point R inv.2).2 ((read_bit (N:=N) p inv.1).mp h.2)

/-- The four probes can be chosen adaptively. The input pair data
and the challenge are fixed before any membership probes are made. -/
theorem four_bits {g : Network} {Z : ℕ → Prop} {b : ℕ}
    (hq : Layout g N b Z Q) (h : rate (family N Q) r) (inc : StrictMono x) :
    Tree N x (2*r+9) 4 (fun R => ¬R 0 ∧ pairs R = pairs Q) := by
  obtain ⟨j,late,_,small⟩ := (read_rate hq.pos).mp h (N+x (2*r+9))
  have before (i : ℕ) (hi : i < 2*r+9) : x i < line (pp j 0) := by
    have := inc hi
    have := pp_large j 0
    unfold line
    omega
  exact build_tree (transfer hq (show N ≤ j by omega) small) inc before
    (C:=∅) (fun _ p => p) (by simp) (by simp) (by omega)

end Erdos338.Four.Pair.Shift

/- ShiftFourBits.lean -/
/-!
For the input of Strategy, even three additional membership answers
at the minimal core cannot certify four vertices. Every candidate
vertex uses a different bit. Changing that bit alone preserves both
column observations and destroys that vertex.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift.FourBits
open Strategy Finset

variable {N b L m a c d e i j : ℕ}

def address (L i : ℕ) := 120 * pp (L+i) 0 + 3

theorem label (L i : ℕ) : x L i = address L i + 11 := by
  unfold x line address
  omega

private theorem adjacent {y : ℕ} (lt : y < x L j) (edgeY : edge (x L) m y (x L j)) :
    ∃ i < m, x L i = y := by
  obtain ⟨i,k,ik,km,eq⟩ := edgeY
  rcases Nat.lt_trichotomy k j with h|h|h
  · have := gap L k j h
    have := strict L ik
    omega
  · subst k
    exact ⟨i,ik.trans km,by omega⟩
  · have := gap L j k h
    omega

/-- All four vertices, in the same order, are original inputs. -/
theorem recover_all (fit : fits L m a c d e) :
    (∃ i < m, x L i = a) ∧ (∃ i < m, x L i = c) ∧
    (∃ i < m, x L i = d) ∧ (∃ i < m, x L i = e) := by
  obtain ⟨ac,cd,de,u,v,w,p,q,r⟩ := fit
  obtain ⟨j,jm,rfl⟩ := Four.recover (gap L) ac cd de u v w p q r
  exact ⟨adjacent (ac.trans (cd.trans de)) p,adjacent (cd.trans de) q,
    adjacent de r,j,jm,rfl⟩

private theorem away (g : Network) {p z : ℕ} (ne : z ≠ 120*p+3) :
    z ∈ family N (Ambiguity.add g N b (fun _ => False) (fun n => n=p)) ↔
      z ∈ family N (core g N b) := by
  unfold family basis
  simp only [Set.mem_ofPred_eq]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl ?_)))
  apply exists_congr
  intro t
  by_cases eq : z = 3*t
  · by_cases digit : t%40 = 1
    · have off : t/40 ≠ p := by omega
      simp only [column,Ambiguity.add,hub_empty,off,or_false]
    · simp [column,digit]
  · simp [eq]

/-- Every input has a one-bit adversary. Its basis loses exactly the
indicated element of the minimal basis, preserving all observed data. -/
theorem change_one (g : Network) (hb : 0 < b) (bb : b < 17)
    (start : N ≤ L) (i : ℕ) :
    ∃ Q, Layout g N b (fun _ => False) Q ∧ data g N b Q ∧
      address L i ∈ family N (core g N b) ∧
      (∀ z, z ∈ family N Q ↔ z ∈ family N (core g N b) ∧ z ≠ address L i) ∧
      x L i ∉ resSumset (family N Q) 3 := by
  let D (n : ℕ) := n = pp (L+i) 0
  let Q := Ambiguity.add g N b (fun _ => False) D
  have ni : N ≤ L+i := by omega
  have lay : Layout g N b (fun _ => False) Q := by
    apply (Ambiguity.two_cells (D:=D) (Z:=fun _ => False) hb bb id id
      (show Touch g (L+i) (L+i) from Or.inl rfl) ?_).1
    exact fun _ h => ⟨L+i,0,ni,Nat.zero_le _,Or.inl rfl,h⟩
  have positive : 0 < pp (L+i) 0 := by have := pp_large (L+i) 0; omega
  have present : address L i ∈ family N (core g N b) := by
    by_contra miss
    have hit : readQ (family N (core g N b)) (pp (L+i) 0) := ⟨positive,miss⟩
    rw [(columns (N:=N) (minimal g N bb).pos).2] at hit
    exact core_away hb bb hit (pp_mod _ _)
  have hidden : address L i ∉ family N Q := by
    have hit : readQ (family N Q) (pp (L+i) 0) := by
      rw [(columns (N:=N) lay.pos).2]
      exact Or.inr rfl
    exact hit.2
  refine ⟨Q,lay,observations lay,present,?_,?_⟩
  · intro z
    by_cases hz : z = address L i
    · simp [hz,hidden]
    · exact (away (N:=N) (b:=b) (p:=pp (L+i) 0) g hz).trans (and_iff_left hz).symm
  · exact (Ambiguity.row_failure (g:=g) (Z:=fun _ => False) (D:=D)
      hb bb ni (Nat.zero_le _)).mpr (Or.inr rfl)

private theorem card_four {S : Finset ℕ} (aS : a ∈ S) (cS : c ∈ S)
    (dS : d ∈ S) (eS : e ∈ S) (ac : a < c) (cd : c < d) (de : d < e) :
    4 ≤ S.card := by
  have sub : ({a,c,d,e} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  have sz : ({a,c,d,e} : Finset ℕ).card = 4 := by
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
    all_goals
      simp only [mem_insert,mem_singleton]
      omega
  exact sz ▸ card_le_card sub

/-- Every sufficient set of queries at the minimal basis contains
the four distinct addresses of the four returned vertices. -/
theorem necessary (g : Network) (hb : 0 < b) (bb : b < 17) (start : N ≤ L)
    (S : Finset ℕ) (fit : fits L m a c d e)
    (works : ∀ Q, Layout g N b (fun _ => False) Q → data g N b Q →
      (∀ z ∈ S, z ∈ family N Q ↔ z ∈ family N (core g N b)) →
      a ∈ resSumset (family N Q) 3 ∧ c ∈ resSumset (family N Q) 3 ∧
      d ∈ resSumset (family N Q) 3 ∧ e ∈ resSumset (family N Q) 3) :
    4 ≤ S.card := by
  have required (i : ℕ) (h : x L i = a ∨ x L i = c ∨ x L i = d ∨ x L i = e) :
      address L i ∈ S := by
    by_contra absent
    obtain ⟨Q,lay,same,_,exactly,bad⟩ := change_one g hb bb start i
    have unchanged (z : ℕ) (hz : z ∈ S) : z ∈ family N Q ↔ z ∈ family N (core g N b) := by
      have ne : z ≠ address L i := fun eq => absent (eq ▸ hz)
      exact (exactly z).trans (and_iff_left ne)
    obtain ⟨va,vc,vd,ve⟩ := works Q lay same unchanged
    apply bad
    rcases h with ha|hc|hd|he
    · exact ha.symm ▸ va
    · exact hc.symm ▸ vc
    · exact hd.symm ▸ vd
    · exact he.symm ▸ ve
  obtain ⟨⟨i,_,hi⟩,⟨j,_,hj⟩,⟨k,_,hk⟩,⟨l,_,hl⟩⟩ := recover_all fit
  have si := required i (Or.inl hi)
  have sj := required j (Or.inr (Or.inl hj))
  have sk := required k (Or.inr (Or.inr (Or.inl hk)))
  have sl := required l (Or.inr (Or.inr (Or.inr hl)))
  have ac := fit.1
  have cd := fit.2.1
  have de := fit.2.2.1
  rw [label] at hi hj hk hl
  exact card_four si sj sk sl (by omega) (by omega) (by omega)

/-- No transcript on at most three membership questions can certify a
common output. The queried positions may be any finite set, in particular
those on the minimal-basis branch of an adaptive decision procedure. -/
theorem lower (g : Network) (hb : 0 < b) (bb : b < 17) (start : N ≤ L)
    (m : ℕ) (S : Finset ℕ) (small : S.card ≤ 3) :
    ¬ ∃ a c d e, fits L m a c d e ∧
      ∀ Q, Layout g N b (fun _ => False) Q → data g N b Q →
        (∀ z ∈ S, z ∈ family N Q ↔ z ∈ family N (core g N b)) →
        a ∈ resSumset (family N Q) 3 ∧ c ∈ resSumset (family N Q) 3 ∧
        d ∈ resSumset (family N Q) 3 ∧ e ∈ resSumset (family N Q) 3 := by
  rintro ⟨a,c,d,e,fit,works⟩
  have := necessary g hb bb start S fit works
  omega

end Erdos338.Four.Pair.Shift.FourBits

/- ShiftOptimal.lean -/
/-! Follow the path of a single input through any adaptive tree.
The entire transcript is certified by the unordered set of tested positions. -/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift
open Finset
variable {N m d : ℕ} {x : ℕ → ℕ} {W : (ℕ → Prop) → Prop}

theorem transcript (tree : Tree N x m d W) (B : Set ℕ) :
    ∃ S : Finset ℕ, S.card ≤ d ∧
      fixedClique N x m (fun R => W R ∧ ∀ z ∈ S, z ∈ family N R ↔ z ∈ B) := by
  induction tree with
  | leaf hit =>
    obtain ⟨a,b,c,e,ab,bc,ce,u,v,w,i,j,k,ok⟩ := hit
    exact ⟨∅,by simp,a,b,c,e,ab,bc,ce,u,v,w,i,j,k,fun R h => ok R h.1⟩
  | @split r W z _ _ yes no =>
    by_cases h : z ∈ B
    · obtain ⟨S,sz,a,b,c,e,ab,bc,ce,u,v,w,i,j,k,ok⟩ := yes
      refine ⟨insert z S,(card_insert_le _ _).trans (by omega),a,b,c,e,ab,bc,ce,u,v,w,i,j,k,?_⟩
      rintro R ⟨valid,same⟩
      exact ok R ⟨⟨valid,(same z (mem_insert_self _ _)).mpr h⟩,
        fun t ht => same t (mem_insert_of_mem ht)⟩
    · obtain ⟨S,sz,a,b,c,e,ab,bc,ce,u,v,w,i,j,k,ok⟩ := no
      refine ⟨insert z S,(card_insert_le _ _).trans (by omega),a,b,c,e,ab,bc,ce,u,v,w,i,j,k,?_⟩
      rintro R ⟨valid,same⟩
      exact ok R ⟨⟨valid,fun on' => h ((same z (mem_insert_self _ _)).mp on')⟩,
        fun t ht => same t (mem_insert_of_mem ht)⟩

theorem not_three (g : Network) (N : ℕ) {b L : ℕ} (hb : 0 < b) (bb : b < 17)
    (start : N ≤ L) (m : ℕ) :
    ¬ Tree N (Strategy.x L) m 3 (fun R => Layout g N b (fun _ => False) R) := by
  intro tree
  obtain ⟨S,sz,a,c,d,e,ac,cd,de,u,v,w,i,j,k,works⟩ :=
    transcript tree (family N (core g N b))
  exact FourBits.lower g hb bb start m S sz
    ⟨a,c,d,e,⟨ac,cd,de,u,v,w,i,j,k⟩,fun R lay _ same => works R ⟨lay,same⟩⟩

theorem optimal {g : Network} (clear : Clear g) (N : ℕ) {b : ℕ}
    (hb : 0 < b) (bb : b < 17) :
    (∀ x : ℕ → ℕ, StrictMono x →
      Tree N x 9 4 (fun R => ¬R 0 ∧ pairs R = pairs (core g N b))) ∧
    (∀ L ≥ N, ∀ m : ℕ,
      ¬Tree N (Strategy.x L) m 3 (fun R => Layout g N b (fun _ => False) R)) := by
  have lay := asLayout (minimal g N bb) hb
  exact ⟨fun _ inc => four_bits lay (sparse lay clear (K:=0) (by simp)) inc,
    fun _ start m => not_three g N hb bb start m⟩

end Erdos338.Four.Pair.Shift
