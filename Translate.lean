/-
Copyright 2026 Javi Lopez. Released under Apache 2.0. See NOTICE.
Proofs and formalization by OpenAI Codex (Astra).
-/
module

public import PairPositive
public import PairSource

@[expose] public section

/- ShiftData.lean -/
/-!
Two columns of the order-three basis. The first is fixed by a starting
index. In the second one we shall allow arbitrary enlargements that
leave all sums of two different entries unchanged.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

def pp (i k : ℕ) : ℕ :=
  17 * (32^(4*((i+2)^2+i+2)+2) + 32^(4*((i+2)^2+k)+3))

def offs (t : ℕ) : ℕ := 17 * 32^(4*t+1)+1

def P (n : ℕ) : Prop := ∃ i k, k ≤ i+1 ∧ n = pp i k

def source (N n : ℕ) : Prop := ∃ i k, N ≤ i ∧ k ≤ i+1 ∧ n = pp i k

def Fill (b n : ℕ) : Prop := 0 < n ∧
  (n%17 = (b*4)%17 ∨ n%17 = (b*6)%17 ∨ n%17 = (b*9)%17 ∨
   n%17 = (b*10)%17 ∨ n%17 = (b*12)%17 ∨ n%17 = (b*14)%17)

def family (N : ℕ) (Q : ℕ → Prop) := basis (source N) Q (fun _ => False) (fun _ => False)

end Erdos338.Four.Pair.Shift

/- ShiftModel.lean -/
/-!
The endpoints of a cell form an oriented interval. The two outer
translations use endpoint keys. The two inner ones use a private key.
All the sums of different entries of the second column are fixed,
while its individual entries need not be.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

structure Network where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  lt : ∀ i, lo i < hi i
  cap : ∀ i, hi i ≤ i+1

def Touch (g : Network) (i j : ℕ) : Prop :=
  i = j ∨ g.hi i = g.lo j ∨ g.hi j = g.lo i

def Plus (g : Network) (i t : ℕ) : Prop := t = 2*i+1 ∨ t = 2*g.hi i
def Minus (g : Network) (i t : ℕ) : Prop := t = 2*i+1 ∨ t = 2*g.lo i ∨ t = 0

def Up (g : Network) (N b n : ℕ) : Prop :=
  ∃ i k t, N ≤ i ∧ k ≤ i+1 ∧ Plus g i t ∧ n = pp i k + b*offs t

def Down (g : Network) (N b n : ℕ) : Prop :=
  ∃ i k t, N ≤ i ∧ k ≤ i+1 ∧ Minus g i t ∧ n + b*offs t = pp i k

def core (g : Network) (N b n : ℕ) : Prop :=
  Fill b n ∨ Up g N b n ∨ Down g N b n

structure Admissible (g : Network) (N b : ℕ) (Q : ℕ → Prop) : Prop where
  small : b < 17
  pos : ¬ Q 0
  contains : ∀ n, core g N b n → Q n
  fixed : pairs Q = pairs (core g N b)

/-- A rule on the pair sums only. No hypothesis about an individual
common point of the two columns occurs here. -/
def Filtered (g : Network) (N : ℕ) (Q : ℕ → Prop) : Prop :=
  ∀ i j k l, N ≤ i → N ≤ j → k ≤ i+1 → l ≤ j+1 →
    pairs Q (pp i k + pp j l) → Touch g i j

end Erdos338.Four.Pair.Shift

/- ShiftWidth.lean -/
/-!
All the comparisons use sums of indices in two columns of the basis.
An offer of a pair outside the second sumset concerns just one prefix.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

def Offer (U Q : ℕ → Prop) (d t : ℕ) : Prop :=
  ∀ i k : Fin (d+1) → ℕ, StrictMono i →
    (∀ s, k s ≤ i s + 1 ∧ U (pp (i s) (k s))) →
    (∀ s, i s < t) →
    ∃ a c, a < c ∧ ¬ pairs Q (pp (i a) (k a) + pp (i c) (k c))

/-- The extra three-term progression starts at a member already in the core. -/
def hub (g : Network) (N b : ℕ) (Z : ℕ → Prop) (n : ℕ) : Prop :=
  core g N b n ∨
    ∃ i k, N ≤ i ∧ k ≤ i+1 ∧ Z i ∧ (n = pp i k ∨ n = pp i k + b*offs 0)

structure Layout (g : Network) (N b : ℕ) (Z Q : ℕ → Prop) : Prop where
  positive : 0 < b
  small : b < 17
  pos : ¬Q 0
  contains : ∀ n, hub g N b Z n → Q n
  fixed : pairs Q = pairs (hub g N b Z)

end Erdos338.Four.Pair.Shift

/- ShiftMeter.lean -/
/-! Count pair sums along a single translate of the first column. -/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift
open Finset
open scoped Classical
noncomputable section

def neighbours (U Q : ℕ → Prop) (j : ℕ) : Finset ℕ :=
  (range j).filter fun i => U (pp i 0) ∧ pairs Q (pp i 0 + pp j 0)

def Light (U Q : ℕ → Prop) (r : ℕ) : Prop :=
  ∀ M, ∃ j, M ≤ j ∧ U (pp j 0) ∧ (neighbours U Q j).card ≤ r

def Clear (g : Network) : Prop :=
  ∀ M, ∃ j, M ≤ j ∧ ∀ i, i < j → ¬ Touch g i j

end
end Erdos338.Four.Pair.Shift
