import Collatz.Ledger.PowerTriplingReturn

/-!
# Locating a first positive comparison from an ordinary minimum

At the trit class 1 we know the exact index, with an opposite
failure at twice the index. At the trit class 0 we use the second
failed neighbour. One power of three lower, the success at 3m
still forces a failed comparison with a controlled index.
-/
namespace CollatzConjecture.PowerTriplingIndex
open PowerResidueBoundary (Depth buyer K)
open PowerResidueWindow (First)
open PowerTriplingBand (at_first)
open PowerOddPrefix (Deal F)
open PowerPairTransfer (Inv)
open PowerBoundaryQuartet (halves)
open PowerRayTernary (oddStep)
set_option maxHeartbeats 4600000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {s v m t : ℕ}

structure Limits (m s v : ℕ) : Prop where
  low : m ≤ 1+3^s*(2*v)
  high : v ≤ K s*m
  exactIndex : ∀ t, m=1+3^s*(2*t) → v=t
  zero : ∀ t, m=3^s*t → v≤t
  triple : ∀ t, 3*m=3^s*t → v≤2*t

theorem lower (h : PowerSixBand.First P m) (g : First P s v) : m ≤ 1+3^s*(2*v) := by
  by_contra! b
  have a:=Nat.mul_le_mul_left (3^s) (by omega : v≤2*v)
  exact g.missed (iff_of_true (h.earlier _ (by positivity) (by omega))
    (h.earlier _ (by positivity) b))

theorem upper (k : Depth s) (i : Inv P) (h : PowerSixBand.First P m) (g : First P s v) :
    v ≤ K s*m := by
  have p:=h.high
  by_contra! e
  exact h.missing ((PowerResidueBoundary.interval k i g.before (by omega) e).mpr
    (h.earlier _ (by decide) p))

theorem exact_index (i : Inv P) (h : PowerSixBand.First P m)
    (g : First P s v) (e : m=1+3^s*(2*t)) : v=t ∧ ¬Deal P s (2*t) := by
  have p:=h.high
  have a : 3^s*(2*t)=2*(3^s*t) := by ring
  have r:=lower h g
  have b : t≤v := by
    by_contra! c
    have z:=Nat.mul_lt_mul_of_pos_left (by omega : 2*v<2*t) (by positivity : 0<3^s)
    omega
  constructor
  · by_contra z
    have j:=g.before t (by omega)
    unfold Deal F at j
    rw [←e] at j
    exact h.missing (j.mp (h.earlier _ (by positivity) (by omega)))
  intro j
  have z : 3^s*(2*(2*t))=2*(3^s*(2*t)) := by ring
  unfold Deal F at j
  rw [←e,show 1+3^s*(2*(2*t))=2*m-1 by omega] at j
  exact h.missing (j.mpr (at_first i h).lower)

theorem zero (i : Inv P) (h : PowerSixBand.First P m)
    (g : First P s v) (e : m=3^s*t) : v≤t := by
  by_contra! z
  have p:=h.high
  have r:=(at_first i h).bits
  have j:=g.before t z
  have a : 3^s*(2*t)=2*m := by rw [e];ring
  unfold Deal F at j
  rw [a,←e,show 1+2*m=2*m+1 by omega] at j
  have b:=halves i ((m+1)/2)
  rw [show 2*((m+1)/2)=1+m by omega] at b
  exact (at_first i h).upper (j.mp (b.mpr (h.earlier _ (by omega) (by omega))))

theorem triple (i : Inv P) (h : PowerSixBand.First P m)
    (g : First P s v) (e : 3*m=3^s*t) : v≤2*t := by
  by_contra! z
  have r:=(at_first i h).bits
  have a:=PowerOddPrefix.three i g.before z
  unfold F at a
  rw [show 3^s*(3*t)=3*(3*m) by rw [e];ring,←e] at a
  have b:=(oddStep i (x:=3*m) (by omega)).mp (at_first i h).paid
  rw [show 1+3*m=3*m+1 by omega] at a
  exact (at_first i h).first (a.mp b)

theorem limits (k : Depth s) (i : Inv P) (h : PowerSixBand.First P m)
    (g : First P s v) : Limits m s v :=
  ⟨lower h g,upper k i h g,fun _ e => (exact_index i h g e).1,
    fun _ => zero i h g,fun _ => triple i h g⟩

#print axioms lower
#print axioms upper
#print axioms exact_index
#print axioms zero
#print axioms triple
#print axioms limits
end CollatzConjecture.PowerTriplingIndex
