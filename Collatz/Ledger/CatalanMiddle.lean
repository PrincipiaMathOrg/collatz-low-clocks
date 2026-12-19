import Collatz.Ledger.CatalanMiddleData
import Collatz.Ledger.PowerShortBoundary

/-!
# The missing middle at v = 32t + 23 suffices

The two successful trajectories meet after five shortcut applications.
Every first failure forces one on this single progression. Equivalently
the only required implication is from 54t + 40 to 54t + 39. That
implication remains open.
-/
namespace CollatzConjecture.CatalanMiddle

open Function
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerShortWitness (Missing)
open PowerTriplingMinimum (Good)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
open CatalanMiddleWalk (License)

set_option maxHeartbeats 4200000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {m t x : ℕ}

def Test (P : ℕ → Prop) : Prop :=
  ∀ t : ℕ, P (54*t+40) → P (54*t+39)

def Gap (P : ℕ → Prop) (t : ℕ) : Prop :=
  P (54*t+40) ∧ ¬P (54*t+39)

def Prior (P : ℕ → Prop) (t : ℕ) : Prop :=
  ∀ j : ℕ, j < t → P (54*j+40) → P (54*j+39)

theorem coincident (t : ℕ) :
    shortcutStep^[5] (32*t+23) = 27*t+20 ∧
    shortcutStep^[5] (3*(32*t+23)) = 27*t+20 ∧
    shortcutStep^[6] (6*(32*t+23)+1) = 81*t+59 := by
  constructor
  · rw [show 32*t+23 = 23+2^5*t by omega, shortcutIterate_add_pow,
      show shortcutStep^[5] 23 = 20 by decide, show shortcutSlope 5 23 = 27 by decide]
    omega
  constructor
  · rw [show 3*(32*t+23) = 69+2^5*(3*t) by omega, shortcutIterate_add_pow,
      show shortcutStep^[5] 69 = 20 by decide, show shortcutSlope 5 69 = 9 by decide]
    omega
  rw [show 6*(32*t+23)+1 = 139+2^6*(3*t) by omega, shortcutIterate_add_pow,
    show shortcutStep^[6] 139 = 59 by decide, show shortcutSlope 6 139 = 27 by decide]
  omega

private theorem label (i : Inv P) (k x : ℕ) : P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (i _)

theorem lower (i : Inv P) (t : ℕ) : P (18*t+13) ↔ P (54*t+40) := by
  have e := turn i (x:=18*t+13) (y:=27*t+20) (by omega) (by omega)
  rw [show 54*t+40=2*(27*t+20) by omega, halves i]
  exact e

theorem gap_iff (i : Inv P) (t : ℕ) : Gap P t ↔ Missing P (32*t+23) := by
  obtain ⟨a,b,c⟩ := coincident t
  have a' := label i 5 (32*t+23)
  have b' := label i 5 (3*(32*t+23))
  have c' := label i 6 (6*(32*t+23)+1)
  rw [a] at a'
  rw [b] at b'
  rw [c] at c'
  have l : P (54*t+40) ↔ P (27*t+20) := by
    rw [show 54*t+40=2*(27*t+20) by omega, halves i]
  have h := turn i (x:=54*t+39) (y:=81*t+59) (by omega) (by omega)
  constructor
  · rintro ⟨yes,no⟩
    exact ⟨by omega, a'.mpr (l.mp yes), fun g => no (h.mpr (c'.mp g)), b'.mpr (l.mp yes)⟩
  intro g
  exact ⟨l.mpr (a'.mp g.start), fun r => g.middle (c'.mpr (h.mp r))⟩

theorem eliminate (i : Inv P) (h : First P m) (l : License P m) : False := by
  have f := PowerTriplingBand.at_first i h
  have r := f.trit
  have b := f.bits
  have a : m%24=7 ∨ m%24=15 ∨ m%96=27 ∨ m%96=91 := by omega
  rcases a with a | a | a | a
  · obtain ⟨j,rfl⟩ : ∃ j, m=24*j+7 := ⟨m/24,by omega⟩
    exact CatalanMiddleData.Row7.solved P i j h l
  · obtain ⟨j,rfl⟩ : ∃ j, m=24*j+15 := ⟨m/24,by omega⟩
    exact CatalanMiddleData.Row15.solved P i j h l
  · obtain ⟨j,rfl⟩ : ∃ j, m=96*j+27 := ⟨m/96,by omega⟩
    exact CatalanMiddleData.Row27.solved P i j h l
  obtain ⟨j,rfl⟩ : ∃ j, m=96*j+91 := ⟨m/96,by omega⟩
  exact CatalanMiddleData.Row91.solved P i j h l

theorem witness (i : Inv P) (h : First P m) :
    ∃ t, m ≤ 54*t+39 ∧ t ≤ 102*m ∧ Gap P t ∧ Prior P t ∧ Missing P (32*t+23) := by
  classical
  have e : ∃ t, t ≤ 102*m ∧ Gap P t := by
    by_contra no
    apply eliminate i h
    intro t k y
    by_contra r
    exact no ⟨t,k,(lower i t).mp y,r⟩
  obtain ⟨k,g⟩ := Nat.find_spec e
  refine ⟨Nat.find e,?_,k,g,?_,(gap_iff i _).mp g⟩
  · exact le_of_not_gt fun l => g.2 (h.earlier _ (by omega) l)
  intro j lt p
  by_contra no
  exact Nat.find_min e lt ⟨le_trans (le_of_lt lt) k,p,no⟩

theorem interval (i : Inv P) (o : P 1) (a : Prior P t) (p : 0 < x)
    (b : 102*x < t) : P x := by
  by_contra no
  obtain ⟨m,k,h⟩ := PowerSixBand.first o p no
  exact eliminate i h fun j l v => a j (by omega) ((lower i _).mp v)

theorem complete (i : Inv P) (o : P 1) (r : Test P) : ∀ x, 0 < x → P x := by
  intro x p
  by_contra no
  obtain ⟨_,_,h⟩ := PowerSixBand.first o p no
  exact eliminate i h fun t _ y => r t ((lower i t).mp y)

/-- The reduction from all odd buyers to the one residue. -/
theorem test_iff (i : Inv P) (o : P 1) : Test P ↔ PowerShortWitness.Complete P := by
  constructor
  · exact fun r _ _ _ _ => complete i o r _ (by omega)
  intro r t y
  by_contra no
  have g := (gap_iff i t).mp ⟨y,no⟩
  exact g.middle (r _ g.odd g.start g.last)

private theorem reachInv : Inv ReachesOne := by
  intro x
  obtain ⟨j,e⟩ := exists_collatzIterate_eq_shortcutIterate 1 x
  change collatzStep^[j] x = shortcutStep x at e
  rw [←e, reachesOne_iff_iterate]

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Test ReachesOne :=
  PowerShortWitness.open_steps_iff.trans (test_iff reachInv ⟨0,rfl⟩).symm

theorem noNontrivialCycle_iff : NoNontrivialCycle ↔ Test (Good (fun b => b)) :=
  PowerShortBoundary.cycle_test.trans
    (test_iff (PowerTriplingMinimum.inv _) (PowerTriplingMinimum.one _)).symm

theorem noDivergentOrbit_iff : NoDivergentOrbit ↔ Test (Good (fun b => ¬b)) :=
  PowerShortBoundary.divergence_test.trans
    (test_iff (PowerTriplingMinimum.inv _) (PowerTriplingMinimum.one _)).symm

#print axioms coincident
#print axioms lower
#print axioms gap_iff
#print axioms eliminate
#print axioms witness
#print axioms interval
#print axioms complete
#print axioms test_iff
#print axioms open_steps_iff
#print axioms noNontrivialCycle_iff
#print axioms noDivergentOrbit_iff

end CollatzConjecture.CatalanMiddle
