import Collatz.Community.Ledger.TriplingClockNinePairReduction
import Collatz.Community.Ledger.TriplingEvenPrefixFold

namespace CollatzConjecture.TriplingClockEightPairReduction
open Function
open private prefix5 from Collatz.Community.Ledger.TriplingOddZeroFold
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval

/-- One exact prefix gives the same comparison at both physical depths. -/
theorem prefix_three {u v : ℕ} (shape : 27*u=1+256*v) :
    shortcutStep^[7] u=6*v+1 := by
  have start := prefix5 (b:=u) (t:=8*v) (by omega)
  have fold := (TriplingEvenPrefixFold.even_fold (L:=5) (h:=1) (v:=v)
    (by simpa using start)).1
  simpa [Nat.add_comm] using fold

/-- At both middle exponents the lower label becomes the same even cofactor. -/
theorem prefix_middle {D u v : ℕ} (phase : D=4 ∨ D=5)
    (shape : 3^D*u=1+256*v) : 3*(shortcutStep^[8] u)=v+1 := by
  rcases phase with rfl|rfl
  · change 81*u=1+256*v at shape
    have form : u=177+256*(u/256) := by omega
    have h := shortcutIterate_add_pow 8 177 (u/256)
    rw [show (2:ℕ)^8=256 by decide,←form,show shortcutStep^[8] 177=19 by decide,
      show shortcutSlope 8 177=27 by decide] at h
    omega
  · change 243*u=1+256*v at shape
    have form : u=59+256*(u/256) := by omega
    have h := shortcutIterate_add_pow 8 59 (u/256)
    rw [show (2:ℕ)^8=256 by decide,←form,show shortcutStep^[8] 59=19 by decide,
      show shortcutSlope 8 59=81 by decide] at h
    omega

theorem three_labels {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {u v : ℕ} (shape : 27*u=1+256*v) : P u ↔ P (6*v+1) :=
  labels hp (prefix_three shape)

theorem middle_labels {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {D u v q : ℕ} (phase : D=4 ∨ D=5) (shape : 3^D*u=1+256*v)
    (coordinate : 3*q=v+1) : P u ↔ P q := by
  have h := prefix_middle phase shape
  exact labels hp (show shortcutStep^[8] u=q by omega)

#print axioms prefix_three
#print axioms prefix_middle
#print axioms middle_labels
end CollatzConjecture.TriplingClockEightPairReduction
