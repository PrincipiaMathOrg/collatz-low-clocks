import Collatz.Community.Ledger.Row314FloorPrimePromotion
import Collatz.Community.Ledger.Row314MiddleFourParallel

namespace CollatzConjecture.Row314MiddleFourFloorPrime

open Function
open ThreeLowPairRank (Q)
open Row314FloorPrimePromotion (rank rank_old_le)
open Row314MiddleFootprints (Allowed)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (Shield)

private theorem helper_unchanged {d : ℕ} (one : d%576 = 82) (L : ℕ) :
    rank L d = Row314MiddleFootprints.weight L d := by
  have notFive : d%2304 ≠ 2098 := by omega
  have noOld : ¬Row314MiddleRaise.Promoted Allowed d := fun h => notFive h.1
  have noNew : ¬Row314FloorPrime226.Promoted' Allowed d := fun h => notFive h.1
  exact (Row314FloorPrimePromotion.weight_eq noNew L).trans
    (Row314MiddleRaise.weight_eq noOld L).symm

private theorem replay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b d i j k l : ℕ} (L : ℕ)
    (five : b%2304 = 2098) (ordinary : ¬Row314OwnThreeFourFive.Raised b)
    (noFloor : ¬Row314StratifiedPrice.Floor LowDonors b)
    (one : d%576 = 82) (shield : Shield d)
    (size : 1073741824*d < 36893488147419103232*b)
    (upper : shortcutStep^[i] b = shortcutStep^[j] d)
    (lower : shortcutStep^[k] (9*b-1) = shortcutStep^[l] (9*d-1))
    (below : TriplingAgreementBelowWith (rank L) P b) : Q P b := by
  have live : ThreeRow224Price.Live b := by
    have e : b = 2098+2304*(b/2304) := by
      clear size
      omega
    rw [e]
    exact Original54CrossedRank.h2live _
  have bro : b%288 = 82 := by
    clear size
    omega
  have dro : d%288 = 82 := by
    clear size
    omega
  have dpos : 0<d := by
    clear size
    omega
  have dunit : d%9 = 1 := by
    clear size
    omega
  have oldFee : Row314MiddleFootprints.weight L d < Row314MiddleFootprints.weight L b :=
    Row314MiddleFull19.wlt live bro (Row314MiddleFull19.live_one one) dro
      (Row314MiddleCrossed2533.helper_fee one shield)
      (Row314MiddleCrossed2533.caller_fee five ordinary noFloor) size
  have fee : rank L d < rank L b := by
    rw [helper_unchanged one L]
    exact oldFee.trans_le (rank_old_le L b)
  exact Row314MiddleFull19.buyP inv dpos dunit fee upper lower below

section Cell32Form1

open Row314MiddleFourParallel.Cell32Form1 (b d b_eq contacts shield noFloor)

theorem cell32_first {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (below : TriplingAgreementBelowWith (rank L) P (Original54Crossed.B 32 (1704207603 + 3486784401*m))) :
    Q P (Original54Crossed.B 32 (1704207603 + 3486784401*m)) := by
  rw [←b_eq m] at below ⊢
  have five : b m%2304 = 2098 := by unfold b; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    rw [b_eq]
    exact Row314MiddleCrossed2533.not_raised 32 _ (by rw [←b_eq]; exact five)
  have nf : ¬Row314StratifiedPrice.Floor LowDonors (b m) := by rw [b_eq]; exact noFloor _
  have one : d m%576 = 82 := by unfold d; omega
  have size : 1073741824*d m < 36893488147419103232*b m := by unfold d b; omega
  exact replay inv L five nr nf one (shield m) size (contacts m).1 (contacts m).2 below

end Cell32Form1

section Cell32Form2

open Row314MiddleFourParallel.Cell32Form2 (b d b_eq contacts shield noFloor)

theorem cell32_second {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (below : TriplingAgreementBelowWith (rank L) P (Original54Crossed.B 32 (2091628092 + 3486784401*m))) :
    Q P (Original54Crossed.B 32 (2091628092 + 3486784401*m)) := by
  rw [←b_eq m] at below ⊢
  have five : b m%2304 = 2098 := by unfold b; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    rw [b_eq]
    exact Row314MiddleCrossed2533.not_raised 32 _ (by rw [←b_eq]; exact five)
  have nf : ¬Row314StratifiedPrice.Floor LowDonors (b m) := by rw [b_eq]; exact noFloor _
  have one : d m%576 = 82 := by unfold d; omega
  have size : 1073741824*d m < 36893488147419103232*b m := by unfold d b; omega
  exact replay inv L five nr nf one (shield m) size (contacts m).1 (contacts m).2 below

end Cell32Form2

section Cell32Form3

open Row314MiddleFourParallel.Cell32Form3 (b d b_eq contacts shield noFloor)

theorem cell32_third {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (below : TriplingAgreementBelowWith (rank L) P (Original54Crossed.B 32 (2866469070 + 3486784401*m))) :
    Q P (Original54Crossed.B 32 (2866469070 + 3486784401*m)) := by
  rw [←b_eq m] at below ⊢
  have five : b m%2304 = 2098 := by unfold b; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    rw [b_eq]
    exact Row314MiddleCrossed2533.not_raised 32 _ (by rw [←b_eq]; exact five)
  have nf : ¬Row314StratifiedPrice.Floor LowDonors (b m) := by rw [b_eq]; exact noFloor _
  have one : d m%576 = 82 := by unfold d; omega
  have size : 1073741824*d m < 36893488147419103232*b m := by unfold d b; omega
  exact replay inv L five nr nf one (shield m) size (contacts m).1 (contacts m).2 below

end Cell32Form3

section Cell15Form2

open Row314MiddleFourParallel.Cell15Form2 (b d b_eq contacts shield noFloor)

theorem cell15 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (below : TriplingAgreementBelowWith (rank L) P (Original54Crossed.B 15 (818507403149 + 892616806656*m))) :
    Q P (Original54Crossed.B 15 (818507403149 + 892616806656*m)) := by
  rw [←b_eq m] at below ⊢
  have five : b m%2304 = 2098 := by unfold b; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    rw [b_eq]
    exact Row314MiddleCrossed2533.not_raised 15 _ (by rw [←b_eq]; exact five)
  have nf : ¬Row314StratifiedPrice.Floor LowDonors (b m) := by rw [b_eq]; exact noFloor _
  have one : d m%576 = 82 := by unfold d; omega
  have size : 1073741824*d m < 36893488147419103232*b m := by unfold d b; omega
  exact replay inv L five nr nf one (shield m) size (contacts m).1 (contacts m).2 below

end Cell15Form2

def Covered (b : ℕ) : Prop :=
  (∃ m, b = Original54Crossed.B 32 (1704207603 + 3486784401*m)) ∨
  (∃ m, b = Original54Crossed.B 32 (2091628092 + 3486784401*m)) ∨
  (∃ m, b = Original54Crossed.B 32 (2866469070 + 3486784401*m)) ∨
  (∃ m, b = Original54Crossed.B 15 (818507403149 + 892616806656*m))

theorem pay_covered {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L b : ℕ} (covered : Covered b) (below : TriplingAgreementBelowWith (rank L) P b) : Q P b := by
  rcases covered with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact cell32_first inv L m below
  · exact cell32_second inv L m below
  · exact cell32_third inv L m below
  · exact cell15 inv L m below

end CollatzConjecture.Row314MiddleFourFloorPrime
