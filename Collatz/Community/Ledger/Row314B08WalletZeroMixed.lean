import Collatz.Community.Ledger.Row314B08GateFourGraphOriginal
import Collatz.Community.Ledger.Row314B08GateFourInterior
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314VolunteerAffineByteReplay

namespace CollatzConjecture.Row314B08WalletZeroMixed

open Axis36OddGate (Agree B N)
open Axis36ReturnPrice (buyer Matching)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old L)
open Row314CostedPointed (K)
open Row314B08GateFourInterior (buyer_price helpers35 live35)
open Row314VolunteerAffineByteReplay (replay replay_sound)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def row (n : ℕ) := 64730820 + 67108864*n
def index (n : ℕ) := 124564002 + 129140163*n
def donor (n : ℕ) := 454445362 + 603979776*index n

theorem donor_eq (n : ℕ) : donor n = N (row n) - 1 := by
  unfold donor index N row
  omega

theorem donor_price (n : ℕ) : old (donor n) = K * donor n := by
  classical
  have outside : donor n % 576 ≠ 82 := by unfold donor index; omega
  have keep : ¬ Discounted (donor n) := fun hit => outside hit.1.1
  have retained : old (donor n) = K * Row314BatchRetainedShield.stock (donor n) :=
    Row314CostlyTerminalLift.at_retained keep
  exact retained.trans (congrArg (fun c => K*c) (Row314Shared54Coupons.wallet0 (index n)))

theorem earlier (n : ℕ) : old (donor n) < old (buyer (row n)) := by
  have small : donor n < buyer (row n) := by unfold donor index buyer B row; omega
  have scale : K ≤ L := Nat.le_mul_of_pos_right K (by decide : 0 < (2:ℕ)^30)
  rw [donor_price, show old (buyer (row n)) = L * buyer (row n) from
    buyer_price _ (live35 _) (Row314B08GateFourGraph.unmarked _)]
  exact (Nat.mul_le_mul_right _ scale).trans_lt
    (Nat.mul_lt_mul_of_pos_left small Row314CriticalOriginal.lp)

theorem words4 :
    replay 4 75234138480068915 77998046721343488 = some (42319202895038765,43873901280755712) ∧
    replay 4 75234138480068914 77998046721343488 = some (42319202895038765,43873901280755712) := by
  decide +kernel

theorem words17 :
    replay 17 677107246320620237 701982420492091392 = some (33893590111614911,35138753210820096) ∧
    replay 17 677107246320620225 701982420492091392 = some (33893590111614911,35138753210820096) := by
  decide +kernel

private theorem same_clock {h a s b t u w : ℕ}
    (lhs : replay h a s = some (u,w)) (rhs : replay h b t = some (u,w)) (n : ℕ) :
    ShortcutMeets (a+s*n) (b+t*n) :=
  ⟨h,h,(replay_sound h a s u w lhs n).trans (replay_sound h b t u w rhs n).symm⟩

theorem matching (n : ℕ) : Matching (row n) (donor n) := by
  left
  constructor
  · rw [show N (row n) = 75234138480068915 + 77998046721343488*n by unfold N row; omega,
        show donor n = 75234138480068914 + 77998046721343488*n by unfold donor index; omega]
    exact same_clock words4.1 words4.2 n
  · rw [show 9*N (row n)+2 = 677107246320620237 + 701982420492091392*n by unfold N row; omega,
        show 9*donor n-1 = 677107246320620225 + 701982420492091392*n by unfold donor index; omega]
    exact same_clock words17.1 words17.2 n

theorem original (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ z, P z ↔ P (shortcutStep z)) (below : Below old P (buyer (row n))) :
    Agree P (buyer (row n)) := by
  apply ((matching n).transport inv (helpers35 Row314B08GateFourGraph.unmarked _ below)).mpr
  exact below (donor n) (by unfold donor index; omega) (by unfold donor index; omega) (earlier n)

#print axioms donor_eq
#print axioms donor_price
#print axioms earlier
#print axioms words4
#print axioms words17
#print axioms matching
#print axioms original
end CollatzConjecture.Row314B08WalletZeroMixed
