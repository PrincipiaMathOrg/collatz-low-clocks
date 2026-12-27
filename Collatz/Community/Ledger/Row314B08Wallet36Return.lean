import Collatz.Community.Ledger.Row314B08FiveHeads
import Collatz.Community.Ledger.Row314B08GateFourGraphOriginal
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314VolunteerAffineByteReplay

namespace CollatzConjecture.Row314B08Wallet36Return

open Axis36OddGate (Agree B)
open Axis36ReturnPrice (buyer)
open Row314B08FiveHeads (lower upper val raw_lower raw_upper)
open Row314B08GateFourInterior (buyer_price live35)
open Row314CriticalOriginal (old L)
open Row314CommonRank (Below)
open Row314CostedPointed (K)
open Row314VolunteerAffineByteReplay (replay replay_sound)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def row (n : ℕ) : ℕ := 2947270973615091505965053 + 19342813113834066795298816 * n
def index (n : ℕ) : ℕ := 3589025625139888250683392 + 23554621393597287150649344 * n
def donor (n : ℕ) : ℕ := 363824434 + 603979776 * index n

/-- The donor has the original registered fee-one stock throughout the row. -/
theorem funded (n : ℕ) : Row314BatchRetainedShield.stock (donor n) = donor n :=
  Row314Shared54Coupons.wallet36 (index n)

/-- Strict earlier price on the original B08 buyer, including the least natural lift. -/
theorem earlier (n : ℕ) : old (donor n) < old (buyer (row n)) := by
  classical
  have bound : old (donor n) ≤ K * donor n := by
    by_cases hit : Discounted (donor n)
    · rw [show old (donor n) = donor n from Row314CostlyTerminalLift.at_discount hit]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    · rw [show old (donor n) = K * Row314BatchRetainedShield.stock (donor n) from
        Row314CostlyTerminalLift.at_retained hit, funded n]
  have room : donor n < 2^30 * buyer (row n) := by
    unfold donor index buyer B row
    omega
  calc
    old (donor n) ≤ K * donor n := bound
    _ < K * (2^30 * buyer (row n)) := Nat.mul_lt_mul_of_pos_left room (Nat.succ_pos _)
    _ = L * buyer (row n) := (Nat.mul_assoc K (2^30) (buyer (row n))).symm
    _ = old (buyer (row n)) :=
      (buyer_price _ (live35 _) (Row314B08GateFourGraph.unmarked _)).symm

private theorem lowerWord :
    replay 64 832396374962015874936110327396300168 5462981741978763773743437712768106496 = some (38233303624140974997261785363, 250923533447324006707450871808) ∧
    replay 57 2167698893130249674312787310904626 14226514953069697327456869043666944 = some (38233303624140974997261785363, 250923533447324006707450871808) := by
  decide +kernel

private theorem upperWord :
    replay 84 30829495368963550923559641755418529 202332657110324584212719915287707648 = some (58132396062804519348678018020, 381520424476945831628649898809) ∧
    replay 77 19509290038172247068815085798141633 128038634577627275947111821393002496 = some (58132396062804519348678018020, 381520424476945831628649898809) := by
  decide +kernel

private theorem pair {h k a da b db c dc : ℕ}
    (left : replay h a da = some (c,dc)) (right : replay k b db = some (c,dc))
    (n : ℕ) : ShortcutMeets (a+da*n) (b+db*n) :=
  ⟨h,k,(replay_sound _ _ _ _ _ left n).trans (replay_sound _ _ _ _ _ right n).symm⟩

private theorem lowHead (n : ℕ) :
    ShortcutMeets (val (lower .physical) (row n)) (donor n) := by
  rw [show val (lower .physical) (row n) = 832396374962015874936110327396300168 + 5462981741978763773743437712768106496 * n by
        simp only [val, lower, row] <;> omega,
      show donor n = 2167698893130249674312787310904626 + 14226514953069697327456869043666944 * n by unfold donor index; omega]
  exact pair lowerWord.1 lowerWord.2 n

private theorem highHead (n : ℕ) :
    ShortcutMeets (val (upper .second) (row n)) (9 * donor n - 1) := by
  rw [show val (upper .second) (row n) = 30829495368963550923559641755418529 + 202332657110324584212719915287707648 * n by
        simp only [val, upper, row] <;> omega,
      show 9 * donor n - 1 = 19509290038172247068815085798141633 + 128038634577627275947111821393002496 * n by unfold donor index; omega]
  exact pair upperWord.1 upperWord.2 n

/-- A single actual wallet purchases the original comparison on every native lift. -/
theorem original (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Below old P (buyer (row n))) : Agree P (buyer (row n)) := by
  have rawL : ShortcutMeets (buyer (row n)) (val (lower .physical) (row n)) :=
    ⟨35,0,raw_lower (row n)⟩
  have rawU : ShortcutMeets (9 * buyer (row n) - 1) (val (upper .second) (row n)) :=
    ⟨35,0,raw_upper (row n)⟩
  have paid : P (donor n) ↔ P (9 * donor n - 1) :=
    below (donor n) (by unfold donor index; omega) (by unfold donor index; omega) (earlier n)
  exact (rawL.label inv).trans (((lowHead n).label inv).trans
    (paid.trans (((highHead n).label inv).symm.trans (rawU.label inv).symm)))

#print axioms funded
#print axioms earlier
#print axioms original

end CollatzConjecture.Row314B08Wallet36Return
