import Collatz.Community.Ledger.Row314JacobiTwoPort
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.Row314M331JacobiPorts
open Row314SmallerTransfers (Meets)
open Row314CommonRank (parent)
open Row314JacobiTwoPort (Coupon paid_of_four_choices)
open Row314AffineWordReplay (run sound)

def height (s : ℕ) := 80509935 + 127401984 * s
def lower (s : ℕ) := 734475185 + 3^19 * s
def upper (s : ℕ) := 178477469468 + 3^24 * s

theorem owner (s : ℕ) : parent (height s) = 23186861362 + 36691771392 * s := by
  unfold parent height
  ring

theorem lower_path (s : ℕ) : Meets (parent (height s)) (lower s) := by
  refine ⟨24, 0, ?_⟩
  rw [owner]
  exact sound 24 23186861362 36691771392 734475185 (3^19) (by decide) s

theorem upper_path (s : ℕ) : Meets (9 * parent (height s) - 1) (upper s) := by
  refine ⟨24, 0, ?_⟩
  rw [owner]
  have affine : 9 * (23186861362 + 36691771392 * s) - 1 =
      208681752257 + 330225942528 * s := by omega
  rw [affine]
  exact sound 24 208681752257 330225942528 178477469468 (3^24) (by decide) s

theorem funded {W : ℕ → ℕ} {s : ℕ}
    (table : ∀ a b : Bool, Coupon W (height s) (lower s) (upper s) (a = true) (b = true)) :
    Row314CommonRank.Paid W (height s) ∨ Row314PaidCrossed.Crossed W (height s) :=
  paid_of_four_choices (lower_path s) (upper_path s) table

#print axioms lower_path
#print axioms upper_path
#print axioms funded
end CollatzConjecture.Row314M331JacobiPorts
