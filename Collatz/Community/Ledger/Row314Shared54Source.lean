import Collatz.Community.Ledger.Row314DirectAffineCoupons
import Collatz.Community.Ledger.Row314Source4575Paid
import Collatz.Community.Ledger.TwoHelperCatalogCarry

namespace CollatzConjecture.Row314Shared54Coupons

open Row314DirectAffineCoupons
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling

abbrev source : Form := (603882650731179169105714, 2178523581616950626746368)
abbrev Span (r m : ℕ) : Prop := ∀ k : ℕ, Bought (val source (r + m*k))

theorem priced {d : ℕ} (phase : d % 2304 = 2098) (good : ¬Row314OwnThreeFourFive.Raised d)
    (floor : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors d) : stock d = d :=
  stock_floor phase good floor

theorem carry_price {d : ℕ} (phase : d % 576 = 82) (s : Row314TwoFamilyIndependentFootprints.Shield d) :
    stock d = 2^30*d :=
  TwoHelperCatalogCarry.at_one
    (R:=Row314TwoFamilyIndependentFootprints.CheapSix) (A:=Row314LocalizedFootprints.LowDonors)
    (X:=Row314TwoFamilyIndependentFootprints.Donors) Row314OwnOneFullGradeTable.grade
    ThreeRow224Closed.scale d phase s

theorem coupon {r m h fee : ℕ} {d : Form} {cross : Bool} (wallet : ∀ k, stock (val d k) = fee * val d k)
    (ok : valid (cut source r m) d 65 h fee cross = true) : Span r m := by
  intro k
  rw [← val_cut]
  exact grant (fun n => (wallet n).le) ok k

theorem trits {r m : ℕ} (h0 : Span r (3*m)) (h1 : Span (r+m) (3*m)) (h2 : Span (r+2*m) (3*m)) :
    Span r m := by
  intro k
  have repr (j : ℕ) (h : k % 3 = j) : r+m*k = (r+m*j)+3*m*(k/3) := by
    calc
      r+m*k = r+m*(k%3+3*(k/3)) := congrArg (fun x => r+m*x) (Nat.mod_add_div k 3).symm
      _ = (r+m*j)+3*m*(k/3) := by rw [h]; ring
  have opts : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
  rcases opts with ht | ht | ht
  · simpa only [repr 0 ht,Nat.mul_zero,Nat.add_zero] using h0 (k/3)
  · simpa only [repr 1 ht,Nat.mul_one] using h1 (k/3)
  · rw [repr 2 ht, Nat.mul_comm m 2]
    exact h2 (k/3)

end CollatzConjecture.Row314Shared54Coupons
