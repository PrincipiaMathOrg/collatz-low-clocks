import Collatz.Community.Ledger.Row314Exact62CouponCore
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.Row314Exact62CouponReplay

open Row314Exact62CouponCore Row314SmallerTransfers
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling

abbrev Form := ℕ × ℕ
def val (p : Form) (k : ℕ) : ℕ := p.1 + p.2 * k

def lowForm (r m : ℕ) : Form := (lower r, 984770902183611232881 * m)
def highForm (r m : ℕ) : Mode → Form
  | .direct => (upper r,2153693963075557766310747 * m)
  | .contracted => ((upper r + 1) / 3 - 1,717897987691852588770249 * m)
  | .expanded => (3 * (upper r + 1) - 1,6461081889226673298932241 * m)

private theorem low_val (r m k : ℕ) : val (lowForm r m) k = lower (r + m * k) := by
  simp [val,lowForm,lower,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

private theorem contracted_val (t : ℕ) :
    (upper t + 1) / 3 - 1 = 435053469062803035817121 + 717897987691852588770249 * t := by
  unfold upper
  omega

private theorem high_val (mode : Mode) (r m k : ℕ) :
    val (highForm r m mode) k = receiver mode (r + m * k) := by
  cases mode
  · simp [val,highForm,receiver,upper,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  · change ((upper r + 1) / 3 - 1) + 717897987691852588770249 * m * k = (upper (r + m*k) + 1) / 3 - 1
    rw [contracted_val,contracted_val]
    simp [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  · simp [val,highForm,receiver,upper,Nat.mul_add,Nat.mul_assoc] <;> omega

def upperDonor (d : Form) : Form := (9 * d.1 - 1,9 * d.2)
private theorem upper_val (d : Form) (positive : 0 < d.1) (k : ℕ) :
    val (upperDonor d) k = 9 * val d k - 1 := by
  simp [val,upperDonor,Nat.mul_add,Nat.mul_assoc]
  omega

def Check (h : ℕ) (d target : Form) : Bool :=
  Row314AffineWordReplay.run h d.1 d.2 == some target

private theorem contact (h : ℕ) (d target : Form) (ok : Check h d target = true) (k : ℕ) :
    Meets (val target k) (val d k) := by
  have check : Row314AffineWordReplay.run h d.1 d.2 = some (target.1,target.2) :=
    beq_iff_eq.mp ok
  exact ⟨0,h,(Row314AffineWordReplay.sound h d.1 d.2 target.1 target.2 check k).symm⟩

def valid (r m : ℕ) (mode : Mode) (d : Form) (h : ℕ) (cross : Bool) : Bool :=
  decide (0 < d.1 ∧ d.1 % 9 = 1 ∧ d.2 % 9 = 0 ∧ d.1 < 2^65 * source r ∧
    d.2 ≤ 2^65 * 1115404073787878720894140416 * m) &&
  (if cross then Check h (upperDonor d) (lowForm r m) && Check h d (highForm r m mode)
   else Check h d (lowForm r m) && Check h (upperDonor d) (highForm r m mode))

theorem grant {r m h : ℕ} {mode : Mode} {d : Form} {cross : Bool}
    (wallet : ∀ k, stock (val d k) = val d k) (ok : valid r m mode d h cross = true) :
    Grant r m mode := by
  intro k
  obtain ⟨nums,phys⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨positive,unit,multiple,base,step⟩ := of_decide_eq_true nums
  refine ⟨val d k,by unfold val; omega,?_,?_,?_⟩
  · simp [val,Nat.add_mod,Nat.mul_mod,unit,multiple]
  · rw [wallet]
    have hk := Nat.mul_le_mul_right k step
    simp [val,source,Nat.mul_add,Nat.mul_assoc] at *
    omega
  · cases cross
    · have both := Bool.and_eq_true_iff.mp phys
      exact Or.inl ⟨low_val r m k ▸ contact h d (lowForm r m) both.1 k,by
        simpa only [high_val,upper_val _ positive] using contact h (upperDonor d) (highForm r m mode) both.2 k⟩
    · have both := Bool.and_eq_true_iff.mp phys
      exact Or.inr ⟨by simpa only [low_val,upper_val _ positive] using contact h (upperDonor d) (lowForm r m) both.1 k,
        by simpa only [high_val] using contact h d (highForm r m mode) both.2 k⟩

theorem priced {d : ℕ} (phase : d % 2304 = 2098) (good : ¬Row314OwnThreeFourFive.Raised d)
    (floor : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors d) : stock d = d :=
  stock_floor phase good floor

end CollatzConjecture.Row314Exact62CouponReplay
