import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

namespace CollatzConjecture.Row314LocalPayment

open TriplingNineStackedThree
open ThreeLowPairRank (Q)
open ThreeCompanionSevenRank (Cheap7)
open ThreeRow224Price (Live W)
open Row314CommonRank (Below Guard parent)
open private retained factor_bound factor_old from Collatz.Community.Ledger.ThreeLowPairRank
open private cap cap_bound off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private inherits bound live_bottom from Collatz.Community.Ledger.ThreeRow224Price
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 4096

/-- If an eligible comparison actually fails with every cheaper comparison supplied,
it has to occur on one of the two rows still open before the row-224 theorem. -/
theorem live_step {price : ℕ → ℕ} {ceiling : ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (pos : 0<ceiling) (h : ∀ n, price n ≤ ceiling)
    {n : ℕ} (pn : 0<n) (an : n%9=1) (below : Below (W price ceiling) P n)
    (fails : ¬Q P n) : Live n := by
  by_contra live
  apply fails
  by_cases bottom : Bottom n
  · have prior := inherits pos h live below
    by_cases row : n%144=91
    · obtain ⟨i,rfl⟩ : ∃ i, n=91+144*i := ⟨n/144,by omega⟩
      exact ThreeRow303Closed.row303 inv i prior
    exact retained inv bottom (fun original => live ⟨original, bottom.elim Or.inl
      (fun rest => rest.elim (fun r => (row r).elim) Or.inr)⟩) prior
  let s := ThreeLowPairRank.step ThreeRow303Closed.budget
  have spos : 0<s := by decide +kernel
  apply nonbottom_step_W inv (W := W price ceiling) (M := ceiling*((s*s)*cap))
    (Nat.mul_pos pos (Nat.mul_pos (Nat.mul_pos spos spos) (by decide +kernel))) ?_ ?_ pn an bottom below
  · intro c _ _
    have old : ThreeRow303Closed.weight c ≤ ((s*s)*cap)*rank c :=
      (Nat.mul_le_mul (factor_bound _ c) (cap_bound c)).trans_eq (Nat.mul_assoc ..).symm
    exact (bound price ceiling h c).trans ((Nat.mul_le_mul_left ceiling old).trans_eq (Nat.mul_assoc ..).symm)
  · intro b _ _ off
    have old : ¬Live b := fun yes => off (live_bottom yes)
    have nc : ¬Cheap7 b := by
      rintro (⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩)
      · exact off (Or.inl r)
      · exact off (Or.inr (Or.inl r))
      · exact off (Or.inr (Or.inr r))
    simp only [W, ite_eq_right old, ThreeRow303Closed.weight, ThreeLowPairRank.W,
      factor_old _ b (Or.inl nc), off_price b off, s, Nat.mul_assoc]

open ThreeRow314Price (coefficient below_preserved)
open ThreeRow224Closed (scale)

theorem guarded_step {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {price : ℕ → ℕ} {multiplier n : ℕ}
    (positive : 0 < multiplier) (bound : ∀ c, price c ≤ multiplier)
    (pn : 0<n) (an : n%9=1) (below : Below (ThreeRow314Price.weight scale price multiplier) P n)
    (fails : ¬Q P n) : ∃ h, n=parent h ∧ Guard h := by
  have lpos : 0 < scale := by decide +kernel
  have price_cap (c : ℕ) : coefficient scale price multiplier c ≤ multiplier * scale^4 := by
    unfold coefficient
    split
    · exact (bound c).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos lpos))
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lpos (Row224FourHeights.grade_le c))
  have live := live_step inv (Nat.mul_pos positive (Nat.pow_pos lpos)) price_cap pn an below fails
  rcases live.1 with ⟨k,rfl,_⟩|⟨i,rfl,_⟩|⟨h,rfl,need⟩
  · exact (fails (ThreeRow224Closed.row224 inv k
      (below_preserved positive bound (by rintro ⟨_,bad⟩; omega) below))).elim
  · rcases live.2 with row | row <;> omega
  exact ⟨h,rfl,need⟩

open Row314OwnTwoLift (OwnOne subsetWeight subsetFee)
open Row314CostlyTerminalLift (admissible Callback)
open Row314CostedPointed (oldWeight Residual Discounted K)
open private oldPaid five from Collatz.Community.Ledger.Row314CostedPointed
open private ownOne_admissible from Collatz.Community.Ledger.Row314OwnTwoLift

/-- Local form of the pointed lifting theorem, with the caller fixed.
The conclusion concerns this same n, without a fresh minimization. -/
theorem callback_step {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {s n : ℕ} {fee : ℕ → ℕ} {F Keep Extra : ℕ → Prop}
    (tariff : Row314TariffBottom.Protected s fee) (positive : ∀ b, 0 < fee b)
    (pay : Row314TariffBottom.Purchases (oldWeight s fee) F Keep Extra P)
    (pn : 0<n) (an : n%9=1)
    (below : Below (Row314CostedPointed.weight s fee F Keep Extra) P n) (fails : ¬Q P n) :
    ∃ h, n=parent h ∧ Guard h ∧ Callback (Residual s fee F Keep Extra) (Discounted s fee F Keep Extra) h := by
  classical
  let cheap := Discounted s fee F Keep Extra
  let C := Row314TariffBottom.ceiling s
  have kp : 0<K := Nat.succ_pos _
  have cp : 0<C := (positive 0).trans_le (tariff.bounded 0)
  have bound' (b : ℕ) : subsetFee cheap fee K b ≤ K*C := by
    unfold subsetFee
    split
    · exact Nat.mul_pos kp cp
    · exact Nat.mul_le_mul_left _ (tariff.bounded b)
  obtain ⟨h,rfl,guard⟩ := guarded_step inv (Nat.mul_pos kp cp) bound' pn an below fails
  refine ⟨h,rfl,guard,?_⟩
  by_cases hit : cheap (parent h)
  · exact Or.inr hit
  have oldBelow : Below (oldWeight s fee) P (parent h) :=
    Row314OwnTwoLift.subset_old_below admissible kp (fun g _ => positive (parent g)) hit below
  by_cases res : Residual s fee F Keep Extra h
  · rcases Row314CostedPointed.classify guard res with one | comp
    · exact Or.inl ⟨res,one⟩
    exfalso
    apply fails
    apply five inv comp
    intro c terminalHit one size
    by_cases smaller : oldWeight s fee c < oldWeight s fee (parent h)
    · obtain ⟨k,eq,_⟩ := ownOne_admissible c one
      exact oldBelow c (by rw [eq]; unfold parent; omega)
        (by rw [eq]; unfold parent; omega) smaller
    exact Row314OwnTwoLift.subset_buy admissible (Nat.lt_succ_self Row314CostedPointed.cap)
      guard hit (positive (parent h)) below c ⟨one,h,guard,res,comp,terminalHit,Nat.le_of_not_gt smaller⟩ size
  exact (fails (oldPaid inv tariff pay guard res oldBelow)).elim

#print axioms live_step
#print axioms guarded_step
#print axioms callback_step
end CollatzConjecture.Row314LocalPayment
