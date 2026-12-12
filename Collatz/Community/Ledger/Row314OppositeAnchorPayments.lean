import Collatz.Community.Ledger.Row314PublicPairedContacts
import Collatz.Community.Ledger.Row314CentreZeroConcrete
import Collatz.Community.Ledger.Row314IndependentUnitFloor
import Collatz.Community.Ledger.Row314MiddleRaise

namespace CollatzConjecture.Row314OppositeAnchorPayments

open Row314CommonRank (parent Paid Below)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314CompFiveTwinAutomaton (comp5_paid comp5_live)
open Row314OwnOneTwinVariableClock (own1_live)
open private paired_joins from Collatz.Community.Ledger.Row314PublicPairedContacts

set_option maxRecDepth 20000
set_option exponentiation.threshold 2048

def ownOneSource (v : ℕ) := 19001764+2^100*v
def ownOneReceiver (v : ℕ) := 19001764+2^90*3^5*v
def compFiveSource (v : ℕ) := 82779146911+2^155*v
def compFiveReceiver (v : ℕ) := 82779146911+2^129*3^13*v

theorem ownOne_contacts (v : ℕ) :
    shortcutStep^[105] (parent (ownOneSource v)) =
      shortcutStep^[95] (parent (ownOneReceiver v)) ∧
    shortcutStep^[105] (9*parent (ownOneSource v)-1) =
      shortcutStep^[95] (9*parent (ownOneReceiver v)-1) := by
  let a : TriplingLowerAffineForm := ⟨5472508114,9*2^105⟩
  let b : TriplingLowerAffineForm := ⟨5472508114,9*2^95*3^5⟩
  have ae : parent (ownOneSource v) = a.value v := by
    simp only [parent, ownOneSource, a, TriplingLowerAffineForm.value]; omega
  have be : parent (ownOneReceiver v) = b.value v := by
    simp only [parent, ownOneReceiver, b, TriplingLowerAffineForm.value]; omega
  rw [ae,be]
  exact paired_joins (a := a) (b := b) (i := 105) (j := 95)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v

theorem compFive_contacts (v : ℕ) :
    shortcutStep^[160] (parent (compFiveSource v)) =
      shortcutStep^[134] (parent (compFiveReceiver v)) ∧
    shortcutStep^[160] (9*parent (compFiveSource v)-1) =
      shortcutStep^[134] (9*parent (compFiveReceiver v)-1) := by
  let a : TriplingLowerAffineForm := ⟨23840394310450,9*2^160⟩
  let b : TriplingLowerAffineForm := ⟨23840394310450,9*2^134*3^13⟩
  have ae : parent (compFiveSource v) = a.value v := by
    simp only [parent, compFiveSource, a, TriplingLowerAffineForm.value]; omega
  have be : parent (compFiveReceiver v) = b.value v := by
    simp only [parent, compFiveReceiver, b, TriplingLowerAffineForm.value]; omega
  rw [ae,be]
  exact paired_joins (a := a) (b := b) (i := 160) (j := 134)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v

theorem ownOne_receiver_weight (E : ℕ → Prop) (L v : ℕ) :
    Row314MiddleRaise.weight E L (parent (ownOneReceiver v)) =
      2^30*parent (ownOneReceiver v) := by
  let b := parent (ownOneReceiver v)
  have address : b = 169400530+143327232*(37+2^79*v) := by
    simp only [b,parent,ownOneReceiver]
    omega
  have shield : Shield b := by
    rw [address]
    exact Row314CarrySixShield.direct (.ray0 _)
  have own : b%576=82 := by simp only [b,parent,ownOneReceiver]; omega
  have bLive : Live b := own1_live (by unfold ownOneReceiver; omega)
  change ThreeRow314Price.weight L (Row314MiddleRaise.price E) _ b = 2^30*b
  rw [ThreeRow314Price.at_open314 bLive (by omega),
    Row314MiddleRaise.non_five (by omega), Row314MiddleRaise.old,
    Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_low grade own shield] <;> rfl

theorem compFive_receiver_weight (E : ℕ → Prop) (L v : ℕ) :
    Row314MiddleRaise.weight E L (parent (compFiveReceiver v)) = parent (compFiveReceiver v) := by
  let n := 1622+2^124*v
  have address : parent (compFiveReceiver v) = Row314IndependentUnitFloor.receiver n := by
    simp only [n,compFiveReceiver,Row314IndependentUnitFloor.receiver,
      Row314IndependentUnitFloor.receiverIndex,Row314IndependentUnitFloor.s,parent]
    omega
  rw [address,Row314MiddleRaise.weight_eq
    (fun promoted => promoted.2.2.2.1 (Row314IndependentUnitFloor.floor n))]
  exact Row314IndependentUnitFloor.receiver_weight L n

theorem ownOne_positive_paid (E : ℕ → Prop) (L : ℕ) {v : ℕ} (pos : 0 < v) :
    Paid (Row314MiddleRaise.weight E L) (ownOneSource v) := by
  have order : Row314MiddleRaise.weight E L (parent (ownOneReceiver v)) <
      Row314MiddleRaise.weight E L (parent (ownOneSource v)) := by
    rw [ownOne_receiver_weight]
    have small : parent (ownOneReceiver v) < parent (ownOneSource v) := by
      simp only [parent,ownOneReceiver,ownOneSource]; omega
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left small (by decide))
    exact Nat.le_trans ((Row314CentreZeroConcrete.stock_compatible L).caller _
      (by unfold ownOneSource; omega)) (Row314MiddleRaise.weight_le E L _)
  exact comp5_paid order ⟨105,95,(ownOne_contacts v).1⟩ ⟨105,95,(ownOne_contacts v).2⟩

theorem compFive_positive_paid (E : ℕ → Prop) (L : ℕ) {v : ℕ} (pos : 0 < v) :
    Paid (Row314MiddleRaise.weight E L) (compFiveSource v) := by
  have order : Row314MiddleRaise.weight E L (parent (compFiveReceiver v)) <
      Row314MiddleRaise.weight E L (parent (compFiveSource v)) := by
    rw [compFive_receiver_weight]
    have small : parent (compFiveReceiver v) < parent (compFiveSource v) := by
      simp only [parent,compFiveReceiver,compFiveSource]; omega
    apply Nat.lt_of_lt_of_le small
    change parent (compFiveSource v) ≤ ThreeRow314Price.weight L (Row314MiddleRaise.price E)
      _ (parent (compFiveSource v))
    rw [ThreeRow314Price.at_open314 (comp5_live (by unfold compFiveSource; omega))
      (by unfold parent; omega)]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right _
      (Row314MiddleRaise.positive E (parent (compFiveSource v)))
  exact comp5_paid order ⟨160,134,(compFive_contacts v).1⟩ ⟨160,134,(compFive_contacts v).2⟩

private theorem center_q {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {j b : ℕ} (lo : shortcutStep^[j] b = 1)
    (hi : shortcutStep^[j] (9*b-1) = 2) : Q P b := by
  have labels (i n : ℕ) : P n ↔ P (shortcutStep^[i] n) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)
  have a := labels j b
  have c := labels j (9*b-1)
  rw [lo] at a
  rw [hi] at c
  have cycle : P 1 ↔ P 2 := by
    rw [← (show shortcutStep 1 = 2 by decide +kernel)]
    exact inv 1
  exact a.trans (cycle.trans c.symm)

/-- The entire height-one cylinder discharges the callback on the actual promoted tariff. -/
theorem ownOne_q {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (E : ℕ → Prop) (L v : ℕ) (below : Below (Row314MiddleRaise.weight E L) P (parent (ownOneSource v))) :
    Q P (parent (ownOneSource v)) := by
  cases v with
  | zero => exact center_q inv (j := 95) (by decide +kernel) (by decide +kernel)
  | succ v => exact Row314CommonRank.pay inv (ownOne_positive_paid E L (Nat.succ_pos v)) below

/-- The entire companion-five cylinder discharges the callback on the actual promoted tariff. -/
theorem compFive_q {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (E : ℕ → Prop) (L v : ℕ) (below : Below (Row314MiddleRaise.weight E L) P (parent (compFiveSource v))) :
    Q P (parent (compFiveSource v)) := by
  cases v with
  | zero => exact center_q inv (j := 134) (by decide +kernel) (by decide +kernel)
  | succ v => exact Row314CommonRank.pay inv (compFive_positive_paid E L (Nat.succ_pos v)) below

#print axioms ownOne_q
#print axioms compFive_q
end CollatzConjecture.Row314OppositeAnchorPayments
