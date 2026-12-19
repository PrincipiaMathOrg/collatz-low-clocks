import Collatz.Community.Ledger.WalletGlobalMarkFailure
import Collatz.Community.Ledger.Row314PaidCrossed

namespace CollatzConjecture.Row314FirstFloorCrossed

open Function
open WalletFirstOriginalFloor (first)
open WalletGlobalMarkFailure (cheap left right)
open WalletLastPivotRank (stock_floor)
open Row314CommonRank (parent Paid)
open Row314PaidCrossed (Crossed PaidCrossed)
open Row314BatchRetainedShield (stock)
open Row314NestedSiblingRule (Base)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix Donors protected_five_iff)
open Row314TwoFamilyIndependentPointed (Keep fee)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314StratifiedPrice (Floor Middle)
open OriginalPaidRayResidual (Merged)

/-- The checked least companion-five Floor has the literal unit fee. -/
theorem donor_unit_fee : fee first = 1 := by
  change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade first = 1
  rw [Row314TwoFamilyPrice.off_six grade (by decide +kernel),
    Row314FlexiblePrice.at_not_one grade (by decide +kernel)]
  exact Row314StratifiedPrice.at_floor grade (by decide +kernel) (by decide +kernel)
    ((protected_five_iff first).mpr (.inl WalletFirstOriginalFloor.present)) WalletFirstOriginalFloor.present

/-- The two donor arms also have a common clock, though their first arrival
clocks at one are different. -/
theorem donor_merged : Merged first :=
  ⟨130,by decide +kernel⟩

/-- The same concrete donor gives both physical transfers at the exact stock
rank. No synchronous merger of the two caller arms is required. -/
theorem transfers_of_strict_stock {h : ℕ} (cash : stock first < stock (parent h))
    (lower : ShortcutReachesOne (parent h)) (upper : ShortcutReachesOne (9*parent h-1)) :
    Paid stock h ∧ Crossed stock h := by
  obtain ⟨i,li⟩ := lower
  obtain ⟨j,rj⟩ := upper
  have positive : 0 < first := by decide +kernel
  have phase : first%9 = 1 := by decide +kernel
  exact ⟨.inr (.inr (.inl ⟨first,positive,phase,cash,⟨i,46,li.trans left.symm⟩,
    ⟨j,130,rj.trans right.symm⟩⟩)),
    ⟨first,positive,phase,cash,⟨i,130,li.trans right.symm⟩,⟨j,46,rj.trans left.symm⟩⟩⟩

/-- The real stock is strictly above the donor on every other unraised kept
companion-five owner. The Floor minimum is the already checked book theorem. -/
theorem donor_stock_lt {h : ℕ} (five : h%8=7) (exception : h%32768≠20871)
    (keep : Keep (parent h)) (different : parent h ≠ first) : stock first < stock (parent h) := by
  classical
  let b := parent h
  have phase : b%2304=2098 := by dsimp [b,parent]; omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised b := by
    unfold Row314OwnThreeFourFive.Raised b parent
    omega
  rw [cheap]
  change first < stock b
  by_cases floor : Floor LowDonors b
  · rw [stock_floor phase ordinary floor]
    exact lt_of_le_of_ne (WalletFirstOriginalFloor.minimum phase floor) (Ne.symm different)
  have live : ThreeRow224Price.Live b := by
    have shape : b=2098+2304*(b/2304) := by omega
    exact shape ▸ Original54CrossedRank.h2live _
  change first < ThreeRow314Price.weight ThreeRow224Closed.scale _ _ b
  rw [ThreeRow314Price.at_open314 live (by omega),Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_not_one grade (by omega)]
  have kept : Row314StratifiedPrice.Keep LowDonors Donors b := keep
  have positive : 0<b := by dsimp [b,parent]; omega
  by_cases middle : Middle b
  · have rate : Row314StratifiedPrice.price LowDonors Donors grade b=Row314StratifiedPrice.middleCharge := by
      simp [Row314StratifiedPrice.price,phase,ordinary,kept,floor,middle]
    rw [rate]
    exact (by decide +kernel : first< Row314StratifiedPrice.middleCharge).trans_le
      (Nat.le_mul_of_pos_right _ positive)
  · have rate : Row314StratifiedPrice.price LowDonors Donors grade b=Row314StratifiedPrice.gradeCharge := by
      simp [Row314StratifiedPrice.price,phase,ordinary,kept,floor,middle]
    rw [rate]
    exact (by decide +kernel : first< Row314StratifiedPrice.gradeCharge).trans_le
      (Nat.le_mul_of_pos_right _ positive)

theorem paid_and_crossed_of_kept_five {h : ℕ} (five : h%8=7) (exception : h%32768≠20871)
    (keep : Keep (parent h)) (lower : ShortcutReachesOne (parent h))
    (upper : ShortcutReachesOne (9*parent h-1)) :
    Paid stock h ∧ (parent h≠first → Crossed stock h) := by
  refine ⟨WalletGlobalMarkFailure.pay five exception keep lower upper,?_⟩
  intro different
  exact (transfers_of_strict_stock (donor_stock_lt five exception keep different) lower upper).2

/-- The excluded-price field of the actual residual predicate rejects either
payment branch. This is uniform in its additional exclusion predicate. -/
theorem not_residual_of_both_arms {h : ℕ} {extra : ℕ → Prop} (five : h%8=7)
    (lower : ShortcutReachesOne (parent h)) (upper : ShortcutReachesOne (9*parent h-1)) :
    ¬Base extra h := by
  intro residual
  have keep : Keep (parent h) := by
    rcases residual.1 with ⟨even,_⟩ | ⟨_,keep⟩
    · omega
    · exact keep
  exact residual.2.2.2.1 (paid_and_crossed_of_kept_five five residual.2.1 keep lower upper).1

theorem not_residual_of_reaches_one {h : ℕ} {extra : ℕ → Prop} (five : h%8=7)
    (lower : ReachesOne (parent h)) (upper : ReachesOne (9*parent h-1)) : ¬Base extra h :=
  not_residual_of_both_arms five ((reachesOne_iff_shortcut _).mp lower) ((reachesOne_iff_shortcut _).mp upper)

/-- The owner of the proposed terminal at 661368466 is kept, but it is
already paid at the original price by a crossed unequal-clock comparison. -/
theorem candidate_crossed : Crossed stock 1291735 := by
  have floor : Floor LowDonors (parent 1291735) := by
    apply Or.inl
    apply Or.inr
    apply Or.inl
    let rs := Row314JointInterior.b41472_12772
    exact ⟨rs,.b41472_12772Path,rs[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),by decide +kernel⟩
  exact (paid_and_crossed_of_kept_five (h := 1291735) (by decide +kernel) (by decide +kernel)
      ((protected_five_iff _).mpr (.inl floor)) ⟨119,by decide +kernel⟩ ⟨154,by decide +kernel⟩).2
    (by decide +kernel)

theorem candidate_not_residual (extra : ℕ → Prop) : ¬Base extra 1291735 :=
  not_residual_of_both_arms (h := 1291735) (by decide +kernel) ⟨119,by decide +kernel⟩ ⟨154,by decide +kernel⟩

#print axioms donor_unit_fee
#print axioms donor_merged
#print axioms transfers_of_strict_stock
#print axioms donor_stock_lt
#print axioms paid_and_crossed_of_kept_five
#print axioms not_residual_of_both_arms
#print axioms not_residual_of_reaches_one
#print axioms candidate_crossed
#print axioms candidate_not_residual

end CollatzConjecture.Row314FirstFloorCrossed
