import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
import Collatz.Community.Ledger.Row314MiddleQuarterCriterion
/-!
# No floor purchase on the second straight helper

All 25-bit matches to the physical helper c₁ of n-3ca310853b
miss the complete gate and interior catalogs. Use the original
LowDonors inclusion for the paired, direct and virtual entries.
Neither the legacy 127 class nor its 1007 image is affordable.
-/

namespace CollatzConjecture.Row314LiveFees
open ThreeHeightSixGateCertificates

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def Sep (f : Form) : Bool :=
  let d := Nat.gcd 33554432 f.slope
  !(2337074%d == f.constant%d)

theorem sep {c : ℕ} {f : Form} (w : c%33554432=2337074)
    (h : Sep f = true) (paid : c%f.slope=f.constant%f.slope) : False := by
  have a : c ≡ 2337074 [MOD 33554432] := by exact w
  have b : c ≡ f.constant [MOD f.slope] := paid
  have t := ((a.of_dvd (Nat.gcd_dvd_left 33554432 f.slope)).symm.trans
    (b.of_dvd (Nat.gcd_dvd_right 33554432 f.slope)))
  simp only [Sep,Bool.not_eq_true',beq_eq_false_iff_ne] at h
  exact h t

private theorem all_known {gs : List Gate} (h : Row314JointCheap.Known gs) :
    gs.all (fun g => Sep g.form) = true := by
  cases h <;> decide +kernel

private theorem all_inside {rs : List Row314FootInterior.Receipt}
    (h : Row314JointInterior.PathData rs) :
    rs.all (fun r => Sep r.gate.form) = true := by
  cases h <;> decide +kernel

theorem outside {c : ℕ} (w : c%33554432=2337074) :
    ¬ (Row314JointCheap.ExtraCheap c ∨ Row314JointInterior.Donors c) := by
  rintro (⟨_,a,g,m,u⟩|⟨_,a,r,m,u⟩)
  · exact sep w (List.all_eq_true.mp (all_known a) g m) u
  · exact sep w (List.all_eq_true.mp (all_inside a) r m) u

theorem phase {c C : ℕ} (val : 3^32*c + 67161497438770012622 = 2^62*C) :
    c%33554432=2337074 := by
  have h : 3^32*c + 67161497438770012622 ≡ 0 [MOD 33554432] := by
    rw [val]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (by decide) C)
  have t : 3^32*c ≡ 3^32*2337074 [MOD 33554432] :=
    Nat.ModEq.add_right_cancel' 67161497438770012622 (h.trans (by decide))
  have inv : 8651137 * 3^32 ≡ 1 [MOD 33554432] := by decide
  have m := t.mul_left 8651137
  rw [← mul_assoc,← mul_assoc] at m
  have a := ((inv.mul_right c).symm.trans m).trans (inv.mul_right 2337074)
  rw [one_mul,one_mul] at a
  exact a

theorem five {c : ℕ} (w : c%33554432=2337074) (row : c%288=82) :
    c%2304=2098 ∧ c%576=370 ∧ c%4608=4402 := by omega

theorem legacy {c t : ℕ} (w : c%33554432=2337074) :
    c ≠ 82+288*(127+288*t) ∧ c ≠ 82+288*(1007+1728*t) := by omega

#print axioms outside
#print axioms phase
end CollatzConjecture.Row314LiveFees

namespace CollatzConjecture.Row314LiveFees
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)
open Row314TwoFamilyIndependentPointed (fee)
open Row314CostedPointed (K)
open Row314CrossedFloorBatchCriterion (weight)
open private five_live from Collatz.Community.Ledger.Row314MiddleQuarterCriterion

set_option exponentiation.threshold 8192

/-- All inputs with these 25 low bits miss both complete catalogs, including
the old sites used by direct and virtually reindexed purchases. -/
theorem no_floor {c : ℕ} (w : c%33554432=2337074) : ¬ Floor LowDonors c := by
  rintro (h | ⟨t,eq,_⟩ | ⟨t,eq,_⟩)
  · exact outside w (Row314LocalizedFootprints.lowDonors_subset h)
  · exact (legacy (t:=t) w).1 eq
  · exact (legacy (t:=t) w).2 eq

theorem high_fee {c : ℕ} (w : c%33554432=2337074) (row : c%288=82) :
    2^65 ≤ fee c := by
  have ⟨hit,a,b⟩ := five w row
  have clear : ¬Row314OwnThreeFourFive.Raised c := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have miss := no_floor w
  delta Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six _ (by omega),
    Row314FlexiblePrice.at_not_one _ (by omega)]
  simp only [Row314StratifiedPrice.price,hit,clear,not_false_eq_true,
    and_self,ite_true,miss,ite_false]
  split
  · decide
  split <;> decide

/-- This is the weight used before any prepaid or residual rank changes. -/
theorem literal {c : ℕ} (w : c%33554432=2337074) (row : c%288=82) :
    K*(2^65*c) ≤ weight c := by
  classical
  have ⟨hit,a,_⟩ := five w row
  have no : ¬Row314OwnTwoLift.OwnOne c := fun h => by have := h.1; omega
  delta Row314CrossedFloorBatchCriterion.weight
  delta Row314CostedPointed.weight
  rw [Row314CostlyTerminalLift.at_retained
    (fun h => no h.1),ThreeRow314Price.at_open314 (five_live hit) row]
  exact Nat.mul_le_mul_left K (Nat.mul_le_mul_right _ (high_fee w row))


set_option maxHeartbeats 4000000 in
theorem c1_excluded {C c B : ℕ} (big : 128 ≤ C) (row : c%288=82)
    (val : 3^32*c+67161497438770012622=2^62*C)
    (buyer : 3^18*B+10131568286=2^36*C)
    (quote : weight B=K*(2^30*B)) : weight B < weight c := by
  have lt : 2^30*B < 2^65*c := by
    clear row quote
    norm_num at val buyer ⊢
    linarith only [big,val,buyer]
  rw [quote]
  exact (Nat.mul_lt_mul_of_pos_left lt (Nat.succ_pos _)).trans_le (literal (phase val) row)

#print axioms no_floor
#print axioms high_fee
#print axioms literal
#print axioms c1_excluded
end CollatzConjecture.Row314LiveFees
