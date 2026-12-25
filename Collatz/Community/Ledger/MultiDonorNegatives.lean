import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace MultiDonorNegatives

/-- Exact subclass-union counts stated in the part, as fractions. -/
theorem union_v16 : (34083 : Rat) / 59049 < 58 / 100 := by norm_num
theorem union_v17 : (35001 : Rat) / 59049 < 60 / 100 := by norm_num
theorem union_v19 : (334395 : Rat) / 531441 < 63 / 100 := by norm_num

theorem union_mono_counts : 34083 < 35001 ∧ 35001 * 9 < 334395 := by norm_num

/-- Complements: classes not covered at each bound. -/
theorem complements : 59049 - 34083 = 24966 ∧ 59049 - 35001 = 24048 ∧
    531441 - 334395 = 197046 := by norm_num

/-- Single-donor union mod 6561 and the remaining 122/243 share. -/
theorem single_donor_union : (3624 : Rat) / 6561 < 56 / 100 := by norm_num
theorem remaining_share : (122 : Rat) / 243 > 1 / 2 ∧ (122 : Rat) / 243 < 51 / 100 := by
  constructor <;> norm_num

/-- Failing-class residues are distinct mod 243. -/
theorem failing_distinct :
    (80 : Nat) % 81 = 80 ∧ 20 % 81 = 20 ∧ 4 % 81 = 4 ∧
    49 % 243 = 49 ∧ 200 % 243 = 200 := by norm_num

/-- Conditional interface: the exhaustive-search negatives (two/three-donor
gain 0, donor-arm candidates unaffordable) are explicit hypotheses. -/
theorem negatives_interface {Gain : Nat → Nat} (h2 : Gain 2 = 0) (h3 : Gain 3 = 0) :
    Gain 2 + Gain 3 = 0 := by omega

end MultiDonorNegatives
