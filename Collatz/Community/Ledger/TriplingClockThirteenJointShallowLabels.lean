import Collatz.Community.Ledger.TriplingClockThirteenJointRank

namespace CollatzConjecture.TriplingClockThirteenJointShallowLabels
open TriplingClockThirteenJointRank

/-- Both endpoints of the physical (0,3) row have the label of one under the
joint-rank induction hypothesis at their original parent. -/
theorem shallow_labels {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (adm : b % 9 = 1) (odd : Odd v) (physical : 27*b = 1+8192*v)
    (below : TriplingAgreementBelowWith (rank W) P b) :
    (P b ↔ P 1) ∧ (P (9*b-1) ↔ P 1) := by
  have paid := initial_interval hp hw below (n := v) (by omega)
    ((show 38*v < b by omega).trans_le (floor hw b))
  have upper : P (9*b-1) ↔ P v := by
    simpa using (triplingUpperHalving_upperLabel hp (h := 0) (u := b) (v := v)
      (by omega) (by decide : 2 ≤ 13) (by decide : 3 = 0+2 ∨ 3 = 0+3)
      (by norm_num; omega))
  have agree := wholeShallow (W := W) hp adm odd physical
    (fun _ hn hprice => initial_interval hp hw below hn hprice)
  exact ⟨agree.trans (upper.trans paid), upper.trans paid⟩

#print axioms shallow_labels
end CollatzConjecture.TriplingClockThirteenJointShallowLabels
