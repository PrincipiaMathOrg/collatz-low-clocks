import Collatz.Community.Ledger.CGTightG
/-! Parity reduction of `Extra` for rows C-G of the 71 pure
binary-slope helper forms (notes n-2d3dd0019b, n-43c0fecfba).
Every row helper has h % 8 = 7. Cheap, Splice and Interior all
require h even, and every one of the fifteen CentreZero charts
has h even, so for h % 8 = 7 the predicate
`Row314BatchPointed.Extra h` reduces to the StratDirectPlus /
VirtualLocal Cells disjunct of Checked, or BatchCovered.
Hence Residual/Discounted on C-G follow from not-Cells,
not-BatchCovered, not-Paid, terminal and cost inputs.
Cells, BatchCovered, terminal, cost and necessity remain open. -/
namespace CollatzConjecture.CGExtraParity

open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion

theorem not_cheap_of_mod8 {h : ℕ} (hm : h % 8 = 7) :
    ¬ Row314CheapOne.Cheap h := by
  intro hit
  have := cheap_even hit
  omega

theorem not_splice_of_mod8 {h : ℕ} (hm : h % 8 = 7) :
    ¬ Row314CheapOneSplice.Splice h := by
  intro hit
  have := splice_even hit
  omega

theorem not_interior_of_mod8 {h : ℕ} (hm : h % 8 = 7) :
    ¬ Row314JointInterior.Interior h := by
  intro hit
  have := interior_even hit
  omega

theorem not_centre_of_mod8 {h : ℕ} (hm : h % 8 = 7) :
    ¬ Row314CentreZeroConcrete.Covered h := by
  intro hit
  rcases hit with hit | hit | hit | hit | hit | hit | hit | hit |
    hit | hit | hit | hit | hit | hit | hit
  · obtain ⟨z, e⟩ := hit
    rw [e] at hm
    unfold Row314CentreZeroChains.Single.hh at hm
    omega
  · obtain ⟨z, e⟩ := hit
    rw [e] at hm
    unfold Row314CentreZeroChains.Centre.hh at hm
    omega
  · obtain ⟨z, e⟩ := hit
    rw [e] at hm
    unfold Row314CentreZeroChains.Sub1.hh at hm
    omega
  · obtain ⟨z, e⟩ := hit
    rw [e] at hm
    unfold Row314CentreZeroChains.Sub2.hh at hm
    omega
  · obtain ⟨z, e⟩ := hit
    rw [e] at hm
    unfold Row314CentreZeroChains.Sub3.hh at hm
    omega
  · obtain ⟨z, e⟩ := hit
    rw [e] at hm
    unfold Row314CentreZeroChains.Sub4.hh at hm
    omega
  · obtain ⟨z, e⟩ := hit
    rw [e] at hm
    unfold Row314CentreZeroChains.Sub5.hh at hm
    omega
  · obtain ⟨z, e⟩ := hit
    rw [e] at hm
    unfold Row314CentreZeroChains.Sub6.hh at hm
    omega
  · obtain ⟨z, e⟩ := hit
    rw [e] at hm
    unfold Row314CentreZeroChains.Sub7.hh at hm
    omega
  · obtain ⟨z, e⟩ := hit
    rw [e] at hm
    unfold Row314CentreZeroChains.Sub8.hh at hm
    omega
  · obtain ⟨z, e⟩ := hit
    rw [e] at hm
    unfold Row314CentreZeroChains.Sub9.hh at hm
    omega
  · obtain ⟨z, e⟩ := hit
    rw [e] at hm
    unfold Row314CentreZeroChains.Sub10.hh at hm
    omega
  · obtain ⟨z, e⟩ := hit
    rw [e] at hm
    unfold Row314CentreZeroChains.Sub11.hh at hm
    omega
  · obtain ⟨z, e⟩ := hit
    rw [e] at hm
    unfold Row314CentreZeroChains.Sub12.hh at hm
    omega
  · obtain ⟨z, e⟩ := hit
    rw [e] at hm
    unfold Row314CentreZeroChains.Sub13.hh at hm
    omega

/-- The Cells disjunct of Checked, at the Donors instance. -/
def Cells (h : ℕ) : Prop :=
  ∃ v, h = 7 + 8 * v ∧
    (Row314StratDirectPlus.Cells Row314LocalizedFootprints.LowDonors
        Row314TwoFamilyIndependentFootprints.Donors
        Row314OwnOneFullGradeTable.grade v ∨
      Row314VirtualLocalRays.Cells Row314LocalizedFootprints.LowDonors
        Row314TwoFamilyIndependentFootprints.Donors
        Row314OwnOneFullGradeTable.grade v)

theorem checked_iff_cells {h : ℕ} (hm : h % 8 = 7) :
    Row314TwoFamilyIndependentFootprints.Checked h ↔ Cells h := by
  constructor
  · intro hit
    rcases hit with cheap | splice | interior | cells
    · exact absurd cheap (not_cheap_of_mod8 hm)
    · exact absurd splice (not_splice_of_mod8 hm)
    · exact absurd interior (not_interior_of_mod8 hm)
    · exact cells
  · intro cells
    exact Or.inr (Or.inr (Or.inr cells))

theorem extra_iff {h : ℕ} (hm : h % 8 = 7) :
    Row314BatchPointed.Extra h ↔
      Cells h ∨ Row314BatchPointed.BatchCovered h := by
  constructor
  · intro hit
    rcases hit with checked | centre | batch
    · exact Or.inl ((checked_iff_cells hm).mp checked)
    · exact absurd centre (not_centre_of_mod8 hm)
    · exact Or.inr batch
  · intro hit
    rcases hit with cells | batch
    · exact Or.inl ((checked_iff_cells hm).mpr cells)
    · exact Or.inr (Or.inr batch)

theorem not_extra_of {h : ℕ} (hm : h % 8 = 7)
    (cells : ¬ Cells h)
    (batch : ¬ Row314BatchPointed.BatchCovered h) :
    ¬ Row314BatchPointed.Extra h :=
  fun hit => ((extra_iff hm).mp hit).elim cells batch

theorem extra_C_iff (t : ℕ) :
    Row314BatchPointed.Extra (CGWholeClassMergers.hC t) ↔
      Cells (CGWholeClassMergers.hC t) ∨
        Row314BatchPointed.BatchCovered (CGWholeClassMergers.hC t) :=
  extra_iff (CGRowArithmetic.row_C t).2.2.2.1

theorem extra_D_iff (t : ℕ) :
    Row314BatchPointed.Extra (CGWholeClassMergers.hD t) ↔
      Cells (CGWholeClassMergers.hD t) ∨
        Row314BatchPointed.BatchCovered (CGWholeClassMergers.hD t) :=
  extra_iff (CGRowArithmetic.row_D t).2.2.2.1

theorem extra_E_iff (t : ℕ) :
    Row314BatchPointed.Extra (CGWholeClassMergers.hE t) ↔
      Cells (CGWholeClassMergers.hE t) ∨
        Row314BatchPointed.BatchCovered (CGWholeClassMergers.hE t) :=
  extra_iff (CGRowArithmetic.row_E t).2.2.2.1

theorem extra_F_iff (t : ℕ) :
    Row314BatchPointed.Extra (CGWholeClassMergers.hF t) ↔
      Cells (CGWholeClassMergers.hF t) ∨
        Row314BatchPointed.BatchCovered (CGWholeClassMergers.hF t) :=
  extra_iff (CGRowArithmetic.row_F t).2.2.2.1

theorem extra_G_iff (t : ℕ) :
    Row314BatchPointed.Extra (CGWholeClassMergers.hG t) ↔
      Cells (CGWholeClassMergers.hG t) ∨
        Row314BatchPointed.BatchCovered (CGWholeClassMergers.hG t) :=
  extra_iff (CGRowArithmetic.row_G t).2.2.2.1

theorem residual_C (t : ℕ)
    (cells : ¬ Cells (CGWholeClassMergers.hC t))
    (batch : ¬ Row314BatchPointed.BatchCovered (CGWholeClassMergers.hC t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hC t)) :
    Row314BatchPointed.Residual (CGWholeClassMergers.hC t) :=
  CGTightFoot.residual_C t
    (not_extra_of (CGRowArithmetic.row_C t).2.2.2.1 cells batch) unpaid

theorem residual_D (t : ℕ)
    (cells : ¬ Cells (CGWholeClassMergers.hD t))
    (batch : ¬ Row314BatchPointed.BatchCovered (CGWholeClassMergers.hD t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hD t)) :
    Row314BatchPointed.Residual (CGWholeClassMergers.hD t) :=
  CGTightFoot.residual_D t
    (not_extra_of (CGRowArithmetic.row_D t).2.2.2.1 cells batch) unpaid

theorem residual_E (t : ℕ)
    (cells : ¬ Cells (CGWholeClassMergers.hE t))
    (batch : ¬ Row314BatchPointed.BatchCovered (CGWholeClassMergers.hE t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hE t)) :
    Row314BatchPointed.Residual (CGWholeClassMergers.hE t) :=
  CGTightFoot.residual_E t
    (not_extra_of (CGRowArithmetic.row_E t).2.2.2.1 cells batch) unpaid

theorem residual_F (t : ℕ)
    (cells : ¬ Cells (CGWholeClassMergers.hF t))
    (batch : ¬ Row314BatchPointed.BatchCovered (CGWholeClassMergers.hF t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hF t)) :
    Row314BatchPointed.Residual (CGWholeClassMergers.hF t) :=
  CGTightFoot.residual_F t
    (not_extra_of (CGRowArithmetic.row_F t).2.2.2.1 cells batch) unpaid

theorem residual_G (t : ℕ)
    (cells : ¬ Cells (CGWholeClassMergers.hG t))
    (batch : ¬ Row314BatchPointed.BatchCovered (CGWholeClassMergers.hG t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hG t)) :
    Row314BatchPointed.Residual (CGWholeClassMergers.hG t) :=
  CGTightG.residual_G t
    (not_extra_of (CGRowArithmetic.row_G t).2.2.2.1 cells batch) unpaid

#print axioms not_centre_of_mod8
#print axioms extra_iff
#print axioms extra_G_iff
#print axioms residual_C
end CollatzConjecture.CGExtraParity
