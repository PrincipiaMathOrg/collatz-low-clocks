import Collatz.Community.Ledger.Row314BatchPointed

namespace CollatzConjecture.Row314BoardM331NoBatchExtra

set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 4096

private abbrev height (s : ℕ) := 80509935 + 127401984*s

private theorem cheapEven {h : ℕ} (hit : Row314CheapOne.Cheap h) : h%2=0 := by
  rcases hit with ⟨t,cell⟩
  rcases cell with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem spliceEven {h : ℕ} (hit : Row314CheapOneSplice.Splice h) : h%2=0 := by
  rcases hit with ⟨t,cell⟩
  rcases cell with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem interiorEven {h : ℕ} (hit : Row314JointInterior.Interior h) : h%2=0 := by
  rcases hit with cell | cell | cell
  · unfold Row314JointInterior.Part0 at cell
    omega
  · unfold Row314JointInterior.Part1 at cell
    omega
  · unfold Row314JointInterior.Part2 at cell
    omega

theorem no_checked (X : ℕ → Prop) (s : ℕ) :
    ¬ Row314GradedCriterion.Checked X (80509935 + 127401984*s) := by
  rintro (h | h | h | ⟨v, eq, hit⟩)
  · have := cheapEven h
    omega
  · have := spliceEven h
    omega
  · have := interiorEven h
    omega
  · rcases hit with (h | h) | h
    · cases h <;> omega
    · cases h <;> omega
    · cases h <;> omega

theorem no_centre (s : ℕ) :
    ¬ Row314CentreZeroConcrete.Covered (80509935 + 127401984*s) := by
  intro hit
  unfold Row314CentreZeroConcrete.Covered at hit
  rcases hit with ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩ | ⟨z,he⟩
  all_goals dsimp only [Row314CentreZeroChains.Single.hh, Row314CentreZeroChains.Centre.hh, Row314CentreZeroChains.Sub1.hh, Row314CentreZeroChains.Sub2.hh, Row314CentreZeroChains.Sub3.hh, Row314CentreZeroChains.Sub4.hh, Row314CentreZeroChains.Sub5.hh, Row314CentreZeroChains.Sub6.hh, Row314CentreZeroChains.Sub7.hh, Row314CentreZeroChains.Sub8.hh, Row314CentreZeroChains.Sub9.hh, Row314CentreZeroChains.Sub10.hh, Row314CentreZeroChains.Sub11.hh, Row314CentreZeroChains.Sub12.hh, Row314CentreZeroChains.Sub13.hh] at he
  all_goals omega

private theorem callers : Row314DirectChainPriceTable.batch.all
    (fun C => decide (C.caller.constant % 2187 ≠ 865 ∧ C.caller.slope % 2187 = 0)) = true := by
  decide +kernel

theorem no_batch (s : ℕ) :
    ¬ Row314BatchPointed.BatchCovered (80509935 + 127401984*s) := by
  rintro ⟨C,hC,z,eq⟩
  have valid := List.all_eq_true.mp callers C hC
  simp only [decide_eq_true_eq] at valid
  have hr : Row314CommonRank.parent (height s) % 2187 = 865 := by
    unfold Row314CommonRank.parent height
    omega
  have hl : ThreeHeightSixGateCertificates.value C.caller z % 2187 = C.caller.constant % 2187 := by
    unfold ThreeHeightSixGateCertificates.value
    rw [Nat.add_mod, Nat.mul_mod, valid.2]
    simp
  exact valid.1 (hl.symm.trans ((congrArg (fun x : ℕ => x%2187) eq.symm).trans hr))

theorem no_extra (s : ℕ) :
    ¬ Row314BatchPointed.Extra (80509935 + 127401984*s) := by
  rintro (h | h | h)
  · exact no_checked _ s h
  · exact no_centre s h
  · exact no_batch s h

#print axioms no_checked
#print axioms no_centre
#print axioms no_batch
#print axioms no_extra
end CollatzConjecture.Row314BoardM331NoBatchExtra
