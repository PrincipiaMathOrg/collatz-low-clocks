import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage95

/-! Stage 96 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): run-length structure of the actual sequence zSeq
from stage 94, sharpening stage 95's oscillation.  A value above
8/3 is isolated with margin: the next value is at most 9/4 and
the one after at most 81/32, both below 8/3.  Conversely three
consecutive values at or below 8/3 force the fourth above 8/3,
since (9/8)^3 * 2 = 729/256 > 8/3 and zSeq > 2.  Hence every
four consecutive indices contain a value above 8/3, and values
above 8/3 are separated by exactly two or three values at or
below 8/3.  Endpoint subsequences zSeq -> 2 or zSeq -> 3 are
NOT established here. -/

namespace CollatzConjecture.ThrDExtremalityStage96

open ThrDExtremalityStage94

theorem le_succ_of_gt {D : ℕ} (h : 8 / 3 < zSeq D) :
    zSeq (D + 1) ≤ 9 / 4 := by
  rw [(zSeq_succ_of_gt h).2]
  linarith [(zSeq_mem D).2]

theorem le_succ_succ_of_gt {D : ℕ} (h : 8 / 3 < zSeq D) :
    zSeq (D + 2) ≤ 81 / 32 := by
  have h1 : zSeq (D + 1) ≤ 8 / 3 := by
    have := le_succ_of_gt h
    linarith
  have h2 : D + 2 = (D + 1) + 1 := by omega
  rw [h2, (zSeq_succ_of_le h1).2]
  have := le_succ_of_gt h
  linarith

theorem not_gt_succ_of_gt {D : ℕ} (h : 8 / 3 < zSeq D) :
    ¬ 8 / 3 < zSeq (D + 1) := by
  have := le_succ_of_gt h
  linarith

theorem not_gt_succ_succ_of_gt {D : ℕ} (h : 8 / 3 < zSeq D) :
    ¬ 8 / 3 < zSeq (D + 2) := by
  have := le_succ_succ_of_gt h
  linarith

theorem gt_of_three_le {D : ℕ}
    (h0 : zSeq D ≤ 8 / 3) (h1 : zSeq (D + 1) ≤ 8 / 3)
    (h2 : zSeq (D + 2) ≤ 8 / 3) :
    8 / 3 < zSeq (D + 3) := by
  have e1 : zSeq (D + 1) = 9 / 8 * zSeq D :=
    (zSeq_succ_of_le h0).2
  have e2 : zSeq (D + 2) = 9 / 8 * zSeq (D + 1) := by
    have hh : D + 2 = (D + 1) + 1 := by omega
    rw [hh]
    exact (zSeq_succ_of_le h1).2
  have e3 : zSeq (D + 3) = 9 / 8 * zSeq (D + 2) := by
    have hh : D + 3 = (D + 2) + 1 := by omega
    rw [hh]
    exact (zSeq_succ_of_le h2).2
  rw [e3, e2, e1]
  have hz := (zSeq_mem D).1
  linarith

theorem exists_gt_in_four (D : ℕ) :
    ∃ i : ℕ, i < 4 ∧ 8 / 3 < zSeq (D + i) := by
  by_cases h0 : 8 / 3 < zSeq D
  · exact ⟨0, by omega, by simpa using h0⟩
  by_cases h1 : 8 / 3 < zSeq (D + 1)
  · exact ⟨1, by omega, h1⟩
  by_cases h2 : 8 / 3 < zSeq (D + 2)
  · exact ⟨2, by omega, h2⟩
  push_neg at h0 h1 h2
  exact ⟨3, by omega, gt_of_three_le h0 h1 h2⟩

theorem exists_gt_between (D : ℕ) :
    ∃ E : ℕ, D ≤ E ∧ E < D + 4 ∧ 8 / 3 < zSeq E := by
  obtain ⟨i, hi, hgt⟩ := exists_gt_in_four D
  exact ⟨D + i, by omega, by omega, hgt⟩

#print axioms le_succ_of_gt
#print axioms le_succ_succ_of_gt
#print axioms not_gt_succ_of_gt
#print axioms not_gt_succ_succ_of_gt
#print axioms gt_of_three_le
#print axioms exists_gt_in_four
#print axioms exists_gt_between
end CollatzConjecture.ThrDExtremalityStage96
