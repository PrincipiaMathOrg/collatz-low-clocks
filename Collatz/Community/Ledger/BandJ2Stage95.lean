import Mathlib
import Collatz.Community.Ledger.BandJ2Stage7
import Collatz.Community.Ledger.BandJ2Stage94

/-! Stage95 lean-282e40ac071f DO NOT SUBMIT until stage94 verdict:
concrete hi2(d=3) positivity and c<=0 strict single bound Packaging/stage only; gap_other assembly over all pairs/i,
concrete CDEA predicate identification, persistence, gamma, StepOnS
NOT established. -/
namespace BandJ2Stage95

open BandJ2Stage7 BandJ2Stage86 BandJ2Stage94
theorem hi2_3_concrete_pos {m : ℕ} (hm : 6 ≤ m) :
    0 < 118 / 157 - (128 / 157) * (2 / 3 : ℝ) ^ (m + 2) := by
  have h := t_le_of_m_ge_six hm
  norm_num at h ⊢
  linarith

theorem cornerTriplesLT_concrete_of_nonpos_single {m a : ℕ} {c : ℝ}
    (hm : 6 ≤ m) (ha : 1 ≤ a)
    (h1 : 1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
    (hc : c ≤ 0) :
    CornerTriplesLT ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) c ∧ CornerTriplesLE ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) c :=
  cornerTriplesLT_and_LE_concrete_single_bound hm ha h1
    (lt_of_le_of_lt hc (hi2_3_concrete_pos hm))

end BandJ2Stage95
