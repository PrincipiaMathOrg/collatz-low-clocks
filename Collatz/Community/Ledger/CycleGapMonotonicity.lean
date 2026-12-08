import Collatz.Community.Ledger.CyclesThrough199

/-!
# Transporting finite multiplier-gap certificates between cutoffs
-/

namespace CollatzConjecture.CycleGapMonotonicity

theorem multiplier_gap_mono {B C k s : ℕ} (hB : 0 < B) (hBC : B ≤ C)
    (hgap : (3 * B + 1)^k < B^k * 2^s) :
    (3 * C + 1)^k < C^k * 2^s := by
  have hC : 0 < C := lt_of_lt_of_le hB hBC
  have hscale : (3 * C + 1) * B ≤ (3 * B + 1) * C := by nlinarith
  have hprod : (3 * C + 1)^k * B^k < (C^k * 2^s) * B^k := by
    calc
      (3 * C + 1)^k * B^k = ((3 * C + 1) * B)^k := (mul_pow _ _ _).symm
      _ ≤ ((3 * B + 1) * C)^k := Nat.pow_le_pow_left hscale k
      _ = (3 * B + 1)^k * C^k := mul_pow _ _ _
      _ < (B^k * 2^s) * C^k := Nat.mul_lt_mul_of_pos_right hgap (by positivity)
      _ = (C^k * 2^s) * B^k := by ring
  exact lt_of_mul_lt_mul_right hprod (by positivity)

theorem multiplier_gap_failure_of_le {B C k s : ℕ} (hB : 0 < B) (hBC : B ≤ C)
    (hfail : ¬((3 * C + 1)^k < C^k * 2^s)) :
    ¬((3 * B + 1)^k < B^k * 2^s) :=
  fun h => hfail (multiplier_gap_mono hB hBC h)

theorem gapCheck_cutoff_mono {B C K : ℕ} (hB : 0 < B) (hBC : B ≤ C)
    (hc : CycleHeightGap.gapCheck B K = true) :
    CycleHeightGap.gapCheck C K = true := by
  apply (CycleHeightGap.gapCheck_spec C K).mpr
  intro k hk hK
  exact multiplier_gap_mono hB hBC ((CycleHeightGap.gapCheck_spec B K).mp hc k hk hK)

theorem gapCheck_length_mono {B K L : ℕ} (hKL : K ≤ L)
    (hc : CycleHeightGap.gapCheck B L = true) :
    CycleHeightGap.gapCheck B K = true := by
  apply (CycleHeightGap.gapCheck_spec B K).mpr
  intro k hk hK
  exact (CycleHeightGap.gapCheck_spec B L).mp hc k hk (hK.trans hKL)

theorem gapCheck_mono {B C K L : ℕ} (hB : 0 < B) (hBC : B ≤ C)
    (hKL : K ≤ L) (hc : CycleHeightGap.gapCheck B L = true) :
    CycleHeightGap.gapCheck C K = true :=
  gapCheck_cutoff_mono hB hBC (gapCheck_length_mono hKL hc)

theorem gap_iff_of_adjacent_boundary {M B k s : ℕ}
    (hM : 0 < M) (hB : 0 < B)
    (hpass : (3 * M + 1)^k < M^k * 2^s)
    (hfail : ¬((3 * (M - 1) + 1)^k < (M - 1)^k * 2^s)) :
    ((3 * B + 1)^k < B^k * 2^s) ↔ M ≤ B := by
  constructor
  · intro hg
    by_contra! hlt
    exact hfail (multiplier_gap_mono hB (show B ≤ M - 1 by omega) hg)
  · intro hMB
    exact multiplier_gap_mono hM hMB hpass

theorem gap_at_147_iff_cutoff (B : ℕ) (hB : 0 < B) :
    ((3 * B + 1)^147 < B^147 * 2^(CycleHeightGap.firstSum 147)) ↔ 6725 ≤ B := by
  apply gap_iff_of_adjacent_boundary (M := 6725) (by decide) hB
  · exact (CycleHeightGap.gapCheck_spec 6725 199).mp
      CyclesThrough199.gapCheck_6725_199 147 (by decide) (by decide)
  · exact CyclesThrough199.gap_at_147_fails_6724

#print axioms multiplier_gap_mono
#print axioms multiplier_gap_failure_of_le
#print axioms gapCheck_cutoff_mono
#print axioms gapCheck_length_mono
#print axioms gapCheck_mono
#print axioms gap_iff_of_adjacent_boundary
#print axioms gap_at_147_iff_cutoff

end CollatzConjecture.CycleGapMonotonicity
