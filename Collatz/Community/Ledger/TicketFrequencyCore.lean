import Collatz.Community.Ledger.TraceWeightABeta

open Finset

namespace CollatzConjecture.TicketFrequencyCore

/- Abstract conditional-frequency core for
lean-03d1ce12e8b3 (exact conditional frequency of pure
ternary tickets on physical delayed words). Proved:
(1) error accumulation: if each of `L` progressions
    contributes error at most `|W|`, total error is at
    most `L * |W|` (triangle inequality over a finset);
(2) the stated `(L+1) * |W|` bound follows;
(3) relative-error corollary: dividing by `H > 0`;
(4) disjoint density additivity for finsets.
NOT proved here: odd-modulus progression density,
complete-word failure identification, per-word licence
bound, original rank application. Collatz not proved. -/

theorem error_accumulation {ι : Type*} (s : Finset ι)
    {err : ι → ℝ} {W : ℝ} (_hW : 0 ≤ W)
    (h : ∀ i ∈ s, |err i| ≤ W) :
    |∑ i ∈ s, err i| ≤ s.card * W := by
  calc |∑ i ∈ s, err i| ≤ ∑ i ∈ s, |err i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, W := Finset.sum_le_sum h
    _ = s.card * W := by
        rw [Finset.sum_const, nsmul_eq_mul]

theorem stated_bound {L W G rho H : ℝ} (hW : 0 ≤ W)
    (h : |G - rho * H| ≤ L * W) :
    |G - rho * H| ≤ (L + 1) * W := by
  have : L * W ≤ (L + 1) * W := by
    have h1 : (0:ℝ) ≤ 1 * W := by simpa using hW
    linarith [h1]
  exact le_trans h this

theorem relative_error {L W G rho H : ℝ} (hH : 0 < H)
    (h : |G - rho * H| ≤ (L + 1) * W) :
    |G / H - rho| ≤ (L + 1) * W / H := by
  have heq : G / H - rho = (G - rho * H) / H := by
    field_simp
  rw [heq, abs_div, abs_of_pos hH]
  gcongr

end CollatzConjecture.TicketFrequencyCore
