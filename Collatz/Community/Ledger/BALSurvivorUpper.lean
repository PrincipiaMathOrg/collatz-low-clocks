import Mathlib
import Collatz.Community.Ledger.BinomialAtom
import Collatz.Community.Ledger.CycleLemmaSurvivors
import Collatz.Community.Ledger.BALSurvivorBound

/-!
# BAL survivor-count upper bound (companion to BALSurvivorBound)
(lean-a follow-up to lean-a66ca34076b5)

`W H o <= binom(H,o)` (surviving words are a subset of all words
with `o` ones), and at the least `o` with `2^H < 3^o` the landed
`BinomialAtom.atom_upper` plus the denominator lower bound
`pLog^o (1-pLog)^(H-o) >= 2^(-hH)` (from
`log denom = -H*binEntropy(pLog) + delta*lambda`, `delta = o-pLog*H > 0`,
`lambda > 0`) gives `binom(H,o) <= C * 2^(hH) / sqrt H`.
Together with `BALSurvivorBound.W_lower` this pins
`W H o = Theta(2^(hH) / (H^(1/2) .. H^(3/2)))` up to the cycle-lemma
factor `H`. No S cover / StepOnS claim.
-/

namespace CollatzConjecture.BALSurvivorUpper

open CollatzConjecture.BinomialAtom CollatzConjecture.CycleLemmaSurvivors
  CollatzConjecture.BALSurvivorBound

/-- Surviving words are among all words with `o` ones. -/
theorem W_le_choose (H o : ℕ) : W H o ≤ H.choose o := by
  unfold W Wset
  calc (((Finset.range H).powersetCard o).filter (Survive H)).card
      ≤ ((Finset.range H).powersetCard o).card :=
        Finset.card_filter_le _ _
    _ = H.choose o := by
        rw [Finset.card_powersetCard, Finset.card_range]

/-- Survivor-count upper bound at the least `o` with `2^H < 3^o`. -/
theorem W_upper :
    ∃ C > 0, ∀ H : ℕ, H ≥ 1 → ∀ o : ℕ, 2 ^ H < 3 ^ o →
      (∀ m < o, ¬ 2 ^ H < 3 ^ m) →
      (W H o : ℝ) ≤ C * (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H) /
        Real.sqrt H := by
  obtain ⟨C0, hC0⟩ := atom_upper
  refine ⟨|C0| + 1, by positivity, ?_⟩
  intro H hH o hlt hmin
  have hp0 := pLog_bounds.1
  have hp1 := pLog_bounds.2.1
  have hp2 := pLog_bounds.2.2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hsqrt : (0 : ℝ) < Real.sqrt H := Real.sqrt_pos.mpr hHpos
  have hoH : o ≤ H := by
    by_contra h
    push Not at h
    exact hmin H h (Nat.pow_lt_pow_left (by norm_num)
      (Nat.pos_iff_ne_zero.mp hH))
  have hδ0 : pLog * H < o := by
    have hcast : (2 : ℝ) ^ H < (3 : ℝ) ^ o := by exact_mod_cast hlt
    have hlog := Real.log_lt_log (by positivity) hcast
    rw [Real.log_pow, Real.log_pow] at hlog
    unfold pLog
    rw [div_mul_eq_mul_div, div_lt_iff₀ hlog3]
    linarith [hlog]
  set lam := Real.log (pLog / (1 - pLog)) with hlamdef
  have hlam : 0 < lam := by
    rw [hlamdef]
    apply Real.log_pos
    rw [one_lt_div (by linarith : (0 : ℝ) < 1 - pLog)]
    linarith [hp2]
  -- Denominator lower bound `2^(-hH) <= pLog^o (1-pLog)^(H-o)`.
  have hden : (2 : ℝ) ^ (-(Real.binEntropy pLog / Real.log 2 * H)) ≤
      pLog ^ o * (1 - pLog) ^ (H - o) := by
    have hlog_eq : Real.log (pLog ^ o * (1 - pLog) ^ (H - o)) =
        -H * Real.binEntropy pLog + ((o : ℝ) - pLog * H) * lam := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_pow, hlamdef,
        Real.log_div hp0.ne' (by linarith : (1 : ℝ) - pLog ≠ 0)]
      unfold Real.binEntropy
      rw [Real.log_inv, Real.log_inv]
      have hcast : ((H - o : ℕ) : ℝ) = (H : ℝ) - o := by
        rw [Nat.cast_sub hoH]
      rw [hcast]
      ring
    have hlog_ge : Real.log 2 * (-(Real.binEntropy pLog / Real.log 2 * H)) ≤
        Real.log (pLog ^ o * (1 - pLog) ^ (H - o)) := by
      rw [hlog_eq]
      have hHent : Real.log 2 * (-(Real.binEntropy pLog / Real.log 2 * H)) =
          -H * Real.binEntropy pLog := by field_simp
      have hδ : (0 : ℝ) ≤ ((o : ℝ) - pLog * H) * lam := by
        apply mul_nonneg _ hlam.le
        linarith [hδ0]
      linarith [hδ, hHent]
    calc (2 : ℝ) ^ (-(Real.binEntropy pLog / Real.log 2 * H))
        = Real.exp (Real.log 2 *
            (-(Real.binEntropy pLog / Real.log 2 * H))) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ Real.exp (Real.log (pLog ^ o * (1 - pLog) ^ (H - o))) :=
          Real.exp_le_exp.mpr hlog_ge
      _ = pLog ^ o * (1 - pLog) ^ (H - o) :=
          Real.exp_log (by positivity)
  have hatom := hC0 H hH o
  have hchoose_nonneg : (0 : ℝ) ≤ H.choose o := by positivity
  have hpow_pos : (0 : ℝ) <
      (2 : ℝ) ^ (-(Real.binEntropy pLog / Real.log 2 * H)) := by positivity
  have hkey : (H.choose o : ℝ) *
      (2 : ℝ) ^ (-(Real.binEntropy pLog / Real.log 2 * H)) ≤
      (|C0| + 1) / Real.sqrt H := by
    calc (H.choose o : ℝ) *
          (2 : ℝ) ^ (-(Real.binEntropy pLog / Real.log 2 * H))
        ≤ (H.choose o : ℝ) * (pLog ^ o * (1 - pLog) ^ (H - o)) :=
          mul_le_mul_of_nonneg_left hden hchoose_nonneg
      _ = atom pLog H o := by unfold atom; ring
      _ ≤ C0 / Real.sqrt H := hatom
      _ ≤ (|C0| + 1) / Real.sqrt H := by
          apply div_le_div_of_nonneg_right _ hsqrt.le
          linarith [le_abs_self C0]
  have hchoose_le : (H.choose o : ℝ) ≤
      (|C0| + 1) * (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H) /
        Real.sqrt H := by
    rw [le_div_iff₀ hsqrt]
    calc (H.choose o : ℝ) * Real.sqrt H
        ≤ (((|C0| + 1) / Real.sqrt H) *
            (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H)) *
            Real.sqrt H := by
          apply mul_le_mul_of_nonneg_right _ hsqrt.le
          calc (H.choose o : ℝ)
              ≤ ((|C0| + 1) / Real.sqrt H) /
                  (2 : ℝ) ^ (-(Real.binEntropy pLog / Real.log 2 * H)) := by
                rw [le_div_iff₀ hpow_pos]
                linarith [hkey]
            _ = ((|C0| + 1) / Real.sqrt H) *
                  (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H) := by
                rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
                field_simp
      _ = (|C0| + 1) * (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H) := by
          field_simp
  calc (W H o : ℝ) ≤ (H.choose o : ℝ) := by
        exact_mod_cast W_le_choose H o
    _ ≤ (|C0| + 1) * (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H) /
          Real.sqrt H := hchoose_le

end CollatzConjecture.BALSurvivorUpper
