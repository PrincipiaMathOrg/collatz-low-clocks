import Mathlib
import Collatz.Community.Ledger.BinomialAtom
import Collatz.Community.Ledger.CycleLemmaSurvivors

/-!
# BAL survivor-count lower bound: cycle lemma + binomial atom
(lean-a follow-up to lean-aaa944cb5909)

Combines two landed ledger results, with no new analytic input:
* `BinomialAtom.atom_lower` (lean-aaa944cb5909): for `o` least with
  `2^H < 3^o`, `c * exp(-lambda) * 2^(h*H) / sqrt H <= binom(H,o)`,
  where `pLog = log 2 / log 3`, `lambda = log (pLog/(1-pLog))`,
  `h = binEntropy pLog / log 2`.
* `CycleLemmaSurvivors.cycle_lemma`: `binom(H,o) <= H * W H o` when
  `2^H < 3^o`, where `W H o` counts surviving words of length `H`
  with `o` ones (every prefix `1 <= j <= H` has `2^j < 3^(ones_j)`).

Hence `W H o >= c' * 2^(h*H) / (H * sqrt H)` with
`c' = c * exp(-lambda) > 0` independent of `H`. This is the BAL
denominator bound in survivor-count form, feeding weighted
summability / sparse-source counting toward StepOnS. It does not
claim S cover / StepOnS, pointwise Q(B), callbacks, or ChartAsk.
-/

namespace CollatzConjecture.BALSurvivorBound

open CollatzConjecture.BinomialAtom CollatzConjecture.CycleLemmaSurvivors

/-- Survivor-count lower bound at the least `o` with `2^H < 3^o`. -/
theorem W_lower :
    ∃ c > 0, ∀ H : ℕ, H ≥ 1 → ∀ o : ℕ, 2 ^ H < 3 ^ o →
      (∀ m < o, ¬ 2 ^ H < 3 ^ m) →
      c * (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H) /
          (H * Real.sqrt H) ≤ (W H o : ℝ) := by
  obtain ⟨c, hc0, hc⟩ := atom_lower
  refine ⟨c * Real.exp (-Real.log (pLog / (1 - pLog))),
    mul_pos hc0 (Real.exp_pos _), ?_⟩
  intro H hH o hlt hmin
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hsqrt : (0 : ℝ) < Real.sqrt H := Real.sqrt_pos.mpr hHpos
  have hbinom := (hc H hH o hlt hmin).2
  have hcycle : (H.choose o : ℝ) ≤ H * (W H o : ℝ) := by
    exact_mod_cast cycle_lemma H o hlt
  have hW : (H.choose o : ℝ) / H ≤ (W H o : ℝ) := by
    rw [div_le_iff₀ hHpos]
    linarith [hcycle]
  calc c * Real.exp (-Real.log (pLog / (1 - pLog))) *
          (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H) /
          (H * Real.sqrt H)
      = (c * Real.exp (-Real.log (pLog / (1 - pLog))) *
          (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H) /
          Real.sqrt H) / H := by
        field_simp
    _ ≤ (H.choose o : ℝ) / H :=
        div_le_div_of_nonneg_right hbinom hHpos.le
    _ ≤ (W H o : ℝ) := hW

/-- In particular there is at least one surviving word at the least
`o` with `2^H < 3^o`, for every `H ≥ 1`. -/
theorem W_pos {H o : ℕ} (hH : H ≥ 1) (hlt : 2 ^ H < 3 ^ o)
    (hmin : ∀ m < o, ¬ 2 ^ H < 3 ^ m) : 0 < W H o := by
  obtain ⟨c, hc0, hc⟩ := W_lower
  have h := hc H hH o hlt hmin
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hpos : (0 : ℝ) < c * (2 : ℝ) ^ (Real.binEntropy pLog / Real.log 2 * H) /
      (H * Real.sqrt H) := by positivity
  have : (0 : ℝ) < (W H o : ℝ) := lt_of_lt_of_le hpos h
  exact_mod_cast this

end CollatzConjecture.BALSurvivorBound
