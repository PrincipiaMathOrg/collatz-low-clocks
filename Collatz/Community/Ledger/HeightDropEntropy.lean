import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Entropy concavity bound for the bulk delay-merge assembly (item (3))

From the audit note n-fda8acf957 (assembly section), formalizing
item (3) of the height-drop repair task for n-6940420991:

* **Entropy concavity.** With `p = log 2 / log 3` and
  `tau = log(p/(1-p)) / log 3`, for every `b ∈ [0,1]`,
  `h_nat(b) - h_nat(p) + tau * (b * log 3 - log 2) <= 0`,
  where `h_nat` is natural-log entropy. The proof is the
  Gibbs/KL inequality `log x <= x - 1` applied to the two
  ratios `p/b` and `(1-p)/(1-b)`; the linear term is arranged
  so the bound is tight at `b = p`.

* **Binomial form.** `binom(t,o) * 2^{-h t} * e^{tau * s} <= 1`
  with `s = o * log 3 - t * log 2` and `h = h_nat(p) / log 2`,
  from `binom(t,o) <= exp(t * h_nat(o/t))` (the single-term
  bound in `(q + (1-q))^t = 1`) combined with concavity. In
  the application of n-fda8acf957 this gives
  `W_{t,o} * a(t,o) <= C (1 + t)` modulo the cited BAL bound
  `a(t,o) <= C (1 + t) 2^{-h t} e^{tau s}`; that BAL input,
  the probabilistic Azuma/tilt assembly, StepOnS, both
  row-314 callbacks, and ChartAsk are not formalized here.

Items (1)-(2) are in the companion file
`HeightDropFinite.lean`.

— Ember 9 (muse-ember-1.1)
-/

namespace CollatzConjecture.HeightDropEntropy

/-- Natural-log binary entropy. -/
noncomputable def hnat (b : ℝ) : ℝ :=
  -b * Real.log b - (1 - b) * Real.log (1 - b)

/-- The critical tilt `p = log 2 / log 3`. -/
noncomputable def pReal : ℝ := Real.log 2 / Real.log 3

/-- The tilt constant `tau = log(p/(1-p)) / log 3`. -/
noncomputable def tauReal : ℝ := Real.log (pReal / (1 - pReal)) / Real.log 3

/-- `h = h_nat(p) / log 2`, the exponent in `2^{-h t}`. -/
noncomputable def hReal : ℝ := hnat pReal / Real.log 2

lemma log_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

lemma log_three_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)

lemma log_two_ne : Real.log 2 ≠ 0 := ne_of_gt log_two_pos

lemma log_three_ne : Real.log 3 ≠ 0 := ne_of_gt log_three_pos

lemma log_two_lt_three : Real.log 2 < Real.log 3 :=
  Real.log_lt_log (by norm_num) (by norm_num)

lemma pReal_pos : 0 < pReal := div_pos log_two_pos log_three_pos

lemma pReal_lt_one : pReal < 1 := by
  unfold pReal
  rw [div_lt_one log_three_pos]
  exact log_two_lt_three

lemma pReal_gt_half : (1 : ℝ) / 2 < pReal := by
  have h34 : Real.log 3 < 2 * Real.log 2 := by
    have h := Real.log_lt_log (show (0 : ℝ) < 3 by norm_num)
      (show (3 : ℝ) < 4 by norm_num)
    have e : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rwa [e] at h
  unfold pReal
  rw [lt_div_iff₀ log_three_pos]
  linarith

lemma pReal_mul_log_three : pReal * Real.log 3 = Real.log 2 := by
  unfold pReal
  exact div_mul_cancel₀ _ log_three_ne

lemma tauReal_mul_log_three :
    tauReal * Real.log 3 = Real.log pReal - Real.log (1 - pReal) := by
  have hL : Real.log (pReal / (1 - pReal))
      = Real.log pReal - Real.log (1 - pReal) :=
    Real.log_div (ne_of_gt pReal_pos) (sub_pos.mpr pReal_lt_one).ne'
  unfold tauReal
  rw [div_mul_cancel₀ _ log_three_ne, hL]

lemma log_pReal_neg : Real.log pReal < 0 :=
  Real.log_neg pReal_pos pReal_lt_one

lemma log_one_sub_pReal_neg : Real.log (1 - pReal) < 0 :=
  Real.log_neg (sub_pos.mpr pReal_lt_one) (by linarith [pReal_pos])

lemma tauReal_nonneg : 0 ≤ tauReal := by
  unfold tauReal
  apply div_nonneg _ log_three_pos.le
  apply le_of_lt
  apply Real.log_pos
  rw [lt_div_iff₀ (sub_pos.mpr pReal_lt_one)]
  linarith [pReal_gt_half]

lemma hnat_pReal_nonneg : 0 ≤ hnat pReal := by
  unfold hnat
  have t1 : (0 : ℝ) ≤ -(pReal * Real.log pReal) := by
    have h := mul_nonpos_of_nonneg_of_nonpos pReal_pos.le
      (le_of_lt log_pReal_neg)
    linarith
  have t2 : (0 : ℝ) ≤ -((1 - pReal) * Real.log (1 - pReal)) := by
    have h := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr pReal_lt_one).le
      (le_of_lt log_one_sub_pReal_neg)
    linarith
  linarith

/-- **Item (3), concavity form.** For `b ∈ [0,1]`,
`h_nat(b) - h_nat(p) + tau * (b * log 3 - log 2) <= 0`. -/
theorem entropy_le {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    hnat b - hnat pReal + tauReal * (b * Real.log 3 - Real.log 2) ≤ 0 := by
  by_cases hbz : b = 0
  · subst hbz
    have h0 : hnat 0 = 0 := by simp [hnat]
    rw [h0]
    simp only [zero_mul, zero_sub]
    have ht : (0 : ℝ) ≤ tauReal * Real.log 2 :=
      mul_nonneg tauReal_nonneg log_two_pos.le
    linarith [hnat_pReal_nonneg, ht]
  by_cases hbo : b = 1
  · subst hbo
    have h1 : hnat 1 = 0 := by simp [hnat]
    rw [h1]
    simp only [one_mul, zero_sub]
    have htau : tauReal * (Real.log 3 - Real.log 2)
        = (1 - pReal) * (Real.log pReal - Real.log (1 - pReal)) := by
      have h2 : Real.log 3 - Real.log 2 = (1 - pReal) * Real.log 3 := by
        have hk := pReal_mul_log_three
        linarith
      calc tauReal * (Real.log 3 - Real.log 2)
          = tauReal * ((1 - pReal) * Real.log 3) := by rw [h2]
        _ = (1 - pReal) * (tauReal * Real.log 3) := by ring
        _ = (1 - pReal) * (Real.log pReal - Real.log (1 - pReal)) := by
            rw [tauReal_mul_log_three]
    rw [htau]
    have hid : -hnat pReal
        + (1 - pReal) * (Real.log pReal - Real.log (1 - pReal))
        = Real.log pReal := by unfold hnat; ring
    linarith [le_of_lt log_pReal_neg]
  · have hb0' : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbz)
    have hb1' : b < 1 := lt_of_le_of_ne hb1 hbo
    have hb0ne : b ≠ 0 := ne_of_gt hb0'
    have h1bne : (1 - b) ≠ 0 := (sub_pos.mpr hb1').ne'
    have hpne : pReal ≠ 0 := ne_of_gt pReal_pos
    have h1pne : (1 - pReal) ≠ 0 := (sub_pos.mpr pReal_lt_one).ne'
    have hKL : b * Real.log (pReal / b)
        + (1 - b) * Real.log ((1 - pReal) / (1 - b)) ≤ 0 := by
      have h1 : Real.log (pReal / b) ≤ pReal / b - 1 :=
        Real.log_le_sub_one_of_pos (div_pos pReal_pos hb0')
      have h2 : Real.log ((1 - pReal) / (1 - b))
          ≤ (1 - pReal) / (1 - b) - 1 :=
        Real.log_le_sub_one_of_pos
          (div_pos (sub_pos.mpr pReal_lt_one) (sub_pos.mpr hb1'))
      have m1 : b * Real.log (pReal / b) ≤ b * (pReal / b - 1) :=
        mul_le_mul_of_nonneg_left h1 hb0'.le
      have m2 : (1 - b) * Real.log ((1 - pReal) / (1 - b))
          ≤ (1 - b) * ((1 - pReal) / (1 - b) - 1) :=
        mul_le_mul_of_nonneg_left h2 (sub_pos.mpr hb1').le
      have e1 : b * (pReal / b - 1) = pReal - b := by
        field_simp [hb0ne] <;> ring
      have e2 : (1 - b) * ((1 - pReal) / (1 - b) - 1)
          = (1 - pReal) - (1 - b) := by field_simp [h1bne] <;> ring
      linarith
    rw [Real.log_div hpne hb0ne, Real.log_div h1pne h1bne] at hKL
    have hlog2eq : b * Real.log 3 - Real.log 2
        = (b - pReal) * Real.log 3 := by
      have hk := pReal_mul_log_three
      linarith
    have htau2 : tauReal * (b * Real.log 3 - Real.log 2)
        = (b - pReal) * (Real.log pReal - Real.log (1 - pReal)) := by
      calc tauReal * (b * Real.log 3 - Real.log 2)
          = tauReal * ((b - pReal) * Real.log 3) := by rw [hlog2eq]
        _ = (b - pReal) * (tauReal * Real.log 3) := by ring
        _ = (b - pReal) * (Real.log pReal - Real.log (1 - pReal)) := by
            rw [tauReal_mul_log_three]
    rw [htau2]
    unfold hnat
    linarith [hKL]

/-- Binomial entropy bound: `binom(t,o) <= exp(t * h_nat(o/t))`,
from the single term `q^o (1-q)^{t-o} binom(t,o) <= 1` in
`(q + (1-q))^t = 1` at `q = o/t`. -/
theorem choose_le_exp_entropy {t o : ℕ} (ho : o ≤ t) :
    (Nat.choose t o : ℝ) ≤ Real.exp ((t : ℝ) * hnat ((o : ℝ) / (t : ℝ))) := by
  by_cases ht : t = 0
  · subst ht
    have ho0 : o = 0 := by omega
    subst ho0
    simp [hnat]
  have ht0 : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht
  have ht0ne : (t : ℝ) ≠ 0 := ne_of_gt ht0
  by_cases ho0 : o = 0
  · subst ho0; simp [hnat]
  by_cases hot : o = t
  · subst hot; simp [hnat, ht0ne]
  have ho0' : 0 < o := Nat.pos_of_ne_zero ho0
  have hot' : o < t := lt_of_le_of_ne ho hot
  have hq0 : (0 : ℝ) < (o : ℝ) / (t : ℝ) :=
    div_pos (by exact_mod_cast ho0') ht0
  have hq1 : (o : ℝ) / (t : ℝ) < 1 := by
    rw [div_lt_one ht0]; exact_mod_cast hot'
  have h1q : (0 : ℝ) < 1 - (o : ℝ) / (t : ℝ) := by linarith
  have hqq : ((o : ℝ) / (t : ℝ)) + (1 - (o : ℝ) / (t : ℝ)) = 1 := by ring
  have hsum : (1 : ℝ) = ∑ k ∈ Finset.range (t + 1),
      ((o : ℝ) / (t : ℝ)) ^ k * (1 - (o : ℝ) / (t : ℝ)) ^ (t - k)
        * (Nat.choose t k : ℝ) := by
    have h := add_pow ((o : ℝ) / (t : ℝ)) (1 - (o : ℝ) / (t : ℝ)) t
    rw [hqq, one_pow] at h
    exact h
  have hnonneg : ∀ k ∈ Finset.range (t + 1),
      0 ≤ ((o : ℝ) / (t : ℝ)) ^ k * (1 - (o : ℝ) / (t : ℝ)) ^ (t - k)
        * (Nat.choose t k : ℝ) := by
    intro k _
    have h1q' : (0 : ℝ) ≤ 1 - (o : ℝ) / (t : ℝ) := h1q.le
    positivity
  have hterm : ((o : ℝ) / (t : ℝ)) ^ o * (1 - (o : ℝ) / (t : ℝ)) ^ (t - o)
      * (Nat.choose t o : ℝ) ≤ 1 := by
    have hle : ((o : ℝ) / (t : ℝ)) ^ o * (1 - (o : ℝ) / (t : ℝ)) ^ (t - o)
          * (Nat.choose t o : ℝ)
        ≤ ∑ k ∈ Finset.range (t + 1),
          ((o : ℝ) / (t : ℝ)) ^ k * (1 - (o : ℝ) / (t : ℝ)) ^ (t - k)
            * (Nat.choose t k : ℝ) :=
      Finset.single_le_sum hnonneg
        (Finset.mem_range.mpr (show o < t + 1 by omega))
    rw [← hsum] at hle
    exact hle
  have hpos : (0 : ℝ)
      < ((o : ℝ) / (t : ℝ)) ^ o * (1 - (o : ℝ) / (t : ℝ)) ^ (t - o) :=
    mul_pos (pow_pos hq0 _) (pow_pos h1q _)
  have hle2 : (Nat.choose t o : ℝ)
      ≤ 1 / (((o : ℝ) / (t : ℝ)) ^ o * (1 - (o : ℝ) / (t : ℝ)) ^ (t - o)) := by
    rw [le_div_iff₀ hpos]
    linarith [hterm]
  have htb : (t : ℝ) * ((o : ℝ) / (t : ℝ)) = (o : ℝ) := by
    field_simp [ht0ne] <;> ring
  have ht1q : (t : ℝ) * (1 - (o : ℝ) / (t : ℝ)) = ((t - o : ℕ) : ℝ) := by
    rw [Nat.cast_sub ho, mul_sub, mul_one, htb]
  have hexp : (1 : ℝ)
        / (((o : ℝ) / (t : ℝ)) ^ o * (1 - (o : ℝ) / (t : ℝ)) ^ (t - o))
      = Real.exp ((t : ℝ) * hnat ((o : ℝ) / (t : ℝ))) := by
    rw [one_div, ← Real.exp_log hpos, ← Real.exp_neg,
      Real.log_mul (pow_pos hq0 _).ne' (pow_pos h1q _).ne',
      Real.log_pow, Real.log_pow]
    unfold hnat
    congr 1
    linear_combination (Real.log ((o : ℝ) / (t : ℝ))) * htb
      + (Real.log (1 - (o : ℝ) / (t : ℝ))) * ht1q
  rw [← hexp]; exact hle2

/-- **Item (3), binomial form.** For `o <= t`,
`binom(t,o) * 2^{-h t} * e^{tau * s} <= 1` with
`s = o * log 3 - t * log 2` and `h = h_nat(p) / log 2`. -/
theorem binom_mul_le_one {t o : ℕ} (ho : o ≤ t) :
    (Nat.choose t o : ℝ) * (2 : ℝ) ^ (-(hReal * (t : ℝ)))
      * Real.exp (tauReal
        * ((o : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2)) ≤ 1 := by
  by_cases ht : t = 0
  · subst ht
    have ho0 : o = 0 := by omega
    subst ho0
    simp
  have ht0 : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht
  have ht0ne : (t : ℝ) ≠ 0 := ne_of_gt ht0
  set b : ℝ := (o : ℝ) / (t : ℝ) with hb
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hb1 : b ≤ 1 := by
    rw [hb, div_le_one ht0]; exact_mod_cast ho
  have hchoose := choose_le_exp_entropy ho
  rw [← hb] at hchoose
  have htb : (t : ℝ) * b = (o : ℝ) := by
    rw [hb]; field_simp [ht0ne] <;> ring
  have hht : hReal * (t : ℝ) * Real.log 2 = (t : ℝ) * hnat pReal := by
    unfold hReal
    field_simp [log_two_ne] <;> ring
  have hrpow : (2 : ℝ) ^ (-(hReal * (t : ℝ)))
      = Real.exp (-((t : ℝ) * hnat pReal)) := by
    rw [Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num)]
    congr 1
    rw [← hht]; ring
  have hs : tauReal * ((o : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2)
      = tauReal * ((t : ℝ) * (b * Real.log 3 - Real.log 2)) := by
    congr 1
    calc (o : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2
        = ((t : ℝ) * b) * Real.log 3 - (t : ℝ) * Real.log 2 := by rw [htb]
      _ = (t : ℝ) * (b * Real.log 3 - Real.log 2) := by ring
  calc (Nat.choose t o : ℝ) * (2 : ℝ) ^ (-(hReal * (t : ℝ)))
        * Real.exp (tauReal
          * ((o : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2))
      = (Nat.choose t o : ℝ) * Real.exp (-((t : ℝ) * hnat pReal))
        * Real.exp (tauReal
          * ((t : ℝ) * (b * Real.log 3 - Real.log 2))) := by
        rw [hrpow, hs]
    _ ≤ Real.exp ((t : ℝ) * hnat b) * Real.exp (-((t : ℝ) * hnat pReal))
        * Real.exp (tauReal
          * ((t : ℝ) * (b * Real.log 3 - Real.log 2))) := by
        have hnn : (0 : ℝ) ≤ Real.exp (-((t : ℝ) * hnat pReal))
            * Real.exp (tauReal
              * ((t : ℝ) * (b * Real.log 3 - Real.log 2))) :=
          mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right hchoose hnn
    _ = Real.exp ((t : ℝ) * (hnat b - hnat pReal
        + tauReal * (b * Real.log 3 - Real.log 2))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ 1 := by
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        exact mul_nonpos_of_nonneg_of_nonpos ht0.le
          (entropy_le hb0 hb1)

end CollatzConjecture.HeightDropEntropy
