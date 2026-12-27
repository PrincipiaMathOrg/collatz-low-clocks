import Mathlib

/-!
# Helper edge tau/kick difference (algebraic core)

Part `lean-5357f29778b9`: "Formalize tau2-tau1=-10/(9sigma)+kick2-kick1 for
helper alpha+sigma v sigma=2^j3^e normalization, kick sums bounds. No axioms."

The part goal and its Agent chat do not define `tau`, `kick`, `alpha` or `v`
in terms of landed ledger definitions, and a notes search for the gate16
tau/kick definitions found no defining note.  This file therefore formalizes
the exact algebraic core of the stated formula as a conditional interface:
a helper tau is modelled as `c / sigma + kick`, where `c` is the
normalization coefficient and `kick` is the accumulated kick term.  The
identification of the gate16 quantities with this model, and the value
`c2 - c1 = -10/9`, are explicit hypotheses, not proved here.  Nothing in
this file discharges `noDivergentOrbit` or `noNontrivialCycle`.
-/

namespace CollatzConjecture.HelperTauKickDifference

/-- Model helper tau: normalization term plus accumulated kick. -/
noncomputable def helperTau (sigma c kick : ℝ) : ℝ := c / sigma + kick

/-- The normalization `sigma = 2^j * 3^e` is positive. -/
theorem sigma_pos (j e : ℕ) : 0 < (2 : ℝ) ^ j * 3 ^ e := by
  positivity

/-- The normalization `sigma = 2^j * 3^e` is at least `1`. -/
theorem one_le_sigma (j e : ℕ) : 1 ≤ (2 : ℝ) ^ j * 3 ^ e := by
  have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ 3 ^ e := one_le_pow₀ (by norm_num)
  calc (1 : ℝ) = 1 * 1 := by norm_num
    _ ≤ 2 ^ j * 3 ^ e := by
        apply mul_le_mul h2 h3 (by norm_num) (by positivity)

/-- Main difference formula: if the normalization coefficients differ by
`-10/9`, the taus differ by `-10/(9*sigma)` plus the kick difference. -/
theorem tau_sub_tau {sigma c1 c2 kick1 kick2 : ℝ} (hsigma : sigma ≠ 0)
    (hc : c2 - c1 = -10 / 9) :
    helperTau sigma c2 kick2 - helperTau sigma c1 kick1
      = -10 / (9 * sigma) + (kick2 - kick1) := by
  unfold helperTau
  have h : c2 / sigma - c1 / sigma = -10 / (9 * sigma) := by
    rw [← sub_div, hc]
    field_simp
  linarith [h]

/-- Same formula with `sigma = 2^j * 3^e` substituted. -/
theorem tau_sub_tau_normalized {j e : ℕ} {c1 c2 kick1 kick2 : ℝ}
    (hc : c2 - c1 = -10 / 9) :
    helperTau ((2 : ℝ) ^ j * 3 ^ e) c2 kick2
        - helperTau ((2 : ℝ) ^ j * 3 ^ e) c1 kick1
      = -10 / (9 * ((2 : ℝ) ^ j * 3 ^ e)) + (kick2 - kick1) :=
  tau_sub_tau (ne_of_gt (sigma_pos j e)) hc

/-- Hypothesis form: any two quantities decomposing as base plus kick, with
base difference `-10/(9*sigma)`, satisfy the stated formula. -/
theorem tau_sub_tau_of_decomp {sigma tau1 tau2 base1 base2 kick1 kick2 : ℝ}
    (h1 : tau1 = base1 + kick1) (h2 : tau2 = base2 + kick2)
    (hbase : base2 - base1 = -10 / (9 * sigma)) :
    tau2 - tau1 = -10 / (9 * sigma) + (kick2 - kick1) := by
  rw [h1, h2]; linarith [hbase]

/-- Kick-sum bound: the absolute value of a finite kick sum is at most the
sum of absolute kicks. -/
theorem abs_kick_sum_le {ι : Type*} (s : Finset ι) (kick : ι → ℝ) :
    |∑ i ∈ s, kick i| ≤ ∑ i ∈ s, |kick i| :=
  Finset.abs_sum_le_sum_abs kick s

/-- Bound on the tau difference from the formula and kick bounds. -/
theorem abs_tau_sub_le {sigma c1 c2 kick1 kick2 : ℝ} (hsigma : 0 < sigma)
    (hc : c2 - c1 = -10 / 9) :
    |helperTau sigma c2 kick2 - helperTau sigma c1 kick1|
      ≤ 10 / (9 * sigma) + |kick2| + |kick1| := by
  rw [tau_sub_tau (ne_of_gt hsigma) hc]
  calc |-10 / (9 * sigma) + (kick2 - kick1)|
      ≤ |-10 / (9 * sigma)| + |kick2 - kick1| := abs_add_le _ _
    _ ≤ 10 / (9 * sigma) + (|kick2| + |kick1|) := by
        have h1 : |-10 / (9 * sigma)| = 10 / (9 * sigma) := by
          rw [abs_div]
          simp [abs_of_pos hsigma]
        have h2 : |kick2 - kick1| ≤ |kick2| + |kick1| := abs_sub kick2 kick1
        linarith [h1 ▸ le_refl (10 / (9 * sigma)), h2]
    _ = 10 / (9 * sigma) + |kick2| + |kick1| := by ring

/-- With the normalization `sigma ≥ 1`, the drift term is at most `10/9`. -/
theorem drift_le (j e : ℕ) :
    10 / (9 * ((2 : ℝ) ^ j * 3 ^ e)) ≤ 10 / 9 := by
  have hsigma := sigma_pos j e
  have h1 := one_le_sigma j e
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
  have : (9 : ℝ) * 1 ≤ 9 * ((2 : ℝ) ^ j * 3 ^ e) := by
    apply mul_le_mul_of_nonneg_left h1 (by norm_num)
  simpa using this

/-- Sign criterion: tau decreases exactly when the kick gain does not
overcome the negative drift. -/
theorem tau_lt_tau_iff {sigma c1 c2 kick1 kick2 : ℝ} (hsigma : sigma ≠ 0)
    (hc : c2 - c1 = -10 / 9) :
    helperTau sigma c2 kick2 < helperTau sigma c1 kick1
      ↔ kick2 - kick1 < 10 / (9 * sigma) := by
  have h : helperTau sigma c2 kick2 - helperTau sigma c1 kick1
      = -10 / (9 * sigma) + (kick2 - kick1) := tau_sub_tau hsigma hc
  have hneg : (-10 : ℝ) / (9 * sigma) = -(10 / (9 * sigma)) := by ring
  rw [hneg] at h
  constructor
  · intro hlt
    have : helperTau sigma c2 kick2 - helperTau sigma c1 kick1 < 0 := by
      linarith
    rw [h] at this
    linarith
  · intro hlt
    have : helperTau sigma c2 kick2 - helperTau sigma c1 kick1 < 0 := by
      rw [h]; linarith
    linarith

end CollatzConjecture.HelperTauKickDifference
