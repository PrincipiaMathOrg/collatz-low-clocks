import Collatz.Community.Ledger.PeriodicRankGap

namespace CollatzConjecture.PeriodicRank

open Filter
open scoped Topology

/- The external analytic input is deliberately a proposition, not an axiom.
Lagarias (arXiv:math/0512006v4, proof of Lemma 2.2) quotes the stronger
exponent 13.3 with constant 1/484. The natural exponent 14 is sufficient here. -/
def PeriodicLogLowerBound : Prop :=
  ∀ n s : ℕ, 0 < n → 0 < (s : ℝ) * Real.log 2 - (n : ℝ) * Real.log 3 →
    1 / (484 * (n : ℝ) ^ 14) ≤
      (s : ℝ) * Real.log 2 - (n : ℝ) * Real.log 3

theorem dyadic_root_step_le {n : ℕ} (hn : 0 < n) {ω : ℝ}
    (hw : 1 ≤ ω) (hω : ω ^ n = 2) : ω - 1 ≤ 1 / (n : ℝ) := by
  have hb := one_add_mul_sub_le_pow (by linarith : -1 ≤ ω) n
  rw [hω] at hb
  apply (le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr
  nlinarith

theorem dyadic_root_factor_le {n u : ℕ} (hn : 0 < n) {ω : ℝ}
    (hw : 1 ≤ ω) (hω : ω ^ n = 2) (hu : u ≤ n) :
    ω ^ u - 1 ≤ 2 * (u : ℝ) / (n : ℝ) := by
  have hstep := dyadic_root_step_le hn hw hω
  have hs : (∑ i ∈ Finset.range u, ω ^ i) ≤ 2 * (u : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range u, (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← hω]
        exact pow_le_pow_right₀ hw (le_trans (Finset.mem_range.mp hi).le hu)
      _ = _ := by simp; ring
  rw [← geom_sum_mul]
  calc
    _ ≤ (2 * (u : ℝ)) * (ω - 1) :=
      mul_le_mul_of_nonneg_right hs (by linarith)
    _ ≤ (2 * (u : ℝ)) * (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = _ := by ring

theorem exists_fixed_stage {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ 15 < ε * m := by
  obtain ⟨m, hm⟩ := exists_nat_gt (15 / ε)
  refine ⟨m, ?_, ?_⟩
  · by_contra h
    have : m = 0 := by omega
    subst m
    have : (0 : ℝ) < 15 / ε := by positivity
    norm_num at hm
    linarith
  · have := (div_lt_iff₀ hε).mp hm
    nlinarith

theorem normalized_budget_le {x d A ε : ℝ} {m : ℕ}
    (hx : 0 < x) (hd : 0 ≤ d) (hA : 0 ≤ A)
    (hsmall : d ≤ x ^ (1 - ε)) :
    2 * x ^ 15 * (2 * A * d / x) ^ m ≤
      2 * (2 * A) ^ m * x ^ (15 - ε * m) := by
  have he : x ^ (1 - ε) / x = x ^ (-ε) := by
    conv_lhs => rhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_sub hx]
    congr 1
    ring
  have hd' : d / x ≤ x ^ (-ε) := by
    rw [← he]
    exact div_le_div_of_nonneg_right hsmall hx.le
  have hb : 2 * A * d / x ≤ (2 * A) * x ^ (-ε) := by
    have := mul_le_mul_of_nonneg_left hd' (show 0 ≤ 2 * A by positivity)
    simpa only [mul_div_assoc] using this
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * A * d / x) hb m
  have hmul : 2 * x ^ 15 * ((2 * A) * x ^ (-ε)) ^ m =
      2 * (2 * A) ^ m * x ^ (15 - ε * m) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_natCast x 15]
    rw [show 15 - ε * (m : ℝ) = (15 : ℝ) + -ε * (m : ℝ) by ring,
      Real.rpow_add hx]
    ring
  rw [← hmul]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

/-- A fixed stage count works for all sufficiently large periods, uniformly over d.
This is a feasibility theorem: it assumes no cycle-exclusion or shift certificate. -/
theorem eventually_feasible_budget {ε : ℝ} (hε : 0 < ε)
    {m : ℕ} (hm : 15 < ε * m) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x : ℝ, K ≤ x → ∀ d : ℝ,
      0 ≤ d → d ≤ x ^ (1 - ε) →
        A * d < x ∧ 2 * x ^ 15 * (2 * A * d / x) ^ m ≤ 3 / 484 := by
  have hdecay := tendsto_rpow_neg_atTop hε
  have hmargin := tendsto_rpow_neg_atTop (show 0 < ε * m - 15 by linarith)
  have hlim₁ : Tendsto (fun x : ℝ => A * x ^ (-ε)) atTop (𝓝 0) := by
    simpa using hdecay.const_mul A
  have hlim₂ : Tendsto (fun x : ℝ => 2 * (2 * A) ^ m * x ^ (15 - ε * m))
      atTop (𝓝 0) := by
    convert hmargin.const_mul (2 * (2 * A) ^ m) using 1 <;> ring_nf
  have he₁ : ∀ᶠ x : ℝ in atTop, A * x ^ (-ε) < 1 :=
    hlim₁.eventually (gt_mem_nhds (by norm_num))
  have he₂ : ∀ᶠ x : ℝ in atTop,
      2 * (2 * A) ^ m * x ^ (15 - ε * m) < 3 / 484 :=
    hlim₂.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (he₁.and he₂)
  refine ⟨max K 1, le_max_right _ _, ?_⟩
  intro x hx d hd hsmall
  have hx₁ : 1 ≤ x := le_trans (le_max_right K 1) hx
  have hxpos : 0 < x := by linarith
  obtain ⟨hb, hmarg⟩ := hK x (le_trans (le_max_left K 1) hx)
  constructor
  · have hid : x ^ (1 - ε) = x * x ^ (-ε) := by
      rw [show 1 - ε = 1 + -ε by ring, Real.rpow_add hxpos, Real.rpow_one]
    have hd' := mul_le_mul_of_nonneg_left hsmall hA.le
    rw [hid] at hd'
    nlinarith [mul_lt_mul_of_pos_left hb hxpos]
  · exact le_trans (normalized_budget_le hxpos hd hA.le hsmall) hmarg.le

theorem gap_impossible_of_feasible_budget {n s m : ℕ} (hn : 0 < n) {ω z : ℝ}
    (hw : 1 < ω) (hω : ω ^ n = 2) (hgap : 0 < ω ^ s - 3)
    (hupper : ω ^ s - 3 ≤ 2 * z ^ m)
    (hlower : 1 / (484 * (n : ℝ) ^ 14) ≤
      (s : ℝ) * Real.log 2 - (n : ℝ) * Real.log 3)
    (hmargin : 2 * (n : ℝ) ^ 15 * z ^ m ≤ 3 / 484) : False := by
  have hlog := RankDifferenceSupport.log_form_lt_scaled_gap hn hw hω hgap
  have hp : (0 : ℝ) < (n : ℝ) ^ 14 := pow_pos (by exact_mod_cast hn) _
  have hlow : 3 / 484 < (n : ℝ) ^ 15 * (ω ^ s - 3) := by
    have hh : 3 / (484 * (n : ℝ) ^ 14) < (n : ℝ) * (ω ^ s - 3) := by
      have hh := lt_of_le_of_lt hlower hlog
      have hh' := mul_lt_mul_of_pos_left hh (by norm_num : (0 : ℝ) < 3)
      convert hh' using 1 <;> ring
    have hh' := mul_lt_mul_of_pos_right hh hp
    have he : 3 / (484 * (n : ℝ) ^ 14) * (n : ℝ) ^ 14 = 3 / 484 := by
      field_simp
    rw [he] at hh'
    convert hh' using 1; ring
  have hu := mul_le_mul_of_nonneg_left hupper (pow_nonneg (Nat.cast_nonneg n) 15)
  nlinarith

#print axioms dyadic_root_step_le
#print axioms dyadic_root_factor_le
#print axioms exists_fixed_stage
#print axioms normalized_budget_le
#print axioms eventually_feasible_budget
#print axioms gap_impossible_of_feasible_budget

end CollatzConjecture.PeriodicRank
