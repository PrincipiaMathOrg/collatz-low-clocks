import Mathlib

/-!
The matrix/table/run hypotheses below are explicit. This module proves the
reset, chronological induction and population-consumer logic, not the external
Padé bounds or a Lean theorem about all actual Collatz cycles.
-/
namespace CollatzConjecture.TrueTroughEnvelope

/-- A threshold on BOTH endpoints is handled by two low branches and one
matrix branch. No eventual-high assumption is made. -/
theorem reset_matrix_bound (x y D H A w : ℝ)
    (hD : 1 ≤ D) (hH : 0 ≤ H) (hx : x ≤ A) (hw : 0 ≤ w)
    (he : y ≤ D * x) (hm : H ≤ x → H ≤ y → y ≤ w * x) :
    y ≤ max (D * H) (w * A) := by
  by_cases hxh : x < H
  · exact le_trans (le_trans he (mul_le_mul_of_nonneg_left hxh.le (by linarith)))
      (le_max_left _ _)
  by_cases hyh : y < H
  · have hhd : H ≤ D * H := by nlinarith
    exact le_trans (le_trans hyh.le hhd) (le_max_left _ _)
  exact le_trans (le_trans (hm (le_of_not_gt hxh) (le_of_not_gt hyh))
    (mul_le_mul_of_nonneg_left hx hw)) (le_max_right _ _)

/-- The cofactor identity charges an actual rise, instead of charging the
entire height of every shortcut minimum. -/
theorem odd_rise_reward (height cofactor κ α a : ℝ)
    (hh : 0 ≤ height) (hid : κ + cofactor = height)
    (hco : cofactor = α * height) (ha : a ≤ α) :
    κ ≤ (1 - a) * height := by
  have := mul_le_mul_of_nonneg_right ha hh
  nlinarith

/-- The certificate may select a raw bound, elementary bound, or one of
several threshold matrices at each chronological position and state.
The predecessor can be ANY earlier true trough. -/
theorem true_trough_height_bound {ι τ : Type*}
    (m : ℕ) (height Y : ℕ → ℝ) (trough : ℕ → Prop)
    (edge : ℕ → ℕ → Prop) (state : ℕ → ι) (F : ℕ → ι → ℝ)
    (D : ℝ) (H : τ → ℝ) (W : τ → ι → ι → ℝ)
    (hD : 1 ≤ D) (hH : ∀ t, 0 ≤ H t) (hW : ∀ t i k, 0 ≤ W t i k)
    (hroot : height 0 ≤ F 0 (state 0))
    (hraw : ∀ j, j < m → height j ≤ Y j)
    (hprev : ∀ j, 0 < j → j < m → trough j →
      ∃ b, b < j ∧ trough b ∧ edge b j)
    (helem : ∀ b j, edge b j → height j ≤ D * height b)
    (hmatrix : ∀ t b j, edge b j → H t ≤ height b → H t ≤ height j →
      height j ≤ W t (state b) (state j) * height b)
    (hcert : ∀ j, 0 < j → j < m → ∀ k,
      (Y j ≤ F j k) ∨
      (∀ b, b < j → ∀ i, D * F b i ≤ F j k) ∨
      (∃ t, D * H t ≤ F j k ∧
        ∀ b, b < j → ∀ i, W t i k * F b i ≤ F j k)) :
    ∀ j, j < m → trough j → height j ≤ F j (state j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj ht
    by_cases hz : j = 0
    · simpa [hz] using hroot
    have hpos : 0 < j := Nat.pos_of_ne_zero hz
    rcases hcert j hpos hj (state j) with hr | he | ⟨t, hreset, hmat⟩
    · exact le_trans (hraw j hj) hr
    · obtain ⟨b, hbj, htb, heb⟩ := hprev j hpos hj ht
      have hb := ih b hbj (lt_trans hbj hj) htb
      calc
        height j ≤ D * height b := helem b j heb
        _ ≤ D * F b (state b) := mul_le_mul_of_nonneg_left hb (by linarith)
        _ ≤ F j (state j) := he b hbj (state b)
    · obtain ⟨b, hbj, htb, heb⟩ := hprev j hpos hj ht
      have hb := ih b hbj (lt_trans hbj hj) htb
      have hh := reset_matrix_bound (height b) (height j) D (H t)
        (F b (state b)) (W t (state b) (state j)) hD (hH t) hb
        (hW t (state b) (state j)) (helem b j heb) (hmatrix t b j heb)
      exact le_trans hh (max_le hreset (hmat b hbj (state b)))

/-- True troughs use their state reward; every other shortcut minimum has
rise one. The assertion about actual shortcut minima is an explicit input. -/
theorem odd_population_bound {ι : Type*}
    (m : ℕ) (height κ R : ℕ → ℝ) (trough : ℕ → Prop)
    (state : ℕ → ι) (F : ℕ → ι → ℝ) (reward : ι → ℝ)
    (hheight : ∀ j, j < m → trough j → height j ≤ F j (state j))
    (hr : ∀ i, 0 ≤ reward i)
    (htrue : ∀ j, j < m → trough j → κ j ≤ reward (state j) * height j)
    (hinterior : ∀ j, j < m → ¬trough j → κ j ≤ 1)
    (hone : ∀ j, j < m → 1 ≤ R j)
    (hcharge : ∀ j, j < m → ∀ i, reward i * F j i ≤ R j) :
    ∀ j, j < m → κ j ≤ R j := by
  intro j hj
  by_cases ht : trough j
  · exact le_trans (htrue j hj ht) (le_trans
      (mul_le_mul_of_nonneg_left (hheight j hj ht) (hr (state j)))
      (hcharge j hj (state j)))
  · exact le_trans (hinterior j hj ht) (hone j hj)

/-- The last incoming-rise cap is used once, without capping earlier rises. -/
theorem population_exclusion (m : ℕ) (κ R : ℕ → ℝ) (K C : ℝ)
    (hR : ∀ j, j < m → κ j ≤ R j) (hcap : κ (m - 1) ≤ C)
    (hK : ∑ j ∈ Finset.range m, κ j = K)
    (hbudget : (∑ j ∈ Finset.range m,
      if j = m - 1 then min (R j) C else R j) < K) : False := by
  have hsum : (∑ j ∈ Finset.range m, κ j) ≤
      ∑ j ∈ Finset.range m, if j = m - 1 then min (R j) C else R j := by
    apply Finset.sum_le_sum
    intro j hj
    have hr := hR j (Finset.mem_range.mp hj)
    split_ifs with heq
    · exact le_min hr (heq ▸ hcap)
    · exact hr
  rw [hK] at hsum
  exact (not_lt_of_ge hsum) hbudget

#print axioms reset_matrix_bound
#print axioms odd_rise_reward
#print axioms true_trough_height_bound
#print axioms odd_population_bound
#print axioms population_exclusion
end CollatzConjecture.TrueTroughEnvelope
