import Mathlib

namespace CollatzConjecture.SturmianSurvivors

/-- Local clock step on `[0, 1)`: `1` when `θ ≥ 1 - α`, else `2`. -/
noncomputable def stepB (α θ : ℝ) : ℕ :=
  if 1 - α ≤ θ then 1 else 2

/-- Fractional phase `θ_j = fract(j * (2 - α))`. -/
noncomputable def theta (α : ℝ) (j : ℤ) : ℝ :=
  Int.fract ((j : ℝ) * (2 - α))

/-- The 3-interval backward rounding orbit for `d₀ = 3`. -/
noncomputable def D3 (α θ : ℝ) : ℕ :=
  if θ < α then 3 else if θ < 2 * α then 4 else 5

/-- The 5-interval backward rounding orbit for `d₀ = 5`. -/
noncomputable def D5 (α θ : ℝ) : ℕ :=
  if θ < 3 * α - 1 then 5
  else if θ < α then 6
  else if θ < 4 * α - 1 then 7
  else if θ < 2 * α then 8
  else 9

/-- Signed remainder `η_j = 2^{b(θ_{j+1})} * D(θ_{j+1}) - 3 * D(θ_j)`. -/
noncomputable def eta (α : ℝ) (D : ℝ → ℕ) (j : ℤ) : ℤ :=
  (2 ^ stepB α (theta α (j + 1)) : ℤ) * (D (theta α (j + 1)) : ℤ) -
    3 * (D (theta α j) : ℤ)

private lemma fract_add_int_eq (x : ℝ) (k : ℤ) :
    Int.fract (x + (k : ℝ)) = Int.fract x := by
  rw [Int.fract, Int.fract, Int.floor_add_intCast]
  push_cast
  ring

private lemma fract_fract_add (x y : ℝ) :
    Int.fract (Int.fract x + y) = Int.fract (x + y) := by
  have h : Int.fract x + y = x + y + ((-⌊x⌋ : ℤ) : ℝ) := by
    rw [Int.fract]
    push_cast
    ring
  rw [h, fract_add_int_eq]

private lemma theta_prev (α : ℝ) (j : ℤ) :
    theta α j = Int.fract (theta α (j + 1) + α) := by
  unfold theta
  rw [fract_fract_add]
  have h : ((j + 1 : ℤ) : ℝ) * (2 - α) + α = (j : ℝ) * (2 - α) + ((2 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h, fract_add_int_eq]

private lemma theta_next (α : ℝ) (j : ℤ) :
    theta α (j + 2) = Int.fract (theta α (j + 1) - α) := by
  unfold theta
  have hsub : Int.fract (((j + 1 : ℤ) : ℝ) * (2 - α)) - α =
      Int.fract (((j + 1 : ℤ) : ℝ) * (2 - α)) + (-α) := by ring
  rw [hsub, fract_fract_add]
  have h : ((j + 1 : ℤ) : ℝ) * (2 - α) + (-α) = ((j + 2 : ℤ) : ℝ) * (2 - α) + ((-2 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h, fract_add_int_eq]

private lemma fract_add_of_bounds {θ α : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hα0 : 0 < α) (hα1 : α < 1) :
    Int.fract (θ + α) = if 1 - α ≤ θ then θ + α - 1 else θ + α := by
  split_ifs with h
  · have h1 : 0 ≤ θ + α - 1 := by linarith
    have h2 : θ + α - 1 < 1 := by linarith
    have : θ + α = (θ + α - 1) + ((1 : ℤ) : ℝ) := by push_cast; ring
    rw [this, fract_add_int_eq, Int.fract_eq_self.mpr ⟨h1, h2⟩]
    push_cast; ring
  · exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

private lemma fract_sub_of_bounds {θ α : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hα0 : 0 < α) (hα1 : α < 1) :
    Int.fract (θ - α) = if α ≤ θ then θ - α else θ - α + 1 := by
  split_ifs with h
  · exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  · have h1 : 0 ≤ θ - α + 1 := by linarith
    have h2 : θ - α + 1 < 1 := by linarith
    have : θ - α = (θ - α + 1) + ((-1 : ℤ) : ℝ) := by push_cast; ring
    rw [this, fract_add_int_eq, Int.fract_eq_self.mpr ⟨h1, h2⟩]
    push_cast; ring

/-- Bounds `2/5 < 2 - log 3 / log 2 < 1/2` from `2^3 < 3^2` and `3^5 < 2^8`. -/
theorem alpha_log_bounds :
    2 / 5 < 2 - Real.log 3 / Real.log 2 ∧ 2 - Real.log 3 / Real.log 2 < 1 / 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhi : (3 : ℝ) / 2 < Real.log 3 / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num) hlog2]
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 3)
      (by norm_num : (2 : ℝ) ^ 3 < (3 : ℝ) ^ 2)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  have hlo : Real.log 3 / Real.log 2 < (8 : ℝ) / 5 := by
    rw [div_lt_div_iff₀ hlog2 (by norm_num)]
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < (3 : ℝ) ^ 5)
      (by norm_num : (3 : ℝ) ^ 5 < (2 : ℝ) ^ 8)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  constructor <;> linarith

/-- `D3` starts at `3`. -/
theorem D3_zero {α : ℝ} (hα0 : 0 < α) : D3 α (theta α 0) = 3 := by
  unfold theta D3
  simp [hα0]

/-- `D5` starts at `5`. -/
theorem D5_zero {α : ℝ} (hα0 : 2 / 5 < α) : D5 α (theta α 0) = 5 := by
  have hpos : 0 < 3 * α - 1 := by linarith
  unfold theta D5
  simp [hpos]

/-- For every `α ∈ (1/3, 1/2)` and every `j : ℤ`, `D3` satisfies `η_j ∈ {-1, 0, 1}`. -/
theorem D3_eta_mem {α : ℝ} (hlo : 1 / 3 < α) (hhi : α < 1 / 2) (j : ℤ) :
    eta α (D3 α) j ∈ ({-1, 0, 1} : Set ℤ) := by
  set θ := theta α (j + 1)
  have hθ0 : 0 ≤ θ := Int.fract_nonneg _
  have hθ1 : θ < 1 := Int.fract_lt_one _
  have hp : theta α j = if 1 - α ≤ θ then θ + α - 1 else θ + α := by
    rw [theta_prev α j, fract_add_of_bounds hθ0 hθ1 (by linarith) (by linarith)]
  unfold eta stepB D3
  rw [hp]
  change (2 ^ (if 1 - α ≤ θ then 1 else 2) : ℤ) *
      (if θ < α then 3 else if θ < 2 * α then 4 else 5 : ℕ) -
      3 * (if (if 1 - α ≤ θ then θ + α - 1 else θ + α) < α then 3
           else if (if 1 - α ≤ θ then θ + α - 1 else θ + α) < 2 * α then 4 else 5 : ℕ) ∈
      ({-1, 0, 1} : Set ℤ)
  split_ifs <;> norm_num <;> linarith

/-- For every `α ∈ (1/3, 1/2)` and every `j : ℤ`, `D3` satisfies the collision rule. -/
theorem D3_collision {α : ℝ} (hlo : 1 / 3 < α) (hhi : α < 1 / 2) (j : ℤ)
    (hb : stepB α (theta α (j + 1)) = 1) :
    eta α (D3 α) j * eta α (D3 α) (j + 1) ≠ -1 := by
  set θ := theta α (j + 1)
  have hθ0 : 0 ≤ θ := Int.fract_nonneg _
  have hθ1 : θ < 1 := Int.fract_lt_one _
  have h1α : 1 - α ≤ θ := by
    unfold stepB at hb
    by_contra h
    rw [ite_eq_right h] at hb
    omega
  have hp : theta α j = θ + α - 1 := by
    rw [theta_prev α j, fract_add_of_bounds hθ0 hθ1 (by linarith) (by linarith), ite_eq_left h1α]
  have hn : theta α (j + 2) = θ - α := by
    rw [theta_next α j, fract_sub_of_bounds hθ0 hθ1 (by linarith) (by linarith),
        ite_eq_left (by linarith)]
  have hb2 : stepB α (theta α (j + 2)) = 2 := by
    unfold stepB
    rw [hn, ite_eq_right (by linarith)]
  unfold eta
  have h11 : j + 1 + 1 = j + 2 := by omega
  rw [h11, hb, hb2, hp, hn]
  unfold D3
  split_ifs <;> norm_num

/-- For every `α ∈ (2/5, 1/2)` and every `j : ℤ`, `D5` satisfies `η_j ∈ {-1, 0, 1}`. -/
theorem D5_eta_mem {α : ℝ} (hlo : 2 / 5 < α) (hhi : α < 1 / 2) (j : ℤ) :
    eta α (D5 α) j ∈ ({-1, 0, 1} : Set ℤ) := by
  set θ := theta α (j + 1)
  have hθ0 : 0 ≤ θ := Int.fract_nonneg _
  have hθ1 : θ < 1 := Int.fract_lt_one _
  have hp : theta α j = if 1 - α ≤ θ then θ + α - 1 else θ + α := by
    rw [theta_prev α j, fract_add_of_bounds hθ0 hθ1 (by linarith) (by linarith)]
  unfold eta stepB D5
  rw [hp]
  change (2 ^ (if 1 - α ≤ θ then 1 else 2) : ℤ) *
      (if θ < 3 * α - 1 then 5 else if θ < α then 6 else if θ < 4 * α - 1 then 7 else if θ < 2 * α then 8 else 9 : ℕ) -
      3 * (if (if 1 - α ≤ θ then θ + α - 1 else θ + α) < 3 * α - 1 then 5
           else if (if 1 - α ≤ θ then θ + α - 1 else θ + α) < α then 6
           else if (if 1 - α ≤ θ then θ + α - 1 else θ + α) < 4 * α - 1 then 7
           else if (if 1 - α ≤ θ then θ + α - 1 else θ + α) < 2 * α then 8 else 9 : ℕ) ∈
      ({-1, 0, 1} : Set ℤ)
  split_ifs <;> norm_num <;> linarith

/-- For every `α ∈ (2/5, 1/2)` and every `j : ℤ`, `D5` satisfies the collision rule. -/
theorem D5_collision {α : ℝ} (hlo : 2 / 5 < α) (hhi : α < 1 / 2) (j : ℤ)
    (hb : stepB α (theta α (j + 1)) = 1) :
    eta α (D5 α) j * eta α (D5 α) (j + 1) ≠ -1 := by
  set θ := theta α (j + 1)
  have hθ0 : 0 ≤ θ := Int.fract_nonneg _
  have hθ1 : θ < 1 := Int.fract_lt_one _
  have h1α : 1 - α ≤ θ := by
    unfold stepB at hb
    by_contra h
    rw [ite_eq_right h] at hb
    omega
  have hp : theta α j = θ + α - 1 := by
    rw [theta_prev α j, fract_add_of_bounds hθ0 hθ1 (by linarith) (by linarith), ite_eq_left h1α]
  have hn : theta α (j + 2) = θ - α := by
    rw [theta_next α j, fract_sub_of_bounds hθ0 hθ1 (by linarith) (by linarith),
        ite_eq_left (by linarith)]
  have hb2 : stepB α (theta α (j + 2)) = 2 := by
    unfold stepB
    rw [hn, ite_eq_right (by linarith)]
  unfold eta
  have h11 : j + 1 + 1 = j + 2 := by omega
  rw [h11, hb, hb2, hp, hn]
  unfold D5
  split_ifs <;> norm_num

end CollatzConjecture.SturmianSurvivors
