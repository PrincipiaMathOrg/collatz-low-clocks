import Mathlib.Tactic

/-!
# E frontier cost pricing (abstract reals)

For `E a b = (10 + 10 * a) / (1 - b)` with `b < 1` and `T > 10`:
the sublevel set `E a b ≤ T` is exactly the linear half-plane
`10 * a + T * b ≤ T - 10`; the quadratic (least-squares) projection of
`(a₀, b₀)` onto the frontier line moves by
`da = 10 * D / (100 + T^2)`, `db = T * D / (100 + T^2)` where
`D = 10 * a₀ + T * b₀ - (T - 10)`, lands on the frontier, and is the
closest frontier point; and `E` is monotone in each argument on its
domain (monotonicity in `b` needs `a ≥ -1`, since for `10 + 10 * a < 0`
increasing `b` makes `E` more negative; landing on `E = T` needs the
projected `b₀ - db < 1`, since at `b = 1` the quotient is undefined).
No census identification or persistence is proved.
-/

namespace EFrontierCostPricing

/-- The frontier cost function. -/
noncomputable def E (a b : ℝ) : ℝ := (10 + 10 * a) / (1 - b)

/-- (1) Frontier characterization: for `b < 1`,
`E a b ≤ T ↔ 10 * a + T * b ≤ T - 10`. -/
theorem E_le_iff {a b T : ℝ} (hb : b < 1) :
    E a b ≤ T ↔ 10 * a + T * b ≤ T - 10 := by
  unfold E
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - b)]
  constructor <;> intro h <;> linarith

/-- Frontier equality form: for `b < 1`,
`E a b = T ↔ 10 * a + T * b = T - 10`. -/
theorem E_eq_iff {a b T : ℝ} (hb : b < 1) :
    E a b = T ↔ 10 * a + T * b = T - 10 := by
  unfold E
  rw [div_eq_iff (ne_of_gt (by linarith : (0 : ℝ) < 1 - b))]
  constructor <;> intro h <;> linarith

/-- The signed frontier excess `D = 10 * a₀ + T * b₀ - (T - 10)`. -/
noncomputable def D (a₀ b₀ T : ℝ) : ℝ := 10 * a₀ + T * b₀ - (T - 10)

/-- Quadratic projection step in `a`. -/
noncomputable def da (a₀ b₀ T : ℝ) : ℝ := 10 * D a₀ b₀ T / (100 + T ^ 2)

/-- Quadratic projection step in `b`; note `db / da = T / 10` when
`D ≠ 0`. -/
noncomputable def db (a₀ b₀ T : ℝ) : ℝ := T * D a₀ b₀ T / (100 + T ^ 2)

/-- The projected point lies on the frontier line. -/
theorem projection_on_frontier (a₀ b₀ T : ℝ) :
    10 * (a₀ - da a₀ b₀ T) + T * (b₀ - db a₀ b₀ T) = T - 10 := by
  unfold da db D
  field_simp
  ring

/-- (2a) The projected point satisfies `E = T`, provided its
`b`-coordinate is still `< 1` (necessary: at `b = 1` the quotient
defining `E` is undefined). -/
theorem projection_E_eq {a₀ b₀ T : ℝ} (hb : b₀ - db a₀ b₀ T < 1) :
    E (a₀ - da a₀ b₀ T) (b₀ - db a₀ b₀ T) = T :=
  (E_eq_iff hb).mpr (projection_on_frontier a₀ b₀ T)

/-- Squared distance moved by the projection. -/
theorem projection_dist_sq (a₀ b₀ T : ℝ) :
    da a₀ b₀ T ^ 2 + db a₀ b₀ T ^ 2
      = D a₀ b₀ T ^ 2 / (100 + T ^ 2) := by
  unfold da db
  field_simp
  ring

/-- (2b) Minimality: among all frontier points `(a, b)` with
`10 * a + T * b = T - 10`, the projection is closest to `(a₀, b₀)`. -/
theorem projection_minimal {a₀ b₀ T a b : ℝ}
    (hfront : 10 * a + T * b = T - 10) :
    da a₀ b₀ T ^ 2 + db a₀ b₀ T ^ 2
      ≤ (a₀ - a) ^ 2 + (b₀ - b) ^ 2 := by
  rw [projection_dist_sq]
  have hD : D a₀ b₀ T = 10 * (a₀ - a) + T * (b₀ - b) := by
    unfold D; linarith
  have hpos : (0 : ℝ) < 100 + T ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  have hcauchy :
      (10 * (a₀ - a) + T * (b₀ - b)) ^ 2
        ≤ (100 + T ^ 2) * ((a₀ - a) ^ 2 + (b₀ - b) ^ 2) := by
    have h := sq_nonneg (10 * (b₀ - b) - T * (a₀ - a))
    nlinarith [h]
  rw [hD]
  linarith [hcauchy]

/-- Ratio of the projection steps: `db = (T / 10) * da`. -/
theorem db_eq (a₀ b₀ T : ℝ) :
    db a₀ b₀ T = (T / 10) * da a₀ b₀ T := by
  unfold da db
  field_simp

/-- (3a) Monotonicity in `a` for `b < 1`. -/
theorem E_mono_a {a a' b : ℝ} (hb : b < 1) (h : a ≤ a') :
    E a b ≤ E a' b := by
  unfold E
  have hpos : (0 : ℝ) < 1 - b := by linarith
  rw [div_le_div_iff₀ hpos hpos]
  nlinarith [h, hb]

/-- Strict monotonicity in `a` for `b < 1`. -/
theorem E_strictMono_a {a a' b : ℝ} (hb : b < 1) (h : a < a') :
    E a b < E a' b := by
  unfold E
  have hpos : (0 : ℝ) < 1 - b := by linarith
  rw [div_lt_div_iff₀ hpos hpos]
  nlinarith [h, hb]

/-- (3b) Monotonicity in `b`: for `a ≥ -1` (so the numerator is
nonnegative) and `b ≤ b' < 1`, `E a b ≤ E a b'`. The hypothesis
`a ≥ -1` is necessary: if `10 + 10 * a < 0`, increasing `b` makes
`E a b` strictly decrease. -/
theorem E_mono_b {a b b' : ℝ} (ha : -1 ≤ a) (hb' : b' < 1)
    (h : b ≤ b') : E a b ≤ E a b' := by
  unfold E
  have hnum : (0 : ℝ) ≤ 10 + 10 * a := by linarith
  have h1 : (0 : ℝ) < 1 - b' := by linarith
  have h2 : (0 : ℝ) < 1 - b := by linarith
  rw [div_le_div_iff₀ h2 h1]
  nlinarith [hnum, h]

/-- Guard: without `a ≥ -1`, monotonicity in `b` fails. At `a = -2`,
`E (-2) 0 = -10 > -20 = E (-2) (1/2)`. -/
theorem E_mono_b_guard : E (-2) (1 / 2) < E (-2) 0 := by
  norm_num [E]

/-- Exact numeric instance: `a₀ = 637784/1000000`,
`b₀ = 288366/1000000`, `T = 20`. The excess is `D = 53629/25000`. -/
theorem instance_D :
    D (637784 / 1000000) (288366 / 1000000) 20 = 53629 / 25000 := by
  norm_num [D]

/-- Exact numeric instance: projection steps. -/
theorem instance_steps :
    da (637784 / 1000000) (288366 / 1000000) 20 = 53629 / 1250000
      ∧ db (637784 / 1000000) (288366 / 1000000) 20 = 53629 / 625000 := by
  constructor <;> norm_num [da, db, D]

/-- Exact numeric instance: projected point and `E = 20` there. -/
theorem instance_projection :
    E (637784 / 1000000 - da (637784 / 1000000) (288366 / 1000000) 20)
        (288366 / 1000000 - db (637784 / 1000000) (288366 / 1000000) 20)
      = 20 := by
  norm_num [E, da, db, D]

/-- Exact numeric instance: squared projection distance. -/
theorem instance_dist_sq :
    da (637784 / 1000000) (288366 / 1000000) 20 ^ 2
        + db (637784 / 1000000) (288366 / 1000000) 20 ^ 2
      = 2876069641 / 312500000000 := by
  norm_num [da, db, D]

end EFrontierCostPricing
