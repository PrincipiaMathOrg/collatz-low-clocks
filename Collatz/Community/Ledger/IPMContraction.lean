import Mathlib

/-! IPM contraction-with-defect + gamma control + coarse/fine TV toy
(delegate lean-98e7938c41a4; sources thinking-f n-33682bb2e8,
n-376288d1d4; toy rationals from audit/verify_thinking_f_eta_estimand.py).

Abstract, no census constants.  `D` is any number bounding
`|sum_x (mu x - nu x) * h x|` for every `h` in the class `F` (so `D` may
be taken to be `d_F mu nu` when that supremum is finite).  Approximate
adjoint invariance: for every `f` in `F` there are `h` in `F` and a
residual `r` with `K*f = eta * h + r` pointwise and `|r| <= delta`.
Then the pushed laws satisfy the same `F`-bound with `eta * D + 2 * delta`,
for sub-probability `mu`, `nu`.

Correction to the delegate's gamma statement: `|gamma mu - gamma nu| <=
2 * D / S` is false as stated without a size hypothesis on `nu g`
(counterexample `muG = nuG = 100`, `muS = 101/100`, `nuS = S = 1`,
`D = 1/100`: difference `100/101 > 2/100`); the general bound proved
here is `D / muS + |nuG| * D / (muS * nuS)`, and the `2 * D / S` form
follows under the explicit extra hypothesis `|nuG| <= nuS`
(i.e. `|gamma nu| <= 1`) with `muS, nuS >= S > 0`.

Consumer: uniform-gamma closure typing on the persistence route; the
coarse-TV eta was falsified (n-9df2702ad5) and the IPM is the proposed
closing metric.  No census eta/delta values are asserted here. -/

namespace IPMContraction

variable {X : Type*} [Fintype X]

/-- Pushforward of a law `mu` through a kernel `K`. -/
def push (K : X → X → ℝ) (mu : X → ℝ) : X → ℝ :=
  fun y => ∑ x, mu x * K x y

/-- Contraction-with-defect: approximate adjoint invariance of `F` under
`K` (factor `eta`, defect `delta`) turns an `F`-bound `D` for `mu, nu`
into the bound `eta * D + 2 * delta` for the pushed laws. -/
theorem contraction {F : Set (X → ℝ)} {K : X → X → ℝ}
    {eta delta D : ℝ} {mu nu : X → ℝ}
    (heta : 0 ≤ eta) (hdelta : 0 ≤ delta)
    (hmu : ∀ x, 0 ≤ mu x) (hnu : ∀ x, 0 ≤ nu x)
    (hmusum : ∑ x, mu x ≤ 1) (hnusum : ∑ x, nu x ≤ 1)
    (hD : ∀ h ∈ F, |∑ x, (mu x - nu x) * h x| ≤ D)
    (happrox : ∀ f ∈ F, ∃ h ∈ F, ∃ r : X → ℝ,
      (∀ x, (∑ y, K x y * f y) = eta * h x + r x) ∧ ∀ x, |r x| ≤ delta) :
    ∀ f ∈ F, |∑ y, (push K mu y - push K nu y) * f y| ≤ eta * D + 2 * delta := by
  intro f hf
  obtain ⟨h, hhF, r, hr_eq, hr_le⟩ := happrox f hf
  have key : (∑ y, (push K mu y - push K nu y) * f y)
      = ∑ x, (mu x - nu x) * (∑ y, K x y * f y) := by
    calc (∑ y, (push K mu y - push K nu y) * f y)
        = ∑ y, ∑ x, (mu x - nu x) * (K x y * f y) := by
          apply Finset.sum_congr rfl
          intro y _
          simp only [push]
          rw [sub_mul, Finset.sum_mul, Finset.sum_mul,
            ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro x _
          ring
      _ = ∑ x, ∑ y, (mu x - nu x) * (K x y * f y) := Finset.sum_comm
      _ = ∑ x, (mu x - nu x) * (∑ y, K x y * f y) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
  have split : (∑ x, (mu x - nu x) * (∑ y, K x y * f y))
      = eta * (∑ x, (mu x - nu x) * h x) + ∑ x, (mu x - nu x) * r x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [hr_eq x]
    ring
  have hres : |∑ x, (mu x - nu x) * r x| ≤ 2 * delta := by
    calc |∑ x, (mu x - nu x) * r x|
        ≤ ∑ x, |(mu x - nu x) * r x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, (mu x + nu x) * delta := by
          apply Finset.sum_le_sum
          intro x _
          rw [abs_mul]
          have h1 : |mu x - nu x| ≤ mu x + nu x := by
            rw [abs_le]
            constructor <;> linarith [hmu x, hnu x]
          exact mul_le_mul h1 (hr_le x) (abs_nonneg _)
            (by linarith [hmu x, hnu x])
      _ = (∑ x, mu x + ∑ x, nu x) * delta := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib]
      _ ≤ 2 * delta := by
          have hsum : ∑ x, mu x + ∑ x, nu x ≤ 2 := by linarith
          nlinarith [hdelta, hsum]
  rw [key, split]
  calc |eta * (∑ x, (mu x - nu x) * h x) + ∑ x, (mu x - nu x) * r x|
      ≤ |eta * (∑ x, (mu x - nu x) * h x)| + |∑ x, (mu x - nu x) * r x| :=
        abs_add_le _ _
    _ ≤ eta * D + 2 * delta := by
        have hmain : |eta * (∑ x, (mu x - nu x) * h x)| ≤ eta * D := by
          rw [abs_mul, abs_of_nonneg heta]
          exact mul_le_mul_of_nonneg_left (hD h hhF) heta
        linarith [hmain, hres]

/-- Invariant ball: a discrepancy sequence contracting by `eta < 1` with
defect `2 * delta` per step stays below any radius `R` with
`2 * delta ≤ (1 - eta) * R` once it starts below `R`. -/
theorem invariant_ball {eta delta R : ℝ} {D : ℕ → ℝ}
    (heta0 : 0 ≤ eta) (heta1 : eta < 1)
    (hR : 2 * delta ≤ (1 - eta) * R) (h0 : D 0 ≤ R)
    (hstep : ∀ n, D (n + 1) ≤ eta * D n + 2 * delta) :
    ∀ n, D n ≤ R := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
      calc D (n + 1) ≤ eta * D n + 2 * delta := hstep n
        _ ≤ eta * R + (1 - eta) * R := by
            have hmul := mul_le_mul_of_nonneg_left ih heta0
            linarith
        _ = R := by ring

/-- Geometric form: with `R = 2 * delta / (1 - eta)`, the discrepancy is
at most `eta ^ n * D 0 + R * (1 - eta ^ n)`. -/
theorem geometric_bound {eta delta : ℝ} {D : ℕ → ℝ}
    (heta0 : 0 ≤ eta) (heta1 : eta < 1)
    (hstep : ∀ n, D (n + 1) ≤ eta * D n + 2 * delta) :
    ∀ n, D n ≤ eta ^ n * D 0 + (2 * delta / (1 - eta)) * (1 - eta ^ n) := by
  intro n
  set R := 2 * delta / (1 - eta) with hRdef
  have hR : (1 - eta) * R = 2 * delta := by
    have hne : (1 - eta) ≠ 0 := by linarith
    rw [hRdef]
    field_simp
  induction n with
  | zero => simp
  | succ n ih =>
      calc D (n + 1) ≤ eta * D n + 2 * delta := hstep n
        _ ≤ eta * (eta ^ n * D 0 + R * (1 - eta ^ n)) + (1 - eta) * R := by
            have hmul := mul_le_mul_of_nonneg_left ih heta0
            linarith [hR]
        _ = eta ^ (n + 1) * D 0 + R * (1 - eta ^ (n + 1)) := by
            rw [pow_succ]
            ring

/-- Gamma control, general form: if `g, s` pairings of `mu, nu` differ by
at most `D` and the `s`-pairings are positive, then the ratios differ by
at most `D / muS + |nuG| * D / (muS * nuS)`. -/
theorem gamma_bound_general {muG nuG muS nuS D : ℝ}
    (hDg : |muG - nuG| ≤ D) (hDs : |muS - nuS| ≤ D)
    (hmuS : 0 < muS) (hnuS : 0 < nuS) :
    |muG / muS - nuG / nuS| ≤ D / muS + |nuG| * D / (muS * nuS) := by
  have hident : muG / muS - nuG / nuS
      = (muG - nuG) / muS + nuG * (nuS - muS) / (muS * nuS) := by
    have e1 : muS ≠ 0 := ne_of_gt hmuS
    have e2 : nuS ≠ 0 := ne_of_gt hnuS
    field_simp
    ring
  rw [hident]
  calc |(muG - nuG) / muS + nuG * (nuS - muS) / (muS * nuS)|
      ≤ |(muG - nuG) / muS| + |nuG * (nuS - muS) / (muS * nuS)| := abs_add_le _ _
    _ ≤ D / muS + |nuG| * D / (muS * nuS) := by
        have h1 : |(muG - nuG) / muS| ≤ D / muS := by
          rw [abs_div, abs_of_pos hmuS]
          exact div_le_div_of_nonneg_right hDg hmuS.le
        have h2 : |nuG * (nuS - muS) / (muS * nuS)|
            ≤ |nuG| * D / (muS * nuS) := by
          rw [abs_div, abs_mul, abs_of_pos (mul_pos hmuS hnuS)]
          have hDs' : |nuS - muS| ≤ D := by
            rw [abs_sub_comm] at hDs
            exact hDs
          have hnum : |nuG| * |nuS - muS| ≤ |nuG| * D :=
            mul_le_mul_of_nonneg_left hDs' (abs_nonneg _)
          exact div_le_div_of_nonneg_right hnum (mul_pos hmuS hnuS).le
        linarith [h1, h2]

/-- Gamma control, `2 * D / S` form, under the explicit extra hypothesis
`|nuG| ≤ nuS` (see header correction) and `muS, nuS ≥ S > 0`. -/
theorem gamma_bound {muG nuG muS nuS D S : ℝ}
    (hDg : |muG - nuG| ≤ D) (hDs : |muS - nuS| ≤ D)
    (hS : 0 < S) (hmuS : S ≤ muS) (hnuS : S ≤ nuS)
    (hD : 0 ≤ D) (hgamma : |nuG| ≤ nuS) :
    |muG / muS - nuG / nuS| ≤ 2 * D / S := by
  have hmuS' : 0 < muS := lt_of_lt_of_le hS hmuS
  have hnuS' : 0 < nuS := lt_of_lt_of_le hS hnuS
  calc |muG / muS - nuG / nuS|
      ≤ D / muS + |nuG| * D / (muS * nuS) :=
        gamma_bound_general hDg hDs hmuS' hnuS'
    _ ≤ D / S + D / S := by
        have h1 : D / muS ≤ D / S :=
          div_le_div_of_nonneg_left hD hS hmuS
        have h2 : |nuG| * D / (muS * nuS) ≤ D / S := by
          have hfact : |nuG| * D / (muS * nuS) = (|nuG| / nuS) * (D / muS) := by
            have e1 : muS ≠ 0 := ne_of_gt hmuS'
            have e2 : nuS ≠ 0 := ne_of_gt hnuS'
            field_simp
          rw [hfact]
          calc (|nuG| / nuS) * (D / muS) ≤ 1 * (D / S) :=
                mul_le_mul ((div_le_one hnuS').mpr hgamma) h1
                  (div_nonneg hD (le_of_lt hmuS')) zero_le_one
            _ = D / S := one_mul _
        linarith [h1, h2]
    _ = 2 * D / S := by ring

/-- Coarse/fine toy laws on four fine states (cells `{0,1}`, `{2,3}`),
exact rationals from the thinking-f script. -/
noncomputable def toyMu : Fin 4 → ℝ := ![51 / 100, 0, 49 / 100, 0]

noncomputable def toyNu : Fin 4 → ℝ := ![0, 49 / 100, 0, 51 / 100]

/-- Toy kernel action: deterministic part sends cell reps `0,2` to `0` and
`1,3` to `2`, then mixes `1/2` with the uniform fine law. -/
noncomputable def toyK (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(p 0 + p 2) / 2 + 1 / 8, 1 / 8, (p 1 + p 3) / 2 + 1 / 8, 1 / 8]

/-- Total variation distance (half the `L1` distance) on `Fin 4`. -/
noncomputable def tv4 (p q : Fin 4 → ℝ) : ℝ :=
  (∑ i, |p i - q i|) / 2

/-- Coarsening to the two cells `{0,1}`, `{2,3}`. -/
noncomputable def coarse (p : Fin 4 → ℝ) : Fin 2 → ℝ := ![p 0 + p 1, p 2 + p 3]

noncomputable def tv2 (p q : Fin 2 → ℝ) : ℝ :=
  (∑ i, |p i - q i|) / 2

/-- Toy: coarse TV starts at `1/50` and ends at `1/2` (ratio `25`), while
fine TV contracts from `1` to `1/2` (factor `1/2`).  Coarse ratio `> 1`
is within-cell composition amplification, not a fine-kernel failure. -/
theorem toy_coarse_fine :
    tv2 (coarse toyMu) (coarse toyNu) = 1 / 50
      ∧ tv2 (coarse (toyK toyMu)) (coarse (toyK toyNu)) = 1 / 2
      ∧ tv4 toyMu toyNu = 1
      ∧ tv4 (toyK toyMu) (toyK toyNu) = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [tv2, tv4, coarse, toyMu, toyNu, toyK, Fin.sum_univ_two,
      Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_three] <;>
    norm_num

end IPMContraction
