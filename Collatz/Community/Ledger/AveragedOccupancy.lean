import Mathlib

/-!
# Averaged occupancy assembly and absolute-mass dichotomy

Standalone formalization of the two proved assembly mechanisms in think104
(`worker-w10a-think104/REPORT.md`, §§2–3), for Principia Collatz Lean part
`lean-3031eec55e73` "averaged occupancy dichotomy".  Serving
`noDivergentOrbit` / `noNontrivialCycle` via the Row314 callbacks
(occupancy); no callback claim is made here.

Setting (think104 §1): `M_t` is normalized `Psi_C` mass, `D_t` its deep
part, `epsilon_t = D_t / M_t`, and a block of length `B` contracts by
`theta(epsilon) = rho + (G - rho) * epsilon` (`rho` on shallow depth,
`G` everywhere).  Here everything is abstracted to sequences over block
starts: `M j`, `D j`, `eps j`, with the block step as a hypothesis.
The values of `rho, G` (think102: `B = 18`, `rho <= 0.9331`,
`G <= 1.2411`) and the occupancy bound itself are *not* proved here.

What is proved:

* **Averaged occupancy (think104 Theorem A, finite form).**
  `averaged_block_decay`: if `M (j+1) <= theta (eps j) * M j` for all `j`
  and the Cesaro average of `eps` over `J` blocks is at most `epsStar`,
  then `M J <= M 0 * theta epsStar ^ J`.  No uniform-in-`t` occupancy
  bound is needed; spikes are harmless if sparse.  The proof replaces
  think104's concavity of `log ∘ theta` by the tangent-line bound
  `theta e <= theta epsStar * exp (c * (e - epsStar))`,
  `c = (G - rho) / theta epsStar`, from `1 + y <= exp y`, and telescopes
  the exponentials (`block_decay_exp` is the un-averaged form).
* **Absolute-mass dichotomy (think104 Theorem B).**
  `absolute_mass_dichotomy`: if at block starts
  `D j <= delta * (K * s ^ j)` (exponential absolute deep-mass bound
  along the target curve `U j = K * s ^ j`), the crude step is
  `M (j+1) <= G * M j`, and `D j <= delta * M j` implies the contracted
  step `M (j+1) <= theta * M j` with `theta <= s`, then
  `M j <= max (M 0 / K) (G / s) * (K * s ^ j)` for all `j`.  No lower
  bound on `M` (no denominator / BAL input) is used: below the target
  curve the crude step is charged to the constant, above it the
  absolute bound converts to relative occupancy `<= delta`.
  Note: the absolute bound must be exponential at the target rate;
  polynomial decay `D_t <= C t ^ (-A)` does *not* suffice (think105
  correction to think104 §3, formalized in `DeepInjectivity.lean`).
* **Threshold arithmetic.** `theta_lt_one_of_eps_lt`: for `rho < G`,
  `theta eps < 1` iff `eps < (1 - rho) / (G - rho) = epsilon_needed`.
  Numeric instances at think102's constants are checked by `norm_num`
  as conditional arithmetic only (`theta_18_eps010`, `theta_18_eps0024`,
  `theta_16_eps010`): e.g. `0.9331 + (1.2411 - 0.9331) * 0.10 = 0.9639 < 1`.
  This does not assert those `rho, G` values; their directed-rounding
  audit is still open, and smaller `rho` must not be restated
  (mimicry guards `rho_18 >= 0.9249`, `rho_16 >= 0.9556`).

What is NOT proved: averaged/uniform occupancy or the absolute bound
themselves, `p00_L = deep_L`, the `rho, G` certificate, BAL-up, TAIL,
`N_H / W_H -> 0`, S-cover, PAIR-lite, StepOnS.  Neither
`noDivergentOrbit` nor `noNontrivialCycle` is discharged; no callback
claim is made.  Chain (think104 §6): averaged occupancy or (ABS) at
`B = 18` with `epsStar, delta <= 0.10` gives block contraction
`theta <= 0.9639`, hence `M_t` decay, PAIR-lite, and (modulo BAL-up /
TAIL / S-cover) summable `C_merge tau`, StepOnS, and via the landed
`collatz_iff_stepOnS` every positive orbit reaching `1`, which is the
input both row-314 callbacks need.  Each link above is still open.
-/

namespace CollatzConjecture.AveragedOccupancy

open Finset

/-- Block contraction factor as a function of deep occupancy:
`theta eps = rho + (G - rho) * eps` (think104 §1). -/
def theta (rho G eps : ℝ) : ℝ := rho + (G - rho) * eps

theorem theta_nonneg {rho G eps : ℝ} (hrho : 0 ≤ rho) (hG : rho ≤ G)
    (heps : 0 ≤ eps) : 0 ≤ theta rho G eps := by
  unfold theta
  have : 0 ≤ (G - rho) * eps := mul_nonneg (by linarith) heps
  linarith

/-- Threshold: `theta eps < 1` iff `eps < epsilon_needed = (1 - rho)/(G - rho)`. -/
theorem theta_lt_one_iff {rho G eps : ℝ} (hG : rho < G) :
    theta rho G eps < 1 ↔ eps < (1 - rho) / (G - rho) := by
  unfold theta
  rw [lt_div_iff₀ (by linarith : (0:ℝ) < G - rho)]
  constructor <;> intro h <;> nlinarith [h]

theorem theta_lt_one_of_eps_lt {rho G eps : ℝ} (hG : rho < G)
    (h : eps < (1 - rho) / (G - rho)) : theta rho G eps < 1 :=
  (theta_lt_one_iff hG).mpr h

/-- Tangent-line bound replacing concavity of `log ∘ theta`:
`theta e <= theta epsStar * exp (c * (e - epsStar))`,
`c = (G - rho) / theta epsStar`, from `1 + y <= exp y`. -/
theorem theta_le_thetaStar_mul_exp {rho G e epsStar : ℝ}
    (hstar : 0 < theta rho G epsStar) :
    theta rho G e ≤ theta rho G epsStar *
      Real.exp ((G - rho) / theta rho G epsStar * (e - epsStar)) := by
  have hne : theta rho G epsStar ≠ 0 := ne_of_gt hstar
  have h1 : theta rho G e
      = theta rho G epsStar * (1 + (G - rho) / theta rho G epsStar * (e - epsStar)) := by
    have h2 : theta rho G epsStar *
        ((G - rho) / theta rho G epsStar * (e - epsStar)) = (G - rho) * (e - epsStar) := by
      field_simp
    rw [mul_add, mul_one, h2]
    unfold theta
    ring
  rw [h1]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hstar)
  have h := Real.add_one_le_exp ((G - rho) / theta rho G epsStar * (e - epsStar))
  linarith

/-- Un-averaged block decay with exponential correction for the
occupancy excess over `epsStar` (think104 Theorem A, telescoped form). -/
theorem block_decay_exp {rho G epsStar : ℝ} (hrho : 0 ≤ rho) (hG : rho ≤ G)
    (hstar : 0 < theta rho G epsStar)
    {M eps : ℕ → ℝ} (hM : ∀ j, 0 ≤ M j) (heps : ∀ j, 0 ≤ eps j)
    (hstep : ∀ j, M (j + 1) ≤ theta rho G (eps j) * M j) (J : ℕ) :
    M J ≤ M 0 * theta rho G epsStar ^ J *
      Real.exp ((G - rho) / theta rho G epsStar *
        ((∑ j ∈ range J, eps j) - J * epsStar)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hthetaJ : 0 ≤ theta rho G (eps J) :=
      theta_nonneg hrho hG (heps J)
    have hboundJ : theta rho G (eps J) * M J
        ≤ (theta rho G epsStar *
            Real.exp ((G - rho) / theta rho G epsStar * (eps J - epsStar))) * M J :=
      mul_le_mul_of_nonneg_right (theta_le_thetaStar_mul_exp hstar) (hM J)
    have hexp_pos : 0 ≤ Real.exp ((G - rho) / theta rho G epsStar * (eps J - epsStar)) :=
      le_of_lt (Real.exp_pos _)
    have hM0star : 0 ≤ M 0 * theta rho G epsStar ^ J :=
      mul_nonneg (hM 0) (pow_nonneg (le_of_lt hstar) J)
    calc M (J + 1) ≤ theta rho G (eps J) * M J := hstep J
      _ ≤ (theta rho G epsStar *
            Real.exp ((G - rho) / theta rho G epsStar * (eps J - epsStar))) * M J :=
          hboundJ
      _ ≤ (theta rho G epsStar *
            Real.exp ((G - rho) / theta rho G epsStar * (eps J - epsStar))) *
          (M 0 * theta rho G epsStar ^ J *
            Real.exp ((G - rho) / theta rho G epsStar *
              ((∑ j ∈ range J, eps j) - J * epsStar))) := by
          apply mul_le_mul_of_nonneg_left ih
          exact mul_nonneg (le_of_lt hstar) hexp_pos
      _ = M 0 * theta rho G epsStar ^ (J + 1) *
            Real.exp ((G - rho) / theta rho G epsStar *
              ((∑ j ∈ range (J + 1), eps j) - (J + 1 : ℕ) * epsStar)) := by
          rw [sum_range_succ, pow_succ,
            show (G - rho) / theta rho G epsStar *
                ((∑ j ∈ range J, eps j + eps J) - ((J + 1 : ℕ) : ℝ) * epsStar)
              = (G - rho) / theta rho G epsStar * (eps J - epsStar)
                + (G - rho) / theta rho G epsStar *
                  ((∑ j ∈ range J, eps j) - J * epsStar) by push_cast; ring,
            Real.exp_add]
          ring

/-- **Averaged occupancy assembly** (think104 Theorem A, finite form):
Cesàro average of block-start occupancy at most `epsStar` over `J`
blocks implies `M J <= M 0 * theta epsStar ^ J`.  Uniform occupancy
is not needed. -/
theorem averaged_block_decay {rho G epsStar : ℝ} (hrho : 0 ≤ rho) (hG : rho ≤ G)
    (hstar : 0 < theta rho G epsStar)
    {M eps : ℕ → ℝ} (hM : ∀ j, 0 ≤ M j) (heps : ∀ j, 0 ≤ eps j)
    (hstep : ∀ j, M (j + 1) ≤ theta rho G (eps j) * M j) {J : ℕ}
    (havg : (∑ j ∈ range J, eps j) ≤ J * epsStar) :
    M J ≤ M 0 * theta rho G epsStar ^ J := by
  have hc : 0 ≤ (G - rho) / theta rho G epsStar :=
    div_nonneg (by linarith) (le_of_lt hstar)
  have hexcess : (G - rho) / theta rho G epsStar *
      ((∑ j ∈ range J, eps j) - J * epsStar) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hc (by linarith)
  have hexp_le : Real.exp ((G - rho) / theta rho G epsStar *
      ((∑ j ∈ range J, eps j) - J * epsStar)) ≤ 1 := by
    have h := Real.exp_le_exp.mpr hexcess
    simpa using h
  have hbase : 0 ≤ M 0 * theta rho G epsStar ^ J :=
    mul_nonneg (hM 0) (pow_nonneg (le_of_lt hstar) J)
  calc M J ≤ M 0 * theta rho G epsStar ^ J *
        Real.exp ((G - rho) / theta rho G epsStar *
          ((∑ j ∈ range J, eps j) - J * epsStar)) :=
        block_decay_exp hrho hG hstar hM heps hstep J
    _ ≤ M 0 * theta rho G epsStar ^ J * 1 :=
        mul_le_mul_of_nonneg_left hexp_le hbase
    _ = M 0 * theta rho G epsStar ^ J := mul_one _

/-- **Absolute-mass dichotomy** (think104 Theorem B): an exponential
absolute deep-mass bound `D j <= delta * (K * s ^ j)` along the target
curve, plus crude step `G` and contracted step `theta <= s` whenever
relative occupancy is at most `delta`, gives
`M j <= max (M 0 / K) (G / s) * (K * s ^ j)` with no lower bound on `M`. -/
theorem absolute_mass_dichotomy {G theta' delta K s : ℝ}
    (hG : 0 ≤ G) (htheta : 0 ≤ theta') (htheta_s : theta' ≤ s)
    (hdelta : 0 ≤ delta) (hK : 0 < K) (hs : 0 < s)
    {M D : ℕ → ℝ} (hM : ∀ j, 0 ≤ M j)
    (hcrude : ∀ j, M (j + 1) ≤ G * M j)
    (hcontract : ∀ j, D j ≤ delta * M j → M (j + 1) ≤ theta' * M j)
    (habs : ∀ j, D j ≤ delta * (K * s ^ j)) (j : ℕ) :
    M j ≤ max (M 0 / K) (G / s) * (K * s ^ j) := by
  set C := max (M 0 / K) (G / s) with hC
  have hC0 : 0 ≤ C := le_trans (div_nonneg (hM 0) (le_of_lt hK)) (le_max_left _ _)
  induction j with
  | zero =>
    simp only [pow_zero, mul_one]
    have h : M 0 / K ≤ C := le_max_left _ _
    rw [div_le_iff₀ hK] at h
    linarith [h]
  | succ j ih =>
    have hU : 0 < K * s ^ j := mul_pos hK (pow_pos hs j)
    have hU' : K * s ^ (j + 1) = s * (K * s ^ j) := by
      rw [pow_succ]; ring
    rw [hU']
    rcases le_total (M j) (K * s ^ j) with hbelow | habove
    · -- Below target curve: crude step, charged to `C >= G / s`.
      have hCs : G ≤ C * s := by
        have h : G / s ≤ C := le_max_right _ _
        rw [div_le_iff₀ hs] at h
        linarith [h]
      calc M (j + 1) ≤ G * M j := hcrude j
        _ ≤ G * (K * s ^ j) := mul_le_mul_of_nonneg_left hbelow hG
        _ ≤ (C * s) * (K * s ^ j) :=
            mul_le_mul_of_nonneg_right hCs (le_of_lt hU)
        _ = C * (s * (K * s ^ j)) := by ring
    · -- Above target curve: absolute bound gives relative occupancy.
      have hrel : D j ≤ delta * M j :=
        le_trans (habs j)
          (mul_le_mul_of_nonneg_left habove hdelta)
      calc M (j + 1) ≤ theta' * M j := hcontract j hrel
        _ ≤ theta' * (C * (K * s ^ j)) :=
            mul_le_mul_of_nonneg_left ih htheta
        _ ≤ s * (C * (K * s ^ j)) := by
            apply mul_le_mul_of_nonneg_right htheta_s
            exact mul_nonneg hC0 (le_of_lt hU)
        _ = C * (s * (K * s ^ j)) := by ring

/-- Conditional numeric check at think102 `B = 18` constants,
`epsStar = 0.10`: `theta = 0.9639 < 1`.  Arithmetic only; the
`rho, G` certificate itself is not asserted. -/
theorem theta_18_eps010 : theta (9331 / 10000) (12411 / 10000) (1 / 10) < 1 := by
  unfold theta; norm_num

/-- Conditional numeric check at think102 `B = 18` constants,
`epsStar = 0.024`: `theta = 0.9405 < 1` (think104 §2). -/
theorem theta_18_eps0024 : theta (9331 / 10000) (12411 / 10000) (24 / 1000) < 1 := by
  unfold theta; norm_num

/-- Conditional numeric check at think102 `B = 16` constants
(`rho <= 0.9629`, `G <= 1.2586`), `epsStar = 0.10`:
`theta = 0.9925 < 1` (think104 §2). -/
theorem theta_16_eps010 : theta (9629 / 10000) (12586 / 10000) (1 / 10) < 1 := by
  unfold theta; norm_num

#print axioms averaged_block_decay
#print axioms absolute_mass_dichotomy
#print axioms theta_lt_one_iff

end CollatzConjecture.AveragedOccupancy
