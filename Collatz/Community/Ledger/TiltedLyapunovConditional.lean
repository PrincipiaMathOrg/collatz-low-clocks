import Mathlib

/-!
# Tilted criticality and conditional Lyapunov certificate

Abstract conditional layer for lean-c4cbb70c22dd (source notes n-48ef363e49,
n-261bccccb6). The identification of the actual tilted chain `W^(p)_D`,
its transition operator, and the ShellBound/HDensStar links are explicit
hypotheses here, not proved. No axioms beyond the standard ones.
-/

namespace TiltedLyapunovConditional

/-- One-step Lyapunov contraction iterates: `Φ (next^[D] z) ≤ ρ^D * Φ z`. -/
theorem lyapunov_iter {ι : Type*} (Φ : ι → ℝ) (next : ι → ι) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hstep : ∀ z, Φ (next z) ≤ ρ * Φ z) (D : ℕ) (z : ι) :
    Φ (next^[D] z) ≤ ρ ^ D * Φ z := by
  induction D generalizing z with
  | zero => simp
  | succ D ih =>
      rw [Function.iterate_succ_apply']
      calc Φ (next (next^[D] z)) ≤ ρ * Φ (next^[D] z) := hstep _
        _ ≤ ρ * (ρ ^ D * Φ z) :=
            mul_le_mul_of_nonneg_left (ih z) hρ
        _ = ρ ^ (D + 1) * Φ z := by ring

/-- Conditional tilted bound: if the tilted weight is dominated by the
Lyapunov potential along the chain, it decays like `C * ρ^D`. -/
theorem tilted_bound_of_lyapunov {ι : Type*} (Φ : ι → ℝ) (next : ι → ι)
    (W : ℕ → ι → ℝ) {ρ C : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ z, Φ (next z) ≤ ρ * Φ z)
    (hΦ : ∀ z, Φ z ≤ C)
    (hW : ∀ D z, W D z ≤ Φ (next^[D] z)) (D : ℕ) (z : ι) :
    W D z ≤ C * ρ ^ D := by
  calc W D z ≤ Φ (next^[D] z) := hW D z
    _ ≤ ρ ^ D * Φ z := lyapunov_iter Φ next hρ hstep D z
    _ ≤ ρ ^ D * C :=
        mul_le_mul_of_nonneg_left (hΦ z) (pow_nonneg hρ D)
    _ = C * ρ ^ D := by ring

/-- Critical lower envelope: `(3p)^D ≤ max 1 (3p)^D`, with equality to `1`
at the critical tilt `p = 1/3`. -/
theorem critical_envelope (p : ℝ) (D : ℕ) :
    (3 * p) ^ D ≤ max 1 ((3 * p) ^ D) := le_max_right _ _

theorem critical_at_third (D : ℕ) : (3 * (1 / 3 : ℝ)) ^ D = 1 := by
  norm_num

/-- Above criticality the envelope exceeds `1` at every positive depth. -/
theorem supercritical_gt_one {p : ℝ} (hp : 1 / 3 < p) {D : ℕ} (hD : 0 < D) :
    1 < (3 * p) ^ D := by
  have h : (1 : ℝ) < 3 * p := by linarith
  exact one_lt_pow₀ h (Nat.pos_iff_ne_zero.mp hD)

/-- Geometric refutation: no bound `(3p)^D ≤ C * ρ^D` for all `D`
when `0 ≤ ρ < 3p` and `C` is fixed. -/
theorem no_geometric_bound_of_rho_lt {p ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hlt : ρ < 3 * p) :
    ¬ ∀ D : ℕ, (3 * p) ^ D ≤ C * ρ ^ D := by
  intro h
  have hp : (0 : ℝ) < 3 * p := lt_of_le_of_lt hρ hlt
  have hratio : ρ / (3 * p) < 1 := (div_lt_one hp).mpr hlt
  have hratio0 : 0 ≤ ρ / (3 * p) := div_nonneg hρ hp.le
  obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1 / (|C| + 1) by positivity)
    hratio
  have hC : C ≤ |C| := le_abs_self C
  have h1 := h D
  have hpow : (0:ℝ) < (3 * p) ^ D := pow_pos hp D
  have hdiv : (1:ℝ) ≤ C * (ρ / (3 * p)) ^ D := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ hpow]
    calc (1:ℝ) * (3 * p) ^ D = (3 * p) ^ D := one_mul _
      _ ≤ C * ρ ^ D := h1
  have h2 : C * (ρ / (3 * p)) ^ D ≤ |C| * (ρ / (3 * p)) ^ D :=
    mul_le_mul_of_nonneg_right hC (pow_nonneg hratio0 D)
  have h3 : |C| * (ρ / (3 * p)) ^ D < 1 := by
    have hpos : (0:ℝ) < |C| + 1 := by positivity
    have := mul_lt_mul_of_pos_left hD hpos
    rw [mul_one_div_cancel (ne_of_gt hpos)] at this
    calc |C| * (ρ / (3 * p)) ^ D ≤ (|C| + 1) * (ρ / (3 * p)) ^ D :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C])
            (pow_nonneg hratio0 D)
      _ < 1 := this
  linarith

/-- Polynomial refutation above criticality is recorded in geometric form:
any purported uniform bound with rate `ρ < 3p` fails; in particular a
constant (polynomial degree zero) bound fails when `p > 1/3`. -/
theorem no_constant_bound_supercritical {p C : ℝ} (hp : 1 / 3 < p) :
    ¬ ∀ D : ℕ, (3 * p) ^ D ≤ C := by
  intro h
  have := no_geometric_bound_of_rho_lt (p := p) (ρ := 1) (C := C)
    (by norm_num) (by linarith)
  apply this
  intro D
  simpa using h D

end TiltedLyapunovConditional
