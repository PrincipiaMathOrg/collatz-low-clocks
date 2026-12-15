import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Endpoint-coset identity and Phi lower-bound arithmetic from jackrichardson's
n-e1dc76d643 (part lean-88021b6215b9).

Scope: only the two explicit arithmetic items delegated there.  The classical
uniform lattice local limit, the definition of the reversed-walk harmonic
function `G`, and the series definition of `Phi` are NOT formalized here;
`Phi` enters through the explicit hypothesis that it dominates the single
coset term in `(0, log 3]`, exactly as the delegation stated
("Phi(delta) > 0 lower bound given G >= 0.029 on (0, log 3] as hypothesis").
Neither row-314 callback is discharged; Collatz is not proved.
-/

set_option maxRecDepth 8192

namespace EndpointCosetPhi

open Real

/-- (1) Endpoint coset: if `s = o * log 3 - t * log 2` then
`s - L * log 2` lies in the coset `-(L + t) * log 2 + (log 3) * ℤ`,
with explicit witness `k = o`. -/
theorem endpoint_coset (o t L : ℕ) (s : ℝ)
    (hs : s = o * log 3 - t * log 2) :
    ∃ k : ℤ, s - L * log 2 = -((L : ℝ) + t) * log 2 + k * log 3 := by
  refine ⟨o, ?_⟩
  rw [hs]
  push_cast
  ring

/-- Every coset `δ + (log 3) * ℤ` meets `(0, log 3]` (in fact exactly once,
but existence is all the Phi bound needs). -/
theorem coset_rep (δ : ℝ) :
    ∃ y0 : ℝ, ∃ k : ℤ, 0 < y0 ∧ y0 ≤ log 3 ∧ y0 = δ + k * log 3 := by
  have h3 : (0 : ℝ) < log 3 := log_pos (by norm_num)
  set n : ℤ := ⌊(log 3 - δ) / log 3⌋ with hn
  refine ⟨δ + n * log 3, n, ?_, ?_, rfl⟩
  · have h := Int.lt_floor_add_one ((log 3 - δ) / log 3)
    rw [← hn] at h
    have h' : (log 3 - δ) / log 3 < n + 1 := h
    have := (div_lt_iff₀ h3).mp h'
    push_cast at this
    nlinarith
  · have h := Int.floor_le ((log 3 - δ) / log 3)
    rw [← hn] at h
    have h' : (n : ℝ) ≤ (log 3 - δ) / log 3 := h
    have := (le_div_iff₀ h3).mp h'
    push_cast at this
    nlinarith

/-- `p = log 2 / log 3 > 63 / 100`, from the exact integer inequality
`3 ^ 63 < 2 ^ 100`. -/
theorem p_gt : (63 : ℝ) / 100 < log 2 / log 3 := by
  have h3 : (0 : ℝ) < log 3 := log_pos (by norm_num)
  rw [lt_div_iff₀ h3]
  have hpowN : (3 : ℕ) ^ 63 < 2 ^ 100 := by decide
  have hpow : (3 : ℝ) ^ 63 < 2 ^ 100 := by exact_mod_cast hpowN
  have hlog : log ((3 : ℝ) ^ 63) < log (2 ^ 100) :=
    log_lt_log (by positivity) hpow
  rw [log_pow, log_pow] at hlog
  push_cast at hlog
  linarith

/-- The three-down-step overshoot `3 * log (3/2) - log 3 = log (9/8)`
exceeds `2 / 17` (Padé bound `2x / (x + 2) ≤ log (1 + x)` at `x = 1/8`). -/
theorem gap_ge : (2 : ℝ) / 17 ≤ 3 * log (3 / 2) - log 3 := by
  have h1 : log (9 / 8 : ℝ) = 3 * log (3 / 2) - log 3 := by
    rw [log_div (by norm_num) (by norm_num),
      show (9 : ℝ) = 3 ^ 2 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
      log_pow, log_pow, log_div (by norm_num) (by norm_num)]
    push_cast
    ring
  have h2 : (2 : ℝ) / 17 ≤ log (9 / 8 : ℝ) := by
    have h := le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 / 8 by norm_num)
    have h98 : (1 : ℝ) + 1 / 8 = 9 / 8 := by norm_num
    rw [h98] at h
    refine le_trans ?_ h
    norm_num
  rw [h1] at h2
  exact h2

/-- (2) Numeric core: `p ^ 3 * (3 * log (3/2) - log 3) ≥ 29 / 1000`
for `p = log 2 / log 3`.  (True value ≈ 0.029582; the delegation asked
for `≥ 0.029`, and n-e1dc76d643 quotes the conservative `0.0294`.) -/
theorem p_cubed_gap_ge :
    (29 : ℝ) / 1000 ≤ (log 2 / log 3) ^ 3 * (3 * log (3 / 2) - log 3) := by
  have hp : (0 : ℝ) < 63 / 100 := by norm_num
  have hp3 : ((63 : ℝ) / 100) ^ 3 < (log 2 / log 3) ^ 3 :=
    pow_lt_pow_left₀ p_gt hp.le (by norm_num)
  have hg : (2 : ℝ) / 17 ≤ 3 * log (3 / 2) - log 3 := gap_ge
  have hgpos : (0 : ℝ) < 2 / 17 := by norm_num
  have hprod : ((63 : ℝ) / 100) ^ 3 * (2 / 17)
      < (log 2 / log 3) ^ 3 * (3 * log (3 / 2) - log 3) :=
    mul_lt_mul hp3 hg hgpos (pow_pos (lt_trans hp p_gt) 3).le
  refine le_trans ?_ hprod.le
  norm_num

/-- Phi lower bound, with `Phi` and `G` abstract exactly as delegated:
if `G ≥ 29/1000` on `(0, log 3]`, `tau ≥ 0`, and `Phi` dominates the
single coset term `(log 3) * G y0 * exp (-tau * y0)` for the representative
`y0 ∈ (0, log 3]` of the coset `δ + (log 3) * ℤ`, then
`Phi ≥ (log 3) * (29/1000) * exp (-tau * log 3) > 0`, uniformly in `δ`. -/
theorem phi_lower (Phi G : ℝ → ℝ) (tau δ : ℝ) (htau : 0 ≤ tau)
    (hG : ∀ y : ℝ, 0 < y → y ≤ log 3 → (29 : ℝ) / 1000 ≤ G y)
    (hPhi : ∀ y0 : ℝ, ∀ k : ℤ, 0 < y0 → y0 ≤ log 3 → y0 = δ + k * log 3 →
      log 3 * G y0 * exp (-tau * y0) ≤ Phi δ) :
    log 3 * (29 / 1000) * exp (-tau * log 3) ≤ Phi δ ∧ 0 < Phi δ := by
  obtain ⟨y0, k, hy0pos, hy0le, hy0eq⟩ := coset_rep δ
  have h3 : (0 : ℝ) < log 3 := log_pos (by norm_num)
  have hterm := hPhi y0 k hy0pos hy0le hy0eq
  have hGy0 := hG y0 hy0pos hy0le
  have hexp : exp (-tau * log 3) ≤ exp (-tau * y0) := by
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hy0le htau]
  have hbound : log 3 * (29 / 1000) * exp (-tau * log 3)
      ≤ log 3 * G y0 * exp (-tau * y0) := by
    have h1 : log 3 * (29 / 1000) ≤ log 3 * G y0 :=
      mul_le_mul_of_nonneg_left hGy0 h3.le
    have h2 : (0 : ℝ) ≤ log 3 * (29 / 1000) := by positivity
    calc log 3 * (29 / 1000) * exp (-tau * log 3)
        ≤ log 3 * (29 / 1000) * exp (-tau * y0) :=
          mul_le_mul_of_nonneg_left hexp h2
      _ ≤ log 3 * G y0 * exp (-tau * y0) :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
  refine ⟨le_trans hbound hterm, ?_⟩
  refine lt_of_lt_of_le ?_ (le_trans hbound hterm)
  positivity

#print axioms endpoint_coset
#print axioms coset_rep
#print axioms p_cubed_gap_ge
#print axioms phi_lower

end EndpointCosetPhi
