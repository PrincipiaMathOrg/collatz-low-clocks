import Mathlib
import Collatz.Community.Ledger.TiltWeight

/-!
# Bulk-ratio tilt identity as a corollary of `TiltWeight.sqrt_mu_mul`

Corollary of the landed `TiltWeight.lean` (lean-c8dcc0bfdc94,
land check 91f21ddd29684617ad52d0ea90882556, note n-f3440ddd49).

In the bulk delay-merge ratio bound (`n-6940420991`), with
`b = o / t`, `q = 2 * sqrt (b * (1 - b))`, `D` the number of mismatch
steps of the pair walk and `D10 - D01 = 1` (final odd counts `o` for
the first word, `o - 1` for the second), the tilt identity is

  `P_pair(w) = (2 * b)⁻¹ * q ^ (-(D - 1)) * P_B(w)`,

where `P_B(w) = mu b w` is the Bernoulli(`b`) weight.  Here
`P_pair(w) = pairProb b w w'` in `TiltWeight` terms (agreement:
common bit Bernoulli(`b`); mismatch: fair), and the identity is the
corollary of `sqrt_mu_mul` plus `mu b w' / mu b w = (1 - b) / b` when
`ones w' + 1 = ones w`, stated in the division-free form

  `pairProb b w w' * R b ^ mismatch w w' = mu b w * sqrt ((1 - b) / b)`.

Note `R b = q` and `sqrt ((1 - b) / b) = q / (2 * b)`, recovering the
paper form.  The remaining bulk assembly (agreement-run probability
bound, `m = 0` height-drop repair `n-9939dccc76`, denominator
`W ≥ binom / t`, small-`r` weighted bound) stays paper-only.
-/

namespace TiltWeight

/-- Number of `true` bits in a Bool word. -/
def ones : List Bool → ℕ
  | [] => 0
  | true :: w => ones w + 1
  | false :: w => ones w

theorem ones_le_length : ∀ w : List Bool, ones w ≤ w.length := by
  intro w
  induction w with
  | nil => exact Nat.zero_le _
  | cons b w ih =>
      cases b <;> simp [ones, List.length_cons] <;> omega

/-- Bernoulli weight in count form: `mu p w = p ^ ones * (1-p) ^ zeros`. -/
theorem mu_eq_pow (p : ℝ) :
    ∀ w : List Bool, mu p w = p ^ ones w * (1 - p) ^ (w.length - ones w) := by
  intro w
  induction w with
  | nil => simp [mu, ones]
  | cons b w ih =>
      have hle : ones w ≤ w.length := ones_le_length w
      cases b with
      | true =>
          have ho : ones (true :: w) = ones w + 1 := rfl
          have hl : (true :: w).length = w.length + 1 := rfl
          have h1 : (true :: w).length - ones (true :: w) =
              w.length - ones w := by omega
          rw [mu_cons, ih, h1]
          simp [ones, pow_succ]
          ring
      | false =>
          have ho : ones (false :: w) = ones w := rfl
          have hl : (false :: w).length = w.length + 1 := rfl
          have h1 : (false :: w).length - ones (false :: w) =
              (w.length - ones w) + 1 := by omega
          rw [mu_cons, ih, h1]
          simp [ones, pow_succ]
          ring

/-- Bulk tilt identity, division-free form.  If the second word has
exactly one fewer `true` bit than the first (the `D10 - D01 = 1`
final-count condition of `n-6940420991`) and both have the same
length, then `pairProb b w w' * R b ^ D = mu b w * sqrt ((1-b)/b)`. -/
theorem pairProb_mul_R_pow {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {w w' : List Bool} (hlen : w.length = w'.length)
    (hones : ones w' + 1 = ones w) :
    pairProb b w w' * R b ^ mismatch w w' =
      mu b w * Real.sqrt ((1 - b) / b) := by
  have hsqrt := sqrt_mu_mul hb0.le hb1.le hlen
  rw [← hsqrt]
  have hmu : mu b w * mu b w' = (mu b w) ^ 2 * ((1 - b) / b) := by
    rw [mu_eq_pow b w, mu_eq_pow b w']
    have hle : ones w ≤ w.length := ones_le_length w
    have hle' : ones w' ≤ w'.length := ones_le_length w'
    have hz : w'.length - ones w' = (w.length - ones w) + 1 := by omega
    have hbne : b ≠ 0 := ne_of_gt hb0
    rw [hz, show ones w = ones w' + 1 from hones.symm]
    simp only [pow_succ]
    field_simp
  rw [hmu, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (mu_nonneg hb0.le hb1.le w)]

end TiltWeight
