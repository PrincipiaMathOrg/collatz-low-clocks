import Collatz.Community.Ledger.PhysicalShadowClockCharts

/-! The terminal point is affine in the index of an exit-phase progression. -/
namespace CollatzConjecture.PhysicalShadowAffineEndpoint

open Function
open private shadow_endpoint from Collatz.Community.Ledger.PhysicalShadowClockCharts

/-- The upper physical arm becomes an affine function of the cofactor's index
in its progression of stride `9 * 2^t`. -/
theorem on_ray (J b e t r h u₀ n : ℕ)
    (hb : b < 2^J)
    (ha : shortcutStep^[J] (9*2^J-(9*b+1)) = 3^e-1)
    (hs : shortcutSlope J (9*2^J-(9*b+1))*9 = 3^e)
    (hu₀ : 0 < u₀) (hr : 0 < r)
    (phase : (3^(h+e)*u₀) % 2^t = r) :
    let u := u₀ + 9*2^t*n
    let B := 2^(J+h)*u-b
    let c₀ := 3^(h+e)*u₀
    shortcutStep^[J+h+t] (9*B-1) =
      (shortcutSlope t (r-1) * (3^(h+e)*9))*n +
        (shortcutStep^[t] (r-1) + shortcutSlope t (r-1)*(c₀/2^t)) := by
  exact
    let u := u₀ + 9*2^t*n
    let c₀ := 3^(h+e)*u₀
    have hu : 0 < u := by dsimp [u]; omega
    have huMass : b < 2^(J+h)*u := by
      rw [pow_add, Nat.mul_assoc]
      exact hb.trans_le (Nat.le_mul_of_pos_right _ (by positivity))
    have hB : 9*(2^(J+h)*u-b)-1 = 9*2^(J+h)*u-(9*b+1) := by
      rw [Nat.mul_assoc]
      omega
    have endpoint := shadow_endpoint J h 9 (9*b+1) e u hu (by omega) ha hs
    have hc₀ : c₀ = r + 2^t*(c₀/2^t) := by
      have hDiv := Nat.mod_add_div c₀ (2^t)
      rw [show c₀ % 2^t = r from phase] at hDiv
      exact hDiv.symm
    have shift : 3^(h+e)*u-1 = (r-1)+2^t*(c₀/2^t+(3^(h+e)*9)*n) := by
      have polynomial : 3^(h+e)*u = c₀ + 2^t*((3^(h+e)*9)*n) := by
        dsimp only [u, c₀]
        ring
      rw [polynomial]
      conv_lhs => enter [1, 1]; rw [hc₀]
      rw [Nat.mul_add]
      omega
    by
      change shortcutStep^[J+h+t] (9*(2^(J+h)*u-b)-1) =
        (shortcutSlope t (r-1) * (3^(h+e)*9))*n +
          (shortcutStep^[t] (r-1) + shortcutSlope t (r-1)*(c₀/2^t))
      rw [hB, Nat.add_comm (J+h) t, iterate_add_apply, endpoint, shift, shortcutIterate_add_pow]
      ring

#print axioms on_ray

end CollatzConjecture.PhysicalShadowAffineEndpoint
