import Collatz.Ledger.MixedResiduesMore
import Collatz.Ledger.GapTwoDyadicAdaptive

namespace CollatzConjecture.PhysicalShadowClockCharts

open Function

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

private theorem exit_cylinder (t r g : ℕ) (hr : 1 ≤ r)
    (he : shortcutStep^[t] (3^g*r-1) = shortcutStep^[t] (r-1))
    (hs : shortcutSlope t (3^g*r-1) * 3^g = shortcutSlope t (r-1))
    (c : ℕ) (hc : c % 2^t = r) :
    shortcutStep^[t] (3^g*c-1) = shortcutStep^[t] (c-1) := by
  exact
    have shape : c = r + 2^t*(c/2^t) := by
      have h := Nat.mod_add_div c (2^t)
      rw [hc] at h
      exact h.symm
    have large : 3^g*c-1 = (3^g*r-1)+2^t*(3^g*(c/2^t)) := by
      conv_lhs => rw [shape]
      rw [Nat.mul_add, show 3^g*(2^t*(c/2^t)) = 2^t*(3^g*(c/2^t)) by ring]
      have : 0 < 3^g*r := by positivity
      omega
    have small : c-1 = (r-1)+2^t*(c/2^t) := by
      conv_lhs => rw [shape]
      omega
    by rw [large, small, shortcutIterate_add_pow, shortcutIterate_add_pow, he, ← Nat.mul_assoc, hs]

private theorem anchored_prefix (J a b e : ℕ)
    (hb : b < a * 2^J)
    (ha : shortcutStep^[J] (a * 2^J - b) = 3^e - 1)
    (hs : shortcutSlope J (a * 2^J - b) * a = 3^e)
    (m : ℕ) (hm : 0 < m) :
    shortcutStep^[J] (a * 2^J * m - b) = 3^e * m - 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact calc
    _ = shortcutStep^[J] ((a * 2^J - b) + 2^J * (a*n)) := by
      congr 1
      rw [Nat.mul_succ, show 2^J * (a*n) = a * 2^J * n by ring]
      omega
    _ = 3^e * n.succ - 1 := by
      rw [shortcutIterate_add_pow, ha, ← Nat.mul_assoc, hs, Nat.mul_succ]
      have := Nat.pow_pos (by decide : 0 < (3 : ℕ)) (n := e)
      omega

private theorem exit_apart (s r g : ℕ) (hr : 1 ≤ r)
    (he : shortcutStep^[s] (3^g*r-1) < shortcutStep^[s] (r-1))
    (hs : shortcutSlope s (3^g*r-1) * 3^g ≤ shortcutSlope s (r-1))
    (c : ℕ) (hc : c % 2^(s+1) = r) :
    shortcutStep^[s] (3^g*c-1) < shortcutStep^[s] (c-1) := by
  exact
    let n := 2*(c/2^(s+1))
    have shape : c = r + 2^s*n := by
      have h := Nat.mod_add_div c (2^(s+1))
      rw [hc, pow_succ, Nat.mul_assoc] at h
      exact h.symm
    have large : 3^g*c-1 = (3^g*r-1)+2^s*(3^g*n) := by
      conv_lhs => rw [shape]
      rw [Nat.mul_add, show 3^g*(2^s*n) = 2^s*(3^g*n) by ring]
      have : 0 < 3^g*r := by positivity
      omega
    have small : c-1 = (r-1)+2^s*n := by
      conv_lhs => rw [shape]
      omega
    by
      rw [large, small, shortcutIterate_add_pow, shortcutIterate_add_pow, ← Nat.mul_assoc]
      exact Nat.add_lt_add_of_lt_of_le he (Nat.mul_le_mul_right n hs)

private theorem shadow_endpoint (J h a b e u : ℕ) (hu : 0 < u)
    (hb : b < a * 2^J)
    (ha : shortcutStep^[J] (a * 2^J - b) = 3^e - 1)
    (hs : shortcutSlope J (a * 2^J - b) * a = 3^e) :
    shortcutStep^[J+h] (a * 2^(J+h) * u - b) = 3^(h+e)*u - 1 := by
  exact calc
    _ = shortcutStep^[h] (shortcutStep^[J] (a * 2^J * (2^h*u) - b)) := by
      rw [Nat.add_comm J h, iterate_add_apply, show (2 : ℕ)^(h+J) = 2^J * 2^h by
        rw [pow_add, mul_comm]]
      ring_nf
    _ = shortcutStep^[h] (2^h * (3^e*u) - 1) := by
      rw [anchored_prefix J a b e hb ha hs (2^h*u) (by positivity)]
      ring_nf
    _ = _ := by rw [adaptive_odd_shift h (3^e*u) (by positivity), pow_add, Nat.mul_assoc]

private theorem physical_arms (J h b eL eR u : ℕ) (hu : 0 < u)
    (hL : b < 2^J)
    (hLbase : shortcutStep^[J] (2^J-b) = 3^eL-1)
    (hLslope : shortcutSlope J (2^J-b) = 3^eL)
    (hRbase : shortcutStep^[J] (9*2^J-(9*b+1)) = 3^eR-1)
    (hRslope : shortcutSlope J (9*2^J-(9*b+1))*9 = 3^eR)
    (hExp : eR ≤ eL) :
    let B := 2^(J+h)*u-b
    let c := 3^(h+eR)*u
    shortcutStep^[J+h] B = 3^(eL-eR)*c-1 ∧
      shortcutStep^[J+h] (9*B-1) = c-1 := by
  exact
    have hR : 9*b+1 < 9*2^J := by omega
    have hmass : b < 2^(J+h)*u := by
      rw [pow_add, Nat.mul_assoc]
      exact hL.trans_le (Nat.le_mul_of_pos_right _ (by positivity))
    have upper : 9*(2^(J+h)*u-b)-1 = 9*2^(J+h)*u-(9*b+1) := by
      rw [Nat.mul_assoc]
      omega
    have phaseL := shadow_endpoint J h 1 b eL u hu (by simpa using hL)
      (by simpa using hLbase) (by simpa using hLslope)
    have phaseR := shadow_endpoint J h 9 (9*b+1) eR u hu hR hRbase hRslope
    have exponents : h+eL = eL-eR+(h+eR) := by omega
    ⟨by simpa only [Nat.one_mul, exponents, pow_add, Nat.mul_assoc] using phaseL,
      by simpa only [upper] using phaseR⟩

private theorem chart_clock (J h b t r eL eR : ℕ) (u : ℕ) (hu : 0 < u)
    (hL : b < 2^J)
    (hLbase : shortcutStep^[J] (2^J-b) = 3^eL-1)
    (hLslope : shortcutSlope J (2^J-b) = 3^eL)
    (hRbase : shortcutStep^[J] (9*2^J-(9*b+1)) = 3^eR-1)
    (hRslope : shortcutSlope J (9*2^J-(9*b+1))*9 = 3^eR)
    (hExp : eR ≤ eL)
    (hr : 1 ≤ r)
    (he : shortcutStep^[t] (3^(eL-eR)*r-1) = shortcutStep^[t] (r-1))
    (hs : shortcutSlope t (3^(eL-eR)*r-1) * 3^(eL-eR) = shortcutSlope t (r-1))
    (hc : (3^(h+eR)*u) % 2^t = r) :
    let B := 2^(J+h)*u-b
    shortcutStep^[J+h+t] B = shortcutStep^[J+h+t] (9*B-1) := by
  exact by
    have arms := physical_arms J h b eL eR u hu hL hLbase hLslope hRbase hRslope hExp
    simpa only [Nat.add_comm (J+h) t, iterate_add_apply (f := shortcutStep) t (J+h),
      arms.1, arms.2] using exit_cylinder t r (eL-eR) hr he hs _ hc

private theorem chart_apart (J h b s r eL eR u : ℕ) (hu : 0 < u)
    (hL : b < 2^J)
    (hLbase : shortcutStep^[J] (2^J-b) = 3^eL-1)
    (hLslope : shortcutSlope J (2^J-b) = 3^eL)
    (hRbase : shortcutStep^[J] (9*2^J-(9*b+1)) = 3^eR-1)
    (hRslope : shortcutSlope J (9*2^J-(9*b+1))*9 = 3^eR)
    (hExp : eR ≤ eL)
    (hr : 1 ≤ r)
    (he : shortcutStep^[s] (3^(eL-eR)*r-1) < shortcutStep^[s] (r-1))
    (hs : shortcutSlope s (3^(eL-eR)*r-1) * 3^(eL-eR) ≤ shortcutSlope s (r-1))
    (hc : (3^(h+eR)*u) % 2^(s+1) = r) :
    let B := 2^(J+h)*u-b
    shortcutStep^[J+h+s] B ≠ shortcutStep^[J+h+s] (9*B-1) := by
  exact by
    have arms := physical_arms J h b eL eR u hu hL hLbase hLslope hRbase hRslope hExp
    simpa only [Nat.add_comm (J+h) s, iterate_add_apply (f := shortcutStep) s (J+h),
      arms.1, arms.2] using (exit_apart s r (eL-eR) hr he hs _ hc).ne

private theorem iterate_mass_lower (t x : ℕ) : x ≤ 2^t * shortcutStep^[t] x := by
  induction t with
  | zero => simp
  | succ t ih =>
    have step (n : ℕ) : n ≤ 2*shortcutStep n := by
      by_cases even : Even n
      · have parity := Nat.even_iff.mp even
        simp only [shortcutStep, ite_eq_left even]
        omega
      · simp only [shortcutStep, ite_eq_right even]
        omega
    rw [iterate_succ_apply', pow_succ, Nat.mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ (step _))

private theorem chart_endpoint_lower (J h b t eL eR u : ℕ) (hu : 0 < u)
    (hL : b < 2^J)
    (hLbase : shortcutStep^[J] (2^J-b) = 3^eL-1)
    (hLslope : shortcutSlope J (2^J-b) = 3^eL)
    (hRbase : shortcutStep^[J] (9*2^J-(9*b+1)) = 3^eR-1)
    (hRslope : shortcutSlope J (9*2^J-(9*b+1))*9 = 3^eR)
    (hExp : eR < eL) :
    let B := 2^(J+h)*u-b
    3^(h+eR)*u ≤ 2^t * shortcutStep^[J+h+t] B := by
  exact by
    have arms := physical_arms J h b eL eR u hu hL hLbase hLslope hRbase hRslope hExp.le
    let c := 3^(h+eR)*u
    have cpos : 0 < c := by dsimp [c]; positivity
    have f : 3 ≤ (3 : ℕ)^(eL-eR) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ))
        (show 1 ≤ eL-eR by omega)
    have fc := Nat.mul_le_mul_right c f
    have large : c ≤ 3^(eL-eR)*c-1 := by omega
    simpa only [Nat.add_comm (J+h) t, iterate_add_apply (f := shortcutStep) t (J+h),
      arms.1] using large.trans (iterate_mass_lower t (3^(eL-eR)*c-1))

/-- Clock `H + 32` for the physical family with center `-908`, where `H = 51 + h`. -/
theorem row224 (h u : ℕ) (hu : 0 < u)
    (hc : (3^(h+26)*u) % 2^32 = 818748825) :
    let B := 2^(51+h)*u-908
    shortcutStep^[51+h+32] B = shortcutStep^[51+h+32] (9*B-1) :=
  chart_clock 51 h 908 32 818748825 36 26 u hu
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hc

/-- Clock `H + 18` for the physical family with center `-485`, where `H = 58 + h`. -/
theorem row303 (h u : ℕ) (hu : 0 < u)
    (hc : (3^(h+31)*u) % 2^18 = 7971) :
    let B := 2^(58+h)*u-485
    shortcutStep^[58+h+18] B = shortcutStep^[58+h+18] (9*B-1) :=
  chart_clock 58 h 485 18 7971 38 31 u hu
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hc

/-- Clock `H + 54` for the physical family with center `-5102`, where `H = 82 + h`. -/
theorem row314 (h u : ℕ) (hu : 0 < u)
    (hc : (3^(h+44)*u) % 2^54 = 5054203067273963) :
    let B := 2^(82+h)*u-5102
    shortcutStep^[82+h+54] B = shortcutStep^[82+h+54] (9*B-1) :=
  chart_clock 82 h 5102 54 5054203067273963 61 44 u hu
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hc

/-- The two arms are distinct one step before the stated merger. -/
theorem row224_apart (h u : ℕ) (hu : 0 < u)
    (hc : (3^(h+26)*u) % 2^32 = 818748825) :
    let B := 2^(51+h)*u-908
    shortcutStep^[51+h+31] B ≠ shortcutStep^[51+h+31] (9*B-1) :=
  chart_apart 51 h 908 31 818748825 36 26 u hu
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hc

/-- Lower bound on the physical endpoint, scaled by the exit length. -/
theorem row224_endpoint_lower (h u : ℕ) (hu : 0 < u) :
    let B := 2^(51+h)*u-908
    3^(h+26)*u ≤ 2^32 * shortcutStep^[51+h+32] B :=
  chart_endpoint_lower 51 h 908 32 36 26 u hu
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The two arms are distinct one step before the stated merger. -/
theorem row303_apart (h u : ℕ) (hu : 0 < u)
    (hc : (3^(h+31)*u) % 2^18 = 7971) :
    let B := 2^(58+h)*u-485
    shortcutStep^[58+h+17] B ≠ shortcutStep^[58+h+17] (9*B-1) :=
  chart_apart 58 h 485 17 7971 38 31 u hu
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hc

/-- Lower bound on the physical endpoint, scaled by the exit length. -/
theorem row303_endpoint_lower (h u : ℕ) (hu : 0 < u) :
    let B := 2^(58+h)*u-485
    3^(h+31)*u ≤ 2^18 * shortcutStep^[58+h+18] B :=
  chart_endpoint_lower 58 h 485 18 38 31 u hu
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The two arms are distinct one step before the stated merger. -/
theorem row314_apart (h u : ℕ) (hu : 0 < u)
    (hc : (3^(h+44)*u) % 2^54 = 5054203067273963) :
    let B := 2^(82+h)*u-5102
    shortcutStep^[82+h+53] B ≠ shortcutStep^[82+h+53] (9*B-1) :=
  chart_apart 82 h 5102 53 5054203067273963 61 44 u hu
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hc

/-- Lower bound on the physical endpoint, scaled by the exit length. -/
theorem row314_endpoint_lower (h u : ℕ) (hu : 0 < u) :
    let B := 2^(82+h)*u-5102
    3^(h+44)*u ≤ 2^54 * shortcutStep^[82+h+54] B :=
  chart_endpoint_lower 82 h 5102 54 61 44 u hu
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms row224
#print axioms row224_apart
#print axioms row224_endpoint_lower
#print axioms row303
#print axioms row303_apart
#print axioms row303_endpoint_lower
#print axioms row314
#print axioms row314_apart
#print axioms row314_endpoint_lower

end CollatzConjecture.PhysicalShadowClockCharts
