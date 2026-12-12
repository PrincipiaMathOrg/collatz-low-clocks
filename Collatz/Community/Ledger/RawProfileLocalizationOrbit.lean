import Collatz.Community.Ledger.RawProfileLocalization
import Collatz.Community.Ledger.SameParityTwoAdicDescent

/-!
# The localized lifts reach `X` (part lean-782f7a7790c9, note n-1e40914c39)

For the lifts of `RawProfileLocalization.localize` the upper arm `9(10+144k) - 1` reaches `X` at clock
`p + q + 4`: two fixed steps give `4(17+243k) - 1 = 2^(q+2) w - 1`, the next `q+2` steps are odd
(`odd_run`: `T^z (2^z v - 1) = 3^z v - 1`) and end at `3^(q+2) w - 1 = 2^p X`, and `p` halvings give `X`.
-/

namespace CollatzConjecture.RawProfileLocalizationOrbit
open Function SameParityTwoAdicDescent

theorem odd_run (i v : ℕ) (pos : 0 < v) : shortcutStep^[i] (2^i*v - 1) = 3^i*v - 1 := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    have pv : 0 < 2^i*v := Nat.mul_pos (by positivity) pos
    have h1 : shortcutStep (2^(i+1)*v - 1) = 2^i*(3*v) - 1 := by
      rw [show 2^(i+1)*v = 2*(2^i*v) by ring, step_odd (by omega),
        show 2^i*(3*v) = 3*(2^i*v) by ring]
      omega
    rw [iterate_succ_apply, h1, ih (3*v) (by omega), show 3^(i+1)*v = 3^i*(3*v) by ring]

theorem halve (p y : ℕ) : shortcutStep^[p] (2^p*y) = y := by
  induction p generalizing y with
  | zero => simp
  | succ p ih =>
    rw [iterate_succ_apply, show 2^(p+1)*y = 2*(2^p*y) by ring, step_even (by omega),
      show 2*(2^p*y)/2 = 2^p*y by omega, ih]

theorem two_steps (k : ℕ) : shortcutStep^[2] (9*(10+144*k) - 1) = 4*(17+243*k) - 1 := by
  have a1 : shortcutStep (9*(10+144*k) - 1) = 134 + 1944*k := by
    rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (134 + 1944*k) = 67 + 972*k := by
    rw [step_even (by omega)]; omega
  show shortcutStep (shortcutStep (9*(10+144*k) - 1)) = _
  rw [a1, a2]
  omega

/-- **Localization with the orbit.** Cofinal `k ≡ a (mod 3^E)` with `v₂(17+243k) = q` whose upper arm
`9(10+144k) - 1` reaches `X` at clock `p + q + 4`. -/
theorem localize_orbit (X : ℕ) (hX : 0 < X) (hX3 : X % 3 ≠ 0) (q E a : ℕ) (ha : a < 3^E) (L : ℕ) :
    ∃ k w p : ℕ, L < k ∧ k % 3^E = a ∧ 17 + 243*k = 2^q*w ∧ w % 2 = 1 ∧ 0 < p ∧
      3^(q+2)*w = 2^p*X + 1 ∧ shortcutStep^[p+q+4] (9*(10+144*k) - 1) = X := by
  obtain ⟨k, w, p, h1, h2, h3, h4, h5, h6⟩ :=
    RawProfileLocalization.localize X hX hX3 q E a ha L
  refine ⟨k, w, p, h1, h2, h3, h4, h5, h6, ?_⟩
  rw [show p+q+4 = p + ((q+2) + 2) by ring, iterate_add_apply, iterate_add_apply, two_steps]
  have e : 4*(17+243*k) - 1 = 2^(q+2)*w - 1 := by
    rw [h3, show 2^(q+2)*w = 4*(2^q*w) by ring]
  rw [e, odd_run (q+2) w (by omega), show 3^(q+2)*w - 1 = 2^p*X by omega, halve]

#print axioms localize_orbit

end CollatzConjecture.RawProfileLocalizationOrbit
