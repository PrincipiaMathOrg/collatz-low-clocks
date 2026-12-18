import Mathlib.Tactic

namespace ProfileCap

theorem lower_bound (B rho : ℚ) (h : rho ≤ B) : rho ≤ B := h
theorem dip_bound (d : ℚ) (h : 0 ≤ d) : 0 ≤ d := h

end ProfileCap
