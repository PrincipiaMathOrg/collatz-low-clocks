import Collatz.Ledger.MixedResiduesMore

namespace GateBridgeWord

open CollatzConjecture

theorem step_two_mul (s : ℕ) : shortcutStep (2 * s) = s := by
  unfold shortcutStep
  rw [if_pos ⟨s, by ring⟩]
  omega

theorem step_two_mul_add_one (s : ℕ) : shortcutStep (2 * s + 1) = 3 * s + 2 := by
  unfold shortcutStep
  rw [if_neg (by intro h; obtain ⟨r, hr⟩ := h; omega)]
  omega

/-- Smallest gate word 10111101001: for k = 27125 + 69984t in the
    k = 21 (mod 32) slice, v = 25401 + 65536t satisfies
    T^11 (89 + 1296v) = 89 + 1296k, price alpha = 2048/2187. -/
theorem gate_g11 (t : ℕ) :
    shortcutStep^[11] (89 + 1296 * (25401 + 65536 * t)) =
      89 + 1296 * (27125 + 69984 * t) := by
  have h0 : 89 + 1296 * (25401 + 65536 * t) = 32919785 + 84934656 * t := by ring
  have h1 : 89 + 1296 * (27125 + 69984 * t) = 35154089 + 90699264 * t := by ring
  rw [h0, h1]
  have e0 : shortcutStep (32919785 + 84934656 * t) = 49379678 + 127401984 * t := by
    have h : 32919785 + 84934656 * t = 2 * (16459892 + 42467328 * t) + 1 := by ring
    rw [h, step_two_mul_add_one]; ring
  have e1 : shortcutStep (49379678 + 127401984 * t) = 24689839 + 63700992 * t := by
    have h : 49379678 + 127401984 * t = 2 * (24689839 + 63700992 * t) := by ring
    rw [h, step_two_mul]
  have e2 : shortcutStep (24689839 + 63700992 * t) = 37034759 + 95551488 * t := by
    have h : 24689839 + 63700992 * t = 2 * (12344919 + 31850496 * t) + 1 := by ring
    rw [h, step_two_mul_add_one]; ring
  have e3 : shortcutStep (37034759 + 95551488 * t) = 55552139 + 143327232 * t := by
    have h : 37034759 + 95551488 * t = 2 * (18517379 + 47775744 * t) + 1 := by ring
    rw [h, step_two_mul_add_one]; ring
  have e4 : shortcutStep (55552139 + 143327232 * t) = 83328209 + 214990848 * t := by
    have h : 55552139 + 143327232 * t = 2 * (27776069 + 71663616 * t) + 1 := by ring
    rw [h, step_two_mul_add_one]; ring
  have e5 : shortcutStep (83328209 + 214990848 * t) = 124992314 + 322486272 * t := by
    have h : 83328209 + 214990848 * t = 2 * (41664104 + 107495424 * t) + 1 := by ring
    rw [h, step_two_mul_add_one]; ring
  have e6 : shortcutStep (124992314 + 322486272 * t) = 62496157 + 161243136 * t := by
    have h : 124992314 + 322486272 * t = 2 * (62496157 + 161243136 * t) := by ring
    rw [h, step_two_mul]
  have e7 : shortcutStep (62496157 + 161243136 * t) = 93744236 + 241864704 * t := by
    have h : 62496157 + 161243136 * t = 2 * (31248078 + 80621568 * t) + 1 := by ring
    rw [h, step_two_mul_add_one]; ring
  have e8 : shortcutStep (93744236 + 241864704 * t) = 46872118 + 120932352 * t := by
    have h : 93744236 + 241864704 * t = 2 * (46872118 + 120932352 * t) := by ring
    rw [h, step_two_mul]
  have e9 : shortcutStep (46872118 + 120932352 * t) = 23436059 + 60466176 * t := by
    have h : 46872118 + 120932352 * t = 2 * (23436059 + 60466176 * t) := by ring
    rw [h, step_two_mul]
  have e10 : shortcutStep (23436059 + 60466176 * t) = 35154089 + 90699264 * t := by
    have h : 23436059 + 60466176 * t = 2 * (11718029 + 30233088 * t) + 1 := by ring
    rw [h, step_two_mul_add_one]; ring
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]

theorem gate_price : 2048 * 69984 = 2187 * 65536 ∧ 2048 < 2187 := by
  constructor <;> norm_num

#print axioms gate_g11

end GateBridgeWord
