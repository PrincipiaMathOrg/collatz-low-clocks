import Mathlib
import Collatz.Community.Ledger.CdeaGapComponents789

/-! [lean-c] Stage14 for lean-febf58d527c2: affine-in-c endpoint
lemmas for the finite-box breakpoint check. A single affine gap
nonnegative at both endpoints is nonnegative throughout; two affine
gaps both negative at c force their crossing value relation.
Full delta=4..9 components NOT established. -/
namespace CollatzConjecture.CdeaGap

theorem affine_nonneg_of_endpoints {p q clo chi c : ℝ}
    (hlo : 0 ≤ p * clo + q) (hhi : 0 ≤ p * chi + q)
    (hc1 : clo ≤ c) (hc2 : c ≤ chi) (hlt : clo < chi) :
    0 ≤ p * c + q := by
  have h1 : (chi - c) * (p * clo + q) + (c - clo) * (p * chi + q)
      = (chi - clo) * (p * c + q) := by ring
  have h2 : 0 ≤ (chi - clo) * (p * c + q) := by
    rw [← h1]
    exact add_nonneg (mul_nonneg (by linarith) hlo)
      (mul_nonneg (by linarith) hhi)
  by_contra hcon
  push_neg at hcon
  have h3 : (chi - clo) * (p * c + q) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hcon
  linarith

theorem affine_neg_of_endpoints {p q clo chi c : ℝ}
    (hlo : p * clo + q < 0) (hhi : p * chi + q < 0)
    (hc1 : clo ≤ c) (hc2 : c ≤ chi) (hlt : clo < chi) :
    p * c + q < 0 := by
  rcases eq_or_lt_of_le hc1 with rfl | hc1'
  · exact hlo
  rcases eq_or_lt_of_le hc2 with rfl | hc2'
  · exact hhi
  have h1 : (chi - c) * (p * clo + q) + (c - clo) * (p * chi + q)
      = (chi - clo) * (p * c + q) := by ring
  have hneg : (chi - c) * (p * clo + q) + (c - clo) * (p * chi + q) < 0 :=
    add_neg (mul_neg_of_pos_of_neg (by linarith) hlo)
      (mul_neg_of_pos_of_neg (by linarith) hhi)
  rw [h1] at hneg
  by_contra hcon
  push_neg at hcon
  have h3 : 0 ≤ (chi - clo) * (p * c + q) :=
    mul_nonneg (by linarith) hcon
  linarith
end CollatzConjecture.CdeaGap
