import Mathlib

/- e-cap pruning (lean-ac75de56e363, thinking-n): abstract symbolic-L
inequalities. L kept symbolic with explicit bounds only where stated;
census soundness / alpha_f NOT established. -/

namespace ECapPruning

/-- e = D - L*Q changes by d - L*q under a step (d,q). -/
theorem step_change (L D Q d q : ℝ) :
    (D + d) - L * (Q + q) - (D - L * Q) = d - L * q := by ring

/-- A step with d >= 1, q <= 13 drops e by at most 13L - 1 (L >= 0). -/
theorem step_ge (L d q : ℝ) (hL : 0 ≤ L) (hd : 1 ≤ d) (hq : q ≤ 13) :
    1 - 13 * L ≤ d - L * q := by
  have h : L * q ≤ L * 13 := mul_le_mul_of_nonneg_left hq hL
  linarith

/-- A child with e2 < 16 reached by a step d >= 1, q <= 16 has
parent e < 15 + 16L. -/
theorem parent_lt (L e e2 d q : ℝ) (hL : 0 ≤ L) (hd : 1 ≤ d)
    (hq : q ≤ 16) (hstep : e2 = e + d - L * q) (hchild : e2 < 16) :
    e < 15 + 16 * L := by
  have h : L * q ≤ L * 16 := mul_le_mul_of_nonneg_left hq hL
  linarith

/-- Iterated drop bound: if every step drops e by at most c, then
e k >= e 0 - k*c. -/
theorem iterated_drop (e : ℕ → ℝ) (c : ℝ)
    (h : ∀ i, e i - c ≤ e (i + 1)) : ∀ k, e 0 - k * c ≤ e k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := h k
    have h2 : ((k + 1 : ℕ) : ℝ) * c = k * c + c := by push_cast; ring
    rw [h2]
    linarith

/-- Contrapositive ancestor bound: if all k steps have q <= 13
(so drop at most 13L - 1 each) and the descendant has
e k < 15 + 16L, then the ancestor satisfies
e 0 <= (15 + 16L) + (13L - 1) * k.  Hence an ancestor strictly
above that bound reaches such a descendant only via a step q >= 14. -/
theorem ancestor_le (L : ℝ) (hL : 0 ≤ L) (e : ℕ → ℝ) (k : ℕ)
    (hstep : ∀ i, e (i + 1) - e i ≥ 1 - 13 * L)
    (hdesc : e k < 15 + 16 * L) :
    e 0 ≤ (15 + 16 * L) + (13 * L - 1) * k := by
  have h := iterated_drop e (13 * L - 1) (fun i => by have := hstep i; linarith) k
  have hk : (0 : ℝ) ≤ k := by exact_mod_cast Nat.zero_le k
  linarith

/-- Numeric forms under explicit L bounds (L = log2 3 - 1 satisfies
these; that identification is a hypothesis here, not proved). -/
theorem numeric_bounds (L : ℝ) (h1 : 0.58496 < L) (h2 : L < 0.58497) :
    24.35936 < 15 + 16 * L ∧ 15 + 16 * L < 24.35952 ∧
    6.60448 < 13 * L - 1 ∧ 13 * L - 1 < 6.60461 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end ECapPruning
