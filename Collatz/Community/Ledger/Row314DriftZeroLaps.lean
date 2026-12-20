import Collatz.Community.Ledger.ThreeRow314Price

/-! Shared lap and entry lemmas for the clock-5 drift-zero fusion cells (template: Row314DriftZeroFusion). -/

namespace CollatzConjecture.Row314DriftZeroLaps
open Function

private theorem lap55 (K : ℕ) (hK : 1 ≤ K) :
    shortcutStep^[11] (2048*K-55) = 2187*K-55 := by
  have h1 : shortcutStep (2048*K-55) = 3072*K-82 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (3072*K-82) = 1536*K-41 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (1536*K-41) = 2304*K-61 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (2304*K-61) = 3456*K-91 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (3456*K-91) = 5184*K-136 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (5184*K-136) = 2592*K-68 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (2592*K-68) = 1296*K-34 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (1296*K-34) = 648*K-17 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (648*K-17) = 972*K-25 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (972*K-25) = 1458*K-37 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (1458*K-37) = 2187*K-55 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem lap37 (K : ℕ) (hK : 1 ≤ K) :
    shortcutStep^[11] (2048*K-37) = 2187*K-37 := by
  have h1 : shortcutStep (2048*K-37) = 3072*K-55 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (3072*K-55) = 4608*K-82 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (4608*K-82) = 2304*K-41 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (2304*K-41) = 3456*K-61 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (3456*K-61) = 5184*K-91 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (5184*K-91) = 7776*K-136 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (7776*K-136) = 3888*K-68 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (3888*K-68) = 1944*K-34 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (1944*K-34) = 972*K-17 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (972*K-17) = 1458*K-25 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (1458*K-25) = 2187*K-37 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

theorem yhead (M : ℕ) (hM : 1 ≤ M) :
    shortcutStep^[19] (524288*M-991) = 19683*M-37 := by
  have h1 : shortcutStep (524288*M-991) = 786432*M-1486 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (786432*M-1486) = 393216*M-743 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (393216*M-743) = 589824*M-1114 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (589824*M-1114) = 294912*M-557 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (294912*M-557) = 442368*M-835 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (442368*M-835) = 663552*M-1252 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (663552*M-1252) = 331776*M-626 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (331776*M-626) = 165888*M-313 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (165888*M-313) = 248832*M-469 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (248832*M-469) = 373248*M-703 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (373248*M-703) = 559872*M-1054 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (559872*M-1054) = 279936*M-527 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (279936*M-527) = 419904*M-790 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (419904*M-790) = 209952*M-395 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (209952*M-395) = 314928*M-592 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h16 : shortcutStep (314928*M-592) = 157464*M-296 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h17 : shortcutStep (157464*M-296) = 78732*M-148 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h18 : shortcutStep (78732*M-148) = 39366*M-74 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h19 : shortcutStep (39366*M-74) = 19683*M-37 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]

theorem laps55 (n K : ℕ) (hK : 1 ≤ K) :
    shortcutStep^[11*n] (2048^n*K-55) = 2187^n*K-55 := by
  induction n generalizing K with
  | zero => simp
  | succ n ih =>
    have e1 : 11*(n+1) = 11*n+11 := by ring
    have e2 : 2048^(n+1)*K = 2048*(2048^n*K) := by ring
    have e3 : 2187*(2048^n*K) = 2048^n*(2187*K) := by ring
    have e4 : 2187^n*(2187*K) = 2187^(n+1)*K := by ring
    have p : 1 ≤ 2048^n*K := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
    rw [e1, iterate_add_apply, e2, lap55 _ p, e3, ih _ (by omega), e4]

theorem laps37 (n K : ℕ) (hK : 1 ≤ K) :
    shortcutStep^[11*n] (2048^n*K-37) = 2187^n*K-37 := by
  induction n generalizing K with
  | zero => simp
  | succ n ih =>
    have e1 : 11*(n+1) = 11*n+11 := by ring
    have e2 : 2048^(n+1)*K = 2048*(2048^n*K) := by ring
    have e3 : 2187*(2048^n*K) = 2048^n*(2187*K) := by ring
    have e4 : 2187^n*(2187*K) = 2187^(n+1)*K := by ring
    have p : 1 ≤ 2048^n*K := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
    rw [e1, iterate_add_apply, e2, lap37 _ p, e3, ih _ (by omega), e4]

theorem key_mod (j w r : ℕ) (hw : w % 32 = r) : (2187^(8*j)*w) % 32 = r % 32 := by
  rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]
  norm_num

theorem labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply']; exact (ih n).trans (inv _)

#print axioms laps55
#print axioms laps37
#print axioms yhead
end CollatzConjecture.Row314DriftZeroLaps
