import Collatz.Ledger.MixedAffineOccupation

/-!
# The occupation bound on a full binary period of the actual affine inputs
-/
namespace CollatzConjecture.MixedAffine

def oddSteps : ℕ → ℕ → ℕ
  | 0,_ => 0
  | t+1,x => x%2 + oddSteps t (shortcutStep x)

namespace Pair
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def level (s : Pair) (t x : ℕ) : ℤ :=
  s.gap + oddSteps t (s.left.val x) - oddSteps t (s.right.val x)

def score (s : Pair) (d : ℤ) (n x : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, if s.level t x=d then (1:ℝ) else 0

variable (s : Pair) (d : ℤ)

theorem parity_index (y : Arm) (r x : ℕ) : y.val (2*x+r)%2=y.bit r := by
  have a : y.val (2*x+r)=2*(y.slope*x)+y.val r := by unfold Arm.val;ring
  rw [a,Arm.bit]
  omega

theorem level_succ (r t x : ℕ) :
    s.level (t+1) (2*x+r)=(s.child r).level t x := by
  rw [level,oddSteps,oddSteps,Arm.step,Arm.step,parity_index,parity_index,level,gap_child]
  simp only [child,Nat.cast_add]
  ring

theorem score_succ (n r x : ℕ) :
    s.score d (n+1) (2*x+r)=(s.child r).score d n x + s.here d := by
  unfold score
  rw [Finset.sum_range_succ']
  simp only [level_succ,here,show s.level 0 (2*x+r)=s.gap by simp [level,oddSteps]]

theorem split_sum (f : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (2*k), f i =
      (∑ i ∈ Finset.range k, f (2*i+0)) + ∑ i ∈ Finset.range k, f (2*i+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,show 2*k+2=2*k+1+1 by omega,
      Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ,Finset.sum_range_succ]
    simp only [Nat.add_zero]
    ring

theorem empirical (n : ℕ) :
    (∑ x ∈ Finset.range (2^n), s.score d n x) = (2:ℝ)^n * visits d n s := by
  induction n generalizing s with
  | zero => simp [score,visits]
  | succ n ih =>
    rw [pow_succ' (2:ℕ),split_sum]
    simp only [score_succ,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,ih,visits]
    push_cast
    ring

theorem period_bound {p : ℕ} (hp : 0<p) (h : Exact p (s.reduced d)) (n : ℕ) :
    (∑ x ∈ Finset.range (2^n), s.score d n x) ≤
      (2:ℝ)^n*((p+2:ℝ)*(1+Real.sqrt n)) := by
  rw [s.empirical]
  exact mul_le_mul_of_nonneg_left (occupation hp h n) (by positivity)

#print axioms level_succ
#print axioms empirical
#print axioms period_bound
end
end Pair
end CollatzConjecture.MixedAffine
