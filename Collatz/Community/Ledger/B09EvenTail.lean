import Collatz.Community.Ledger.B09LiftMoment

namespace CollatzConjecture.B09EvenTail
open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000


open B09AffineMoment B09LiftMoment B09HighCount B09PrefixSurvival

/-- The moment at zero produces an all-even tail without searching for it. -/
theorem even (a b k : ℕ) (odd : b%2=1) :
    ∃ i, i < 2^k ∧ shortcutOddCount k (a+b*i) = 0 := by
  have h := affine a b k odd 0
  rw [add_zero,one_pow] at h
  by_contra! no
  have z : (∑ i ∈ range (2^k), (0:ℝ)^shortcutOddCount k (a+b*i)) = 0 :=
    sum_eq_zero (fun i hi => zero_pow (no i (mem_range.mp hi)))
  exact zero_ne_one (z.symm.trans h)

theorem choose (a b d k : ℕ) (odd : b%2=1) :
    ∃ i, i < 2^k ∧ ∀ t, shortcutOddCount (d+k) (a+2^d*b*(i+2^k*t)) =
        shortcutOddCount d a := by
  obtain ⟨i,lt,eq⟩ := even (shortcutStep^[d] a) _ k (odd_product (third (shortcutOddCount d a)) odd)
  refine ⟨i,lt,fun t => ?_⟩
  rw [show a+2^d*b*(i+2^k*t)=a+2^d*b*i+2^(d+k)*(b*t) by rw [pow_add]; ring,
      shortcutOddCount_add_pow, B09LiftMoment.split, eq, add_zero]

theorem small (k n : ℕ) : shortcutOddCount k n ≤ k := by
  induction k with
  | zero => simp [shortcutOddCount]
  | succ k ih => rw [shortcutOddCount_succ_last];omega

theorem two {u v b d k l C : ℕ} (odd : b%2=1)
    (first : C*3^shortcutOddCount d u < 2^(d+k))
    (last : C*3^(shortcutOddCount d v+k) < 2^(d+k+l)) :
    ∃ i, i < 2^(k+l) ∧ ∀ t,
      ¬High C (d+k) (u+2^d*b*(i+2^(k+l)*t)) ∧
      ¬High C (d+k+l) (v+2^d*b*(i+2^(k+l)*t)) := by
  obtain ⟨x,p,h⟩ := choose u b d k odd
  obtain ⟨y,q,g⟩ := choose (v+2^d*b*x) b (d+k) l odd
  have lt : x+2^k*y < 2^(k+l) := by
    rw [pow_add]
    have z := Nat.mul_le_mul_left (2^k) (show y+1≤2^l by omega)
    rw [mul_add,mul_one] at z
    omega
  refine ⟨x+2^k*y,lt,fun t => ?_⟩
  unfold High
  rw [show x+2^k*y+2^(k+l)*t=x+2^k*(y+2^l*t) by rw [pow_add];ring, h,
      show v+2^d*b*(x+2^k*(y+2^l*t))=v+2^d*b*x+2^(d+k)*b*(y+2^l*t) by rw [pow_add];ring,
      g, B09LiftMoment.split]
  refine ⟨not_le.mpr first,not_le.mpr (lt_of_le_of_lt ?_ last)⟩
  gcongr
  exact small _ _

#print axioms even
#print axioms choose
#print axioms small
#print axioms two
end CollatzConjecture.B09EvenTail
