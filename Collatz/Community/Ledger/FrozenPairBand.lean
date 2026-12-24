import Collatz.Community.Ledger.FrozenPairPotential

/-!
# Mismatch counts and the expected absolute grade

Finite binomial bounds in both directions on every odd affine offset
progression. The lower bound is §2 of n-7e8ba03620. The expressions W m e
use the starting signed grade, and W_origin evaluates the zero-grade case.
-/

namespace CollatzConjecture.PairClockTail.Frozen
noncomputable section

/-- Mean absolute position after m steps of a simple symmetric walk from e. -/
def W : ℕ → ℤ → ℝ
  | 0, e => e.natAbs
  | m+1, e => (W m (e+1) + W m (e-1))/2

theorem W_neg (m : ℕ) (e : ℤ) : W m (-e) = W m e := by
  induction m generalizing e with
  | zero => simp [W]
  | succ m ih =>
    rw [W,W,show -e+1=-(e-1) by omega, show -e-1=-(e+1) by omega, ih, ih,add_comm]

private theorem W_mid (m : ℕ) (e d : ℤ) :
    2*W m e ≤ W m (e+d)+W m (e-d) := by
  induction m generalizing e with
  | zero =>
    simp only [W]
    exact_mod_cast (show 2*e.natAbs ≤ (e+d).natAbs+(e-d).natAbs by omega)
  | succ m ih =>
    rw [W,W,W,show e+d+1=e+1+d by omega,show e+d-1=e-1+d by omega,
      show e-d+1=e+1-d by omega,show e-d-1=e-1-d by omega]
    linarith only [ih (e+1),ih (e-1)]

theorem W_zero_le (m : ℕ) (e : ℤ) : W m 0 ≤ W m e := by
  have h := W_mid m 0 e
  rw [zero_add,zero_sub,W_neg] at h
  linarith

private theorem W_shift (m : ℕ) (e d : ℤ) :
    W m (e+d) ≤ (e.natAbs : ℝ) + W m d := by
  induction m generalizing d with
  | zero =>
    simp only [W]
    exact_mod_cast (show (e+d).natAbs ≤ e.natAbs+d.natAbs by omega)
  | succ m ih =>
    rw [W,W,show e+d+1=e+(d+1) by omega,show e+d-1=e+(d-1) by omega]
    linarith only [ih (d+1),ih (d-1)]

theorem W_le (m : ℕ) (e : ℤ) : W m e ≤ (e.natAbs : ℝ) + W m 0 := by
  simpa using W_shift m e 0

theorem W_mono (m : ℕ) : W m 0 ≤ W (m+1) 0 := by
  rw [W,zero_add,zero_sub,W_neg]
  linarith only [W_zero_le m 1]

/-- The odd extension of killed survival to the integer line. -/
private def signedWalk : ℕ → ℤ → ℝ
  | 0, e => e.sign
  | m+1, e => (signedWalk m (e+1) + signedWalk m (e-1))/2

private theorem signed_neg (m : ℕ) (e : ℤ) : signedWalk m (-e) = -signedWalk m e := by
  induction m generalizing e with
  | zero => simp [signedWalk]
  | succ m ih =>
    rw [signedWalk,signedWalk,show -e+1=-(e-1) by omega,
      show -e-1=-(e+1) by omega, ih, ih]
    ring

private theorem signed_nat (m e : ℕ) : signedWalk m e = Radial.walk m e := by
  induction m generalizing e with
  | zero =>
    cases e with
    | zero => simp [signedWalk,Radial.walk]
    | succ e => simp [signedWalk,Radial.walk,Int.sign_eq_one_of_pos]
  | succ m ih =>
    cases e with
    | zero =>
      have h := signed_neg (m+1) 0
      rw [neg_zero] at h
      rw [Nat.cast_zero,Radial.floor_zero]
      linarith
    | succ e =>
      rw [Radial.walk,signedWalk,show (↑(e+1):ℤ)+1=↑(e+2) by omega,
        show (↑(e+1):ℤ)-1=↑e by omega, ih,ih,add_comm]

private theorem W_first (e : ℤ) : W 0 e = e * signedWalk 0 e := by
  rcases e with (_|e)|e <;> simp [W,signedWalk,Int.sign]
  positivity

/-- Separate the initial position from the contribution of each increment.
Each increment has the same correlation with the final sign. -/
private theorem W_signed (m : ℕ) (e : ℤ) :
    W (m+1) e = e * signedWalk (m+1) e +
      ((m+1:ℕ):ℝ) * (signedWalk m (e+1) - signedWalk m (e-1))/2 := by
  induction m generalizing e with
  | zero =>
    rw [W,W_first,W_first]
    simp only [signedWalk]
    push_cast
    ring
  | succ m ih =>
    rw [W,ih,ih]
    simp only [signedWalk,add_sub_cancel_right,sub_add_cancel]
    push_cast
    ring

theorem W_origin (m : ℕ) : W (m+1) 0 = ((m+1:ℕ):ℝ) * Radial.walk m 1 := by
  rw [W_signed,zero_add,zero_sub,signed_neg,←signed_nat]
  push_cast
  ring

end
end CollatzConjecture.PairClockTail.Frozen

/-!
# Counting mismatches in a complete dyadic block

We recover the exact distribution from the generating function of
FrozenPairPotential. The cutoff counts strictly fewer than m moves.
-/

namespace CollatzConjecture.PairClockTail.Frozen
noncomputable section
open Finset

/-- Probability of fewer than m grade moves by date t. -/
def missCDF : ℕ → ℕ → State → ℝ
  | _, 0, _ => 0
  | 0, _+1, _ => 1
  | t+1, m+1, x =>
    if Even x.2 then (missCDF t (m+1) (left x) + missCDF t (m+1) (right x))/2
    else (missCDF t m (left x) + missCDF t m (right x))/2

theorem missCDF_nonneg (t m : ℕ) (x : State) : 0 ≤ missCDF t m x := by
  induction t generalizing m x with
  | zero => cases m <;> simp [missCDF]
  | succ t ih =>
    cases m with
    | zero => simp [missCDF]
    | succ m =>
      rw [missCDF]
      split <;> exact div_nonneg (add_nonneg (ih _ _) (ih _ _)) (by norm_num)

open Polynomial

/-- The coefficient of degree j records the probability of exactly j moves. -/
def movePoly : ℕ → State → Polynomial ℝ
  | 0, _ => 1
  | t+1, x => (if Even x.2 then 1 else X) *
      (C (1/2 : ℝ) * (movePoly t (left x) + movePoly t (right x)))

theorem eval_movePoly (z : ℝ) (t : ℕ) (x : State) :
    (movePoly t x).eval z = moveGen z t x := by
  induction t generalizing x with
  | zero => simp [moveGen,movePoly]
  | succ t ih =>
    rw [moveGen,movePoly]
    split <;> simp only [eval_mul, eval_one, eval_X, eval_C, eval_add, ih] <;> ring

theorem dyadic_movePoly (t : ℕ) (e a b : ℤ) (ha : Odd a) :
    ∑ i ∈ range (2^t), movePoly t (e,b+a*i) = (1+X)^t := by
  apply Polynomial.funext
  intro z
  rw [eval_finsetSum]
  simp only [eval_movePoly, eval_pow, eval_add, eval_one, eval_X]
  exact dyadic_moveGen z t e a b ha

theorem missCDF_coeff (t m : ℕ) (x : State) :
    missCDF t m x = ∑ j ∈ range m, (movePoly t x).coeff j := by
  induction t generalizing m x with
  | zero =>
    cases m with
    | zero => simp [missCDF]
    | succ m =>
      rw [missCDF, movePoly, sum_range_succ']
      simp [Polynomial.coeff_one]
  | succ t ih =>
    cases m with
    | zero => simp [missCDF]
    | succ m =>
      rw [missCDF, movePoly]
      split
      · rw [one_mul]
        simp only [coeff_C_mul, coeff_add, ← mul_sum, sum_add_distrib, ← ih]
        ring
      · rw [sum_range_succ']
        simp only [coeff_X_mul, coeff_X_mul_zero, coeff_C_mul, coeff_add,
          ← mul_sum, sum_add_distrib, ← ih]
        ring

theorem dyadic_movePoly_coeff (t j : ℕ) (e a b : ℤ) (ha : Odd a) :
    ∑ i ∈ range (2^t), (movePoly t (e,b+a*i)).coeff j = (t.choose j : ℝ) := by
  rw [← finsetSum_coeff, dyadic_movePoly t e a b ha, coeff_one_add_X_pow]

/-- The exact binomial cumulative count for every odd affine block of offsets. -/
theorem dyadic_missCDF (t m : ℕ) (e a b : ℤ) (ha : Odd a) :
    ∑ i ∈ range (2^t), missCDF t m (e,b+a*i) =
      ∑ j ∈ range m, (t.choose j : ℝ) := by
  simp_rw [missCDF_coeff]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => dyadic_movePoly_coeff t j e a b ha


end
end CollatzConjecture.PairClockTail.Frozen

/-!
# A binomial count on each side of the expected absolute grade

The number of moves and the signs of the moves may be dependent.
The lower comparison fills any unused portion of a move budget by new
fair signs. The upper comparison charges at most one per excess clock.
-/
namespace CollatzConjecture.PairClockTail.Frozen
open Finset
open scoped Classical
noncomputable section

private theorem unchanged (x : State) (h : Even x.2) :
    (left x).1 = x.1 ∧ (right x).1 = x.1 := by
  obtain ⟨l,r⟩ := kGrade_step x
  simp only [kGrade,kMove,h,↓reduceIte,add_zero,sub_zero] at l r
  exact ⟨by exact_mod_cast l,by exact_mod_cast r⟩

private theorem moved (x : State) (h : ¬Even x.2) :
    (left x).1 = x.1+1 ∧ (right x).1 = x.1-1 := by
  obtain ⟨l,r⟩ := kGrade_step x
  simp only [kGrade,kMove,h,↓reduceIte] at l r
  exact ⟨by exact_mod_cast l,by exact_mod_cast r⟩

theorem missCDF_le (t m : ℕ) (x : State) : missCDF t m x ≤ 1 := by
  induction t generalizing m x with
  | zero => cases m <;> simp [missCDF]
  | succ t ih =>
    cases m with
    | zero => norm_num [missCDF]
    | succ m =>
      rw [missCDF]
      split
      · linarith only [ih (m+1) (left x),ih (m+1) (right x)]
      · linarith only [ih m (left x),ih m (right x)]

theorem fill (t m : ℕ) (x : State) :
    W m x.1 ≤ height t x + W m 0 * missCDF t m x := by
  induction t generalizing m x with
  | zero =>
    cases m with
    | zero => simp [W,missCDF,height,kmean,H,level]
    | succ m => simpa [height,kmean,H,level,missCDF] using W_le (m+1) x.1
  | succ t ih =>
    cases m with
    | zero =>
      rw [missCDF,mul_zero,add_zero]
      exact height_mono x (Nat.zero_le _)
    | succ m =>
      rw [height_succ,missCDF]
      split
      · rename_i h
        obtain ⟨a,b⟩ := unchanged x h
        have p := ih (m+1) (left x)
        have q := ih (m+1) (right x)
        rw [a] at p
        rw [b] at q
        linarith only [p,q]
      · rename_i h
        obtain ⟨a,b⟩ := moved x h
        have p := ih m (left x)
        have q := ih m (right x)
        rw [a] at p
        rw [b] at q
        rw [W]
        linarith only [p,q,mul_le_mul_of_nonneg_right (W_mono m) (missCDF_nonneg t m (left x)),
          mul_le_mul_of_nonneg_right (W_mono m) (missCDF_nonneg t m (right x))]

theorem binomial_floor (t m : ℕ) (e a b : ℤ) (ha : Odd a) (R : ℝ) :
    ((low t e a b R).card : ℝ) * (W m e - R) ≤
      W m 0 * ∑ j ∈ range m, (t.choose j : ℝ) := by
  have each (i : ℕ) (h : i ∈ low t e a b R) :
      W m e - R ≤ W m 0 * missCDF t m (e,b+a*i) := by
    have u : height t (e,b+a*i) ≤ R := (mem_filter.mp h).2
    have w := fill t m (e,b+a*i)
    dsimp only at w
    linarith only [u,w]
  have h := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,←mul_sum] at h
  have nn : 0 ≤ W m 0 := by
    clear h each
    induction m with
    | zero => simp [W]
    | succ m ih => exact ih.trans (W_mono _)
  rw [←dyadic_missCDF t m e a b ha]
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => missCDF_nonneg _ _ _) nn)

theorem initial (m : ℕ) (e : ℤ) : (e.natAbs : ℝ) ≤ W m e := by
  induction m generalizing e with
  | zero => exact le_rfl
  | succ m ih =>
    have l : 2*(e.natAbs:ℝ) ≤ (e+1).natAbs+( (e-1).natAbs:ℝ) := by
      exact_mod_cast (show 2*e.natAbs ≤ (e+1).natAbs+(e-1).natAbs by omega)
    rw [W]
    linarith only [ih (e+1),ih (e-1),l]

theorem excess (t m : ℕ) (x : State) :
    height t x ≤ W m x.1 + t * (1 - missCDF t (m+1) x) := by
  induction t generalizing m x with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact initial m x.1
  | succ t ih =>
    rw [height_succ,missCDF,Nat.cast_succ]
    split
    · rename_i h
      obtain ⟨a,b⟩ := unchanged x h
      have p := ih m (left x)
      have q := ih m (right x)
      rw [a] at p
      rw [b] at q
      linarith only [p,q,missCDF_le t (m+1) (left x),missCDF_le t (m+1) (right x)]
    · rename_i h
      obtain ⟨a,b⟩ := moved x h
      cases m with
      | zero =>
        have p := ih 0 (left x)
        have q := ih 0 (right x)
        rw [a,W] at p
        rw [b,W] at q
        have l : ((x.1+1).natAbs:ℝ) ≤ x.1.natAbs+1 := by exact_mod_cast
          (show (x.1+1).natAbs ≤ x.1.natAbs+1 by omega)
        have r : ((x.1-1).natAbs:ℝ) ≤ x.1.natAbs+1 := by exact_mod_cast
          (show (x.1-1).natAbs ≤ x.1.natAbs+1 by omega)
        simp only [missCDF,W]
        linarith only [p,q,l,r,mul_nonneg (Nat.cast_nonneg t) (missCDF_nonneg t 1 (left x)),
          mul_nonneg (Nat.cast_nonneg t) (missCDF_nonneg t 1 (right x))]
      | succ m =>
        have p := ih m (left x)
        have q := ih m (right x)
        rw [a] at p
        rw [b] at q
        rw [W]
        linarith only [p,q,missCDF_le t (m+1) (left x),missCDF_le t (m+1) (right x)]

def high (t : ℕ) (e a b : ℤ) (R : ℝ) :=
  (range (2^t)).filter fun i => R ≤ height t (e,b+a*(i:ℕ))

theorem binomial_ceiling (t m : ℕ) (e a b : ℤ) (ha : Odd a) (R : ℝ) :
    ((high t e a b R).card : ℝ) * (R - W m e) ≤
      t * (2^t - ∑ j ∈ range (m+1), (t.choose j : ℝ)) := by
  have each (i : ℕ) (h : i ∈ high t e a b R) :
      R - W m e ≤ t * (1 - missCDF t (m+1) (e,b+a*i)) := by
    have u : R ≤ height t (e,b+a*i) := (mem_filter.mp h).2
    have w := excess t m (e,b+a*i)
    dsimp only at w
    linarith only [u,w]
  have h := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,←mul_sum] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have eq : 2^t - ∑ j ∈ range (m+1), (t.choose j : ℝ) =
      ∑ i ∈ range (2^t), (1 - missCDF t (m+1) (e,b+a*i)) := by
    rw [sum_sub_distrib,dyadic_missCDF t (m+1) e a b ha]
    simp
  rw [eq]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun _ _ _ => sub_nonneg.mpr (missCDF_le _ _ _)

end
end CollatzConjecture.PairClockTail.Frozen

open CollatzConjecture.PairClockTail.Frozen
#print axioms W_origin
#print axioms dyadic_missCDF
#print axioms fill
#print axioms excess
#print axioms binomial_floor
#print axioms binomial_ceiling
