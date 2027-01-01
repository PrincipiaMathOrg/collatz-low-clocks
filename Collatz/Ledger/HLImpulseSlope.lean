import Collatz.Ledger.HLImpulsePair

/-!
# Selecting a response index without a uniform bound on the motif length

For ‖z‖^L=1/2, the accumulated excess before a nonunit tells us
whether its impulse is strictly smaller than the initial term.
-/

namespace CollatzConjecture.HLImpulse

open HLScopeTwoRoot (F two minus)
open HLScopeFilter HLPriority HLGridBound IsUltrametricDist

variable {w : Seq} {z : F} {L H r n j i : ℕ}

def excess (w : Seq) (j : ℕ) := date w j-j

theorem ticks (w : Seq) (p : ∀ i, 0 < w i) (n : ℕ) : n ≤ date w n := by
  induction n with
  | zero => simp
  | succ n ih => rw [date]; have := p n; omega

theorem excess_step (p : ∀ i, 0 < w i) (n : ℕ) :
    excess w (n+1) = excess w n + (w n - 1) := by
  unfold excess
  rw [date]
  have := ticks w p n
  have := p n
  omega

theorem excess_mono (p : ∀ i, 0 < w i) : Monotone (excess w) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [excess_step p]
  omega

theorem scale_end (z : F) (w : Seq) (i n : ℕ) :
    scale z w i (n+1) = scale z w i n * slope z (w (i+n)) := by
  induction n generalizing i with
  | zero => simp [scale]
  | succ n ih =>
    rw [scale,ih (i+1),scale,show i+1+n=i+(n+1) by omega]
    ring

theorem mass_end (z : F) (w : Seq) (i n : ℕ) :
    mass z w i (n+1) = mass z w i n + scale z w i n * (2^w (i+n)-2) := by
  induction n generalizing i with
  | zero => simp [mass,scale]
  | succ n ih =>
    rw [mass,ih (i+1),mass,scale,show i+1+n=i+(n+1) by omega]
    ring

theorem scale_eq (p : ∀ j, 0 < w j) (z : F) (n : ℕ) :
    scale z w 0 n=2^excess w n/z^n := by
  induction n with
  | zero => simp [excess,scale,date]
  | succ n ih =>
    rw [scale_end,ih,Nat.zero_add,slope,excess_step p]
    have r : (2:F)^w n=2^(w n-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (p n)]
    rw [r,pow_add,pow_succ,show (2:F)^(w n-1)*2/(2*z) = 2^(w n-1)/z by
      rw [mul_comm (2:F) z,mul_div_mul_right _ _ two_ne_zero]]
    rw [div_mul_div_comm]

/-- The parameter H controls only the positions of the impulses
within w. The leading 2 has already contributed one unit of excess. -/
def Dense (w : Seq) (n H : ℕ) : Prop :=
  ∀ j<n, 1 < w j → j+1 < H*(excess w j+1)

theorem small_term (p : ∀ j, 0 < w j) (u : HLScopeTwoRoot.Unit L z)
    (r j : ℕ) (q : j+r < L*(excess w j+1)) :
    ‖scale z w 0 j * (2^w j-2)/z^r‖ < 1 := by
  have pos := norm_pos_iff.mpr u.nz
  have b : ‖(2:F)^w j-2‖ ≤ 1/2 := by
    apply (minus _ _).trans
    rw [norm_pow,two]
    exact max_le (pow_le_of_le_one (by norm_num) (by norm_num) (p j).ne') le_rfl
  rw [scale_eq p,norm_div,norm_mul,norm_div,norm_pow,norm_pow,norm_pow,two]
  rw [div_mul_eq_mul_div,div_div]
  have a := u.inverse q
  rw [pow_mul,u.eq,pow_succ,pow_add] at a
  exact (div_lt_one (by positivity)).mpr
    ((mul_le_mul_of_nonneg_left b (by positivity)).trans_lt a)

#print axioms excess_step
#print axioms excess_mono
#print axioms scale_end
#print axioms mass_end
#print axioms scale_eq
#print axioms small_term

theorem Dense.small (p : ∀ j, 0 < w j) (h : Dense w n H)
    (u : HLScopeTwoRoot.Unit L z) (le : H ≤ L) :
    ‖mass z w 0 n/z‖ < 1 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    have b := ih (fun j l => h j (by omega))
    rw [mass_end,Nat.zero_add,add_div]
    by_cases o : w n=1
    · rw [o]; simpa using b
    have a := (h n (by omega) (by have := p n; omega)).trans_le
      (Nat.mul_le_mul_right _ le)
    exact (norm_add_le_max _ _).trans_lt (max_lt b (by simpa using small_term p u 1 n a))

theorem mass_zero (z : F) (g : ∀ i<j, w i=1) : mass z w 0 j=0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [mass_end,Nat.zero_add,g j (by omega),ih (fun i l => g i (by omega))]
    simp

theorem ex_zero (p : ∀ j, 0 < w j) (g : ∀ i<j, w i=1) : excess w j=0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [excess_step p,g j (by omega),ih (fun i l => g i (by omega))]

theorem moved_small (p : ∀ j, 0 < w j)
    (g : ∀ i<j, w i=1) (q : 1 < w j) (l : j<n) (a : n ≤ r)
    (u : HLScopeTwoRoot.Unit (j+(r+1)) z) (eq : z^(j+(r+1))=2) :
    ‖1+mass z w 0 n/z^(r+1)‖ < 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases t : j=n
    · subst n
      rw [mass_end,Nat.zero_add,mass_zero z g,zero_add,scale_eq p,ex_zero p g,pow_zero]
      have v : (1:F)/z^j*(2^w j-2)/z^(r+1)=(2^w j-2)/2 := by
        rw [div_mul_eq_mul_div,one_mul,div_div,←pow_add,eq]
      rw [v,show (1:F)+(2^w j-2)/2=2^w j/2 by ring,norm_div,norm_pow,two]
      exact (div_lt_one (by norm_num)).mpr (by
        have t : (1/2:ℝ)^w j=(1/2)^(w j-1)*(1/2) := by rw [← pow_succ,Nat.sub_add_cancel (p j)]
        rw [t]
        exact mul_lt_of_lt_one_left (by norm_num)
          (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)))
    have b := ih (by omega) (by omega)
    have k : 2 ≤ excess w n+1 := by
      have z₁ := excess_mono p (show j+1 ≤ n by omega)
      rw [excess_step p] at z₁
      omega
    have m : n+(r+1) < (j+(r+1))*(excess w n+1) := by
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ k)
      omega
    rw [mass_end,Nat.zero_add,add_div,←add_assoc]
    exact (norm_add_le_max _ _).trans_lt (max_lt b (small_term p u (r+1) n m))

#print axioms Dense.small
#print axioms mass_zero
#print axioms ex_zero
#print axioms moved_small

end CollatzConjecture.HLImpulse
