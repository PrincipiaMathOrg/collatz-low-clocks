import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.Row314InverseTritWords
open Function
set_option maxHeartbeats 500000
set_option exponentiation.threshold 8192

private theorem odd_step (a : ℕ) (pa : 0 < a) :
    shortcutStep (2*a-1) = 3*a-1 := by
  have odd : ¬ Even (2*a-1) := by rw [Nat.even_iff]; omega
  rw [shortcutStep, if_neg odd]
  omega

/-- The first j actual shortcut steps are odd, including the case j=0. -/
private theorem odd_word (j n : ℕ) (pn : 0 < n) :
    shortcutStep^[j] (2^j*n-1) = 3^j*n-1 := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    have scale : 2^(j+1)*n = 2*(2^j*n) := by rw [pow_succ]; ring
    have shift : shortcutStep (2^(j+1)*n-1) = 2^j*(3*n)-1 := by
      rw [scale, odd_step _ (Nat.mul_pos (Nat.two_pow_pos j) pn),
        show 3*(2^j*n) = 2^j*(3*n) by ring]
    rw [iterate_succ_apply, shift, ih (3*n) (by omega), pow_succ, Nat.mul_assoc]

private theorem five_left (k : ℕ) : shortcutStep^[5] (2+32*k)=1+9*k := by
  have eqn := shortcutIterate_add_pow 5 2 k
  have one : shortcutStep^[5] 2=1 := by decide +kernel
  have slope : shortcutSlope 5 2=9 := by decide +kernel
  rw [one,slope] at eqn
  exact eqn

private theorem five_right (k : ℕ) : shortcutStep^[5] (26+32*k)=8+9*k := by
  have eqn := shortcutIterate_add_pow 5 26 k
  have eight : shortcutStep^[5] 26=8 := by decide +kernel
  have slope : shortcutSlope 5 26=9 := by decide +kernel
  rw [eight,slope] at eqn
  exact eqn

/-- The required residue and both affine tails, with no long numeric iteration. -/
theorem tails {b z : ℕ} (eqn : 32*b=5+9*z) :
    shortcutStep^[5] (z-1)=b ∧ shortcutStep^[5] (9*z-1)=9*b-1 := by
  let k := 1+2*z-7*b
  have bk : b=1+9*k := by dsimp only [k]; omega
  have zk : z=3+32*k := by omega
  constructor
  · exact (congrArg (shortcutStep^[5]) (show z-1=2+32*k by omega)).trans
      ((five_left k).trans bk.symm)
  · exact (congrArg (shortcutStep^[5]) (show 9*z-1=26+32*(9*k) by omega)).trans
      ((five_right (9*k)).trans (by omega))

/-- Every clock and exponent is symbolic throughout the argument. -/
theorem paths (n : ℕ) {b t : ℕ} (pt : 0 < t) (eqn : 32*b=5+3^(n+2)*t) :
    shortcutStep^[5+n] (2^n*t-1)=b ∧
    shortcutStep^[5+(n+2)] (2^(n+2)*t-1)=9*b-1 := by
  have split : (3:ℕ)^(n+2)*t = 9*(3^n*t) := by
    rw [pow_add]
    change 3^n*9*t=9*(3^n*t)
    ac_rfl
  obtain ⟨l,r⟩ := tails (b:=b) (z:=3^n*t) (eqn.trans (congrArg (fun z : ℕ => 5+z) split))
  constructor
  · exact (iterate_add_apply shortcutStep 5 n _).trans
      ((congrArg (shortcutStep^[5]) (odd_word n t pt)).trans l)
  · exact (iterate_add_apply shortcutStep 5 (n+2) _).trans
      ((congrArg (shortcutStep^[5]) (odd_word (n+2) t pt)).trans
        ((congrArg (fun z : ℕ => shortcutStep^[5] (z-1)) split).trans r))

/-- Only the powers with exponents 84, 76, 53, and 48 are reflected. -/
theorem price : (2:ℕ)^5788 ≤ 3^3652 := by
  have h : (2:ℕ)^84 ≤ 3^53 := by decide +kernel
  have k : (2:ℕ)^76 ≤ 3^48 := by decide +kernel
  calc
    (2:ℕ)^5788 = (2^84)^68*2^76 :=
      (pow_add (2:ℕ) (84*68) 76).trans
        (congrArg (fun x : ℕ => x*2^76) (pow_mul (2:ℕ) 84 68))
    _ ≤ (3^53)^68*3^48 := Nat.mul_le_mul (Nat.pow_le_pow_left h 68) k
    _ = 3^3652 :=
      ((pow_add (3:ℕ) (53*68) 48).trans
        (congrArg (fun x : ℕ => x*3^48) (pow_mul (3:ℕ) 53 68))).symm

theorem paths3652 {b t : ℕ} (pt : 0 < t) (eqn : 32*b=5+3^3652*t) :
    shortcutStep^[3655] (2^3650*t-1)=b ∧
    shortcutStep^[3657] (2^3652*t-1)=9*b-1 :=
  paths 3650 pt eqn

#print axioms tails
#print axioms paths
#print axioms price
#print axioms paths3652
end CollatzConjecture.Row314InverseTritWords
