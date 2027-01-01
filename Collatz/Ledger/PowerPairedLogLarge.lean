import Collatz.Ledger.PowerPairedLogSigned
import Collatz.Ledger.PowerPairedLogLcm

namespace CollatzConjecture.PowerPairedLog

/-! An effective one-sided separation for all large B. -/

theorem absorb {n : ℕ} (hn : 100 ≤ n) :
    12*512*((n:ℝ)+1)*(81/100)^n < 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have s : (100:ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    rw [pow_succ]
    linarith only [ih,mul_le_mul_of_nonneg_right s
      (show (0:ℝ) ≤ (81/100)^n by positivity),
      (show (0:ℝ) ≤ (81/100)^n by positivity)]

theorem below_one {A B n : ℕ} (hn : 100 ≤ n) (bn : B < 512*(n+1))
    (lo : 3*B < 2*A) (hi : A ≤ 2*B) :
    (Nat.lcmUpto (16*n+1) : ℝ)*form A B (G n) < 1 := by
  have lc : (Nat.lcmUpto (16*n+1) : ℝ) ≤ 4^(16*n+1) := by
    exact_mod_cast lcm_le_four (16*n+1)
  obtain ⟨l,r⟩ := form_bounds n lo hi
  have p : 0 ≤ form A B (G n) := le_trans (by positivity) l
  have b : (B:ℝ) ≤ 512*((n:ℝ)+1) := by exact_mod_cast bn.le
  calc
    _ ≤ (4:ℝ)^(16*n+1)*(3*B*((9/10)/4^8)^(2*n)) := mul_le_mul lc r p (by positivity)
    _ = 12*(B:ℝ)*(81/100)^n := by
      rw [pow_add, pow_one, pow_mul ((9:ℝ)/10/4^8) 2, pow_mul (4:ℝ) 16,
        show ((9:ℝ)/10/4^8)^2 = (81/100)/4^16 by norm_num, div_pow]
      field_simp
      ring
    _ ≤ 12*512*((n:ℝ)+1)*(81/100)^n := by
      rw [mul_assoc (12:ℝ) 512]
      gcongr
    _ < _ := absorb hn

theorem large_gap {A B n : ℕ} (hn : 100 ≤ n) (bn : B < 512*(n+1))
    (lo : 3*B < 2*A) (hi : A ≤ 2*B) (p : 0 < gap A B) :
    1/2^(150*n+9) ≤ gap A B := by
  let L : ℝ := Nat.lcmUpto (16*n+1)
  have lp : 0 < L := by unfold L; exact_mod_cast Nat.lcmUpto_pos _
  have small : L*form A B (G n) < 1 := below_one hn bn lo hi
  obtain ⟨c,hc,cb,z,hz⟩ := integer_form (expandG n) A B
  change L*(form A B (G n) - c*gap A B) = z at hz
  have rz : (z:ℝ) < 1 := by
    linarith only [hz,small,mul_nonneg lp.le (mul_nonneg hc p.le)]
  have nz : (z:ℝ) ≤ 0 := by
    have z1 : z < 1 := by exact_mod_cast rz
    exact_mod_cast (show z ≤ 0 by omega)
  have h : form A B (G n) ≤ c*gap A B := by
    apply sub_nonpos.mp
    exact nonpos_of_mul_nonpos_right (hz.trans_le nz) lp
  have w := ((form_bounds n lo hi).1.trans h).trans
    (mul_le_mul_of_nonneg_right (cb.trans (budget n)) p.le)
  rw [div_le_iff₀ (by positivity)] at w ⊢
  rw [show 150*n+9 = (90*n+4)+(60*n+5) by omega, pow_add, ← mul_assoc,
    mul_comm (gap A B)]
  exact w

theorem large_exclusion {A B : ℕ} (hb : 51200 ≤ B)
    (lo : 3*B < 2*A) (hi : A ≤ 2*B) (p : 0 < gap A B)
    (h : gap A B < 1/2^(B/2)) : False := by
  have a := large_gap (n := B/512) (by omega) (by omega) lo hi p
  exact (not_lt_of_ge (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 150*(B/512)+9 ≤ B/2 by omega)))) (a.trans_lt h)

#print axioms absorb
#print axioms below_one
#print axioms large_gap
#print axioms large_exclusion
end CollatzConjecture.PowerPairedLog
