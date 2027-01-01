import Collatz.Ledger.PowerPairedLogClear

namespace CollatzConjecture.PowerPairedLog

open Real

/-! One rational lower approximation suffices to cover the entire
middle range. The two comparisons are kernel computations on naturals. -/

set_option exponentiation.threshold 55000 in
theorem compare_exact :
    (2:ℕ)^50508 < 3^31867 ∧ 3^31867*130000 < 2^50508*130001 := by
  decide +kernel

theorem compare_log_of {m n : ℕ} (h₀ : (2:ℕ)^m < 3^n)
    (h₁ : 3^n*130000 < 2^m*130001) :
    0 < (n:ℝ)*log 3 - m*log 2 ∧ (n:ℝ)*log 3 - m*log 2 ≤ 1/130000 := by
  have h : (2:ℝ)^m < 3^n := by exact_mod_cast h₀
  have c : (3:ℝ)^n*130000 < 2^m*130001 := by exact_mod_cast h₁
  have p : 0 < (2:ℝ)^m := pow_pos (by norm_num) _
  have e : (n:ℝ)*log 3 - m*log 2 = log (3^n/2^m) := by
    rw [log_div (by positivity) p.ne', log_pow, log_pow]
  rw [e]
  refine ⟨log_pos ((one_lt_div p).mpr h), (log_le_sub_one_of_pos (by positivity)).trans ?_⟩
  rw [sub_le_iff_le_add, div_le_iff₀ p]
  linarith only [c]

theorem compare_log :
    0 < 31867*log 3 - 50508*log 2 ∧
      31867*log 3 - 50508*log 2 ≤ 1/130000 := by
  simpa only [Nat.cast_ofNat] using compare_log_of compare_exact.1 compare_exact.2

theorem small_gap {A B : ℕ} (b : 36 ≤ B) (h : gap A B < 1/2^(B/2)) :
    gap A B < 1/262144 := by
  apply h.trans_le
  rw [show (262144:ℝ) = 2^18 by norm_num]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

theorem compare_middle {A B : ℕ} (lo : 36 ≤ B) (hi : B ≤ 51200) (p : 0 < gap A B)
    (h : gap A B < 1/2^(B/2)) : False := by
  have a := small_gap lo h
  obtain ⟨l,r⟩ := compare_log
  have pl : 0 < log 2 := log_pos (by norm_num)
  have kl : (31867*(A:ℝ)-50508*B)*log 2 > 0 := by
    unfold gap at p
    linarith only [p,mul_nonneg (Nat.cast_nonneg B) l.le]
  have natural : 50508*B < 31867*A := by
    have pos := pos_of_mul_pos_left kl pl.le
    exact_mod_cast (sub_pos.mp pos)
  have kv : 50508*(B:ℝ)+1 ≤ 31867*A := by
    exact_mod_cast (show 50508*B+1 ≤ 31867*A by omega)
  have ub : (B:ℝ) ≤ 51200 := by exact_mod_cast hi
  unfold gap at a
  linarith only [log_two_gt_d9,a,ub,mul_le_mul_of_nonneg_left r (Nat.cast_nonneg B),
    mul_le_mul_of_nonneg_right kv pl.le]

theorem narrow {A B : ℕ} (lo : 36 ≤ B) (p : 0 < gap A B)
    (h : gap A B < 1/2^(B/2)) : 3*B < 2*A ∧ A ≤ 2*B := by
  have a := small_gap lo h
  have b : (36:ℝ) ≤ B := by exact_mod_cast lo
  unfold gap at p a
  have low : 3*(B:ℝ) < 2*A := by
    linarith only [b,p,mul_lt_mul_of_pos_left log_three_gt_d9 (by linarith : (0:ℝ) < B),
      mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg A)]
  have high : (A:ℝ) ≤ 2*B := by
    linarith only [b,a,mul_lt_mul_of_pos_left log_three_lt_d9 (by linarith : (0:ℝ) < B),
      mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg A)]
  exact_mod_cast And.intro low high

theorem gap_of_powers {A B : ℕ} (p : 3^B < 2^A)
    (h : 2^(B/2)*(2^A-3^B)<3^B) : 0 < gap A B ∧ gap A B < 1/2^(B/2) := by
  have q : (3:ℝ)^B < 2^A := by exact_mod_cast p
  have t : (2:ℝ)^(B/2)*(2^A-3^B)<3^B := by
    have e : ((2^(B/2)*(2^A-3^B):ℕ):ℝ) < ((3^B:ℕ):ℝ) := Nat.cast_lt.mpr h
    rw [Nat.cast_mul, Nat.cast_sub p.le] at e
    push_cast at e
    exact e
  have e : gap A B = log (2^A/3^B) := by
    rw [log_div (by positivity) (by positivity), log_pow, log_pow]
    rfl
  rw [e]
  refine ⟨log_pos ((one_lt_div (by positivity)).mpr q),
    (log_le_sub_one_of_pos (by positivity)).trans_lt ?_⟩
  rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
  field_simp
  linarith only [t]

#print axioms compare_exact
#print axioms compare_log
#print axioms small_gap
#print axioms compare_middle
#print axioms narrow
#print axioms gap_of_powers
end CollatzConjecture.PowerPairedLog
