import Collatz.Community.Ledger.AffineCap

/-!
# A constant prefactor for the binary suffix estimate

Use the full mixed and fixed counts in AffineCap.lifts, hence the
window determinant and the common integer label, at cap 1.273.
The overlap with the trivial count suffices for an absolute factor 12
at exponent .99998. The explicit statement covers q=0 as well.
-/
namespace CollatzConjecture.Binary126
open Real Finset WideData Function

variable {M : ℕ} {U : Finset ℕ}

private theorem absorb {m : ℝ} (hm : 112500 ≤ m) :
    100*(3*m+1)^9*(3:ℝ)^(0.999*m) ≤ (3:ℝ)^(0.99998*m) := by
  have mpos : 0 < m := by linarith only [hm]
  have l3 : 1 ≤ log 3 := by linarith only [log_three_gt_d9]
  have u3 : log 3 ≤ 1.1 := by linarith only [log_three_lt_d9]
  have c100 : log 100 ≤ 5 * log 3 := by
    have h := log_le_log (by norm_num : (0:ℝ) < 100) (by norm_num : (100:ℝ) ≤ 3^(5:ℕ))
    rw [log_pow] at h
    exact_mod_cast h
  have h := log_le_sub_one_of_pos (show 0 < (3*m+1) / 3^12 by positivity)
  rw [log_div (by positivity) (by positivity), log_pow] at h
  norm_num at h
  have slope := mul_le_mul_of_nonneg_left l3 (sub_nonneg.mpr hm)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_rpow (by norm_num),log_rpow (by norm_num)]
  push_cast
  linarith only [hm,h,c100,slope,u3]

theorem large (hm : 112500 ≤ M) (all : ∀ u ∈ U, Supported 1.273 M u) :
    (U.card:ℝ) ≤ (3:ℝ)^(0.99998*(M:ℝ)) :=
  (AffineCap.lifts all).trans (absorb (by exact_mod_cast hm))

theorem constant (all : ∀ u ∈ U, Supported 1.273 M u) :
    (U.card:ℝ) ≤ 12*(3:ℝ)^(0.99998*(M:ℝ)) := by
  rcases le_or_gt 112500 M with big|small
  · exact (large big all).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hm : (M:ℝ) < 112500 := by exact_mod_cast small
  have sub : U ⊆ range (3^M) := fun i hi => mem_range.mpr (all i hi).2.1
  have h := card_le_card sub
  rw [card_range] at h
  have c : (3:ℝ)^(2.25:ℝ) ≤ 12 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num) ?_
    rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3),
      show (2.25:ℝ)*((4:ℕ):ℝ) = ((9:ℕ):ℝ) by norm_num,rpow_natCast]
    norm_num
  calc
    (U.card:ℝ) ≤ (3:ℝ)^M := by exact_mod_cast h
    _ ≤ (3:ℝ)^((2.25:ℝ)+0.99998*M) := by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hm])
    _ ≤ _ := by
      rw [rpow_add (by norm_num : (0:ℝ) < 3)]
      exact mul_le_mul_of_nonneg_right c (by positivity)

def Paid (M u : ℕ) : Prop := 0 < u ∧ u < 3^M ∧ ∃ m mq q j y : ℕ,
    m+1=2^(4*M+82)*u ∧ q ≤ 4*M+82 ∧ 2^q*(mq+1)=3^q*(m+1) ∧
    5308443*y ≤ 4*m+2 ∧ shortcutStep^[j] y = mq ∧ q+M < shortcutOddCount j y ∧
    100*shortcutOddCount j y ≤ 100*q+126*M

theorem supported {u : ℕ} (hu : Paid M u) : Supported 1.273 M u := by
  obtain ⟨pos,top,m,mq,q,j,y,ex,hq,eq,pay,hit,lo,hi⟩ := hu
  refine ⟨pos,top,m,mq,q,j,y,ex,hq,eq,pay,hit,by omega,?_⟩
  have h : (100:ℝ)*((shortcutOddCount j y-q:ℕ):ℝ) ≤ 126*(M:ℝ) := by
    exact_mod_cast (show 100*(shortcutOddCount j y-q) ≤ 126*M by omega)
  linarith only [h, Nat.cast_nonneg (α := ℝ) M]

theorem twelve (all : ∀ u ∈ U, Paid M u) :
    (U.card:ℝ) ≤ 12*(3:ℝ)^(0.99998*(M:ℝ)) :=
  constant (fun u hu => supported (all u hu))

theorem requested (all : ∀ u ∈ U, Paid M u) :
    (U.card:ℝ) ≤ 100*((2:ℝ)*M+1)^9*(3:ℝ)^(0.99998*(M:ℝ)) := by
  have m : 1 ≤ (2:ℝ)*M+1 := by linarith only [Nat.cast_nonneg (α := ℝ) M]
  exact (twelve all).trans (mul_le_mul_of_nonneg_right
    (by linarith only [one_le_pow₀ m (n := 9)]) (by positivity))

#print axioms large
#print axioms constant
#print axioms requested
end CollatzConjecture.Binary126
