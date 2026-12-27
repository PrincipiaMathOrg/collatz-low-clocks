import Collatz.Community.Ledger.WalletZeroSuffixDebt
namespace CollatzConjecture.WalletZeroSuffixRate

/-- Binary logarithmic coordinates: c is the logarithm of 3/2. -/
theorem bound {c k M r s b E j f p : ℝ} (hc : 0 < c) (Mpos : 0 ≤ M)
    (last : s ≤ r) (bits : b ≤ s) (time : j-k ≤ M+r-s)
    (odd : f=k-b+E) (even : p=j-f) (price : j-k ≤ (1+c)*E)
    (drift : c*(f-max E 0) ≤ (1+c)*p+(s-b)) :
    c*k ≤ c*M+(1+2*c)*r :=by
  have cs:=mul_le_mul_of_nonneg_left last hc.le
  have cb:=mul_le_mul_of_nonneg_left bits hc.le
  have ct:=mul_le_mul_of_nonneg_left time hc.le
  have cp : p-b ≤ c*E :=by nlinarith only [even,odd,price]
  by_cases ep:0 ≤ E
  · rw [max_eq_left ep] at drift
    rw [even,odd] at drift
    nlinarith only [drift,price,ct,cs,cb,last]
  · have en:E ≤ 0:=by linarith
    rw [max_eq_right en,sub_zero] at drift
    have pb:p ≤ b:=by nlinarith only [cp,mul_nonpos_of_nonneg_of_nonpos hc.le en]
    have cpd:=mul_le_mul_of_nonneg_left pb hc.le
    rw [odd] at drift
    nlinarith only [cp,drift,cpd,cb,cs,last,mul_nonneg hc.le Mpos]

theorem cutoff {c k M r : ℝ} (base : 7 < 12*c) (rpos : 0 < r)
    (late : 7*M+26*r ≤ 7*k) : ¬c*k ≤ c*M+(1+2*c)*r :=by
  have cpos:0 ≤ c:=by linarith
  have cost:=mul_le_mul_of_nonneg_left late cpos
  have gain:=mul_lt_mul_of_pos_right base rpos
  intro small
  nlinarith only [cost,gain,small]

theorem logarithm_check : (2:ℕ)^19  <  3^12 :=by decide +kernel

theorem strong {c k M r s b E j f p : ℝ} (lo : 1  ≤  2*c) (hi : 5*c  ≤  3)
    (Mpos : 0  ≤  M) (last : s  ≤  r) (bits : b  ≤  s) (time : j-k  ≤  M+r-s)
    (odd : f=k-b+E) (even : p=j-f) (price : j-k  ≤  (1+c)*E)
    (drift : c*(f-max E 0)  ≤  2*c*p+c+(s-b)) :
    k  ≤  3*M/4+3*r+1 :=by
  have hc:0 < c:=by linarith
  have pp : p-b  ≤  c*E :=by nlinarith only [even,odd,price]
  have cs:=mul_le_mul_of_nonneg_left last hc.le
  have cb:=mul_le_mul_of_nonneg_left bits (show 0  ≤  3*c-1 by linarith)
  apply (mul_le_mul_iff_right₀ hc).mp
  by_cases ep:0  ≤  E
  · rw [max_eq_left ep,odd] at drift
    have both : (1+c)*(p-b)  ≤  c*(M+r-s) :=by
      have t:=mul_le_mul_of_nonneg_left time hc.le
      rw [even,odd] at pp ⊢
      nlinarith only [t,pp]
    have hh:=mul_le_mul_of_nonneg_right hi (show 0  ≤  M+r-s by linarith)
    have rate : 8*(p-b)  ≤  3*(M+r-s) :=by
      apply (mul_le_mul_iff_right₀ (show 0 < 1+c by linarith)).mp
      nlinarith only [hh,both]
    have rr:=mul_le_mul_of_nonneg_left rate hc.le
    nlinarith only [rr,drift,cb,cs]
  · have en:E  ≤  0:=by linarith
    rw [max_eq_right en,sub_zero,odd] at drift
    have pb:p  ≤  b:=by nlinarith only [pp,mul_nonpos_of_nonneg_of_nonpos hc.le en]
    have cmp:=mul_le_mul_of_nonneg_left pb (show 0  ≤  2*c-1 by linarith)
    nlinarith only [pp,drift,cmp,cb,cs,mul_nonneg hc.le Mpos]

theorem growth_checks : (2:ℕ)^3  <  3^2 ∧ 3^5  <  (2:ℕ)^8 :=by decide +kernel
#print axioms strong

#print axioms bound
#print axioms cutoff
end CollatzConjecture.WalletZeroSuffixRate
