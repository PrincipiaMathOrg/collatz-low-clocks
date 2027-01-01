import Collatz.Community.Ledger.WalletZeroSuffixRate
namespace CollatzConjecture.WalletAllSuffixRate

theorem persistent {c k M r s a b E j f p : ℝ} (lo : 1 ≤ 2*c) (hi : 5*c ≤ 3)
    (Mpos : 0 ≤ M) (last : s ≤ r) (bits : b ≤ s) (apos : 0 ≤ a) (bpos : 0 ≤ b)
    (time : j-k ≤ M+r-s) (odd : f=k+a-b+E) (even : p=j-f)
    (price : j-k ≤ (1+c)*E)
    (drift : c*(f-max E 0) ≤ 2*c*p+c+(s-b)+c*max (a-b) 0) :
    k ≤ 3*M/4+3*r+1 :=by
  have hc : 0<c:=by linarith
  have ca:=mul_le_mul_of_nonneg_left apos hc.le
  have cc:=mul_le_mul_of_nonneg_left bits (show 0≤3*c-1 by linarith)
  have cs:=mul_le_mul_of_nonneg_left last hc.le
  have pay : p+(a-b)≤c*E:=by nlinarith only [odd,even,price]
  have ma : max (a-b) 0≤a:=max_le (by linarith) apos
  have cm:=mul_le_mul_of_nonneg_left ma hc.le
  apply (mul_le_mul_iff_right₀ hc).mp
  by_cases ep : 0≤E
  · rw [max_eq_left ep,odd] at drift
    have both : (1+c)*(p+(a-b))≤c*(M+r-s):=by
      have t:=mul_le_mul_of_nonneg_left time hc.le
      rw [even,odd] at pay ⊢
      nlinarith only [t,pay]
    have hh:=mul_le_mul_of_nonneg_right hi (show 0≤M+r-s by linarith)
    have rate : 8*(p+(a-b))≤3*(M+r-s):=by
      apply (mul_le_mul_iff_right₀ (show 0<1+c by linarith)).mp
      nlinarith only [hh,both]
    have rr:=mul_le_mul_of_nonneg_left rate hc.le
    nlinarith only [rr,drift,cm,cc,cs,ca]
  · have en : E≤0:=by linarith
    rw [max_eq_right en,sub_zero,odd] at drift
    have pb : p+(a-b)≤0:=by nlinarith only [pay,mul_nonpos_of_nonneg_of_nonpos hc.le en]
    have cmp:=mul_le_mul_of_nonneg_left pb (show 0≤2*c-1 by linarith)
    nlinarith only [pay,drift,cm,cmp,cc,cs,ca,mul_nonneg hc.le Mpos]

#print axioms persistent
end CollatzConjecture.WalletAllSuffixRate
