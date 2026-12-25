import Collatz.Community.Ledger.WalletChartPrefixCertificate
namespace CollatzConjecture.WalletChartUpperCertificate
open WalletChartPrefixCertificate (partial_fee counted)
open WalletChartNaturalPrice (Match start entrance W D)
open WalletChartNaturalPorts (owner slope forward)
open WalletPositiveFareFloor (Path)
open WalletCriticalSampleCheck (S)
open WalletLadderWords (C up)
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount
theorem bounds {z b R j h k u g i} (pair:Match z b R j h k (u:ℕ))
    (fit:WalletChartAllMembers.Funded z b j h k g) (time:i≤20+j):
    2^g*slope z (!b)*2^i*(T^[i] (up (C u))) < (9*W)*S z*3^(O i (up (C u)))*owner z (!b) R:=by
  have p:Path j k ((start true u:ℤ)+1) ((owner z (!b) R:ℤ)+1):=by
    rw [show (start true u:ℤ)+1=2332092543642+3^25*(u:ℤ) by simp [start];ring]
    exact pair.2
  have ent:T^[20] (up (C u))=start true u:=entrance true u
  have c20:O 20 (up (C u))=13:=by
    rw [show up (C u)=up (C 0)+2^20*(3^12*u) by unfold up C;omega,shortcutOddCount_add_pow]
    decide +kernel
  have oc:O (20+j) (up (C u))=13+k:=by rw [shortcutOddCount_add,c20,ent,counted p]
  have target:T^[20+j] (up (C u))=owner z (!b) R:=by
    have eq:=forward p
    rw [Nat.add_comm,Function.iterate_add_apply,ent];omega
  have str:(2^g*slope z (!b))*2^(20+j)<((9*W)*S z)*3^(O (20+j) (up (C u))):=by
    rw [oc,pow_add,pow_add]
    have full:=fit.2
    change 2^g*D*slope z (!b)*2^j<W*S z*3^25*3^k at full
    have scaled:3^10*((2^g*slope z (!b))*(2^20*2^j))<3^10*(((9*W)*S z)*(3^13*3^k)):=by
      simpa only [D,show (61917364224:ℕ)=2^20*3^10 by decide,show (3:ℕ)^25=3^10*(9*3^13) by decide,
        Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using full
    exact Nat.lt_of_mul_lt_mul_left scaled
  have pos:0<T^[20+j] (up (C u)):=by rw [target];cases z <;> cases b <;> simp [owner,WalletChartNaturalPorts.intercept] <;> omega
  obtain ⟨s,hs⟩:=Nat.exists_eq_add_of_le time
  rw [hs] at str pos target
  rw [←target]
  exact partial_fee str pos

#print axioms bounds
end CollatzConjecture.WalletChartUpperCertificate
