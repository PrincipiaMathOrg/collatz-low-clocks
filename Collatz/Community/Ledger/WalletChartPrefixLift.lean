import Collatz.Community.Ledger.WalletChartPrefixCertificate
namespace CollatzConjecture.WalletChartPrefixLift
open WalletChartNaturalPrice (Match W)
open WalletChartNaturalPorts (owner slope)
open WalletCriticalSampleCheck (S axis)
open WalletLadderWords (C)
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount

theorem excludes {z b r m i j h k u g d c v t} (base:2^g*c=W*axis z r+d)
    (inc:2^g*(2^i*v)=W*S z*m)
    (test:W*S z*3^(O i c)*owner z b r ≤ 2^g*slope z b*2^i*(T^[i] c))
    (pair:Match z b (r+m*t) j h k (u:ℕ))
    (fit:WalletChartAllMembers.Funded z b j h k g) (time:i≤20+j):
    2^g*C u≠W*axis z (r+m*t)+d:=by
  intro fail
  have ce:C u=c+2^i*(v*t):=by
    apply Nat.eq_of_mul_eq_mul_left (by positivity:0<2^g)
    calc
      _=W*axis z (r+m*t)+d:=fail
      _=(W*axis z r+d)+(W*S z*m)*t:=by unfold axis;ring
      _=2^g*c+(2^g*(2^i*v))*t:=by rw [base,inc]
      _=_:=by ring
  have bound:=WalletChartPrefixCertificate.bounds pair fit time
  rw [ce,shortcutOddCount_add_pow,shortcutIterate_add_pow,shortcutSlope_eq_three_pow] at bound
  have oe:owner z b (r+m*t)=owner z b r+slope z b*(m*t):=by unfold owner;ring
  rw [oe] at bound
  have same:(2^g*slope z b*2^i)*(3^(O i c)*(v*t))=
    (W*S z*3^(O i c))*(slope z b*(m*t)):=by
    linear_combination slope z b*3^(O i c)*t*inc
  simp only [Nat.mul_add] at bound
  rw [same] at bound
  omega

#print axioms excludes
end CollatzConjecture.WalletChartPrefixLift
