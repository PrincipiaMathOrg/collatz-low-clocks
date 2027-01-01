import Collatz.Community.Ledger.WalletChartAccumulation
import Collatz.Community.Ledger.WalletChartUpperCertificate
namespace CollatzConjecture.WalletChartBothEscapes
open WalletChartNaturalPrice (W D)
open WalletChartNaturalPorts (owner slope intercept)
open WalletCriticalSampleCheck (axis S)
open WalletChartNaturalCenter (LineCenter)
open WalletLadderWords (C up)
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount

theorem upper_bound {z b r g d c} (center:LineCenter z b r g d)
    (base:2^g*c=W*axis z r+d) (cp:0<c) (i:ℕ):
    2^g*slope z (!b)*2^i*(T^[i] (up c))<(9*W)*S z*3^(O i (up c))*owner z (!b) r:=by
  obtain ⟨t,j,h,k,u,large,p,f,debt⟩:=center (g+i) ((2^g*D*(intercept z b+1))*2^i)
  have far:=WalletChartNaturalCenter.size p f (by omega)
  have time:i≤20+j:=by
    by_contra! late
    have po:2^j≤(2:ℕ)^i:=Nat.pow_le_pow_right (by decide) (by omega)
    have bad:=Nat.mul_le_mul_left (2^g*D*(intercept z b+1)) po
    omega
  have inc:2^g*(2^i*(W*S z))=W*S z*2^(g+i):=by rw [pow_add];ring
  have ce:C u=c+2^i*(W*S z*t):=by
    apply Nat.eq_of_mul_eq_mul_left (by positivity:0<2^g)
    calc
      _=W*axis z (r+2^(g+i)*t)+d:=debt
      _=(W*axis z r+d)+(W*S z*2^(g+i))*t:=by unfold axis;ring
      _=2^g*c+(2^g*(2^i*(W*S z)))*t:=by rw [base,inc]
      _=_:=by ring
  have cu:up (C u)=up c+2^i*(((9*W)*S z)*t):=by rw [ce,WalletDifferentSeeds.up_add _ _ cp];ring
  have h0:=WalletChartUpperCertificate.bounds p f time
  rw [cu,shortcutOddCount_add_pow,shortcutIterate_add_pow,shortcutSlope_eq_three_pow] at h0
  have oe:owner z (!b) (r+2^(g+i)*t)=owner z (!b) r+slope z (!b)*(2^(g+i)*t):=by unfold owner;ring
  rw [oe] at h0
  have same:(2^g*slope z (!b)*2^i)*(3^(O i (up c))*(((9*W)*S z)*t))=
    ((9*W)*S z*3^(O i (up c)))*(slope z (!b)*(2^(g+i)*t)):=by
    rw [pow_add];ring
  simp only [Nat.mul_add] at h0
  rw [same] at h0
  omega

theorem harmonic {z b r g d c} (center:LineCenter z b r g d)
    (base:2^g*c=W*axis z r+d) (hc:0<c):
    Summable (fun i:ℕ=>1/(T^[i] (up c):ℝ)):=by
  have uc:0<up c:=by unfold up;omega
  apply WalletFaultReciprocals.summable uc (M:=((9*W)*S z*owner z (!b) r:ℕ))
  intro i
  unfold WalletFaultReciprocals.corrected
  apply (div_le_iff₀ (by positivity)).2
  have pos:0<2^g*slope z (!b):=by cases z <;> cases b <;> simp [WalletChartNaturalPorts.slope] <;> positivity
  have le:=Nat.le_mul_of_pos_left (2^i*(T^[i] (up c))) pos
  have h:=upper_bound center base hc i
  have out:2^i*(T^[i] (up c))≤((9*W)*S z*owner z (!b) r)*3^(O i (up c)):=by
    rw [←Nat.mul_assoc] at le
    exact le.trans (by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h.le)
  exact_mod_cast out

theorem joint {z r} (acc:WalletChartAccumulation.Center z r):
    ∃ b g d c,WalletChartFaultTables.Mem z g d ∧ 2^g*c=W*axis z r+d ∧ 0<c ∧
      LineCenter z b r g d ∧ Summable (fun i:ℕ=>1/(T^[i] c:ℝ)) ∧
        Summable (fun i:ℕ=>1/(T^[i] (up c):ℝ)):=by
  obtain ⟨b,g,d,hit,line⟩:=WalletChartAccumulation.extract_line acc
  obtain ⟨c,hc,base⟩:=WalletChartAccumulation.payer line
  exact ⟨b,g,d,c,hit,base,hc,line,WalletChartNaturalCenter.harmonic line base hc,harmonic line base hc⟩

#print axioms upper_bound
#print axioms joint
end CollatzConjecture.WalletChartBothEscapes
