import Collatz.Community.Ledger.WalletChartPrefixLift
import Collatz.Community.Ledger.WalletChartExactEnvelope
import Collatz.Community.Ledger.WalletFaultReciprocals
namespace CollatzConjecture.WalletChartNaturalCenter
open WalletChartNaturalPrice (W D Match)
open WalletChartAllMembers (Funded)
open WalletChartNaturalPorts (slope intercept owner)
open WalletCriticalSampleCheck (Row S A axis)
open WalletLadderWords (C)
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount

theorem size {z b R j h k u g} (p:Match z b R j h k (u:ℕ)) (f:Funded z b j h k g)
    (debt:W*axis z R≤2^g*C u):R<(2^g*D*(intercept z b+1))*2^j:=by
  have hbad:¬WalletChartExactEnvelope.Point z b j h g R:=fun ok=>debt.not_gt (WalletChartExactEnvelope.pay p.1 ok)
  change ¬2^g*D*2^j*(owner z b R+1)≤W*axis z R*(3^19*3^h) at hbad
  have bound:=Nat.lt_of_not_ge hbad
  unfold owner axis at bound
  have l:=f.1
  change 2^g*D*slope z b*2^j<W*S z*3^19*3^h at l
  have lin:=Nat.mul_le_mul_right R (Nat.succ_le_of_lt l)
  nlinarith only [bound,lin,Nat.zero_le (W*A z*(3^19*3^h))]

def LineCenter (z:Row) (b:Bool) (r g d:ℕ):Prop:=
  ∀ e M:ℕ,∃ t j h k u:ℕ,
    let R:=r+2^e*t
    M≤R ∧ Match z b R j h k (u:ℕ) ∧ Funded z b j h k g ∧ 2^g*C u=W*axis z R+d

theorem lower_bound {z b r g d c} (center:LineCenter z b r g d)
    (base:2^g*c=W*axis z r+d) (i:ℕ):
    2^g*slope z b*2^i*(T^[i] c)<W*S z*3^(O i c)*owner z b r:=by
  obtain ⟨t,j,h,k,u,large,p,f,debt⟩:=center (g+i) ((2^g*D*(intercept z b+1))*2^i)
  have far:=size p f (by omega)
  have time:i≤20+j:=by
    by_contra! late
    have po:2^j≤(2:ℕ)^i:=Nat.pow_le_pow_right (by decide) (by omega)
    have bad:=Nat.mul_le_mul_left (2^g*D*(intercept z b+1)) po
    omega
  by_contra! fail
  have inc:2^g*(2^i*(W*S z))=W*S z*2^(g+i):=by rw [pow_add];ring
  exact WalletChartPrefixLift.excludes base inc fail p f time debt

theorem harmonic {z b r g d c} (center:LineCenter z b r g d)
    (base:2^g*c=W*axis z r+d) (hc:0<c):
    Summable (fun i:ℕ=>1/(T^[i] c:ℝ)):=by
  apply WalletFaultReciprocals.summable hc (M:=(W*S z*owner z b r:ℕ))
  intro i
  unfold WalletFaultReciprocals.corrected
  apply (div_le_iff₀ (by positivity)).2
  have pos:0<2^g*slope z b:=by cases z <;> cases b <;> unfold WalletChartNaturalPorts.slope <;> positivity
  have le:=Nat.le_mul_of_pos_left (2^i*(T^[i] c)) pos
  have h:=lower_bound center base i
  have out:2^i*(T^[i] c)≤(W*S z*owner z b r)*3^(O i c):=by
    rw [←Nat.mul_assoc] at le
    exact le.trans (by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h.le)
  exact_mod_cast out

theorem escape {c:ℕ} (hc:0<c) (sum:Summable (fun i:ℕ=>1/(T^[i] c:ℝ))) (B:ℕ):
    ∃ N,∀ i≥N,B<T^[i] c:=by
  have event:=sum.tendsto_atTop_zero.eventually_lt_const (by positivity:0<1/((B:ℝ)+1))
  obtain ⟨N,upper⟩:=Filter.eventually_atTop.mp event
  refine ⟨N,fun i ge=>?_⟩
  have h:=upper i ge
  change 1/(T^[i] c:ℝ)<1/((B:ℝ)+1) at h
  have hp:0<(T^[i] c:ℝ):=by exact_mod_cast WalletFaultReciprocals.positive hc i
  have big:= (one_div_lt_one_div hp (by positivity:0<(B:ℝ)+1)).mp h
  exact_mod_cast (lt_trans (by linarith:(B:ℝ)<B+1) big)

theorem divergence {z b r g d c} (center:LineCenter z b r g d)
    (base:2^g*c=W*axis z r+d) (hc:0<c):¬NoDivergentOrbit:=by
  intro bound
  obtain ⟨B,cap⟩:=bound c hc
  obtain ⟨N,more⟩:=escape hc (harmonic center base hc) B
  obtain ⟨m,eq⟩:=exists_collatzIterate_eq_shortcutIterate N c
  exact ((eq ▸ cap m).not_gt) (more N le_rfl)

#print axioms size
#print axioms lower_bound
#print axioms harmonic
#print axioms divergence
end CollatzConjecture.WalletChartNaturalCenter
