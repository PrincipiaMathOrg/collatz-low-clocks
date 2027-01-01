import Collatz.Community.Ledger.WalletChartNaturalCenter
import Mathlib.Data.Fintype.Pigeonhole
namespace CollatzConjecture.WalletChartAccumulation
open WalletCriticalSampleCheck (Row axis S)
open WalletChartNaturalPrice (W Match)
open WalletChartAllMembers (Funded)
open WalletChartNaturalCenter (LineCenter)
open WalletChartFaultTables (Mem)
open WalletLadderWords (C)

def Fault (z:Row) (R:ℕ):Prop := ∃ b j h k u g,Match z b R j h k (u:ℕ) ∧
  Funded z b j h k g ∧ W*axis z R≤2^g*C u

def Center (z:Row) (r:ℕ):Prop := ∀ e M:ℕ,∃ t:ℕ,M≤r+2^e*t ∧ Fault z (r+2^e*t)

theorem small_delta {z g d} (hit:Mem z g d):d<2^44:=by
  have small: g<7:=(WalletChartFaultTables.digits hit).1
  have num:∀g:Fin 7, let e:=WalletChartFaultTables.entry z g; e.1+e.2.1*e.2.2≤2^44:=by
    cases z <;> decide +kernel
  exact hit.2.2.trans_le (num ⟨g,small⟩)

theorem extract_line {z r} (center:Center z r):∃b g d,Mem z g d ∧ LineCenter z b r g d:=by
  classical
  have pick (n:ℕ):∃(t:ℕ) (b:Bool) (g:Fin 7) (d:Fin (2^44)) (j h k u:ℕ),
      n≤r+2^n*t ∧ Match z b (r+2^n*t) j h k (u:ℕ) ∧ Funded z b j h k g ∧
      2^(g:ℕ)*C u=W*axis z (r+2^n*t)+d ∧ Mem z g d:=by
    obtain ⟨t,le,b,j,h,k,u,g,p,f,bad⟩:=center n n
    obtain ⟨d,eq⟩:=Nat.exists_eq_add_of_le bad
    have hit:=WalletChartAllMembers.fault p f eq
    exact ⟨t,b,⟨g,(WalletChartFaultTables.digits hit).1⟩,⟨d,small_delta hit⟩,j,h,k,u,le,p,f,eq,hit⟩
  choose t side saving delta j h k u large paired fit debt book using pick
  let tag:ℕ→Bool×Fin 7×Fin (2^44):=fun n=>(side n,saving n,delta n)
  obtain ⟨⟨b,g,d⟩,inf⟩:=Finite.exists_infinite_fiber tag
  have often (m:ℕ):∃n, m<n ∧ side n=b ∧ saving n=g ∧ delta n=d:=by
    obtain ⟨n,mem,lt⟩:=(Set.infinite_coe_iff.mp inf).exists_gt m
    change (side n,saving n,delta n)=(b,g,d) at mem
    simpa only [Prod.mk.injEq] using (show ∃ n, m<n ∧ (side n,saving n,delta n)=(b,g,d) from ⟨n,lt,mem⟩)
  obtain ⟨w,_,sb,sg,sd⟩:=often 0
  refine ⟨b,g,d,?_,?_⟩
  · simpa only [sg,sd] using book w
  · intro e M
    obtain ⟨n,both,sb,sg,sd⟩:=often (max e M)
    have en:e≤n:=(le_max_left e M).trans both.le
    have Mn:M≤n:=(le_max_right e M).trans both.le
    have form:2^n*t n=2^e*(2^(n-e)*t n):=by
      rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le en]
    refine ⟨2^(n-e)*t n,j n,h n,k n,u n,?_,?_,?_,?_⟩
    · simpa only [←form] using Mn.trans (large n)
    · simpa only [sb,form] using paired n
    · simpa only [sb,sg] using fit n
    · simpa only [sg,sd,form] using debt n

theorem payer {z b r g d} (line:LineCenter z b r g d):∃ c:ℕ,0<c ∧ 2^g*c=W*axis z r+d:=by
  obtain ⟨t,j,h,k,u,_,_,_,eq⟩:=line g 0
  have step:2^g*C u=(W*axis z r+d)+2^g*(W*S z*t):=by unfold axis at *;linear_combination eq
  have div:2^g∣(W*axis z r+d)+2^g*(W*S z*t):=⟨C u,step.symm⟩
  obtain ⟨c,base⟩:=(Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr div
  have money:0<W*axis z r:=by cases z <;> unfold W axis WalletCriticalSampleCheck.A <;> positivity
  refine ⟨c,?_,base.symm⟩
  by_contra! zero
  have ce:c=0:=by omega
  rw [ce,Nat.mul_zero] at base
  omega

theorem no_natural_center (bounded:NoDivergentOrbit) (z:Row) (r:ℕ):¬Center z r:=by
  intro hit
  obtain ⟨b,g,d,_,l⟩:=extract_line hit
  obtain ⟨c,pos,eq⟩:=payer l
  exact WalletChartNaturalCenter.divergence l eq pos bounded

theorem local_finite (bounded:NoDivergentOrbit) (z:Row) (r:ℕ):
    ∃ e M:ℕ,∀t,M≤r+2^e*t→¬Fault z (r+2^e*t):=by
  have h:=no_natural_center bounded z r
  unfold Center at h
  push Not at h
  exact h

#print axioms no_natural_center
#print axioms local_finite
end CollatzConjecture.WalletChartAccumulation
