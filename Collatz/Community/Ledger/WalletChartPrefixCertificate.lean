import Collatz.Community.Ledger.WalletChartAllMembers
import Collatz.Community.Ledger.WalletFaultOrbitFloor
namespace CollatzConjecture.WalletChartPrefixCertificate
open WalletChartNaturalPrice (Match start entrance W D)
open WalletChartNaturalPorts (owner slope forward)
open WalletPositiveFareFloor (Path)
open WalletCriticalSampleCheck (S)
open WalletLadderWords (C)
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount

theorem counted {j h y} {a:ℕ} (p:Path j h ((a:ℤ)+1) y): O j a=h:=by
  generalize hx:(a:ℤ)+1=x at p
  induction p with
  | nil=>rfl
  | @odd j h x y z p eq ih=>
    have prev:=forward (hx ▸ p : Path j h ((a:ℤ)+1) y)
    have odd:¬Even (T^[j] a):=by rw [Nat.even_iff];omega
    rw [shortcutOddCount_add,ih hx]
    simp [shortcutOddCount,odd]
  | @even j h x y z p eq ih=>
    have prev:=forward (hx ▸ p : Path j h ((a:ℤ)+1) y)
    have even:Even (T^[j] a):=by rw [Nat.even_iff];omega
    rw [shortcutOddCount_add,ih hx]
    simp [shortcutOddCount,even]

theorem partial_fee {i s c D F:ℕ}
    (fit:D*2^(i+s)<F*3^(O (i+s) c)) (pos:0<T^[i+s] c):
    D*2^i*(T^[i] c)<F*3^(O i c)*(T^[i+s] c):=by
  let y:=T^[i] c
  have eq:T^[i+s] c=T^[s] y:=by rw [Nat.add_comm,Function.iterate_add_apply]
  have tail:=WalletFaultOrbitFloor.mass s y
  have times:=Nat.mul_lt_mul_of_pos_right fit pos
  rw [shortcutOddCount_add,pow_add,pow_add,eq] at times
  have step:3^(O s y)*(D*2^i*y)<3^(O s y)*(F*3^(O i c)*(T^[s] y)):=by
    calc
      _=(D*2^i)*(3^(O s y)*y):=by ring
      _≤(D*2^i)*(2^s*(T^[s] y)):=Nat.mul_le_mul_left _ tail
      _=(D*(2^i*2^s))*(T^[s] y):=by ring
      _<(F*(3^(O i c)*3^(O s y)))*(T^[s] y):=times
      _=_:=by ring
  rw [eq];exact Nat.lt_of_mul_lt_mul_left step

theorem bounds {z b R j h k u g i} (pair:Match z b R j h k (u:ℕ))
    (fit:WalletChartAllMembers.Funded z b j h k g) (time:i≤20+j):
    2^g*slope z b*2^i*(T^[i] (C u)) < W*S z*3^(O i (C u))*owner z b R:=by
  have p:Path j h ((start false u:ℤ)+1) ((owner z b R:ℤ)+1):=by
    rw [show (start false u:ℤ)+1=3199029554+3^19*(u:ℤ) by simp [start];ring]
    exact pair.1
  have ent:T^[20] (C u)=start false u:=entrance false u
  have c20:O 20 (C u)=9:=by
    rw [show C u=C 0+2^20*(3^10*u) by unfold C;ring,shortcutOddCount_add_pow]
    decide +kernel
  have oc:O (20+j) (C u)=9+h:=by rw [shortcutOddCount_add,c20,ent,counted p]
  have target:T^[20+j] (C u)=owner z b R:=by
    have eq:=forward p
    rw [Nat.add_comm,Function.iterate_add_apply,ent];omega
  have str:(2^g*slope z b)*2^(20+j)<(W*S z)*3^(O (20+j) (C u)):=by
    rw [oc,pow_add,pow_add]
    have full:=fit.1
    change 2^g*D*slope z b*2^j<W*S z*3^19*3^h at full
    have scaled:3^10*((2^g*slope z b)*(2^20*2^j))<3^10*((W*S z)*(3^9*3^h)):=by
      simpa only [D,show (61917364224:ℕ)=2^20*3^10 by decide,show (3:ℕ)^19=3^10*3^9 by decide,
        Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using full
    exact Nat.lt_of_mul_lt_mul_left scaled
  have pos:0<T^[20+j] (C u):=by rw [target];cases z <;> cases b <;> unfold owner WalletChartNaturalPorts.intercept <;> positivity
  obtain ⟨s,hs⟩:=Nat.exists_eq_add_of_le time
  rw [hs] at str pos target
  rw [←target]
  exact partial_fee str pos

#print axioms bounds
end CollatzConjecture.WalletChartPrefixCertificate
