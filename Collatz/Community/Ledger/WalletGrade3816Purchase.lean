import Collatz.Community.Ledger.WalletGrade3816Profiles
import Collatz.Community.Ledger.WalletGrade3816Arithmetic
import Collatz.Community.Ledger.WalletGrade3816Dynamics
import Collatz.Community.Ledger.Wallet286Priced
namespace CollatzConjecture.WalletGrade3816Purchase
open WalletWholeCalledExit (Y O)
open WalletGrade3816Arithmetic (C)
local notation "T" => shortcutStep
set_option exponentiation.threshold 12000
set_option maxHeartbeats 1500000

theorem bounded {v U V t p : ℕ} (W : ℕ→ℕ)
    (cap : ∀ c,c%419904=396370 → W c≤2^128*c) (floor : O v≤W (O v))
    (head : Y v+112=2^199*U) (shell : 3^130*U=5+2^(3824+2*t)*V)
    (lo : (3^(2+t)*V)%2^3474=WalletGrade3816Words.seed)
    (hi : 3^(3823+2*t)*V=1+2^7679*(4+8*p)) :
    WalletBoundedPaid.Bounded W (O v/288) (11731+2*t) :=by
  let n:=2^(11+2*t)*V
  have sh : 3^130*U=5+2^3813*n:=by
    dsimp only [n];rw [←Nat.mul_assoc,←pow_add,show 3813+(11+2*t)=3824+2*t by ring];exact shell
  have oa : 3^130*U=5+2^117*(2^(3707+2*t)*V):=by
    rw [←Nat.mul_assoc,←pow_add,show 117+(3707+2*t)=3824+2*t by ring];exact shell
  have own:=WalletAdditiveOwner.owner oa head
  have own' : 123329495011708990974900260817232214728824366796574324605061468433916083*O v+1196399277092224325747163495990176004860141392906140709186912862523014666=2^(465+2*(1792+t))*V:=by
    rw [own,←Nat.mul_assoc,←pow_add,show 342+(3707+2*t)=465+2*(1792+t) by ring]
  have ol:=WalletAdditiveOwner.even own'
  have ou:=WalletAdditiveOwner.upper (d:=O v) (t:=2*(1792+t)) (by unfold O;positivity) own'
  have form : 81*C n+14=2^(11+2*t)*V :=(Nat.add_comm _ _).trans (WalletGrade3816Arithmetic.form sh)
  have cpos:0<C n:=by unfold C;positivity
  have dl:=WalletGrade3816Dynamics.lowerE form
  have du:=WalletGrade3816Dynamics.upper (t:=7+2*t) cpos (by rw [show 4+(7+2*t)=11+2*t by ring];exact form)
  rw [show 4+(7+2*t)=11+2*t by ring] at du
  have ol' : T^[4049+2*t] (O v)=1+3^1872*(3^(2+t)*V):=by
    rw [show 4049+2*t=465+2*(1792+t) by ring,ol,←Nat.mul_assoc,←pow_add,show 1872+(2+t)=82+(1792+t) by ring]
  have ou' : T^[4049+2*t] (9*O v-1)=3^3816*(3^(7+2*t)*V)-1:=by
    rw [show 4049+2*t=465+2*(1792+t) by ring,←Nat.mul_assoc,←pow_add,show 3816+(7+2*t)=239+2*(1792+t) by ring]
    exact Nat.eq_sub_of_add_eq ou
  have du' : T^[11+2*t] (9*C n-1)=3^(7+2*t)*V-1:=Nat.eq_sub_of_add_eq du
  have lower : T^[7523+2*t] (O v)=T^[3485+2*t] (C n):=by
    rw [show 7523+2*t=3474+(4049+2*t) by ring,show 3485+2*t=3474+(11+2*t) by ring]
    simp only [Function.iterate_add_apply,ol',dl]
    exact WalletGrade3816Profiles.lower lo
  have upper : T^[11731+2*t] (9*O v-1)=T^[7693+2*t] (9*C n-1):=by
    rw [show 11731+2*t=7682+(4049+2*t) by ring,show 7693+2*t=7682+(11+2*t) by ring]
    simp only [Function.iterate_add_apply,ou',du']
    exact WalletGrade3816Profiles.upper (by rw [←Nat.mul_assoc,←pow_add,show 3816+(7+2*t)=3823+2*t by ring];exact hi)
  have div : 64∣n:=dvd_mul_of_dvd_left (show 2^6∣2^(11+2*t) from Nat.pow_dvd_pow _ ((by decide : 6≤11).trans (Nat.le_add_right 11 (2*t)))) _
  have row:=WalletGrade3816Arithmetic.row sh div
  have cheap : W (C n)<W (O v) :=(cap _ row).trans_lt ((WalletGrade3816Arithmetic.cash sh head).trans_le floor)
  have a : Row314CommonRank.parent (O v/288)=O v:=by clear * - v;unfold Row314CommonRank.parent O;omega
  have co : C n%9=1:=by have h:=Nat.mod_mod_of_dvd (C n) (by decide : 9∣419904);rw [row] at h;exact h.symm
  refine Or.inr (Or.inr (Or.inl ⟨C n,cpos,co,?_,?_,?_⟩))
  · rwa [a]
  · rw [a]; exact ⟨7523+2*t,Nat.add_le_add_right (by decide : 7523≤11731) _,3485+2*t,Nat.add_le_add_right (by decide : 3485≤11731) _,lower⟩
  · rw [a]; exact ⟨11731+2*t,le_rfl,7693+2*t,Nat.add_le_add_right (by decide : 7693≤11731) _,upper⟩
#print axioms bounded
end CollatzConjecture.WalletGrade3816Purchase
