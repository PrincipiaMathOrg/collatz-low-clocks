import Collatz.Community.Ledger.Wallet286TwoArms
namespace CollatzConjecture.Wallet286OriginalClocks
open WalletWholeCalledExit (Y O)
open WalletAdditiveArithmetic (C)
open Wallet286TwoArms (lowerResidue upperResidue)
local notation "T" => shortcutStep
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
set_option exponentiation.threshold 1000

def seed : ℕ := 5032714778804875277195514741567466124038967304062580182351257761855384401021285587515

theorem modperiod (k : ℕ) : 3^(2^(k+1)) ≡ 1 [MOD 2^(k+3)] :=by
  obtain ⟨x,hx⟩:=Wallet286TwoArms.period k
  unfold Nat.ModEq
  rw [hx]
  simp [Nat.add_mod]

theorem twist {b m V D : ℕ} (h e : ℕ) (per : 3^b ≡ 1 [MOD m]) (phase : V ≡ D [MOD m]) :
    3^(e+b*h)*V ≡ 3^e*D [MOD m] :=by
  rw [pow_add,pow_mul]
  simpa only [one_pow,mul_one] using ((Nat.ModEq.refl (3^e)).mul (per.pow h)).mul phase

theorem residue_at (k : ℕ) {V : ℕ} (h e : ℕ) (phase : V ≡ seed [MOD 2^(k+3)]) :
    3^(e+2^(k+1)*h)*V ≡ 3^e*seed [MOD 2^(k+3)] :=
  twist (b:=2^(k+1)) (m:=2^(k+3)) h e (modperiod k) phase

theorem residue {V : ℕ} (h e : ℕ) (phase : V ≡ seed [MOD 2^286]) :
    3^(e+2^284*h)*V ≡ 3^e*seed [MOD 2^286] :=
  residue_at 283 h e phase

theorem low {X : ℕ} (phase : X%2^286=lowerResidue) :
    T^[286] (1+3^42*X)=T^[286] (1+X) :=by
  have decomp:=Nat.mod_add_div X (2^286)
  have eq : X=lowerResidue+2^286*(X/2^286):=by simpa only [phase] using decomp.symm
  let a:=X/2^286
  change X=lowerResidue+2^286*a at eq
  calc
    _ = T^[286] (5107416852005206894644796732913907900452224561634273666038442354356225272982620467742237252029220151553236+2^286*(3^42*a)) :=by congr 1;rw [eq];unfold lowerResidue;ring
    _ = _ := (Wallet286TwoArms.lower a).symm.trans (by congr 1;rw [eq];unfold lowerResidue;ring)

theorem up {Z : ℕ} (phase : Z%2^286=upperResidue) :
    T^[286] (3^156*Z-1)=T^[286] (Z-1) :=by
  have decomp:=Nat.mod_add_div Z (2^286)
  have eq : Z=upperResidue+2^286*(Z/2^286):=by simpa only [phase] using decomp.symm
  let a:=Z/2^286
  change Z=upperResidue+2^286*a at eq
  have l : Z-1=100589453086640780108596888372896933519441889600251901177687667881549408663535973615224+2^286*a :=by unfold upperResidue at eq;omega
  have u : 3^156*Z-1=27131148792009847046711752770820898542568106784423532371868116757231220447683605306975904857850138188315982446653503174354710093397239023028614248958391404957224+2^286*(3^156*a) :=by
    rw [eq,mul_add]
    unfold upperResidue
    have base : 3^156*100589453086640780108596888372896933519441889600251901177687667881549408663535973615225=27131148792009847046711752770820898542568106784423532371868116757231220447683605306975904857850138188315982446653503174354710093397239023028614248958391404957225 :=by decide +kernel
    rw [base]
    omega
  rw [u,l]
  exact (Wallet286TwoArms.upper a).symm

theorem clocks {v U V t : ℕ} (head : Y v+112=2^199*U)
    (shell : 3^130*U=5+2^(240+2*t)*V)
    (lo : (3^(40+t)*V)%2^286=lowerResidue)
    (hi : (3^(83+2*t)*V)%2^286=upperResidue) :
    let c:=C (2^(123+2*t)*V)
    T^[751+2*t] (O v)=T^[409+2*t] c ∧
      T^[751+2*t] (9*O v-1)=T^[409+2*t] (9*c-1) :=by
  let n:=2^(123+2*t)*V
  have sh : 3^130*U=5+2^117*n :=by
    dsimp only [n];rw [←Nat.mul_assoc,←pow_add,show 117+(123+2*t)=240+2*t by ring];exact shell
  have form:=WalletAdditiveArithmetic.form sh
  have own:=WalletAdditiveOwner.owner sh head
  have own' : 123329495011708990974900260817232214728824366796574324605061468433916083*O v+1196399277092224325747163495990176004860141392906140709186912862523014666=2^(465+2*t)*V:=by
    rw [own];dsimp only [n];rw [←Nat.mul_assoc,←pow_add,show 342+(123+2*t)=465+2*t by ring]
  have base : 10460353203*C n+1480047049130=2^(123+2*t)*V :=(Nat.add_comm _ _).trans form
  have ol:=WalletAdditiveOwner.even own'
  have ou:=WalletAdditiveOwner.upper (d:=O v) (t:=2*t) (by unfold O;positivity) own'
  have lt1 : 47+2*(38+t)=123+2*t:=by ring
  have lt2 : 2+(38+t)=40+t:=by ring
  have ut1 : 40+(83+2*t)=123+2*t:=by ring
  have l:=WalletAdditiveDynamics.lowerE (d:=C n) (V:=V) (t:=38+t) (by rw [lt1];exact base)
  rw [lt1,lt2] at l
  have u:=WalletAdditiveDynamics.upper (d:=C n) (V:=V) (t:=83+2*t) (by unfold C;positivity) (by rw [ut1];exact base)
  rw [ut1] at u
  have ol' : T^[465+2*t] (O v)=1+3^42*(3^(40+t)*V) :=by
    rw [ol,←Nat.mul_assoc,←pow_add,show 42+(40+t)=82+t by ring]
  have ou' : T^[465+2*t] (9*O v-1)=3^156*(3^(83+2*t)*V)-1 :=by
    rw [←Nat.mul_assoc,←pow_add,show 156+(83+2*t)=239+2*t by ring];exact Nat.eq_sub_of_add_eq ou
  have u' : T^[123+2*t] (9*C n-1)=3^(83+2*t)*V-1 :=Nat.eq_sub_of_add_eq u
  change T^[751+2*t] (O v)=T^[409+2*t] (C n) ∧ T^[751+2*t] (9*O v-1)=T^[409+2*t] (9*C n-1)
  rw [show 751+2*t=286+(465+2*t) by ring,show 409+2*t=286+(123+2*t) by ring]
  simp only [Function.iterate_add_apply,ol',ou',l,u']
  exact ⟨low lo,up hi⟩

theorem on_class {v U V : ℕ} (h : ℕ) (head : Y v+112=2^199*U)
    (shell : 3^130*U=5+2^(240+2*(2^284*h))*V) (phase : V ≡ seed [MOD 2^286]) :
    let t:=2^284*h
    let c:=C (2^(123+2*t)*V)
    T^[751+2*t] (O v)=T^[409+2*t] c ∧
      T^[751+2*t] (9*O v-1)=T^[409+2*t] (9*c-1) :=by
  have l:=residue h 40 phase
  have u:=residue (2*h) 83 phase
  have a : 2^284*(2*h)=2*(2^284*h) :=by ring
  rw [a] at u
  unfold Nat.ModEq at l u
  apply clocks head shell
  · exact l.trans Wallet286TwoArms.cofactor.1
  · exact u.trans Wallet286TwoArms.cofactor.2

#print axioms on_class
#print axioms clocks
#print axioms residue
end CollatzConjecture.Wallet286OriginalClocks
