import Collatz.Community.Ledger.HeavyLockPureLogBook
import Collatz.Community.Ledger.HeavyLockUniversalRectangles
namespace CollatzConjecture.HeavyLockPureFamilies
open HeavyLockFloorBook HeavyLockPureLogBook
set_option maxHeartbeats 7000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 2048

private theorem tune {x : Plate} (mem : x∈plates) {c : ℕ} (hc : Usable c) (floor : ℕ) :
    ∃ t n, floor≤t ∧ floor≤n ∧ 768≤n ∧ x.bits≤n ∧
      E t=c*2^n ∧ t%x.modulus=x.phase := by
  let required:=floor+768+x.bits+A+D0*(floor+x.phase)
  let z:=offset c+required+1
  let n:=chart x+turn*z-offset c
  have tz : 2*z≤turn*z := Nat.mul_le_mul_right z (by decide +kernel : 2≤turn)
  have main : required≤n := by dsimp [n,z] at *;omega
  have ec : offset c+n=chart x+turn*z := by dsimp [n,z] at *;omega
  have ph : (2^turn)^z≡1 [MOD M] := by simpa using rotates.pow z
  have cert := plate mem
  have tgt : 2^(chart x)≡A+D0*x.phase [MOD M] := by
    change 2^(chart x)%M=(A+D0*x.phase)%M
    rw [←Nat.powMod_def];exact cert.2.2
  have eq : c*2^n≡A+D0*x.phase [MOD M] := calc
    c*2^n ≡ 2^(offset c)*2^n [MOD M] := (phase hc).symm.mul_right _
    _ = 2^(chart x)*(2^turn)^z := by rw [←pow_add,ec,pow_add,pow_mul]
    _ ≡ 2^(chart x) [MOD M] := by simpa using ph.mul_left (2^(chart x))
    _ ≡ A+D0*x.phase [MOD M] := tgt
  have pos : 0<c := by have := hc.2.1;omega
  have size : A+D0*(floor+x.phase)≤c*2^n := by
    have n0 : n≤2^n := Nat.le_of_lt Nat.lt_two_pow_self
    have n1 : 2^n≤c*2^n := Nat.le_mul_of_pos_left _ pos
    dsimp [required] at main;omega
  have ax : A+D0*x.phase≤c*2^n :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) _).trans size
  obtain ⟨v,ev⟩:= (Nat.modEq_iff_exists_eq_add ax).mp (Nat.ModEq.of_dvd cert.1 eq.symm)
  let t:=x.phase+x.modulus*v
  have TK : c*2^n=A+D0*t := by rw [ev];dsimp [t];ring
  have big : floor≤t := by rw [TK] at size;unfold D0 at size;omega
  have co : t%x.modulus=x.phase := by
    dsimp [t];rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt cert.2.1]
  refine ⟨t,n,big,?_,?_,?_,TK.symm,co⟩ <;> dsimp [required] at main <;> omega

theorem funded_class {x : Plate} (mem : x∈plates) {c : ℕ} (hc : Usable c) (floor : ℕ) :
    ∃ t H, floor≤t ∧ floor≤H ∧
      940+6561*Qparam t=2^H*c ∧ Hit x t ∧
      (∀ i j, i ≤ max 768 (B t).log2 → j ≤ max 768 (B t).log2 →
        shortcutStep^[i] (B t)≠shortcutStep^[j] (9*B t-1)) := by
  obtain ⟨t,n,tg,ng,deep,bits,pure,ternary⟩:=tune mem hc floor
  let H:=n+9
  have raw : 940+6561*Qparam t=2^H*c := by
    calc
      _ = 512*E t := by unfold Qparam E;omega
      _ = 2^H*c := by rw [pure]; dsimp [H];rw [pow_add];ring
  have eligible : Hit x t := ⟨ternary,by rw [pure];exact dvd_mul_of_dvd_right (pow_dvd_pow 2 bits) c⟩
  have scaled : 729*B t+382=64*(940+6561*Qparam t) := by unfold B Qparam;omega
  have bp : 0<B t := by unfold B;omega
  have sz : B t<2^(H+7) := by
    rw [raw] at scaled
    have u : c<1458 := hc.1
    have bound:=Nat.mul_lt_mul_of_pos_left u (Nat.two_pow_pos H)
    rw [pow_add];omega
  have clock : max 768 (B t).log2≤H+6 := by
    have l:=(Nat.log2_lt (Nat.ne_of_gt bp)).mpr sz
    dsimp [H];omega
  have lock : 2^H∣940+6561*Qparam t := ⟨c,raw⟩
  refine ⟨t,H,tg,by dsimp [H];omega,raw,eligible,?_⟩
  exact fun _ _ hi hj=>HeavyLockUpperRectangle.upper lock (hi.trans clock) (hj.trans clock)

#print axioms funded_class
end CollatzConjecture.HeavyLockPureFamilies
