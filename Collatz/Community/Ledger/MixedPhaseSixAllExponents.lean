import Collatz.Community.Ledger.MixedPhaseSixJoint
import Collatz.Community.Ledger.PhaseSixAdaptiveExtraction

namespace CollatzConjecture.MixedPhaseSixAllExponents

open Function Finset
open MixedPhaseSixContacts (exponent)
open MixedPhaseSixWide (source)
open MixedThreeHelperRank (Bundle)
open ExactGateIndependentCriterion (frontier)
open ExactEvenGateCriterion (accepts)
open PhaseSixDirectReplay (replay replay_lift_pair contact_persists mersenneTest terminalTest)
open PhaseSixAdaptiveCertificate (verifyLeaf every_address)
open MixedPhaseSixJoint (terminalTestAt)
open private odd_power from Collatz.Community.Ledger.MixedPhaseSixDirect

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

private theorem match_cofactor (n h w : ℕ) (height : 27 ≤ h)
    (wlim : w < 2^23) (wodd : w%2=1) :
    ∃ u : ℕ, 2^h < u ∧ u < 2^(h+1) ∧ u%9=1 ∧ u%2=1 ∧
      (3^n*u)%2^23=w := by
  let modulus := (2:ℕ)^23
  let base := (w*2796203^n)%modulus
  let t := (2*(10-(2^h+base)%9))%9
  let u := 2^h+base+modulus*t
  have inv : Nat.ModEq modulus (3*2796203) 1 := by decide +kernel
  have base_lt : base < modulus := Nat.mod_lt _ (by decide +kernel)
  have wlt : w < modulus := wlim
  have addr : Nat.ModEq modulus (3^n*base) w := calc
    _ ≡ 3^n*(w*2796203^n) [MOD modulus] :=
      (Nat.mod_modEq (w*2796203^n) modulus).mul_left _
    _ = w*(3*2796203)^n := by rw [mul_pow]; ring
    _ ≡ w*1^n [MOD modulus] := (inv.pow _).mul_left _
    _ = _ := by simp
  have base_pos : 0 < base := by
    by_contra! missing
    have eq : base=0 := by omega
    change (3^n*base)%modulus=w%modulus at addr
    rw [eq, mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt wlt] at addr
    omega
  have packed : 9*modulus ≤ 2^h := calc
    _ ≤ 2^27 := by decide +kernel
    _ ≤ _ := Nat.pow_le_pow_right (by decide) height
  have tlt : t < 9 := Nat.mod_lt _ (by decide)
  have cap : base+modulus*t < 9*modulus := by
    have hmul : modulus*t ≤ modulus*8 := Nat.mul_le_mul_left _ (by omega)
    omega
  have low : 2^h < u := by dsimp [u]; omega
  have high : u < 2^(h+1) := by rw [pow_succ]; dsimp [u]; omega
  have lift : Nat.ModEq modulus u base := by
    have p0 : Nat.ModEq modulus (2^h) 0 :=
      Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 (by omega))
    have p1 : Nat.ModEq modulus (modulus*t) 0 :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    simpa [u] using (p0.add (Nat.ModEq.refl base)).add p1
  have paid : Nat.ModEq modulus (3^n*u) w := (lift.mul_left _).trans addr
  have bino := paid.of_dvd (Nat.pow_dvd_pow 2 (by decide : 1 ≤ 23))
  change (3^n*u)%2=w%2 at bino
  have odd : u%2=1 := by
    rw [Nat.mul_mod, odd_power, wodd] at bino
    simpa using bino
  have unit : u%9=1 := by
    let residue := (2^h+base)%9
    have small : residue<9 := Nat.mod_lt _ (by decide)
    have ht : t=(2*(10-residue))%9 := rfl
    have residue_ok : (residue+5*t)%9=1 := by omega
    change (2^h+base+8388608*t)%9=1
    have link : residue=(2^h+base)%9 := rfl
    omega
  have normal : (3^n*u)%modulus=w%modulus := paid
  rw [Nat.mod_eq_of_lt wlt] at normal
  exact ⟨u,low,high,unit,odd,normal⟩

private theorem terminal_test_persists {r width cap z zBig : ℕ}
    (wpos : 1 ≤ width) (limit : width ≤ cap) (address : zBig%2^width=z)
    (hit : terminalTestAt r width z) : terminalTestAt r cap zBig := by
  let total := zBig+2^cap
  let t := total/2^width-1
  let floor := z+2^width
  let v := 2^r*floor
  have rs : total%2^width=z := by
    dsimp [total]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 limit),Nat.add_zero,
      Nat.mod_mod,address]
  have big : 2^width ≤ total :=
    (Nat.pow_le_pow_right (by decide) limit).trans (by dsimp [total]; omega)
  have positive : 1 ≤ total/2^width :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using big)
  have Eq : total=floor+2^width*t := by
    have base := Nat.mod_add_div total (2^width)
    have tail : total/2^width=1+t := by dsimp [t]; omega
    rw [rs,tail,Nat.mul_add,Nat.mul_one] at base
    dsimp [floor]
    omega
  have vs : 2 ≤ v := calc
    (2:ℕ) = 2^1 := by decide
    _ ≤ 2^width := Nat.pow_le_pow_right (by decide) wpos
    _ ≤ floor := by dsimp [floor]; omega
    _ ≤ v := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have left : 16*(2^r*total)-17 = (16*v-17)+2^(r+width+4)*(1*t) := by
    have product : 16*(2^r*total) = 16*v+2^(r+width+4)*t := by
      rw [show r+width+4=r+(width+4) by omega, pow_add, pow_add (2:ℕ) width 4]
      unfold v
      calc
        _ = 16*(2^r*(floor+2^width*t)) := congrArg (fun n : ℕ => 16*(2^r*n)) Eq
        _ = _ := by norm_num; ring
    rw [product, Nat.one_mul]
    omega
  have right : 27*(2^r*total)-17 = (27*v-17)+2^(r+width)*(27*t) := by
    have product : 27*(2^r*total) = 27*v+2^(r+width)*(27*t) := by
      rw [pow_add]
      unfold v
      calc
        _ = 27*(2^r*(floor+2^width*t)) := congrArg (fun n : ℕ => 27*(2^r*n)) Eq
        _ = _ := by ring
    rw [product]
    omega
  have normalized :
      replay (r+width+4) (16*(2^r*total)-17) 1 =
        replay (r+width) (27*(2^r*total)-17) 27 := by
    have old : replay (r+width+4) (16*v-17) 1 =
        replay (r+width) (27*v-17) 27 := hit
    rw [left,right,replay_lift_pair,replay_lift_pair,old]
  have result := contact_persists normalized (cap-width)
  rwa [show r+width+4+(cap-width)=r+cap+4 by omega,
    show r+width+(cap-width)=r+cap by omega] at result

private theorem direct_test_persists {k cap w : ℕ} (limit : k ≤ cap)
    (hit : mersenneTest k w) : mersenneTest cap w := by
  have matchPair : replay k (243*w-1) 243 = replay k (w-1) 1 := hit
  have result := contact_persists matchPair (cap-k)
  rwa [show k+(cap-k)=cap by omega] at result

private theorem actual_ratio {a g r u : ℕ} (clock : a=11*g+9+r) (large : 806 ≤ a) :
    let E := 2+32768*(4*g+r+1)-(r+4*g)
    Nat.ModEq (2^17) (3*(3^(a-9)*u)*3^E) (3^(7*g+3)*u) := by
  let E := 2+32768*(4*g+r+1)-(r+4*g)
  let n := 4*g+r+1
  have sum : E+(a-8)=32768*n+(7*g+3) := by dsimp [E,n]; omega
  change Nat.ModEq (2^17) (3*(3^(a-9)*u)*3^E) (3^(7*g+3)*u)
  calc
    _ = 3^(E+(a-8))*u := by
      rw [pow_add,show a-8=1+(a-9) by omega,pow_add]
      norm_num
      ring
    _ = ((3:ℕ)^32768)^n*(3^(7*g+3)*u) := by rw [sum,pow_add,pow_mul]; ring
    _ ≡ 1^n*(3^(7*g+3)*u) [MOD 2^17] :=
      ((show Nat.ModEq (2^17) ((3:ℕ)^32768) 1 from PhaseSixRatio.period 12).pow n).mul_right _
    _ = _ := by simp

theorem exists_direct_in_band (s : ℕ) :
    ∃ u : ℕ, 2^(4*((exponent s-9)/11)-2) < u ∧
      u < 2^(4*((exponent s-9)/11)-1) ∧ u%9=1 ∧ MixedPhaseSixDirect.Direct s u := by
  let a := exponent s
  let g := (a-9)/11
  let r := (a-9)%11
  let h := 4*g-2
  let E := 2+32768*(4*g+r+1)-(r+4*g)
  let j := E/8
  have big : 806 ≤ a := by unfold a exponent; omega
  have even : a%2=0 := by unfold a exponent; omega
  have clock : a=11*g+9+r := by dsimp [g,r]; omega
  have rlt : r<11 := Nat.mod_lt _ (by decide)
  have eMod : E%8=(6+3*r)%8 := by dsimp [E]; omega
  have eEq : E=(6+3*r)%8+8*j := by
    have eq := Nat.mod_add_div E 8
    rw [eMod] at eq
    exact eq.symm
  obtain ⟨width,k,w,wlow,whigh,certificate⟩ := every_address r j rlt
  rw [←eEq] at certificate
  simp only [verifyLeaf, Bool.and_eq_true, decide_eq_true_eq] at certificate
  have bounds : k≤23 ∧ w<2^(max width k) ∧ w%2=1 := certificate.1.1.2.2
  have direct : mersenneTest k w := certificate.1.2
  let b := (3*w*3^E)%2^width
  have term : terminalTestAt r width b := certificate.2
  have wlim : w < 2^23 :=
    bounds.2.1.trans_le (Nat.pow_le_pow_right (by decide) (max_le (whigh.trans (by decide : 17≤23)) bounds.1))
  obtain ⟨u,ulo,uhi,unit,odd,addr⟩ := match_cofactor (a-9) h w
    (by dsimp [h,g]; omega) wlim bounds.2.2
  let Z := 3^(7*g+3)*u
  have target : Nat.ModEq (2^17) (3*w*3^E) Z := by
    have base : Nat.ModEq (2^23) (3^(a-9)*u) w := by
      change (3^(a-9)*u)%2^23=w%2^23
      rw [addr, Nat.mod_eq_of_lt wlim]
    have step := (base.of_dvd (Nat.pow_dvd_pow 2 (by decide : 17≤23))).symm
    exact ((step.mul_left 3).mul_right (3^E)).trans (actual_ratio (u:=u) clock big)
  have small : (Z%2^17)%2^width=b := by
    have down := target.of_dvd (Nat.pow_dvd_pow 2 whigh)
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 whigh)]
    exact down.symm
  have term17 : terminalTestAt r 17 (Z%2^17) :=
    terminal_test_persists (by omega) whigh small term
  have high : u < 2^(4*g-1) := by
    rw [show 4*g-1=h+1 by dsimp [h,g]; omega]
    exact uhi
  refine ⟨u,ulo,high,unit,?_⟩
  have d23 := direct_test_persists bounds.1 direct
  change u%2=1 ∧ mersenneTest 23 ((3^(a-9)*u)%2^23) ∧ terminalTest r (Z%2^17)
  rw [addr]
  refine ⟨odd,d23,?_⟩
  unfold terminalTestAt at term17
  unfold terminalTest
  simpa only [show r+17+4=r+21 by omega, Nat.add_comm (Z%2^17) (2^17)] using term17

theorem every_exponent (s : ℕ) :
    ∃ u : ℕ, 2^(4*((exponent s-9)/11)-2) < u ∧
      u < 2^(4*((exponent s-9)/11)-1) ∧ u%9=1 ∧
      MixedPhaseSixDirect.Direct s u ∧
      MixedPhaseSixDirect.Covered (source (exponent s) u) ∧
      (∀ k, source (exponent s) u=244+288*k → ¬2^19 ∣ 56+72*k) ∧
      ¬Bundle (source (exponent s) u) ∧ accepts (source (exponent s) u)=false ∧
      ¬HeightThreeTernaryTrade.Bought (source (exponent s) u) ∧
      (frontier (source (exponent s) u)).Nonempty := by
  obtain ⟨u,lo,hi,unit,hit⟩ := exists_direct_in_band s
  have pu : 0 < u := by omega
  have hu : u%2=1 := hit.1
  exact ⟨u,lo,hi,unit,hit,Or.inr ⟨s,u,pu,unit,hit,rfl⟩,
    MixedPhaseSixDirect.range_open s u unit hu lo hi⟩

#print axioms terminal_test_persists
#print axioms exists_direct_in_band
#print axioms every_exponent

end CollatzConjecture.MixedPhaseSixAllExponents
