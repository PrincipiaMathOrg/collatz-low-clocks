import Collatz.Community.Ledger.HeavyLockLowerPaidBook
import Collatz.Community.Ledger.HeavyLockAllPureWallets
namespace CollatzConjecture.HeavyLockVariableDonor
open Function HeavyLockLowerBookAPI HeavyLockSignedTrace
open ThreeHeightSixGateCertificates (Form value upper)
open HeavyLockFloorBook (Match)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 10000
def depth (r : Row) := r.power-3000
def N (r : Row) := 3^depth r
def digit (r : Row) := r.baseDigit%N r
def first (r : Row) := 2^r.bits*digit r
def step (r : Row) := 2^r.bits*N r
def qstart (r : Row) := (first r-112)/729
def qinc (r : Row) := step r/729
def astart (r : Row) := (2^r.shift*first r-r.numerator)/N r
def ainc (r : Row) := 2^(r.shift+r.bits)
def buyer (r : Row) : Form := ⟨82+576*qstart r,576*qinc r⟩
def middle (r : Row) : Form := ⟨2^r.jump*astart r-r.centre,2^r.jump*ainc r⟩
def Qparam (r : Row) (t : ℕ) := qstart r+qinc r*t
def Core (r : Row) : Prop :=
  1 ≤ depth r ∧ r.numerator%3≠0 ∧ (r.centre+82)%64=0 ∧ 0 < r.qperiod ∧
  r.qbase ≤ qstart r ∧ (qstart r-r.qbase)%r.qperiod=0 ∧ qinc r%r.qperiod=0 ∧
  112+729*qstart r=first r ∧ 729*qinc r=step r ∧
  2^r.shift*first r=r.numerator+N r*astart r ∧
  2^r.shift*step r=N r*ainc r ∧
  (middle r).constant+r.centre=2^r.jump*astart r ∧ 0<(middle r).constant ∧
  (middle r).constant≤2^200*(buyer r).constant ∧ (middle r).slope≤2^200*(buyer r).slope ∧
  Match (buyer r) (middle r) r.i (r.jump+r.j) ∧ Match (upper (buyer r)) (upper (middle r)) r.v (r.jump+r.w)
instance (r : Row) : Decidable (Core r) := by unfold Core;infer_instance
private theorem contact {a d : Form} {i j : ℕ} (ok : Match a d i j) (z : ℕ) :
    shortcutStep^[i] (value a z)=shortcutStep^[j] (value d z) := by
  rw [endpoint_value a i z ok.1,endpoint_value d j z ok.2.1,ok.2.2]

theorem coarse {r : Row} (ok : Core r) (z : ℕ) :
    (∃ t, Qparam r z=r.qbase+r.qperiod*t) ∧
    112+729*Qparam r z=first r+step r*z ∧ value (buyer r) z=82+576*Qparam r z ∧
    2^r.shift*(first r+step r*z)=r.numerator+N r*(astart r+ainc r*z) ∧
    value (middle r) z+r.centre=2^r.jump*(astart r+ainc r*z) ∧ 0 < value (middle r) z ∧
    value (middle r) z≤2^200*value (buyer r) z ∧
    shortcutStep^[r.i] (value (buyer r) z)=shortcutStep^[r.j] (shortcutStep^[r.jump] (value (middle r) z)) ∧
    shortcutStep^[r.v] (9*value (buyer r) z-1)=shortcutStep^[r.w] (shortcutStep^[r.jump] (9*value (middle r) z-1)) := by
  obtain ⟨_,_,_,_,firstq,off,stepq,be,se,bm,sm,mc,cp,price,sl,lo,hi⟩:=ok
  obtain ⟨a,ha⟩:=Nat.dvd_of_mod_eq_zero off
  obtain ⟨v,hv⟩:=Nat.dvd_of_mod_eq_zero stepq
  have low:=contact lo z
  have upp:=contact hi z
  have bp : 0<(buyer r).constant := by change 0<82+576*qstart r;omega
  rw [upper_value (buyer r) z bp,upper_value (middle r) z cp] at upp
  rw [Nat.add_comm r.jump r.j,iterate_add_apply] at low
  rw [Nat.add_comm r.jump r.w,iterate_add_apply] at upp
  refine ⟨⟨a+v*z,?_⟩,?_,?_,?_,?_,?_,?_,low,upp⟩
  · unfold Qparam;rw [hv,Nat.mul_add,←mul_assoc,←hv,←ha];omega
  · unfold Qparam;linear_combination be+z*se
  · unfold value buyer Qparam;ring
  · linear_combination bm+z*sm
  · unfold value;change (middle r).constant+2^r.jump*ainc r*z+r.centre=_;linear_combination mc
  · unfold value;omega
  · unfold value;rw [Nat.mul_add,←mul_assoc];exact Nat.add_le_add price (Nat.mul_le_mul_right _ sl)

private theorem odd_digit {r : Row} (ok : Core r) : Nat.Coprime (2^r.shift*2^r.bits) (N r) := by
  unfold N;rw [←pow_add]
  exact ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
private theorem lift {r : Row} (ok : Core r) {E H c : ℕ} (eq : E=2^H*c) (bits : r.bits ≤ H)
    (res : 2^r.shift*E≡r.numerator [MOD N r]) :
    ∃ z, E=first r+step r*z := by
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le bits
  let a:=2^k*c
  have de : E=2^r.bits*a := by rw [eq,hk,pow_add];dsimp [a];ring
  have origin :=ok.2.2.2.2.2.2.2.2.2.1
  have y : 2^r.shift*first r ≡ r.numerator [MOD N r] := by
    rw [origin];simp [Nat.ModEq]
  have both :=res.trans y.symm
  rw [de] at both
  change 2^r.shift*(2^r.bits*a)≡2^r.shift*(2^r.bits*digit r) [MOD N r] at both
  have whole : (2^r.shift*2^r.bits)*a ≡ (2^r.shift*2^r.bits)*digit r [MOD N r] := by simpa only [mul_assoc] using both
  have h:=Nat.ModEq.cancel_left_of_coprime (odd_digit ok).symm whole
  have np : 0 < N r := by dsimp [N];positivity
  have small : digit r < N r := Nat.mod_lt _ np
  have re : a%N r=digit r := Nat.mod_eq_of_modEq h small
  refine ⟨a/N r,?_⟩
  rw [de];unfold first step
  have :=Nat.mod_add_div a (N r)
  rw [re] at this
  linear_combination (2^r.bits)*this.symm
private theorem unit_pow (c n : ℕ) (h : c%3≠0) : (2^n*c)%3≠0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ,mul_comm (2^n) 2,mul_assoc,Nat.mul_mod];omega

private theorem row {r : Row} (ok : Core r) {s u D : ℕ} (large : 6 ≤ s)
    (eq : D+r.centre=2^(r.jump+s)*u)
    (digit : u ≡ (r.centre+1)*5^(r.jump+s) [MOD 9]) : D%576=82 := by
  let n:=r.jump+s
  have inv : (2:ℕ)^n*5^n ≡ 1 [MOD 9] := by
    rw [←mul_pow];simpa using ((by decide : (2:ℕ)*5≡1 [MOD 9]).pow n)
  have first : 2^n*u ≡ r.centre+1 [MOD 9] := calc
    _ ≡ 2^n*((r.centre+1)*5^n) [MOD 9] := digit.mul_left _
    _ = (r.centre+1)*(2^n*5^n) := by ring
    _ ≡ _ [MOD 9] := by simpa using inv.mul_left (r.centre+1)
  have nine : D≡82 [MOD 9] := by
    have a : D+r.centre ≡ 1+r.centre [MOD 9] := by rw [eq,Nat.add_comm 1];exact first
    exact (Nat.ModEq.add_right_cancel' r.centre a).trans (by decide)
  have factor : 64∣2^n := (show (2:ℕ)^6∣2^n from pow_dvd_pow 2 (by dsimp [n];omega))
  have sum : D+r.centre≡0 [MOD 64] := Nat.modEq_zero_iff_dvd.mpr (eq ▸ dvd_mul_of_dvd_left factor u)
  have other : 82+r.centre ≡ 0 [MOD 64] := by
    rw [Nat.add_comm];exact ok.2.2.1
  have sixty:=Nat.ModEq.add_right_cancel' r.centre (sum.trans other.symm)
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 64 9)).mp ⟨sixty,nine⟩

theorem stretch {r : Row} (core : Core r) (ok : Valid r) (c floor s cap : ℕ)
    (unit : c%3≠0) (big : 6 ≤ s) (cp : 1 ≤ cap) (shrink : cap*2^s<3^s) :
    ∃ z H D, floor ≤ H ∧ (∃ t, Qparam r z=r.qbase+r.qperiod*t) ∧
      112+729*Qparam r z=2^H*c ∧ HeavyLockPureWindows.wall (Qparam r z) ∧
      0 < D ∧ D%576=82 ∧ cap*D<2^200*(82+576*Qparam r z) ∧
      shortcutStep^[r.i] (82+576*Qparam r z)=shortcutStep^[r.j+(r.jump+s)] D ∧
      shortcutStep^[r.v] (9*(82+576*Qparam r z)-1)=shortcutStep^[r.w+(r.jump+s)] (9*D-1) := by
  let m:=N r
  let pick:=(r.centre+1)*5^(r.jump+s)%9
  let y:=r.numerator+m*3^s*pick
  let lim:=floor+r.bits+HeavyLockPureWindows.enough c+r.centre+1
  have md : 3∣m := (show (3:ℕ)^1∣3^depth r from pow_dvd_pow 3 core.1)
  have yu : y%3≠0 := by
    obtain ⟨a,ha⟩:=md
    have h : y=r.numerator+3*(a*3^s*pick) := by dsimp [y];rw [ha];ring
    rw [h,Nat.add_mul_mod_self_left];exact core.2.1
  obtain ⟨H,v,hg,vg,exactE⟩:=HeavyLockTernaryTuning.realize (unit_pow c r.shift unit) yu (depth r+s+1) 0 lim
  let E:=2^H*c
  let u:=pick+9*v
  have pmod : 3^(depth r+s+1+1)=m*3^s*9 := by dsimp [m,N];rw [pow_succ,pow_succ (3:ℕ) (depth r+s),pow_add];ring
  simp only [pow_zero,one_mul] at exactE
  rw [pmod] at exactE
  have exactu : 2^r.shift*E=r.numerator+N r*(3^s*u) := by
    dsimp [E,u,y,m] at *;linear_combination exactE
  have residue : 2^r.shift*E≡r.numerator [MOD N r] := by rw [exactu];simp [Nat.ModEq]
  obtain ⟨z,ez⟩:=lift core (show E=2^H*c by rfl) (by dsimp [lim] at hg;omega) residue
  obtain ⟨shape,loc,bv,am,cm,mp,price,lo,hi⟩:=coarse core z
  have raw : 112+729*Qparam r z=2^H*c := loc.trans ez.symm
  have same : astart r+ainc r*z=3^s*u := by
    rw [←ez,exactu] at am
    exact (Nat.eq_of_mul_eq_mul_left (by dsimp [N];positivity) (Nat.add_left_cancel am)).symm
  rw [same,←mul_assoc] at cm
  let D:=2^(r.jump+s)*u-r.centre
  have up : r.centre < u := by dsimp [u,lim] at *;omega
  have sm : r.centre<2^(r.jump+s)*u := up.trans_le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have dpos : 0 < D := Nat.sub_pos_of_lt sm
  have de : D+r.centre=2^(r.jump+s)*u := Nat.sub_add_cancel (by omega)
  have udigit : u≡(r.centre+1)*5^(r.jump+s) [MOD 9] := by dsimp [u,pick,Nat.ModEq];simp
  have da:=row core big de udigit
  have de' := de;rw [pow_add] at de'
  have vv:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hits:=HeavyLockNegativeCompression.both mp dpos cm de' (le_refl _) (le_refl _) vv.1 vv.2.1
  have buy:=HeavyLockNegativeCompression.discount (by omega : 0 < u) cp shrink cm de'
  rw [bv] at price lo hi
  refine ⟨z,H,D,by dsimp [lim] at hg;omega,shape,raw,HeavyLockPureWindows.lower raw (by dsimp [lim] at hg;omega),
    dpos,da,buy.trans_le price,lo.trans ?_,hi.trans ?_⟩
  · rw [iterate_add_apply,hits.1]
  · rw [iterate_add_apply,hits.2]

theorem saving {r : Row} (core : Core r) (ok : Valid r) (c floor M : ℕ) (unit : c%3≠0) :
    ∃ z H D s, floor ≤ H ∧ (∃ t, Qparam r z=r.qbase+r.qperiod*t) ∧
      112+729*Qparam r z=2^H*c ∧ HeavyLockPureWindows.wall (Qparam r z) ∧
      0 < D ∧ D%576=82 ∧ (M+1)*2^1137*D<82+576*Qparam r z ∧
      shortcutStep^[r.i] (82+576*Qparam r z)=shortcutStep^[r.j+(r.jump+s)] D ∧
      shortcutStep^[r.v] (9*(82+576*Qparam r z)-1)=shortcutStep^[r.w+(r.jump+s)] (9*D-1) := by
  let n:=M+1400
  let cap:=(M+1)*2^1337
  have capBound : cap≤2^n := calc
    _ ≤ 2^(M+1)*2^1337 := Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
    _ = 2^(M+1+1337) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [n];omega)
  have shrink : cap*2^(2*n)<3^(2*n) := calc
    _ ≤ 2^n*2^(2*n) := Nat.mul_le_mul_right _ capBound
    _ = 8^n := by rw [pow_mul,←mul_pow];norm_num
    _ < (9:ℕ)^n := Nat.pow_lt_pow_left (by decide) (by dsimp [n];omega)
    _ = _ := by rw [pow_mul];norm_num
  obtain ⟨z,H,D,hf,shape,raw,wall,dp,da,price,l,u⟩:=stretch core ok c floor (2*n) cap unit
    (by dsimp [n];omega) (by change 0<(M+1)*2^1337;positivity) shrink
  have cmp : 2^200*((M+1)*2^1137*D)<2^200*(82+576*Qparam r z) := calc
    _ = cap*D := by change _=(M+1)*2^(200+1137)*D;rw [pow_add];ring
    _ < _ := price
  exact ⟨z,H,D,2*n,hf,shape,raw,wall,dp,da,Nat.lt_of_mul_lt_mul_left cmp,l,u⟩
#print axioms stretch
#print axioms saving
end CollatzConjecture.HeavyLockVariableDonor

namespace CollatzConjecture.HeavyLockVariableData
open HeavyLockLowerBookAPI HeavyLockVariableDonor HeavyLockLowerBook
set_option maxHeartbeats 25000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 10000
private theorem all_core : rows.all (fun r=>decide (Core r))=true := by decide +kernel
theorem core {r : Row} (m : r∈rows) : Core r := of_decide_eq_true (List.all_eq_true.mp all_core _ m)
#print axioms core
end CollatzConjecture.HeavyLockVariableData

namespace CollatzConjecture.HeavyLockVariableWallet
open HeavyLockLowerBookAPI HeavyLockVariableDonor
open Row314CommonRank (parent)
open Row314CrossedFloorBatchCriterion (weight)
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 10000
theorem actual {r : Row} (mem : r∈HeavyLockLowerBook.rows) (c floor M : ℕ) (unit : c%3≠0) :
    ∃ z H D s, floor ≤ H ∧ (∃ t, Qparam r z=r.qbase+r.qperiod*t) ∧
      112+729*Qparam r z=2^H*c ∧ HeavyLockPureWindows.wall (Qparam r z) ∧
      0 < D ∧ D%576=82 ∧ (M+1)*weight D < weight (82+576*Qparam r z) ∧
      shortcutStep^[r.i] (82+576*Qparam r z)=shortcutStep^[r.j+(r.jump+s)] D ∧
      shortcutStep^[r.v] (9*(82+576*Qparam r z)-1)=shortcutStep^[r.w+(r.jump+s)] (9*D-1) ∧
      ∀ h, parent h=82+576*Qparam r z → Row314PaidCrossed.PaidCrossed weight h := by
  obtain ⟨z,H,D,s,hg,shape,raw,wall,dp,da,cheap,l,u⟩:=saving (HeavyLockVariableData.core mem)
    (HeavyLockLowerBook.valid mem) c floor M unit
  have cap : weight D≤2^1137*D := (HeavyLockDeepSeedRank.row_bounds _ da).2
  have buyer : 82+576*Qparam r z ≤ weight (82+576*Qparam r z) :=
    (HeavyLockDeepSeedRank.row_bounds _ (by omega : (82+576*Qparam r z)%576=82)).1
  have rawPrice : (M+1)*(2^1137*D)<82+576*Qparam r z := by simpa only [mul_assoc] using cheap
  have sale : (M+1)*weight D < weight (82+576*Qparam r z) :=
    (Nat.mul_le_mul_left (M+1) cap).trans_lt (rawPrice.trans_le buyer)
  have less : weight D < weight (82+576*Qparam r z) :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos M)).trans_lt sale
  refine ⟨z,H,D,s,hg,shape,raw,wall,dp,da,sale,l,u,?_⟩
  intro h src
  apply Or.inl;apply Or.inr;apply Or.inr;apply Or.inl
  exact ⟨D,dp,by omega,by rwa [src],⟨r.i,r.j+(r.jump+s),by rwa [src]⟩,⟨r.v,r.w+(r.jump+s),by rwa [src]⟩⟩
#print axioms actual
end CollatzConjecture.HeavyLockVariableWallet
