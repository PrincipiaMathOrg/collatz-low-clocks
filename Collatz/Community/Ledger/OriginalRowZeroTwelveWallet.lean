import Collatz.Community.Ledger.OriginalRowZeroTwelvePaired
import Collatz.Community.Ledger.OriginalPositiveCenterTwoDonors

/-! # The fourth-residual test along the affordable two-arm return

A further ternary refinement buys an ordinary ancestor of the upper
component. Together with the fixed forward wallet on the lower component,
this activates the published extended test. This complements the two
explicit fourth-residual examples on the same construction.
-/
namespace CollatzConjecture.OriginalRowZeroTwelveWallet

open Function
open OriginalRowZeroTwelveReturn (B C)
open OriginalRowZeroTwelvePaired (paid Reduction)
open OriginalSinglePairReduction (upper Q Invariant)
open OriginalSignedWallIterationTariff (tariff)
open OriginalTwoDonorInterval (Affordable)
open OneFamilyChainEndToEnd (V)
open private clock from Collatz.Community.Ledger.OriginalPositiveCenterTwoDonors
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
local notation "T" => shortcutStep
set_option Elab.async false

/-- Pull a refined ternary target address back through an affine unit
after removing the fixed ternary factor of its slope. -/
private theorem pull {e s q r a d v : ℕ} (wide : s≤q) (unit : Nat.Coprime 3 d)
    (near : v ≡ a+3^e*d*r [MOD 3^(e+s)]) :
    ∃ z, z ≡ r [MOD 3^s] ∧ ∀ u, u ≡ z [MOD 3^q] → a+3^e*d*u ≡ v [MOD 3^(e+q)] := by
  let off:=3^e*(a+1)-a
  have enough : a≤3^e*(a+1) := (Nat.le_succ a).trans
    (Nat.le_mul_of_pos_left _ (by positivity : 0<(3:ℕ)^e))
  have shift (u : ℕ) : a+3^e*d*u+off=3^e*(a+1+d*u) := calc
    _ = off+a+3^e*d*u := by omega
    _ = _ := by rw [show off+a=3^e*(a+1) from Nat.sub_add_cancel enough];ring
  obtain ⟨b,_,old,ready⟩:=OriginalPositiveCenterTwoDonors.pullback wide (shift r) near
  obtain ⟨z,_,choose⟩:=linear_class (p:=3^q) (a:=d) (b:=a+1) (t:=b) (by positivity) (unit.pow_left q)
  have parent:=(((choose z).mpr (Nat.ModEq.refl z)).of_dvd (pow_dvd_pow 3 wide)).trans old
  exact ⟨z,Nat.ModEq.cancel_left_of_coprime (unit.pow_left s) (Nat.ModEq.add_left_cancel' (a+1) parent),
    fun u h=>ready ((choose u).mpr h) (shift u)⟩

/-- A further class fixes an affordable inverse clock for any affine
ternary-unit target with known slope valuation. -/
private theorem refine (a d e s r : ℕ) (ep : 0<e) (au : ¬3∣a) (du : Nat.Coprime 3 d) :
    ∃ q z j, s≤q ∧ z ≡ r [MOD 3^s] ∧ ∀ u, u ≡ z [MOD 3^q] →
      ∃ y>0, tariff*y<a+3^e*d*u ∧ T^[j] y=a+3^e*d*u := by
  have multiple : 3∣3^e*d*r := (dvd_pow_self 3 ep.ne').trans
    (show 3^e∣3^e*d*r by exact ⟨d*r,by ring⟩)
  have unit : ¬3∣a+3^e*d*r := by omega
  obtain ⟨m,large,block⟩:=OriginalPositiveCenterTwoDonors.refine_unit (e+s) (a+3^e*d*r) 0 1 21
    (by omega) unit (by decide)
  let k:=m+21
  obtain ⟨v,_,near,choose⟩:=block k (by simp [k])
  let q:=3*k+2-e
  have eqn : e+q=3*k+2 := by dsimp [q,k];omega
  have wide : s≤q := by dsimp [q,k];omega
  obtain ⟨z,old,replay⟩:=pull wide du near
  refine ⟨q,z,3*k+m,wide,old,?_⟩
  intro u phase
  have addr:=replay u phase
  rw [eqn] at addr
  obtain ⟨y,_,ret,paid,_⟩:=choose _ addr
  have admitted:=ret.admitted
  exact ⟨y,by omega,by simpa only [Nat.one_mul] using paid,clock ret⟩

private theorem upper_address (u : ℕ) : upper (B u)=9644921+3^12*16*u := by
  unfold B upper;omega

/-- An arbitrarily refined ternary neighborhood gives the upper arm an
ordinary ancestor inside the parent wallet at a fixed clock. -/
theorem upper_wallet (s r : ℕ) : ∃ q z j, s≤q ∧ z ≡ r [MOD 3^s] ∧
    ∀ u, u ≡ z [MOD 3^q] → ∃ y>0, 196609*y≤B u ∧ T^[j] y=upper (B u) := by
  obtain ⟨q,z,j,w,near,select⟩:=refine 9644921 16 12 s r (by decide) (by decide) (by decide)
  refine ⟨q,z,j,w,near,?_⟩
  intro u ph
  obtain ⟨y,yp,fee,hit⟩:=select u ph
  rw [←upper_address] at fee hit
  change 1769481*y<9*B u-1 at fee
  exact ⟨y,yp,by omega,hit⟩

private theorem old_pass {v j : ℕ}
    (w : ∃ y>0, 196609*y≤B (paid v) ∧ T^[j] y=upper (B (paid v)))
    (highClock : j≤(B (paid v)).log2+1) : ¬TriplingFullHorizonResidual.Residual4 (B (paid v)) := by
  let x:=B (paid v)
  have parent:= (OriginalRowZeroTwelvePaired.paid_clock v).1
  have fee:= (OriginalRowZeroTwelvePaired.price v).trans
    (OriginalRowZeroTwelveReturn.bounds (paid v)).2.1
  have wide : 2^56≤x := by unfold x B paid;omega
  have pos : 0<x := by omega
  have lowClock:= (Nat.le_log2 pos.ne').mpr wide
  have forward : ResistantTwoBlockNative.forwardCheck x x=true := by
    simp only [ResistantTwoBlockNative.forwardCheck,List.any_eq_true,List.mem_range,decide_eq_true_eq]
    refine ⟨56,by omega,?_⟩
    change 0<T^[56] (B (paid v)) ∧ 196609*T^[56] (B (paid v))≤B (paid v)
    rw [parent];exact ⟨by omega,fee.le⟩
  obtain ⟨y,yp,yf,yh⟩:=w
  have inverse : TriplingShortAncestorResidual.shortAncestor x (9*x-1)=true := by
    simp only [TriplingShortAncestorResidual.shortAncestor,List.any_eq_true,List.mem_range,decide_eq_true_eq]
    change j≤x.log2+1 at highClock
    change 196609*y≤x at yf
    exact ⟨y,by omega,j,by omega,yp,yh⟩
  have row : 10+144*(x/144)=x := by
    have phase : x%144=10 := (OriginalRowZeroTwelveReturn.bounds (paid v)).2.2.2.2.1
    omega
  have ext : TriplingShortAncestorResidual.extended (x/144)=true := by
    unfold TriplingShortAncestorResidual.extended
    simp only [row,forward,inverse,Bool.true_and,Bool.or_true]
  change ¬TriplingFullHorizonResidual.test4 (x/144)=false
  simp [TriplingFullHorizonResidual.test4,TriplingSymmetricResidual.test,ext]

/-- In every ternary class the paid straight-return family has cofinally
many genuinely sparse pairs where the published historical test already
accepts the larger parent. -/
theorem cofinal_outside (s r L : ℕ) : ∃ v>L, paid v ≡ r [MOD 3^s] ∧ Reduction (paid v) ∧
    ¬TriplingFullHorizonResidual.Residual4 (B (paid v)) := by
  obtain ⟨q,z,j,qs,near,select⟩:=upper_wallet s r
  obtain ⟨v,large,ph,step⟩:=OriginalRowZeroTwelvePaired.cofinal_paid q z (L+2^j)
  have big : 2^j≤B (paid v) := by unfold B paid;omega
  have bp : 0<B (paid v) := by unfold B paid;omega
  have horizon := (Nat.le_log2 bp.ne').mpr big
  have flag:=old_pass (select _ ph) (Nat.le_succ_of_le horizon)
  exact ⟨v,(Nat.le_add_right L (2^j)).trans_lt large,(ph.of_dvd (pow_dvd_pow 3 qs)).trans near,step,flag⟩

#print axioms upper_wallet
#print axioms cofinal_outside
end CollatzConjecture.OriginalRowZeroTwelveWallet
