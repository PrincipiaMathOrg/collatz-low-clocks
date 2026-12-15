import Collatz.Community.Ledger.TernaryOriginal35Purchase
import Collatz.Community.Ledger.TernaryFarCompanions
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
namespace CollatzConjecture.TernaryOriginal35Phase
open FundedParentGeometry (outer height)
open TernaryOriginal35Purchase (M fits idx)
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 1000
private def m := 282429536481
private def A := TernaryReversal36Address.K*2^786
private def C := A/3
private def g : (ZMod m)ˣ := ZMod.unitOfCoprime (2^54) (by decide +kernel)
private def c : (ZMod m)ˣ := ZMod.unitOfCoprime C (by decide +kernel)

private theorem value (n : ℕ) : ((g^n : (ZMod m)ˣ) : ZMod m) = (((2^54)^n : ℕ) : ZMod m) := by
  simp [g]
private theorem cycle (n : ℕ) : g^n=1 ↔ Nat.powMod (2^54) n m=1 := by
  rw [Nat.powMod_def]
  have unitval : (((1 : ℕ) : ZMod m))=(1:ZMod m) := by simp
  have eq : g^n=1 ↔ ((((2^54)^n : ℕ) : ZMod m))=((1:ℕ):ZMod m) := by
    constructor
    · intro h;rw [←value,h];simp
    intro h;apply Units.ext;rw [value,h];simp
  rw [eq,ZMod.natCast_eq_natCast_iff']
  rfl

private theorem period : orderOf g=3486784401 := by
  have h : g^(3^20)=1 := (cycle _).mpr (by decide +kernel)
  have ne : g^(3^19)≠1 := fun eq=>(by decide +kernel : Nat.powMod (2^54) (3^19) m≠1) ((cycle _).mp eq)
  obtain ⟨k,le,e⟩:=(Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp (orderOf_dvd_iff_pow_eq_one.mpr h)
  have low : 20≤k := by
    by_contra! smaller
    have dvd : orderOf g ∣ 3^19 := e ▸ pow_dvd_pow 3 (by omega)
    exact ne (orderOf_dvd_iff_pow_eq_one.mp dvd)
  have k20:k=20 := by omega
  simpa [k20] using e

private theorem lifted (t : ℕ) : outer t+101=A*(2^54)^t := by
  have e : 300+height t=786+54*t := by unfold height;omega
  let z:=TernaryReversal36Address.K*2^300*2^height t
  have pos : 0<2^height t := Nat.two_pow_pos _
  have big : 101≤z := by unfold z TernaryReversal36Address.K;omega
  change z-101+101=_
  rw [Nat.sub_add_cancel big]
  dsimp only [z,A];rw [Nat.mul_assoc,←pow_add,e,pow_add,pow_mul,Nat.mul_assoc]

theorem clock {s t : ℕ} (h : outer t ≡ outer s [MOD M]) : t%3486784401=s%3486784401 := by
  have both:=h.add_right 101
  rw [lifted,lifted,show A=3*C by decide +kernel,Nat.mul_assoc,Nat.mul_assoc] at both
  change 3*(C*(2^54)^t) ≡ 3*(C*(2^54)^s) [MOD 3*m] at both
  have reduced:=Nat.ModEq.mul_left_cancel' (by decide : 3≠0) both
  have eq:=(ZMod.natCast_eq_natCast_iff _ _ _).mpr reduced
  have units : c*g^t=c*g^s := by
    apply Units.ext
    simp only [Units.val_mul,value,c,ZMod.coe_unitOfCoprime]
    simpa only [Nat.cast_mul] using eq
  have flat:=pow_inj_mod.mp (mul_left_cancel units)
  rwa [period] at flat

private theorem same {s t : ℕ} (hs : fits (outer s)=true) (ht : fits (outer t)=true) :
    t%3486784401=s%3486784401 := by
  have x : outer t%M=62549774974 := of_decide_eq_true ht
  have y : outer s%M=62549774974 := of_decide_eq_true hs
  exact clock (s:=s) (t:=t) (x.trans y.symm)

theorem exact_phase (t : ℕ) : fits (outer t)=true ↔ t%3486784401=2997111780 := by
  constructor
  · intro yes
    exact (same (s:=idx 0) (t:=t) (TernaryOriginal35Purchase.phase 0) yes).trans
      (by decide +kernel : idx 0%3486784401=2997111780)
  intro addr
  have total:=Nat.mod_add_div t 3486784401
  have e : t=idx (t/3486784401) := by unfold idx TernaryOriginal35Purchase.sub;omega
  rw [e];exact TernaryOriginal35Purchase.phase _
theorem branch (u : ℕ) : fits (outer (81*u))=true ↔ u%43046721=37001380 := by
  rw [exact_phase]
  have e : (81*u)%3486784401=81*(u%43046721) := Nat.mul_mod_mul_left 81 u 43046721
  rw [e];omega

theorem residual (u : ℕ) (off : u%43046721≠37001380) :
    ∃ w∈TernaryOriginal35Purchase.frontier (outer (81*u)),
      outer (81*u)≤w ∧ w<2*outer (81*u)+1430 ∧ w%3456=2026 := by
  let b:=outer (81*u)
  have earlier : TernaryReversal36Frontier.covers b=false := TernaryReversalResidual.off (TernaryReversalResidual.address u)
  have later : fits b=false := Bool.eq_false_iff.mpr (fun h=>off ((branch u).mp h))
  have row82Off : TernaryRow82Book.covers b=false := TernaryBothEvenFrontier.outer_off _
  have evenOff : TernaryEvenDonorBook.covers b=false := TernaryEvenDonorStrict.outer_off _
  have pureOff : PureOriginalGuard.covered b=false := TernaryPureOriginalUnion.outer_off _
  have sameMenu : TernaryOriginal35Purchase.frontier b=TernaryReversal36Frontier.frontier b := by
    simp only [TernaryOriginal35Purchase.frontier,TernaryOriginal35Purchase.covers,TernaryReversal36Frontier.frontier,TernaryReversal33Frontier.frontierOf,
      earlier,later,pureOff,evenOff,row82Off,Bool.false_or,Bool.false_eq_true,ite_false]
  change ∃ w∈TernaryOriginal35Purchase.frontier b,_
  rw [sameMenu];exact TernaryReversalResidual.live u

theorem empty_iff (u : ℕ) : TernaryOriginal35Purchase.frontier (outer (81*u))=∅ ↔ u%43046721=37001380 := by
  constructor
  · intro empty
    by_contra wrong
    obtain ⟨w,mem,_⟩:=residual u wrong
    rw [empty] at mem;exact Finset.notMem_empty w mem
  intro eq
  have bought:=(branch u).mpr eq
  simp [TernaryOriginal35Purchase.frontier,TernaryOriginal35Purchase.covers,TernaryReversal33Frontier.frontierOf,bought]

open Function IndependentParentFrontier TriplingNineStackedThree EvenCoverActualParent
open OriginalFarSiblingWindow (filtered)
def discounted := filtered TernaryOriginal35Purchase.frontier

theorem discounted_criterion {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    (∀ n : ℕ,0 < n → n%9=1 → Q P n) ↔
      (∀ B,Bottom B → TriplingAgreementBelowWith W P B → ∀ w∈discounted B,Q P w) := by
  have refn:=OriginalFarSiblingWindow.refines TernaryOriginal35Purchase.frontier
  constructor
  · intro all B bot below w mem
    exact (TernaryOriginal35Purchase.criterion inv).mp all B bot below w (refn.1 B mem)
  · intro all
    apply (TernaryOriginal35Purchase.criterion inv).mpr
    intro B bot below w mem
    exact refn.2 inv below mem (all B bot below w)

theorem discounted_residual (u : ℕ) (off : u%43046721≠37001380) :
    TernaryFarCompanions.Seven TernaryOriginal35Purchase.frontier (outer (81*u)) := by
  obtain ⟨w,mem,_⟩:=residual u off
  exact TernaryFarCompanions.original _ ⟨w,mem⟩

theorem discounted_empty_iff (u : ℕ) :
    discounted (outer (81*u))=∅ ↔ u%43046721=37001380 := by
  constructor
  · intro empty
    by_contra off
    have seven:=TernaryFarCompanions.at_least_seven (discounted_residual u off)
    change 7 ≤ (discounted (outer (81*u))).card at seven
    simp [empty] at seven
  · intro bought
    have empty:=(empty_iff u).mpr bought
    simp [discounted,filtered,empty]

theorem discounted_gain (u : ℕ) : let B:=outer (idx u)
    7 ≤ (TernaryFarCompanions.frontier B).card ∧ discounted B=∅ := by
  obtain ⟨_,empty⟩:=TernaryOriginal35Purchase.gain u
  exact ⟨TernaryFarCompanions.at_least_seven (TernaryFarCompanions.remains (TernaryOriginal35Purchase.sub u)),
    by simp [discounted,filtered,empty]⟩

#print axioms discounted_criterion
#print axioms discounted_residual
#print axioms discounted_empty_iff
#print axioms discounted_gain
#print axioms branch
#print axioms residual
#print axioms empty_iff
#print axioms clock
#print axioms exact_phase
end CollatzConjecture.TernaryOriginal35Phase
