import Collatz.Community.Ledger.TriplingSynchronizedCollateralResidual
import Collatz.Community.Ledger.TriplingFixedHeightSparse

/-! An input-dependent common-descendant comparison at the original one-family price.
The certified upper visitor is twenty-one odd steps shorter than the upper run. -/
namespace CollatzConjecture.TwentyOneVisitor
open Function TriplingForwardEndpointResidual TriplingOneFamilySparseRequests
open private odd_tower iter_pos drops_of_iterate noWord_of_congruence from
  Collatz.Community.Ledger.TriplingForwardEndpointResidual
open private step_even step_odd from Collatz.Community.Ledger.TriplingSynchronizedCollateralReturn
open private step_of_host_test from Collatz.Community.Ledger.TriplingSynchronizedCollateralResidual
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

theorem tail (t : ℕ) :
    shortcutStep^[104] (3^21*(8571+2^104*t)-1) =
      shortcutStep^[104] ((8571+2^104*t)-1) := by
  have left : 3^21*(8571+2^104*t)-1=89655687302912+2^104*(3^21*t) := by
    rw [Nat.mul_add, Nat.mul_left_comm (3^21) (2^104)]
    omega
  have right : (8571+2^104*t)-1=8570+2^104*t := by omega
  rw [left,right,shortcutIterate_add_pow,shortcutIterate_add_pow]
  have a : shortcutStep^[104] 89655687302912 = 20 := by decide +kernel
  have b : shortcutStep^[104] 8570 = 20 := by decide +kernel
  have sa : shortcutSlope 104 89655687302912 = 3^39 := by decide +kernel
  have sb : shortcutSlope 104 8570 = 3^60 := by decide +kernel
  rw [a,b,sa,sb,←Nat.mul_assoc,←pow_add]

private theorem upper_two (k s : ℕ) (shape : 27*(10+144*k)+2=16*s) :
    shortcutStep^[2] (9*(10+144*k)-1)=4*s-1 := by
  change shortcutStep (shortcutStep _) = _
  rw [show 9*(10+144*k)-1=2*(44+648*k)+1 by omega,step_odd,
    show 3*(44+648*k)+2=2*(67+972*k) by omega,step_even]
  omega

def Paid (k : ℕ) : Prop := ∃ r w t : ℕ, 58≤r ∧ 0<w ∧
  27*(10+144*k)+2=16*(2^(r+19)*w) ∧ 3^r*w=8571+2^104*t

theorem original_step {k : ℕ} (ok : Paid k) {P : ℕ→Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) : OneFamilyBoundedRank.Step P k := by
  obtain ⟨r,w,t,hr,wp,shape,phase⟩ := ok
  let B := 10+144*k
  let u := 9*B-1
  let a := 2^r*w-1
  have ap : 0<a := by
    have big := (Nat.one_lt_two_pow (by omega : r≠0)).trans_le (Nat.le_mul_of_pos_right _ wp)
    dsimp only [a]; omega
  have cost : 196609*a≤B := by
    have eq : 16*(2^(r+19)*w)=8388608*(2^r*w) := by rw [pow_add]; ring
    change 27*B+2=_ at shape
    rw [eq] at shape
    dsimp only [a]
    clear * - shape
    omega
  have two : shortcutStep^[2] u=2^(r+21)*w-1 := by
    have h := upper_two k _ shape
    change shortcutStep^[2] u = _ at h
    rw [h,show 2^(r+21)*w=4*(2^(r+19)*w) by rw [pow_add,pow_add]; ring]
  have clock : shortcutStep^[104+(r+21)+2] u=shortcutStep^[104+r] a := by
    rw [iterate_add_apply,two,iterate_add_apply,odd_tower (r+21) w wp,
      iterate_add_apply,show a=2^r*w-1 from rfl,odd_tower r w wp,pow_add]
    have e : 3^r*3^21*w=3^21*(3^r*w) := by ring
    rw [e,phase]
    exact tail t
  have d : 2^77 ∣ 2^(r+19)*w :=
    dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) w
  have low := (TriplingSparseLowerLabel.first_label B _ shape d).1
  intro _ label
  have lhs := (TriplingResidualFirstPassage.label hp 81 B).trans
    (label _ (iter_pos 81 B (Nat.add_pos_left (by decide : 0<10) _)) low.le)
  have left := TriplingResidualFirstPassage.label hp (104+(r+21)+2) u
  have right := TriplingResidualFirstPassage.label hp (104+r) a
  rw [clock] at left
  exact lhs.trans (left.trans (right.symm.trans (label a ap cost))).symm

def Remaining (k : ℕ) := SynchronizedCollateral.Remaining k ∧ ¬Paid k

theorem collatz_iff_remaining :
    (∀ n, 0<n → ReachesOne n) ↔
      ∀ k, Remaining k → (ReachesOne (10+144*k) ↔ ReachesOne (9*(10+144*k)-1)) := by
  constructor
  · intro all k h
    exact SynchronizedCollateral.collatz_iff_remaining.mp all k h.1
  · intro rest
    apply OneFamilyReduction.collatz_of_profile214
    apply OneFamilyBoundedRank.family_of_step
      (fun _ hp n hn hq => OneFamilyReduction.bounded_cover hp n hn hq)
      TriplingResidualFirstPassage.invariant
    intro k
    by_cases pay : Paid k
    · exact original_step pay TriplingResidualFirstPassage.invariant
    by_cases old : good k
    · exact step_of_host_test TriplingResidualFirstPassage.invariant old
    by_cases coll : SynchronizedCollateral.ClockTwoPaid k
    · obtain ⟨L,r,w,a,H,hh,wp,odd,shape,tower,ter,gain⟩ := coll
      exact SynchronizedCollateral.paid_meeting_step L r w k a H hh wp odd shape tower ter gain _
        TriplingResidualFirstPassage.invariant
    · intro _ _
      exact rest k ⟨⟨old,coll⟩,pay⟩

/-- The cofactor of the first request ray is witnessK-1. -/
def witnessK : ℕ := 194208260810284762944851649450386618251591467851377709407341995499392808105817133670630776731471768799990141905450959593419003580750325010319264896540952451315499033982270488091176409457685
private def witnessW : ℕ := 3519785458106666306471429486579744057
private def witnessT : ℕ := 2^512*witnessW
private def witnessB : ℕ := 10+144*witnessK

private theorem positive_at : Paid witnessK := by
  refine ⟨493,witnessW,(3^493*witnessW)/2^104,by decide,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

private theorem sparse_at : TriplingMersenneSupport.S witnessB := by
  let ray : RequestRay := ⟨615,576,154,144⟩
  let j := witnessK-1
  have reg : TriplingMersenneSupport.paperRequests[0]?=some ray := rfl
  have hit : parent ray j=witnessB := by decide +kernel
  change sparse Nat.size TriplingMersenneSupport.paperRequests witnessB = true
  rw [←hit]
  apply sparse_of_request (List.mem_of_getElem? reg) (by decide) (by decide +kernel)
  decide +kernel

private theorem old_fails : ¬good witnessK := by
  intro h
  change (_ ∨ _) ∧ (forwardTest witnessB (9*witnessB-1) ∨ wordTest (6*witnessB-1)) at h
  obtain f|w := h.2
  · obtain ⟨i,cl,pos,cost⟩ := f
    have bound : shortcutStep^[i] (9*witnessB-1)<witnessB := by clear * - pos cost; omega
    have noDrop : drops witnessB (witnessB.log2+1) (9*witnessB-1)=false := by decide +kernel
    rw [drops_of_iterate cl pos bound] at noDrop
    contradiction
  · exact noWord_of_congruence (q:=9) (x:=6*witnessB-1) (by decide)
      (by decide +kernel) (by decide +kernel) w

private theorem collateral_fails : ¬SynchronizedCollateral.ClockTwoPaid witnessK := by
  rintro ⟨L,r,w,a,H,_,wp,odd,shape,tower,_,_⟩
  have hzero : 27*(10+144*witnessK)+2=16*witnessT := by decide +kernel
  have shape' := Nat.eq_of_mul_eq_mul_left (by decide : 0<16) (shape.symm.trans hzero)
  have small : L<640 := by
    by_contra! large
    have lo := Nat.pow_le_pow_right (by decide : 0<2) large
    have hi := Nat.le_mul_of_pos_right (2^L) wp
    have cap : witnessT<2^640 := by decide +kernel
    clear * - lo hi cap shape'
    omega
  have div : witnessT % 2^L=0 := Nat.mod_eq_zero_of_dvd ⟨w,shape'.symm⟩
  have quotient : witnessT / 2^L=w := by rw [←shape',Nat.mul_div_cancel_left _ (by positivity)]
  have table : ∀ i : Fin 640, witnessT % 2^i.val=0 →
      (3^(i.val+2)*(witnessT/2^i.val)+1)%4≠0 := by decide +kernel
  have different := table ⟨L,small⟩ div
  change (3^(L+2)*(witnessT/2^L)+1)%4≠0 at different
  rw [quotient,tower] at different
  obtain ⟨j, hj⟩ := odd
  have four : 2^2 ∣ 2^(r+1) := Nat.pow_dvd_pow 2 (by omega)
  exact different (Nat.mod_eq_zero_of_dvd four)

/-- A genuine sparse parent omitted by both prior tests has the new paid Step. -/
theorem sparse_strict : ∃ k, TriplingMersenneSupport.S (10+144*k) ∧
    SynchronizedCollateral.Remaining k ∧ Paid k :=
  ⟨witnessK,sparse_at,⟨old_fails,collateral_fails⟩,positive_at⟩

#print axioms original_step
#print axioms collatz_iff_remaining
#print axioms sparse_strict

end CollatzConjecture.TwentyOneVisitor
