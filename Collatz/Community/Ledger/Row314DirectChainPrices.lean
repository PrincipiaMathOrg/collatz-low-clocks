import Collatz.Community.Ledger.AffineHelperChain
import Collatz.Community.Ledger.Row314MiddleRaise
import Collatz.Community.Ledger.Row314CompFiveTwinAutomaton

namespace CollatzConjecture.Row314DirectChainPrices

open AffineHelperChain (Chain Hop)
open ThreeHeightSixGateCertificates (Form value)
open Row314CommonRank (parent)
open Row314MiddleRaise (price weight)
open ThreeRow224Price (Live)

structure Ticket where
  base : ℕ
  stride : ℕ
  sound : ∀ t, Row314DirectSupport.Donors (base+stride*t)

def tickets : List Ticket := [
    ⟨31129325362,19327352832,.gate0⟩,
    ⟨102956847922,57982058496,.gate1⟩,
    ⟨64302142258,57982058496,.gate2⟩,
    ⟨132185465650,77309411328,.gate3⟩,
    ⟨810292663090,463856467968,.gate4⟩,
    ⟨14296163122,9663676416,.gate5⟩,
    ⟨655673840434,463856467968,.gate6⟩,
    ⟨83629495090,57982058496,.gate7⟩,
    ⟨501055017778,463856467968,.gate8⟩,
    ⟨678889313074,463856467968,.gate9⟩,
    ⟨833508135730,463856467968,.gate10⟩,
    ⟨524270490418,463856467968,.gate11⟩,
    ⟨136054711090,77309411328,.gate12⟩]

def fits (g : Ticket) (f : Form) : Bool :=
  decide (g.base≤f.constant ∧ g.stride ∣ f.constant-g.base ∧ g.stride ∣ f.slope)

private theorem donor {g : Ticket} {f : Form} (ok : fits g f = true) (z : ℕ) :
    Row314DirectSupport.Donors (value f z) := by
  obtain ⟨le,⟨p,hp⟩,⟨q,hq⟩⟩ := of_decide_eq_true ok
  have base : f.constant = g.base+g.stride*p := by omega
  have eq : value f z = g.base+g.stride*(p+q*z) := by
    unfold value
    rw [base,hq]
    ring
  rw [eq]
  exact g.sound _

def Funded (C : Chain) : Bool :=
  decide (C.caller.constant%2304=2098 ∧ C.caller.slope%2304=0) &&
    C.hops.all (fun h => tickets.any (fun g => fits g h.form))

private theorem live_five {b : ℕ} (phase : b%2304=2098) : Live b := by
  have eq : b = parent (7+8*(b/2304)) := by unfold parent; omega
  rw [eq]
  exact Row314CompFiveTwinAutomaton.comp5_live (by omega)

theorem unit {b : ℕ} (hit : Row314DirectSupport.Donors b) (E : ℕ → Prop) (L : ℕ) :
    weight E L b=b := by
  have low : Row314LocalizedFootprints.LowDonors b := Or.inr (Or.inr (Or.inl hit))
  have addr : b%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised b := by
    cases hit <;> unfold Row314OwnThreeFourFive.Raised <;> constructor <;> omega
  have fee : price E b=1 := by
    rw [Row314MiddleRaise.at_floor (Or.inl low)]
    unfold Row314MiddleRaise.old
    rw [Row314TwoFamilyPrice.off_six Row314OwnOneFullGradeTable.grade (by omega),
      Row314FlexiblePrice.at_not_one Row314OwnOneFullGradeTable.grade (by omega)]
    exact Row314StratifiedPrice.of_A _ addr.1 addr.2 low
  change ThreeRow314Price.weight L (price E) _ b=b
  rw [ThreeRow314Price.at_open314 (live_five addr.1) (by omega),fee,Nat.one_mul]

/-- A live five-caller can buy any physically smaller chain certified on these
thirteen Floor tickets. No test of the caller's specific price tier is needed. -/
theorem pay {C : Chain} (geometry : C.Valid) (small : C.Small) (funded : Funded C=true)
    (E : ℕ → Prop) (L z : ℕ) {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith (weight E L) P (value C.caller z)) :
    P (value C.caller z) ↔ P (9*value C.caller z-1) := by
  obtain ⟨head,all⟩ := Bool.and_eq_true_iff.mp funded
  obtain ⟨c0,cstep⟩ := of_decide_eq_true head
  have phase : value C.caller z % 2304 = 2098 := by
    obtain ⟨s,hs⟩ := Nat.dvd_of_mod_eq_zero cstep
    unfold value
    rw [hs,Nat.mul_assoc,Nat.add_mul_mod_self_left,c0]
  have floor : value C.caller z ≤ weight E L (value C.caller z) := by
    change _ ≤ ThreeRow314Price.weight L (price E) _ _
    rw [ThreeRow314Price.at_open314 (live_five phase) (by omega)]
    exact Nat.le_mul_of_pos_left _ (Row314MiddleRaise.positive E _)
  apply Chain.pay_small inv geometry small z _ below
  intro h mem
  obtain ⟨g,_,fit⟩ := List.any_eq_true.mp (List.all_eq_true.mp all h mem)
  rw [unit (donor fit z) E L]
  exact (Chain.small_values small z h mem).2.1.trans_le floor

#print axioms unit
#print axioms pay
end CollatzConjecture.Row314DirectChainPrices
