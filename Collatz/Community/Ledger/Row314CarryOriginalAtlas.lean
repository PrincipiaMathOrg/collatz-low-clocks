import Collatz.Community.Ledger.Row314RegisteredCarryCharts
import Collatz.Community.Ledger.Row314ShieldCarryCriterion

namespace CollatzConjecture.Row314CarryOriginalAtlas
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314RegisteredCarryCharts (UsedEntry source buyer onForm onForm_val)
open Row314DirectAffineCoupons (stock val cut valid grant)
open Row314RunOneSourceOriginalClient (Witness)

structure Entry where
  owner : Form
  helper : Gate
  registered : ∃ gs, Row314CarrySix.Book owner gs ∧ helper∈gs

/-- The two affine indices identify a Carry edge and the registration for its caller. -/
structure Chart where
  entry : Entry
  used : UsedEntry
  index : Row314DirectAffineCoupons.Form
  unitIndex : Row314DirectAffineCoupons.Form
  residue : ℕ
  modulus : ℕ
  donorClock : ℕ
  crossed : Bool

abbrev donor (c : Chart) := onForm c.entry.helper.form c.index
abbrev caller (c : Chart) := onForm c.entry.owner c.index
def check (c : Chart) : Bool :=
  decide (caller c = onForm c.used.ticket.gate.form c.unitIndex ∧
          (caller c).1%4608=946 ∧ (caller c).2%4608=0 ∧
          (donor c).1%576=82 ∧ (donor c).2%576=0) &&
    valid (cut source c.residue c.modulus) (donor c) 24 c.donorClock (2^30) c.crossed

theorem purchased (c : Chart) (verified : check c = true) (k : ℕ) :
    Witness (val source (c.residue+c.modulus*k)) := by
  obtain ⟨numeric,physical⟩ := Bool.and_eq_true_iff.mp verified
  obtain ⟨same,cp,cs,dp,ds⟩ := of_decide_eq_true numeric
  rw [← Row314DirectAffineCoupons.val_cut]
  apply grant _ physical
  intro j
  have unitPhase : val (caller c) j % 4608 = 946 := by simp [val,Nat.add_mod,Nat.mul_mod,cp,cs]
  have phase : val (donor c) j % 576 = 82 := by simp [val,Nat.add_mod,Nat.mul_mod,dp,ds]
  obtain ⟨gs,reg,hm⟩ := c.entry.registered
  obtain ⟨us,used,um⟩ := c.used.registered
  have gift : Row314TwoFamilyIndependentOne.SixDonor (val (caller c) j) :=
    ⟨unitPhase,us,used,c.used.ticket,um,val c.unitIndex j,
      by rw [same]; exact onForm_val _ _ _⟩
  have edge : Row314CarrySix.Edge (val (caller c) j) (val (donor c) j) :=
    ⟨_,_,reg,c.entry.helper,hm,val c.index j,onForm_val _ _ _,onForm_val _ _ _⟩
  apply le_of_eq
  apply Row314Shared54Coupons.carry_price phase
  exact (Row314ShieldCarryCriterion.shield_iff _ _).mpr
    (Or.inl ⟨phase,Or.inr ⟨_,Or.inl gift,edge⟩⟩)

theorem original (c : Chart) (verified : check c = true) (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (c.residue+c.modulus*k))) :
    ThreeLowPairRank.Q P (buyer (c.residue+c.modulus*k)) := by
  apply Row314RunOneSourceOriginalClient.consume (321148848+1162261467*(c.residue+c.modulus*k)) _ inv prior
  intro h v addr param
  have ev : v=c.residue+c.modulus*k := by omega
  subst v
  exact Row314RunOneSourceOriginalClient.funded_of_witness addr
    (Row314RunOneSourceOriginalClient.selected_stock _) (purchased c verified k)

#print axioms purchased
#print axioms original
end CollatzConjecture.Row314CarryOriginalAtlas
