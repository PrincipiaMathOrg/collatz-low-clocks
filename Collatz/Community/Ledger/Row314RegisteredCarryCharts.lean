import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314RegisteredCarryCharts
open Row314DirectAffineCoupons (Form val cut stock valid grant)
open ThreeHeightSixGateCertificates (Gate value)
open Row314RunOneSourceOriginalClient (Witness)
open Row314RebookCompSix (seeds)
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

/-- Each entry refers to a literal companion-six book and one of its gates. -/
structure FootEntry where
  owner : ThreeHeightSixGateCertificates.Form
  helper : Gate
  registered : ∃ gs, Row314CarrySix.Book owner gs ∧ Row314FootRank.CompanionBook gs ∧
    seeds gs ≠ seeds Row314FootRank.b81_28 ∧ helper ∈ gs

structure UsedEntry where
  ticket : Row314FootOne.Ticket
  registered : ∃ us, Row314TwoFamilyIndependentOne.Used us ∧ ticket ∈ us

def onForm (f : ThreeHeightSixGateCertificates.Form) (j : Form) : Form :=
  (f.constant+f.slope*j.1, f.slope*j.2)

theorem onForm_val (f : ThreeHeightSixGateCertificates.Form) (j : Form) (k : ℕ) :
    val (onForm f j) k = value f (val j k) := by simp [val,onForm,value]; ring

/-- The two affine indices identify a Carry edge and the registration for its caller. -/
structure Chart where
  foot : FootEntry
  used : UsedEntry
  index : Form
  unitIndex : Form
  residue : ℕ
  modulus : ℕ
  donorClock : ℕ
  crossed : Bool

abbrev source : Form := (273737926450,990677827584)
abbrev donor (c : Chart) := onForm c.foot.helper.form c.index
abbrev caller (c : Chart) := onForm c.foot.owner c.index
abbrev buyer (s : ℕ) := 82+576*(14923+16384*(321148848+1162261467*s))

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
  obtain ⟨gs,reg,book,other,hm⟩ := c.foot.registered
  obtain ⟨us,used,um⟩ := c.used.registered
  have gift : Row314TwoFamilyIndependentOne.SixDonor (val (caller c) j) :=
    ⟨unitPhase,us,used,c.used.ticket,um,val c.unitIndex j,
      by rw [same]; exact onForm_val _ _ _⟩
  have edge : Row314CarrySix.Edge (val (caller c) j) (val (donor c) j) :=
    ⟨_,_,reg,c.foot.helper,hm,val c.index j,onForm_val _ _ _,onForm_val _ _ _⟩
  apply le_of_eq
  apply Row314Shared54Coupons.carry_price phase
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨phase,gs,book,other,_,hm,?_⟩
    rw [onForm_val]
    simp [value,Nat.add_mod]
  · exact Or.inr ⟨_,Or.inl gift,edge⟩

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
end CollatzConjecture.Row314RegisteredCarryCharts
