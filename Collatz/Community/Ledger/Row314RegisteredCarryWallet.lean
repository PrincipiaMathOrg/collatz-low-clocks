import Collatz.Community.Ledger.Row314RegisteredCarryCharts

namespace CollatzConjecture.Row314RegisteredCarryWallet
open Row314RegisteredCarryCharts (FootEntry UsedEntry onForm onForm_val)
open Row314DirectAffineCoupons (Form val stock)

/-- A reusable check of the original Carry registration on two affine indices. -/
def registrationFits (f : FootEntry) (u : UsedEntry) (i j : Form) : Bool :=
  let c := onForm f.owner i
  let d := onForm f.helper.form i
  decide (c = onForm u.ticket.gate.form j ∧ c.1%4608=946 ∧ c.2%4608=0 ∧
    d.1%576=82 ∧ d.2%576=0)

theorem original_price (f : FootEntry) (u : UsedEntry) (i j : Form)
    (ok : registrationFits f u i j = true) (n : ℕ) :
    stock (val (onForm f.helper.form i) n) = 2^30 * val (onForm f.helper.form i) n := by
  obtain ⟨same,cp,cs,dp,ds⟩ := of_decide_eq_true ok
  have unitPhase : val (onForm f.owner i) n % 4608 = 946 := by
    simp [val,Nat.add_mod,Nat.mul_mod,cp,cs]
  have phase : val (onForm f.helper.form i) n % 576 = 82 := by
    simp [val,Nat.add_mod,Nat.mul_mod,dp,ds]
  obtain ⟨gs,reg,book,other,hm⟩ := f.registered
  obtain ⟨us,used,um⟩ := u.registered
  have gift : Row314TwoFamilyIndependentOne.SixDonor (val (onForm f.owner i) n) :=
    ⟨unitPhase,us,used,u.ticket,um,val j n,by rw [same]; exact onForm_val _ _ _⟩
  have edge : Row314CarrySix.Edge (val (onForm f.owner i) n) (val (onForm f.helper.form i) n) :=
    ⟨_,_,reg,f.helper,hm,val i n,onForm_val _ _ _,onForm_val _ _ _⟩
  apply Row314Shared54Coupons.carry_price phase
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨phase,gs,book,other,_,hm,?_⟩
    rw [onForm_val]
    simp [ThreeHeightSixGateCertificates.value,Nat.add_mod]
  · exact Or.inr ⟨_,Or.inl gift,edge⟩

#print axioms original_price
end CollatzConjecture.Row314RegisteredCarryWallet
