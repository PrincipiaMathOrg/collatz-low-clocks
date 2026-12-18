import Collatz.Community.Ledger.Row314BuyerFootprints
import Collatz.Community.Ledger.row314_h2_port_catalog

namespace CollatzConjecture.Row314H2PortOverlap
open ThreeHeightSixGateCertificates
open Row314LocalizedFootprints (LowDonors)
open Row314H2Port (source)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

abbrev k (z : ℕ) := 8858760525737+812479653347328*z
abbrev h (z : ℕ) := 807+1024*k z
abbrev B (z : ℕ) := source (k z)
abbrev base := 2612554784166382642
abbrev stride := 239609999527967195136

private theorem normal (z : ℕ) : B z=base+stride*z := by unfold B source k base stride; omega
private theorem parent (z : ℕ) : Row314TariffBottom.parent (h z)=B z := by
  unfold Row314TariffBottom.parent h B source; omega

private def Outside (g : Gate) : Bool := decide (Avoids base stride g.form.slope (g.form.constant%g.form.slope))

private theorem cheap_books {gs : List Gate} (known : Row314JointCheap.Known gs) : gs.all Outside=true := by
  cases known <;> decide +kernel

private theorem interior_books {rs : List Row314FootInterior.Receipt} (known : Row314JointInterior.PathData rs) :
    rs.all (fun r => Outside r.gate)=true := by
  cases known <;> decide +kernel

private theorem not_cheap (z : ℕ) : ¬Row314JointCheap.ExtraCheap (B z) := by
  rintro ⟨gs,known,g,mem,eq⟩
  have out : Avoids base stride g.form.slope (g.form.constant%g.form.slope) :=
    of_decide_eq_true (List.all_eq_true.mp (cheap_books known) g mem)
  exact avoids_at out z ((normal z) ▸ eq)

private theorem not_interior (z : ℕ) : ¬Row314JointInterior.Donors (B z) := by
  rintro ⟨rs,known,r,mem,eq⟩
  have out : Avoids base stride r.gate.form.slope (r.gate.form.constant%r.gate.form.slope) :=
    of_decide_eq_true (List.all_eq_true.mp (interior_books known) r mem)
  exact avoids_at out z ((normal z) ▸ eq)

theorem nonfloor (z : ℕ) : ¬Row314StratifiedPrice.Floor LowDonors (B z) := by
  rintro (low|⟨t,eq,_⟩|⟨t,eq,_⟩)
  · rcases low with called|inside|direct|virt
    · exact not_cheap z (Row314FootCallerCheap.called_in_original called)
    · exact not_interior z inside
    · exact not_cheap z (Row314DirectSupport.subset_cheap direct)
    · exact not_cheap z (Row314VirtualLocalRays.donors_are_extraCheap virt)
  all_goals change B z = 82+288*_ at eq
  all_goals rw [normal] at eq
  all_goals unfold base stride at eq
  all_goals omega

abbrev gateIndex (z : ℕ) := 17302266650+1586874322944*z
abbrev buyer (z : ℕ) := 498379186+272097792*gateIndex z

private theorem six_edge (z : ℕ) : Row314CarrySix.Edge (buyer z) (B z) := by
  let gs := Row314FootRank.b59049_49106
  refine ⟨⟨498379186,272097792⟩,gs,.b59049_49106,gs[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),gateIndex z,rfl,?_⟩
  change B z=276565042+150994944*(gateIndex z)
  rw [normal]; unfold base stride gateIndex; omega

private theorem cheap_buyer (z : ℕ) : Row314TwoFamilyIndependentFootprints.CheapSix (buyer z) := by
  apply Or.inl
  constructor
  · unfold buyer gateIndex; omega
  let rs := Row314IndependentOwnOne.replace2187_2018
  refine ⟨rs,.breplace2187_2018,rs[10]'(by decide +kernel),List.getElem_mem (by decide +kernel),
    9238295204+847288609443*z,?_⟩
  change buyer z=1489477042+509607936*(9238295204+847288609443*z)
  unfold buyer gateIndex; omega

theorem kept (L z : ℕ) : Row314BuyerFootprints.Kept L (B z) := by
  have foot : Row314FootRank.Foot (B z) := by
    let gs := Row314FootRank.b59049_49106
    refine ⟨gs,.of59049_49106,gs[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change B z%150994944=276565042%150994944
    rw [normal]; unfold base stride; omega
  have old : Row314MiddleFootprints.SixDonor (B z) :=
    ⟨buyer z,Or.inl (cheap_buyer z),six_edge z⟩
  have new : Row314BuyerFootprints.SixDonor (B z) :=
    ⟨buyer z,Or.inl (cheap_buyer z),six_edge z⟩
  refine ⟨(Row314TwoFamilyIndependentFootprints.protected_five_iff _).2 (Or.inr (Or.inl foot)),?_⟩
  intro raised
  rcases raised.2.2.2.2 with allowed|clear
  · exact allowed (Or.inl old)
  · exact clear (Or.inl new)

private theorem not_checked (z : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Checked (h z) := by
  have odd : h z%2=1 := by unfold h; omega
  rintro (cheap|splice|inside|⟨v,eq,direct|virt⟩)
  · have := cheap_even cheap; omega
  · have := splice_even splice; omega
  · have := interior_even inside; omega
  · unfold h k at eq
    rcases direct with first|second
    · cases first <;> omega
    · cases second <;> omega
  · unfold h k at eq
    cases virt <;> omega

/-- Every member belongs to the preceding explicit frontier and is paid by the new
three-terminal substitution on the same rank. -/
theorem explicit_and_replayed (L z : ℕ) :
    Row314BuyerFootprints.Explicit L (h z) ∧ Row314H2Port.Replayed (h z) := by
  refine ⟨⟨Or.inr ⟨by unfold h; omega,(parent z) ▸ kept L z⟩,?_,?_,not_checked z⟩,?_⟩
  · unfold h k; omega
  · rintro ⟨t,e⟩
    unfold h k at e
    rcases e with e|e|e|e|e|e <;> omega
  · apply Row314H2Catalog.replayed _ (nonfloor z)
    have e : k z=3624263+387420489*(22866+2097152*z) := by unfold k; omega
    rw [e]
    exact .ray0 _

#print axioms explicit_and_replayed
end CollatzConjecture.Row314H2PortOverlap

