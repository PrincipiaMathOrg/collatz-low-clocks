import Collatz.Community.Ledger.OriginalMarkedOwner
import Collatz.Community.Ledger.Row314PositiveFloor
import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

namespace CollatzConjecture.Row314M331OwnerFour
open Row314CommonRank (Guard Paid parent)
open OriginalMarkedOwner (tariff)
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling

set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

abbrev header (s : ℕ) : ℕ := 80509935+127401984*s
private abbrev owner : Form :=
  ⟨169953946930,878593375698602933152567773987530652929014486850741982701027328⟩
private abbrev donor : Form :=
  ⟨27180550450,138996217639818042158902323619121060326660494990058790231998464⟩

private theorem donor_stock (w : ℕ) : tariff (value donor w) = value donor w := by
  apply stock_floor
  · unfold value donor; dsimp only; omega
  · unfold Row314OwnThreeFourFive.Raised value donor; dsimp only; omega
  · apply Or.inl; apply Or.inr; apply Or.inl
    refine ⟨Row314JointInterior.b41472_100,.b41472_100Path,
      Row314JointInterior.b41472_100[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (27180550450+138996217639818042158902323619121060326660494990058790231998464*w)%603979776
      = 1209420082%603979776
    omega

private theorem physical_join (f g : Form) (i j w : ℕ)
    (pf : 2^i ∣ f.slope) (pg : 2^j ∣ g.slope) (same : endpoint f i=endpoint g j) :
    Row314SmallerTransfers.Meets (value f w) (value g w) := by
  refine ⟨i,j,?_⟩
  rw [endpoint_value f i w pf,endpoint_value g j w pg,same]

/-- The stock paid by the owner is the tariff in its residual hypothesis. -/
theorem paid (w : ℕ) (guard : Guard (header (4+2^174*w))) :
    Paid tariff (header (4+2^174*w)) := by
  have form : parent (header (4+2^174*w)) = value owner w := by
    unfold parent header owner value
    dsimp only
    omega
  have price : tariff (value donor w)<tariff (parent (header (4+2^174*w))) := by
    rw [donor_stock]
    apply lt_of_lt_of_le _ (OriginalMarkedOwner.physical guard)
    rw [form]
    unfold value donor owner
    dsimp only
    omega
  refine Or.inr (Or.inr (Or.inl ⟨value donor w,?_,?_,price,?_,?_⟩))
  · unfold value donor; dsimp only; omega
  · unfold value donor; dsimp only; omega
  · rw [form]
    exact physical_join owner donor 198 189 w (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [form,← upper_value owner w (by decide),← upper_value donor w (by decide)]
    exact physical_join (upper owner) (upper donor) 171 162 w
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms paid
end CollatzConjecture.Row314M331OwnerFour
