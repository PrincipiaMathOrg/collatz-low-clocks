import Collatz.Community.Ledger.Row314BuyerFootprints
namespace CollatzConjecture.Row314FloorLegacyImage
open ThreeHeightSixGateCertificates
open Row314LocalizedFootprints (LowDonors)
open Row314TariffBottom (parent)
open Row314FootInterior (Receipt)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def ok (f : Form) := decide (Avoids 1375282 2359296 f.slope (f.constant%f.slope))

private theorem cheap {gs} (book : Row314JointCheap.Known gs) : gs.all (fun g => ok g.form)=true := by
  cases book <;> decide

private theorem interior {rs} (book : Row314JointInterior.PathData rs) :
    rs.all (fun r : Receipt => ok r.gate.form)=true := by
  cases book <;> decide

private theorem outside_cheap (t : ℕ) : ¬Row314JointCheap.ExtraCheap (1375282+2359296*t) := by
  rintro ⟨gs,book,g,mem,eqn⟩
  exact avoids_at (of_decide_eq_true (List.all_eq_true.mp (cheap book) g mem)) t eqn

theorem no_low_4775 (t : ℕ) : ¬LowDonors (parent (4775+8192*t)) := by
  have eqn : parent (4775+8192*t)=1375282+2359296*t := by unfold parent; omega
  rw [eqn]
  rintro (called|inside|direct|virt)
  · exact outside_cheap t (Row314FootCallerCheap.called_in_original called)
  · obtain ⟨rs,book,r,mem,eqn⟩ := inside
    exact avoids_at (of_decide_eq_true (List.all_eq_true.mp (interior book) r mem)) t eqn
  · exact outside_cheap t (Row314DirectSupport.subset_cheap direct)
  exact outside_cheap t (Row314VirtualLocalRays.donors_are_extraCheap virt)

theorem no_image (b : ℕ) : ¬Row314StratifiedPrice.Image LowDonors b := by
  rintro ⟨t,_,low⟩
  exact no_low_4775 t low

theorem floor_iff (b : ℕ) : Row314StratifiedPrice.Floor LowDonors b ↔
    LowDonors b ∨ ∃ t, b=parent (127+288*t) ∧ Row314FootRank.Foot (parent (226+512*t)) := by
  constructor
  · rintro (low|bank|image)
    · exact Or.inl low
    · exact Or.inr bank
    exact (no_image b image).elim
  rintro (low|bank)
  · exact Or.inl low
  exact Or.inr (Or.inl bank)

#print axioms no_low_4775
#print axioms floor_iff
end CollatzConjecture.Row314FloorLegacyImage
