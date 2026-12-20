import Collatz.Community.Ledger.OneFamilySparse5130Original

namespace CollatzConjecture.OneFamilySparse5130
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open private row top move from Collatz.Community.Ledger.OneFamilySparse15063Direct

def x (t : ℕ) := 1038808 + 531441*t

private theorem buyer_lower (t : ℕ) : shortcutStep^[12] (B t) = 9*x t-8 := by
  have clk := row 157590874 80621568 12 9349264 4782969 t (by decide +kernel) (by decide +kernel)
  unfold B x
  omega

private theorem donor_lower (t : ℕ) : shortcutStep^[23] (D t) = x t :=
  row 147574810 75497472 23 1038808 531441 t (by decide +kernel) (by decide +kernel)

private theorem upper_contact (t : ℕ) :
    shortcutStep^[12] (9*B t-1) = shortcutStep^[23] (9*D t-1) := by
  unfold B D
  rw [top _ _ (by decide) _,top _ _ (by decide) _]
  exact (row _ _ 12 6815612933 3486784401 t (by decide +kernel) (by decide +kernel)).trans
    (row _ _ 23 6815612933 3486784401 t (by decide +kernel) (by decide +kernel)).symm

/-- Under the original Below, the remaining comparison is a single pair for every natural cofactor. -/
theorem original_iff {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) (t : ℕ)
    (below : TriplingAgreementBelowWith V P (B t)) :
    Q P (B t) ↔ (P (9*x t-8) ↔ P (x t)) := by
  have give := below (D t) (by unfold D; omega) (by unfold D; omega) (uniform_price t)
  have lowB := move inv (h := 12) (j := 0) (buyer_lower t)
  have lowD := move inv (h := 23) (j := 0) (donor_lower t)
  have bridge := (move inv (upper_contact t)).trans (give.symm.trans lowD)
  exact ⟨fun hb => lowB.symm.trans (hb.trans bridge), fun h => lowB.trans (h.trans bridge.symm)⟩

end CollatzConjecture.OneFamilySparse5130
#print axioms CollatzConjecture.OneFamilySparse5130.original_iff
