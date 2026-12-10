import Collatz.Community.Ledger.OriginalWalletGraph
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-! A nonunit component minimum is itself the source of a split original
request. The witness retains the literal request and its cofactor. -/
namespace CollatzConjecture.SparseMeetComponentSource

open OriginalWalletGraph (Meet meet_refl meet_symm meet_trans meet_step)
open TriplingOneFamilySparseRequests (Q source parent drops drops_sound sparse_of_request)
open TriplingMersenneSupport (S paperRequests)
open OneFamilyPaperRequestBounds (paper_ray_bounds)
open OneFamilyPaperSourceRule (sourceRule_paperRequests)

/-- The orbit of a component minimum certifies the whole source horizon
at a request whose parent separates that component's two arm labels. -/
theorem component_minimum_request {m : ℕ} (hm : 1 < m)
    (minimum : ∀ y, 0 < y → y < m → ¬ Meet m y) :
    ∃ r ∈ paperRequests, ∃ t,
      source r t = m ∧ S (parent r t) ∧ parent r t < 196609*m ∧
        ¬ (Meet m (parent r t) ↔ Meet m (9*parent r t-1)) := by
  classical
  have invariant (x : ℕ) : Meet m x ↔ Meet m (shortcutStep x) :=
    ⟨fun hit => meet_trans hit (meet_step x),
      fun hit => meet_trans hit (meet_symm (meet_step x))⟩
  have failure : ∃ r ∈ paperRequests, ∃ t, source r t=m ∧ ¬ Q (Meet m) (parent r t) := by
    by_contra absent
    have callbacks : ∀ r ∈ paperRequests, ∀ t, source r t=m → Q (Meet m) (parent r t) := by
      intro r mem t eq
      by_contra split
      exact absent ⟨r,mem,t,eq,split⟩
    obtain ⟨y,pos,lt,label⟩ := sourceRule_paperRequests (Meet m) invariant m hm callbacks
    exact minimum y pos lt (label.mp (meet_refl m))
  obtain ⟨r,mem,t,eq,split⟩ := failure
  have live : drops m m.size m = false := by
    cases h : drops m m.size m with
    | false => rfl
    | true =>
      obtain ⟨y,pos,lt,label⟩ := drops_sound invariant m m.size m h
      exact False.elim (minimum y pos lt (label.mp (meet_refl m)))
  obtain ⟨stride,bounds⟩ := paper_ray_bounds r mem
  obtain ⟨_,profile,price⟩ := bounds t
  have sparse : S (parent r t) := sparse_of_request mem stride profile (by rwa [eq])
  exact ⟨r,mem,t,eq,sparse,by rwa [eq] at price,split⟩

#print axioms component_minimum_request

end CollatzConjecture.SparseMeetComponentSource
