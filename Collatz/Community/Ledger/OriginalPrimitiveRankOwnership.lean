import Collatz.Community.Ledger.OriginalPrimitiveRankOwnershipTable
import Collatz.Community.Ledger.LeastLiveSourceRank

/-! # Exact least live source for the primitive and wide parents

All requests on the four progressions have the same row-zero source.
Whenever any request survives, the actual least-live-source rank is
therefore `4*B-1`. This also holds for an arbitrary choice of fuel.
-/
namespace CollatzConjecture.OriginalPrimitiveRankOwnership

open TriplingOneFamilySparseRequests TriplingMersenneSupport LeastLiveSourceRank

/-- The possible source is determined by the parent, independently of
which fuel function supplies the survival condition. -/
theorem live_source {fuel : ℕ→ℕ} {B x : ℕ} (phase : Supported B) (live : LiveFor fuel paperRequests B x) :
    x=4*B-1 := by
  obtain ⟨r,mem,v,src,par,_⟩:=live
  rw [←src,←par]
  exact source_of_supported mem (par.symm ▸ phase)

theorem tau_eq_of_sparse {fuel : ℕ→ℕ} {B : ℕ} (phase : Supported B) (hit : sparse fuel paperRequests B=true) :
    tau fuel paperRequests B=4*B-1 := by
  obtain ⟨r,mem,v,_,par,_,live⟩:=sparse_iff.mp hit
  apply live_source (fuel:=fuel) phase
  exact tau_spec ⟨_,r,mem,v,rfl,par,live⟩

/-- The least live source for the published full binary-horizon set. -/
theorem tau_eq {B : ℕ} (phase : Class B) (s : S B) : tau Nat.size paperRequests B=4*B-1 :=
  tau_eq_of_sparse (Or.inl phase) s

theorem wide_tau_eq {B : ℕ} (phase : Wide B) (s : S B) : tau Nat.size paperRequests B=4*B-1 :=
  tau_eq_of_sparse (Or.inr phase) s

#print axioms tau_eq
#print axioms wide_tau_eq
end CollatzConjecture.OriginalPrimitiveRankOwnership
