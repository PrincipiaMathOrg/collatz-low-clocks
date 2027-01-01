import Collatz.Community.Ledger.OneFamilySparseFiniteTernaryBuyers

namespace CollatzConjecture.OneFamilySparseCatalogueTernaryBuyers
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open HeightOneTernaryRefinement OneFamilySparseFiniteTernaryBuyers

private def raw (r : RequestRay) : ℕ×ℕ := (r.parentBase/144,r.parentStride/144)

private theorem coordinates {r : RequestRay} (mem : r∈paperRequests) :
    0 < (raw r).2 ∧ ∀ z, parent r z=buyer ((raw r).1+(raw r).2*z) := by
  obtain ⟨ps,bounds⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
  have a := (bounds 0).2.1
  have b := (bounds 1).2.1
  simp only [parent,Nat.mul_zero,Nat.add_zero,Nat.mul_one] at a b
  have start : r.parentBase=10+144*(r.parentBase/144) := by omega
  have stride : r.parentStride=144*(r.parentStride/144) := by omega
  refine ⟨by dsimp [raw];omega,?_⟩
  intro z
  dsimp [parent,buyer,raw]
  calc
    r.parentBase+r.parentStride*z = (10+144*(r.parentBase/144))+(144*(r.parentStride/144))*z :=
      congrArg₂ (·+·) start (congrArg (·*z) stride)
    _ = _ := by ring

/-- All original requests at the same natural cofactor have both physical ports purchased
    through their own fixed clocks. Every lift, including the least one, is outside Residual4. -/
theorem every_original_request (a d : ℕ) (pd : 0 < d) :
    ∃ h r, r < 3^h ∧ ∀ ray∈paperRequests, ∃ l u, ∀ j,
      let b := parent ray (a+d*(r+3^h*j))
      IncomingAt 18 l b b ∧ IncomingAt 18 u b (9*b-1) ∧
      ¬ TriplingFullHorizonResidual.Residual4 b ∧
      ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P b → Q P b := by
  have pos : ∀ pair∈paperRequests.map raw, 0 < pair.2 := by
    intro pair mem
    obtain ⟨ray,rmem,rfl⟩ := List.mem_map.mp mem
    exact (coordinates rmem).1
  obtain ⟨h,r,hr,all⟩ := simultaneous _ pos a d pd
  refine ⟨h,r,hr,?_⟩
  intro ray mem
  obtain ⟨l,u,ports⟩ := all _ (List.mem_map.mpr ⟨ray,mem,rfl⟩)
  refine ⟨l,u,?_⟩
  intro j
  dsimp only
  rw [(coordinates mem).2]
  exact ports j

#print axioms every_original_request
end CollatzConjecture.OneFamilySparseCatalogueTernaryBuyers
