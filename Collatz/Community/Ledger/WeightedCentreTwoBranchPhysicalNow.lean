import Collatz.Community.Ledger.WeightedCentreNegativeCycleIterNow
import Collatz.Community.Ledger.WeightedCentreNegativeCycleElevenNow

namespace CollatzConjecture.WeightedCentreTwoBranchPhysicalNow
open WeightedCentrePhysicalPhaseRebaseNow
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

/-- At every physical residual -3 phase, there are two disjoint attainable
whole refinements: two short laps (four trits and six ticks), or one long
lap (seven trits and eleven ticks). Both retain the physical residual,
full contacts and odd counts, and their distinct exact cash factors. -/
theorem children {q J : ℕ} {f g : ℕ → ℕ} (P : Phase q J f g)
    (hD : ∀ v, P.y v = P.x v + 3) :
    ∃ r s : ℕ, r < 81 ∧ s < 2187 ∧
      (∀ v w : ℕ, r + 81*v ≠ s + 2187*w) ∧
      ∃ Q : Phase (q+4) (J+6) (fun v => f (r+81*v)) (fun v => g (r+81*v)),
      ∃ R : Phase (q+7) (J+11) (fun v => f (s+2187*v)) (fun v => g (s+2187*v)),
      (∀ v, Q.y v = Q.x v + 3) ∧ (∀ v, R.y v = R.x v + 3) ∧
      (∀ v, 81*(Q.x v+10) = 64*(P.x (r+81*v)+10)) ∧
      (∀ v, 2187*(R.x v+37) = 2048*(P.x (s+2187*v)+37)) := by
  obtain ⟨r,hr,Q,hQ,hx⟩ := WeightedCentreNegativeCycleIterNow.pump_iter P hD 2
  obtain ⟨s,hs,hres,R,hR,hy⟩ := WeightedCentreNegativeCycleElevenNow.pump P hD
  refine ⟨r,s,hr,hs,?_,Q,R,hQ,hR,hx,hy⟩
  intro v w e
  have h := hx v
  change 81*(Q.x v+10) = 64*(P.x (r+81*v)+10) at h
  rw [e] at h
  have hm := WeightedCentreNegativeCycleElevenNow.disjoint _ (hres w)
  have hd := Nat.mod_add_div (P.x (s+2187*w)+10) 81
  rw [hm] at hd
  omega

#print axioms children
end CollatzConjecture.WeightedCentreTwoBranchPhysicalNow
