import Collatz.Community.Ledger.RayFortyExitNegativeCycle
import Collatz.Community.Ledger.RayExitNegativeLift

/-! # The h = 2 bounded-contact obstruction on the physical ray-40 chart

`RayExitNegativeLift.Phase N v` (@kelvinleung) is the exact `k = 1`, `H = 3`, `e = 2`, `h = 2` phase of the
physical ray parameter `1 + 8v`, with exit `27·x v + 1 = 2048·t`, `t + 1 = 2^N z`, `z` odd, `z ≥ 1225`;
`RayExitNegativeLift.lift` gives a cofinal progression of such `v` for every `N ≥ 8`. On every such `v` the
normalized exit pair `(t, 27t+2)` has no bounded forward contact
(`RayFortyExitNegativeCycle.no_bounded_forward_contact`): for clocks `m, n ≤ N`, the outputs neither coincide nor
form `(d, 9d-1)` in either order (`physical`, `cofinal`). A finite-horizon limitation only; the same `v` are paid
by other means in `RayExitNegativePayment`. -/

namespace CollatzConjecture.RayFortyExitNegativeCycleLift
open Function

/-- Bounded forward contacts fail at the exit of every physical `Phase N` parameter. -/
theorem physical {N v : ℕ} (ph : RayExitNegativeLift.Phase N v) :
    ∃ t : ℕ, 27*RayExitNegativeLift.x v+1=2048*t ∧ ∀ m n : ℕ, m≤N → n≤N →
      shortcutStep^[m] t ≠ shortcutStep^[n] (27*t+2) ∧
      ¬(0 < shortcutStep^[m] t ∧ shortcutStep^[n] (27*t+2)=9*shortcutStep^[m] t-1) ∧
      ¬(0 < shortcutStep^[n] (27*t+2) ∧ shortcutStep^[m] t=9*shortcutStep^[n] (27*t+2)-1) := by
  obtain ⟨t,z,w,big,odd,ht,e,_⟩ := ph
  refine ⟨t,e,fun m n hm hn => ?_⟩
  have h := RayFortyExitNegativeCycle.no_bounded_forward_contact (N:=N) hm hn big
  have tz : 2^N*z-1=t := by omega
  dsimp only at h
  rw [tz] at h
  exact h

/-- A cofinal progression of physical parameters at every horizon `N ≥ 8`. -/
theorem cofinal (N A : ℕ) (hN : 8≤N) :
    ∃ a, A≤a ∧ ∀ i : ℕ, ∃ t : ℕ, 27*RayExitNegativeLift.x (a+2^(N+12)*i)+1=2048*t ∧
      ∀ m n : ℕ, m≤N → n≤N →
        shortcutStep^[m] t ≠ shortcutStep^[n] (27*t+2) ∧
        ¬(0 < shortcutStep^[m] t ∧ shortcutStep^[n] (27*t+2)=9*shortcutStep^[m] t-1) ∧
        ¬(0 < shortcutStep^[n] (27*t+2) ∧ shortcutStep^[m] t=9*shortcutStep^[n] (27*t+2)-1) := by
  obtain ⟨a,ha,phase⟩ := RayExitNegativeLift.lift N A hN
  exact ⟨a,ha,fun i => physical (phase i)⟩

#print axioms physical
#print axioms cofinal
end CollatzConjecture.RayFortyExitNegativeCycleLift
