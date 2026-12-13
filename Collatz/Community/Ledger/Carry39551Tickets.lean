import Collatz.Community.Ledger.Row314CarrySixCatalog
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneBooks
import Collatz.Community.Ledger.Carry39551Chart
namespace CollatzConjecture.Carry39551Tickets
open Carry39551Chart
open Row314FootRank (Foot b6561_4974)
open Row314CarrySix (Edge)
open Row314TwoFamilyIndependentOne (SixDonor)
open ThreeHeightSixGateCertificates (value)
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def B (v : ℕ) := 350061614002+7925422620672*v
theorem witnesses (v : ℕ) : Foot (C v) ∧ SixDonor (B v) ∧ Edge (B v) (C v) := by
  let g:=b6561_4974[14]'(by decide +kernel)
  have gm : g∈b6561_4974 := List.getElem_mem _
  have gf : g.form=⟨51665909554,29386561536⟩ := by decide +kernel
  let t:=Row314IndependentOwnOne.replace729_580[0]'(by decide +kernel)
  have tm : t∈Row314IndependentOwnOne.replace729_580 := List.getElem_mem _
  have tf : t.gate.form=⟨2169263026,1207959552⟩ := by decide +kernel
  refine ⟨⟨_,.of6561_4974,g,gm,?_⟩,
    ⟨by unfold B;omega,_,.breplace729_580,t,tm,288+6561*v,?_⟩,
    ⟨⟨53154226,30233088⟩,_,.b6561_4974,g,gm,11577+262144*v,?_,?_⟩⟩
  · rw [gf];unfold C;dsimp only;omega
  · rw [tf];unfold B value;ring
  · unfold B value;ring
  rw [gf];unfold C value;ring

#print axioms witnesses
end CollatzConjecture.Carry39551Tickets
