import Collatz.Community.Ledger.Row314RegisteredCarryCharts

namespace CollatzConjecture.Row314Raw53VolunteerBuyers
open Row314RegisteredCarryCharts

private def foot_b729_398_0 : FootEntry :=
  ⟨⟨5194162,3359232⟩, Row314FootRank.b729_398[0]'(by decide +kernel),
    ⟨Row314FootRank.b729_398, .b729_398, .of729_398, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_547_31 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_547[31]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_547, .breplace729_547, List.getElem_mem (by decide +kernel)⟩⟩

private def donor13093 : Chart := ⟨foot_b729_398_0,unit_replace729_547_31,(31955494224936339,144115188075855872),(5687391428217429,25649407252758528),13093,59049,86,true⟩
private theorem registered13093 : check donor13093 = true := by decide +kernel

theorem original13093 (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (13093+59049*k))) :
    ThreeLowPairRank.Q P (buyer (13093+59049*k)) :=
  original donor13093 registered13093 k inv prior

#print axioms original13093

private def foot_b729_314_0 : FootEntry :=
  ⟨⟨4807090,3359232⟩, Row314FootRank.b729_314[0]'(by decide +kernel),
    ⟨Row314FootRank.b729_314, .b729_314, .of729_314, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_333_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_333[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_333, .breplace729_333, List.getElem_mem (by decide +kernel)⟩⟩

private def donor37826 : Chart := ⟨foot_b729_314_0,unit_replace729_333_0,(738551497931332859,1152921504606846976),(2434190728045163,3799912185593856),37826,59049,83,false⟩
private theorem registered37826 : check donor37826 = true := by decide +kernel

theorem original37826 (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (37826+59049*k))) :
    ThreeLowPairRank.Q P (buyer (37826+59049*k)) :=
  original donor37826 registered37826 k inv prior

#print axioms original37826

end CollatzConjecture.Row314Raw53VolunteerBuyers
