import Collatz.Community.Ledger.LowRowAffineCover

namespace CollatzConjecture.Row224HeightSixFullCover

open LowRowAffineCover (Leaf Buy)
open ThreeHeightSixGateCertificates (value)

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

private def section0 : Leaf := ⟨0, 3, 9, [
  ⟨⟨61953364, 301989888⟩, 25, false⟩,
  ⟨⟨30976660, 150994944⟩, 24, false⟩,
  ⟨⟨285481206676, 1391569403904⟩, 34, false⟩,
  ⟨⟨123906772, 603979776⟩, 26, true⟩,
  ⟨⟨856447984468, 4174708211712⟩, 34, false⟩,
  ⟨⟨1141930642996, 5566277615616⟩, 36, true⟩
]⟩

private theorem section0_ok : section0.Valid 2836 4608 (2^29) [(512,276),(1024,532)] := by
  decide +kernel

private def section1 : Leaf := ⟨1, 3, 9, [
  ⟨⟨10407466324, 19327352832⟩, 31, false⟩,
  ⟨⟨2927099890, 5435817984⟩, 26, false⟩,
  ⟨⟨1097662420, 2038431744⟩, 23, false⟩,
  ⟨⟨10407465460, 19327352832⟩, 31, false⟩,
  ⟨⟨40654036, 75497472⟩, 23, false⟩,
  ⟨⟨20326834, 37748736⟩, 22, false⟩,
  ⟨⟨4287700, 7962624⟩, 15, true⟩
]⟩

private theorem section1_ok : section1.Valid 2836 4608 (2^29) [(512,276),(1024,532)] := by
  decide +kernel

private def section2 : Leaf := ⟨2, 3, 9, [
  ⟨⟨4113748, 4718592⟩, 19, false⟩,
  ⟨⟨303298702804, 347892350976⟩, 32, false⟩,
  ⟨⟨9478083988, 10871635968⟩, 27, false⟩,
  ⟨⟨592380244, 679477248⟩, 23, true⟩
]⟩

private theorem section2_ok : section2.Valid 2836 4608 (2^29) [(512,276),(1024,532)] := by
  decide +kernel

/-- The three ternary sections cover every row-224 height-six caller. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (buy : Buy (2^29) [(512,276),(1024,532)] P (2836+4608*t)) :
    P (2836+4608*t) ↔ P (9*(2836+4608*t)-1) := by
  have use (l : Leaf) (ok : l.Valid 2836 4608 (2^29) [(512,276),(1024,532)])
      (period : l.period = 3) (phase : t % 3 = l.seed) :
      P (2836+4608*t) ↔ P (9*(2836+4608*t)-1) := by
    have source_eq : value (l.source 2836 4608) (t/3) = 2836+4608*t := by
      change 2836+4608*l.seed+(4608*l.period)*(t/3) = 2836+4608*t
      rw [period]
      omega
    have h := Leaf.pay inv ok (t/3)
    rw [source_eq] at h
    exact h buy
  rcases (show t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 by omega) with h | h | h
  · exact use section0 section0_ok rfl h
  · exact use section1 section1_ok rfl h
  · exact use section2 section2_ok rfl h

#print axioms pay
end CollatzConjecture.Row224HeightSixFullCover
