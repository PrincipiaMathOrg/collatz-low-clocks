import Collatz.Community.Ledger.PureBelowQuarterCatalogue

namespace CollatzConjecture.PureBelowQuarterDepth17Cover
open Function TriplingNineStackedThree PureBelowQuarterCatalogue

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def cell : Fin 5 → Entry := ![
  ⟨3408090897308534570,12157665459056928801,754682038149914687476,14005630608833581978752,143134247911943190619,2656331146614175432704,66,5,65,4,false,1⟩,
  ⟨7102940954125030949,12157665459056928801,83736790579616420441620468,229468251895129407139872768,15881658680463244263143515,43521329506126650289422336,66,5,82,21,true,1⟩,
  ⟨2162635010944340474,12157665459056928801,12701046484491105228148,14005630608833581978752,1204450778177348548699,1328165573307087716352,65,5,65,5,true,1⟩,
  ⟨771740738058529837,12157665459056928801,28502806760576061491695356353708020,30798707417495963292300701130031104,2702944818360763828934322021562459,2920666982925840541048404185186304,65,5,108,48,false,1⟩,
  ⟨2759930982740697130,12157665459056928801,46648144326246727633862644,229468251895129407139872768,4423682237749744475289691,21760664753063325144711168,65,5,81,21,false,1⟩]

theorem valid : ∀ i : Fin 5, Valid (cell i) := by decide +kernel

def Covered (t : ℕ) : Prop := ∃ i : Fin 5, t % (cell i).period = (cell i).first

theorem bothRanks {t : ℕ} {P : ℕ → Prop} (h : Covered t)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    let B := 2^(812+66*t)-12
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  obtain ⟨i,hi⟩ := h
  have ht : (cell i).first + (cell i).period * (t / (cell i).period) = t := by
    rw [← hi, Nat.mod_add_div]
  refine purchase (valid i) inv (t / (cell i).period) (2^(812+66*t)-12) ?_
  rw [ht]

#print axioms valid
#print axioms bothRanks
end CollatzConjecture.PureBelowQuarterDepth17Cover
