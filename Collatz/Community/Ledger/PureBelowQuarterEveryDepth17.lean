import Collatz.Community.Ledger.PureBelowQuarterDepth17Cover
import Collatz.Community.Ledger.PureBelowQuarterCatalogue16

namespace CollatzConjecture.PureBelowQuarterEveryDepth17
open TriplingNineStackedThree PureBelowQuarterCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def representative : Fin 18 → Entry := ![
  ⟨6642818146365390469,12157665459056928801,4902272475338332507636,14005630608833581978752,929773134043486599259,2656331146614175432704,66,5,65,4,true,1⟩,
  PureBelowQuarterCatalogue16.cell 15,
  PureBelowQuarterCatalogue16.cell 5,
  ⟨5737467991702735657,12157665459056928801,6376001636415103815412,14005630608833581978752,1209283052702396037211,2656331146614175432704,66,5,65,4,true,1⟩,
  PureBelowQuarterDepth17Cover.cell 3,
  PureBelowQuarterDepth17Cover.cell 4,
  PureBelowQuarterCatalogue16.cell 4,
  ⟨95727045317709754,1350851717672992089,1297656379254763360878580,25496472432792156348874752,276880120456574601990811,5440166188265831286177792,63,5,79,21,false,1⟩,
  ⟨137249206872901471,4052555153018976267,1822649647985581207284063649398772,10266235805831987764100233710010368,437509802225899727554460654225179,2464312766843677956509591031250944,60,5,103,48,true,1⟩,
  PureBelowQuarterDepth17Cover.cell 0,
  PureBelowQuarterCatalogue16.cell 10,
  PureBelowQuarterCatalogue16.cell 11,
  PureBelowQuarterCatalogue16.cell 8,
  PureBelowQuarterDepth17Cover.cell 1,
  PureBelowQuarterCatalogue16.cell 6,
  PureBelowQuarterCatalogue16.cell 9,
  PureBelowQuarterDepth17Cover.cell 2,
  PureBelowQuarterCatalogue16.cell 7]

theorem valid (i : Fin 18) : Valid (representative i) := by
  fin_cases i
  · decide +kernel
  · exact PureBelowQuarterCatalogue16.valid 15
  · exact PureBelowQuarterCatalogue16.valid 5
  · decide +kernel
  · exact PureBelowQuarterDepth17Cover.valid 3
  · exact PureBelowQuarterDepth17Cover.valid 4
  · exact PureBelowQuarterCatalogue16.valid 4
  · decide +kernel
  · decide +kernel
  · exact PureBelowQuarterDepth17Cover.valid 0
  · exact PureBelowQuarterCatalogue16.valid 10
  · exact PureBelowQuarterCatalogue16.valid 11
  · exact PureBelowQuarterCatalogue16.valid 8
  · exact PureBelowQuarterDepth17Cover.valid 1
  · exact PureBelowQuarterCatalogue16.valid 6
  · exact PureBelowQuarterCatalogue16.valid 9
  · exact PureBelowQuarterDepth17Cover.valid 2
  · exact PureBelowQuarterCatalogue16.valid 7

def phase (i : Fin 18) : ℕ := 14348907*(i.val%9)+1+i.val/9

theorem phases : ∀ i : Fin 18, (representative i).first%129140163=phase i ∧
    129140163 ∣ (representative i).period ∧ 0<(representative i).period := by
  decide +kernel

private theorem phase_exists (r : ℕ) (lt : r<129140163)
    (branch : r%14348907=1 ∨ r%14348907=2) : ∃ i : Fin 18, phase i=r := by
  have q : r/14348907<9 := by omega
  rcases branch with h | h
  · refine ⟨⟨r/14348907, by omega⟩, ?_⟩
    unfold phase
    change 14348907*((r/14348907)%9)+1+(r/14348907)/9=r
    omega
  · refine ⟨⟨9+r/14348907, by omega⟩, ?_⟩
    unfold phase
    change 14348907*((9+r/14348907)%9)+1+(9+r/14348907)/9=r
    omega

/-- Every depth-17 cell in either prefix contains an infinite paying progression. -/
theorem gradePhase (r : ℕ) (bound : r<3^17) (branch : r%3^15=1 ∨ r%3^15=2) :
    ∃ e : Entry, e.first%3^17=r ∧ 3^17∣e.period ∧ 0<e.period ∧ Valid e := by
  obtain ⟨i, hi⟩ := phase_exists r bound branch
  obtain ⟨residue, period, positive⟩ := phases i
  exact ⟨representative i, residue.trans hi, period, positive, valid i⟩

#print axioms gradePhase
end CollatzConjecture.PureBelowQuarterEveryDepth17
