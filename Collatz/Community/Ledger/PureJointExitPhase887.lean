import Collatz.Community.Ledger.PureBelowQuarterCatalogue

namespace CollatzConjecture.PureJointExitPhase887
open TriplingNineStackedThree PureBelowQuarterCatalogue
open private physical from Collatz.Community.Ledger.PureBelowQuarterCatalogue
open private affine_mod from Collatz.Community.Ledger.PureBelowQuarterOuterTrits

def entry : Entry :=
  ⟨412407504345309234, 499751156776108032,
    16324473848022016341311476, 18864974482835913207447552,
    18388875478858654225051, 21250649172913403461632, 38, 5, 37, 4, true, 1⟩

def grade (v : ℕ) : ℕ := entry.first + entry.period * v
def buyer (v : ℕ) : ℕ := 2^(812+66*grade v)-12

theorem valid : Valid entry := by decide +kernel

theorem phase (v : ℕ) : grade v % 65536 = 8242 := by
  change (entry.first + entry.period*v) % 65536 = 8242
  exact (affine_mod entry.first entry.period v 65536 (by decide +kernel)).trans
    (by decide +kernel)

theorem witness (v : ℕ) :
    ∃ C, 0<C ∧ 887*C<buyer v ∧ C%1024=667 := by
  obtain ⟨q, eq⟩ := physical (r := entry)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) v
  change buyer v=parent entry q at eq
  refine ⟨donor entry q, ?_, ?_, ?_⟩
  · simp [donor,entry]
  · rw [eq]
    simp only [donor,parent,entry]
    omega
  · change (entry.c + entry.dc*q)%1024=667
    exact (affine_mod entry.c entry.dc q 1024 (by decide +kernel)).trans
      (by decide +kernel)

theorem purchases (v : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P (buyer v) →
      (P (buyer v) ↔ P (9*buyer v-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (buyer v) →
      (P (buyer v) ↔ P (9*buyer v-1))) :=
  purchase valid inv v (buyer v) rfl

#print axioms valid
#print axioms phase
#print axioms witness
#print axioms purchases
end CollatzConjecture.PureJointExitPhase887
