import Collatz.Community.Ledger.TriplingOneFamilySourceExcision
import Collatz.Community.Ledger.TriplingBinarySurvivalRays

namespace CollatzConjecture.TriplingOneFamily20890
open TriplingOneFamilySourceExcision TriplingBinarySurvivalRays TriplingTowerForkRoute TriplingAffineRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

def CutSource (n : ℕ) : Prop :=
  (∃ j, n=83559+48922361856*j) ∨ (∃ j, n=41278313319+41278242816*j)

private theorem small_word {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (w : String) (x y : Form) (ok : follow (fun _ => false) x (digits w) = some y)
    (k : ℕ) (pos : 0<value y k) (sm : value y k<value x k) : Smaller P (value x k) :=
  ⟨_,pos,sm,walk_label hp (afford := fun _ => false) (k := k) (by intros; contradiction) (digits w) x y ok⟩

theorem cut_descent {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n : ℕ} (src : CutSource n) : Smaller P n := by
  rcases src with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact small_word hp "OOOHOOOOHHOOOOOHOHHHOOHOHH" (83559,48922361856) (53600,31381059609)
      (by decide +kernel) j (by change 0<53600+31381059609*j; omega)
      (by change 53600+31381059609*j<83559+48922361856*j; omega)
  · exact small_word hp "OOOHOOOOOOHOHHHOOHOHH" (41278313319,41278242816) (31381113209,31381059609)
      (by decide +kernel) j (by change 0<31381113209+31381059609*j; omega)
      (by change 31381113209+31381059609*j<41278313319+41278242816*j; omega)

theorem requesting_source_survives : Survives 83559 := by
  have checks : ∀ j : Fin 18, 83559 ≤ shortcutStep^[j.val] 83559 := by decide +kernel
  intro i hi
  exact checks ⟨i,by change i≤17 at hi; omega⟩

/-- The incidence premise is discharged for the original table by the all-record CRT sieve. -/
theorem strict_excision {useAt : ℕ → ℕ → Prop} (at_base : useAt 83559 20890)
    (incidence : ∀ j n, 1<n → useAt n (20890+12230590464*j) → CutSource n) :
    Needed useAt (fun n => ¬Survives n) 20890 ∧
    ∀ j, ¬Needed useAt (fun n => ¬Survives n ∨ CutSource n) (20890+12230590464*j) := by
  constructor
  · exact ⟨83559,by decide,at_base,fun h => h requesting_source_survives⟩
  · intro j
    exact excluded_of_all_sources (fun n hn h => Or.inr (incidence j n hn h))

#print axioms cut_descent
#print axioms requesting_source_survives
#print axioms strict_excision
end CollatzConjecture.TriplingOneFamily20890
