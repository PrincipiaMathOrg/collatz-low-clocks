import Collatz.Community.Ledger.OriginalSparseSourceWallet

/-! Use the original source rule to pay both arms within the quadratic
height cap and retain the exact original-rank comparison on the remainder. -/
namespace CollatzConjecture.OriginalSparseAdaptiveBand

open Function
open TriplingForwardBandResidual (ResidualBand bandPair forwardBand forwardBand_iff visitsWallet)
open OriginalSparseFirstFailure (Sparse upper)
open OriginalSparseSourceWallet
open TriplingOneFamilySparseRequests

/-- A forward visit to the adaptive wallet within the old quadratic cap. -/
def Pays (B x : ℕ) : Prop :=
  ∃ j, (∀ i ≤ j, shortcutStep^[i] x ≤ B^2) ∧
    0 < shortcutStep^[j] x ∧ SourceWallet B (shortcutStep^[j] x)

def Remaining (B : ℕ) : Prop :=
  ResidualBand B ∧ ¬ (Pays B B ∧ Pays B (upper B))

theorem paid_step : OneFamilyResidual.StepOn (fun B => Pays B B ∧ Pays B (upper B)) := by
  apply stepOn_of_sourceWallet_visits
  rintro B _ _ ⟨⟨i, _, ip, iw⟩, j, _, jp, jw⟩
  exact ⟨⟨i, ip, iw⟩, j, jp, jw⟩

theorem noDivergentOrbit_iff_remaining :
    NoDivergentOrbit ↔ ∀ B, 0 < B → Sparse B → Remaining B → Q HasBoundedOrbit B := by
  refine (OriginalSparsePaidUpper.noDivergentOrbit_iff_band_except paid_step).trans ?_
  constructor
  · intro all B pos sparse h
    exact all B pos sparse h.1 h.2
  · intro all B pos sparse band no
    exact all B pos sparse ⟨band, no⟩

theorem collatz_iff_remaining :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn Remaining :=
  OriginalSparsePaidUpper.collatz_iff_band_except paid_step

/-- A pre-cap adaptive receipt can change an arm's verdict only if the
receipt's own orbit fails to reach the old wallet within that cap. -/
theorem old_of_paid_of_tail {B x : ℕ} (h : Pays B x)
    (safe : ∀ y, 0 < y → SourceWallet B y →
      ∃ k, visitsWallet B (B^2) shortcutStep y k) :
    forwardBand B (B^2) x = true := by
  obtain ⟨j, boundedPrefix, pos, paid⟩ := h
  obtain ⟨k, tail, fee⟩ := safe _ pos paid
  refine (forwardBand_iff ..).mpr ⟨k+j, ?_, ?_⟩
  · intro i hi
    by_cases early : i ≤ j
    · exact boundedPrefix i early
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : j ≤ i)
      rw [Nat.add_comm j d, iterate_add_apply]
      exact tail d (by omega)
  · rwa [iterate_add_apply]

#print axioms noDivergentOrbit_iff_remaining
#print axioms collatz_iff_remaining
#print axioms old_of_paid_of_tail

end CollatzConjecture.OriginalSparseAdaptiveBand
