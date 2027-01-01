import Collatz.Community.Ledger.Row314CofactorCharge
import Collatz.Community.Ledger.Row314LongFloorKBuyers

namespace CollatzConjecture.Row314LongFloorKCoefficient
open Row314CofactorCharge (reading decode)
open Row314LongFloorK (cells start)

abbrev base : ℕ := 441988712243111602450
abbrev degree (v : ℕ) := base + Row314CofactorCharge.stride 36 21 * v

def Selected (v : ℕ) : Prop :=
  ∃ c ∈ cells, reading base 36 21 c 0 15 (degree v)

theorem support (v : ℕ) : Selected v ↔ ∃ c ∈ cells, ∃ k, v = c+14348907*k := by
  constructor
  · rintro ⟨c,mem,hit⟩
    obtain ⟨k,e⟩ := (decode base 36 21 v c 0 15).mp hit
    exact ⟨c,mem,k,e⟩
  · rintro ⟨c,mem,k,e⟩
    exact ⟨c,mem,(decode base 36 21 v c 0 15).mpr ⟨k,e⟩⟩

private theorem physical (c k : ℕ) :
    degree (c+14348907*k) =
    Row314RegisteredCarryCharts.buyer (start c+Row314LongFloorK.stride*k) := by
  dsimp only [degree,base,Row314CofactorCharge.stride,Row314RegisteredCarryCharts.buyer,
    start,Row314LongFloorK.stride]
  ring

theorem original {P : ℕ → Prop} (v : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (sel : Selected v)
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (degree v)) :
    ThreeLowPairRank.Q P (degree v) := by
  obtain ⟨c,mem,k,rfl⟩ := (support v).mp sel
  rw [physical] at below ⊢
  exact Row314LongFloorK.selected_original mem k inv below

#print axioms support
#print axioms original
end CollatzConjecture.Row314LongFloorKCoefficient
