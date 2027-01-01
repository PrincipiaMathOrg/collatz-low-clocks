import Collatz.Community.Ledger.InverseDebtExtensionCore

/- Inverse-debt rectangle (lean-e61be0fbb845), staged third slice.
   Clock-gap and census-scaling layer over the landed extension
   clocks: the raw clock always exceeds the native clock by 26,
   extension clocks exceed the base clocks by exactly the K
   increment, and a census with only-self bounded at any extension
   leaves every non-self probe unbounded with card one less than
   the census. NOT established here: the 1832-probe census itself,
   WalletInverseDebt / WalletActualDebt instantiation, the CRT
   chart identification, or the K-extension checkers.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtClockCore

open CollatzConjecture.InverseDebtExtensionCore
open CollatzConjecture.InverseDebtRectangleCore

/-- The raw clock exceeds the native clock by exactly 26. -/
theorem rclock_gap (K : ℕ) : Rclock K = Hclock K + 26 := rfl

/-- Extension clocks exceed the base K = 161 clocks by the
    K increment. -/
theorem extension_gap {K : ℕ} (hK : 161 ≤ K) :
    Hclock K = Hclock 161 + (K - 161) ∧
    Rclock K = Rclock 161 + (K - 161) := by
  constructor <;> simp only [Hclock, Rclock] <;> omega

/-- The four extension K values are strictly increasing. -/
theorem extension_K_order : 161 < 186 ∧ 186 < 366 ∧ 366 < 651 ∧
    651 < 1005 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Census scaling: a census of any size containing self, with
    only self bounded, leaves card − 1 non-self probes, none
    bounded. -/
theorem census_scaling {α : Type} [DecidableEq α] {bounded : α → Prop}
    (probes : Finset α) (self : α) (hself : self ∈ probes)
    (honly : ∀ x, bounded x → x = self) :
    (probes.erase self).card + 1 = probes.card ∧
    ∀ x ∈ probes.erase self, ¬ bounded x := by
  constructor
  · rw [Finset.card_erase_of_mem hself]
    have hpos : 0 < probes.card := Finset.card_pos.mpr ⟨self, hself⟩
    omega
  · intro x hx
    simp only [Finset.mem_erase] at hx
    exact not_bounded_of_only_self honly hx.1

/-- Base parameters: z = 112, J = 199, K = 161 give H = 464,
    R = 490, and 1832 probes leave 1831 non-self. -/
theorem base_parameters :
    Hclock 161 = 464 ∧ Rclock 161 = 490 ∧ 1832 - 1 = 1831 ∧
    112 + 199 + 161 = 472 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

end CollatzConjecture.InverseDebtClockCore
