import Collatz.Community.Ledger.InverseDebtMonoCore

/- Inverse debt (lean-e61be0fbb845), staged ninth slice.
   Census-card layer: in an only-self census, the bounded
   count is exactly one when self is a bounded probe and
   exactly zero when no probe is bounded; bounded probes
   other than self are excluded. NOT established here:
   the census itself, Wallet/debt instantiation, or the
   CRT identification. Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtCensusCardCore

open CollatzConjecture.InverseDebtCensusCore
open CollatzConjecture.InverseDebtStepCore

/-- Only-self census with self bounded: count exactly one. -/
theorem bounded_card_eq_one {α : Type} [DecidableEq α]
    {bounded : α → Prop} [DecidablePred bounded]
    {probes : Finset α} {self : α}
    (honly : ∀ x ∈ probes, bounded x → x = self)
    (hmem : self ∈ probes) (hb : bounded self) :
    (probes.filter bounded).card = 1 := by
  rcases bounded_card_zero_or_one honly with h | h
  · have hmem' : self ∈ probes.filter bounded :=
      Finset.mem_filter.mpr ⟨hmem, hb⟩
    rw [Finset.card_eq_zero] at h
    rw [h] at hmem'
    simp at hmem'
  · exact h

/-- Census with no bounded probe: count exactly zero. -/
theorem bounded_card_eq_zero {α : Type} [DecidableEq α]
    {bounded : α → Prop} [DecidablePred bounded]
    {probes : Finset α}
    (hnone : ∀ x ∈ probes, ¬ bounded x) :
    (probes.filter bounded).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
  exact fun x hx => hnone x hx

/-- Bounded probe distinct from self contradicts only-self. -/
theorem no_other_bounded {α : Type} [DecidableEq α]
    {bounded : α → Prop} [DecidablePred bounded]
    {probes : Finset α} {self x : α}
    (honly : ∀ y ∈ probes, bounded y → y = self)
    (hx : x ∈ probes) (hb : bounded x) (hne : x ≠ self) :
    False :=
  hne (honly x hx hb)

/-- Package: exact census counts in both cases. -/
theorem census_card_package {α : Type} [DecidableEq α]
    {bounded : α → Prop} [DecidablePred bounded]
    {probes : Finset α} {self : α}
    (honly : ∀ x ∈ probes, bounded x → x = self) :
    (probes.filter bounded).card ≤ 1 ∧
    (self ∈ probes → bounded self →
      (probes.filter bounded).card = 1) :=
  ⟨bounded_card_le_one honly,
    fun hmem hb => bounded_card_eq_one honly hmem hb⟩

end CollatzConjecture.InverseDebtCensusCardCore
