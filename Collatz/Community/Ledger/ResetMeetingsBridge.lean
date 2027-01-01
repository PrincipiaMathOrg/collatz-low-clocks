import Mathlib.Tactic

/-!
# Reset meetings + tariff/rank bridge (abstract form)

Part `lean-c62fa33f56b3`.  Affine meeting and membership/rank
hypotheses explicit.
-/

namespace CollatzConjecture.ResetMeetingsBridge

/-- Affine forms meet when they share a value. -/
def AffineMeet (a b c d : ℕ) : Prop := ∃ t, a + b * t = c + d * t

theorem affineMeet_refl (a b : ℕ) : AffineMeet a b a b :=
  ⟨0, by ring⟩

theorem affineMeet_symm {a b c d : ℕ} (h : AffineMeet a b c d) :
    AffineMeet c d a b := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ht.symm⟩

/-- Tariff/rank bridge: tariff drop plus membership gives rank
drop (explicit bridge hypothesis). -/
theorem rank_drop_of_tariff {tariff rank : ℕ → ℕ} {c B : ℕ}
    {Member : ℕ → Prop}
    (hmem : Member c) (htariff : tariff c < tariff B)
    (hbridge : ∀ x y, Member x → tariff x < tariff y →
      rank x < rank y) :
    rank c < rank B :=
  hbridge c B hmem htariff

/-- Reset payment: meeting + rank drop + transport gives
payment predicate (explicit). -/
theorem reset_payment {Payment Transport : Prop}
    {tariff rank : ℕ → ℕ} {c B a b d e : ℕ}
    {Member : ℕ → Prop}
    (hmeet : AffineMeet a b d e)
    (hmem : Member c) (htariff : tariff c < tariff B)
    (hbridge : ∀ x y, Member x → tariff x < tariff y →
      rank x < rank y)
    (htrans : Transport)
    (hpay : AffineMeet a b d e → rank c < rank B → Transport →
      Payment) :
    Payment :=
  hpay hmeet (rank_drop_of_tariff hmem htariff hbridge) htrans

#print axioms reset_payment

end CollatzConjecture.ResetMeetingsBridge
