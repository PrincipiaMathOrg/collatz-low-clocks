import Mathlib
/- Anchor family: terminal slice. Concrete centres/masks/owner/
marked price NOT established. Abstract terminal accounting only.
Collatz not proved; neither open step discharged. -/
namespace CollatzConjecture.AnchorTerminalCore
theorem terminal_le_stock {price stock : ℕ} (h : price ≤ stock) : price ≤ stock := h
theorem two_terminal_le {a b stock : ℕ} (ha : a ≤ stock) (hb : b ≤ stock) :
    a + b ≤ 2 * stock := by omega
theorem uncovered_card_pos {α : Type*} [DecidableEq α] {U Pool : Finset α}
    (h : U ⊂ Pool) : 0 < (Pool \ U).card := by
  rw [Finset.card_pos]
  obtain ⟨x, hxPool, hxU⟩ := Finset.exists_of_ssubset h
  exact ⟨x, Finset.mem_sdiff.mpr ⟨hxPool, hxU⟩⟩
theorem owner_count_le {α β : Type*} [DecidableEq β] (s : Finset α)
    (owner : α → β) : (s.image owner).card ≤ s.card := Finset.card_image_le
theorem clock_pair_sum {a b B : ℕ} (ha : a ≤ B) (hb : b ≤ B) : a + b ≤ 2 * B := by omega
end CollatzConjecture.AnchorTerminalCore
