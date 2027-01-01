import Collatz.Community.Ledger.Row314Exact30Theta2946

namespace CollatzConjecture.Row314Exact30Theta2946Client

/-- Original comparison on every member of the marked progression selected at 2946. -/
theorem original_buyer (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (8473291182020691098806546 + 18864974482835913207447552 * j)) :
    ThreeLowPairRank.Q P (8473291182020691098806546 + 18864974482835913207447552 * j) := by
  have buyer_eq : Row314Exact30OriginalClient.buyer
      (1050356718 + 1162261467 * Row314Exact30Theta2946.parameter j) =
      8473291182020691098806546 + 18864974482835913207447552 * j := by
    unfold Row314Exact30OriginalClient.buyer Row314Exact30Theta2946.parameter
    omega
  rw [← buyer_eq] at prior ⊢
  exact Row314Exact30Theta2946.original j inv prior

#print axioms original_buyer
end CollatzConjecture.Row314Exact30Theta2946Client
