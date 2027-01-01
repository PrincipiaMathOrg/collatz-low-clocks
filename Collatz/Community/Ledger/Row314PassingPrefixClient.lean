import Collatz.Community.Ledger.Row314PassingPrefix

namespace CollatzConjecture.Row314PassingPrefixClient

open Row314PassingPrefix Row314FullPendingRow Row314FiniteDyadicPrefix

/-- The passing row and its strongest certified complete prefix at its first passing time. -/
theorem row19 {H : ℕ} (pass : W 19 H < 1/256) :
    70 ≤ H ∧ ∀ n, 0 < n → n ≤ 53 → Hit H n :=
  ⟨seventy_of_pass_nineteen pass, fun _ hn hb => through_fiftythree hn hb pass⟩

/-- The next input genuinely takes more than 70 shortcuts. -/
theorem first_later_input : ¬ Hit 70 54 := by
  have bounded : ∀ k ∈ Finset.range 71, shortcutStep^[k] 54 ≠ 1 := by decide
  rintro ⟨k,hk,hit⟩
  exact (bounded k (Finset.mem_range.mpr (by omega))) hit

end CollatzConjecture.Row314PassingPrefixClient

#print axioms CollatzConjecture.Row314PassingPrefix.exists_hit_of_charge
#print axioms CollatzConjecture.Row314PassingPrefix.simpleEntry_le_weight
#print axioms CollatzConjecture.Row314PassingPrefix.seventy_of_pass_nineteen
#print axioms CollatzConjecture.Row314PassingPrefix.through_fiftythree
#print axioms CollatzConjecture.Row314PassingPrefixClient.row19
#print axioms CollatzConjecture.Row314PassingPrefixClient.first_later_input
