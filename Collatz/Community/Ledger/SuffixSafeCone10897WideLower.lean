import Collatz.Community.Ledger.SuffixSafeConeAbsentVerified
import Collatz.Community.Ledger.SuffixSafeConeSharedChecked
import Collatz.Community.Ledger.SuffixSafeConeSharedRoots
import Collatz.Community.Ledger.SuffixSafeConeLargeChecked
import Collatz.Community.Ledger.SuffixSafeConeLargeRoots

/-! Lower bound at the larger price cap from the two relevant charts. The shared
goal chart includes both possible source labels and is reused at the smaller cap. -/

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeSeparation ConeTable ConeAbsentPrices

theorem sharedFacts : (∀ v, shared v ≤ shared (shortcutStep v)+1) ∧ GateClosed shared 4284896546 ∧ (∀ v, 0<shared v → ¬Covers (fun v => max (small v) (large v)) 0 v) := by
  apply ConeCertifiedEntry.facts (eligible:=eligible) (heavy:=sharedHeavy) (fun _ s => ConeAbsentPrices.original s)
  · intro v; exact max_le (Nat.le_of_lt (lookup_bound ..)) (Nat.le_of_lt (lookup_bound ..))
  · exact sharedRoots
  · apply all_entries (test:=ConeCertifiedEntry.entry eligible shared (fun v => max (small v) (large v)) 4284896546 sharedHeavy) (by decide)
    exact sharedChecked

private theorem largeFacts : (∀ v, large v ≤ large (shortcutStep v)+1) ∧ GateClosed large 4284896546 ∧ (∀ v, 0<large v → ¬Covers shared 0 v) := by
  apply ConeCertifiedEntry.facts (eligible:=eligible) (heavy:=largeHeavy) (fun _ s => ConeAbsentPrices.original s)
  · exact fun _ => Nat.le_of_lt (lookup_bound ..)
  · exact largeRoots
  · apply all_entries (test:=ConeCertifiedEntry.entry eligible large shared 4284896546 largeHeavy) (by decide)
    exact largeChecked

/-- Doubling the cutoff admits no literal walk shorter than 97 columns. -/
theorem larger_cap (p : Walk 21794 1) (cheap : p.allBelow 4284896546) : 97 ≤ p.length := by
  exact lower_of_atlases (a:=47) (b:=49) largeFacts.1 sharedFacts.1 largeFacts.2.1 sharedFacts.2.1
    (by rw [large_root]; decide) (by rw [shared_root]; decide) largeFacts.2.2
    (fun _ pos => no_cover_of_le (fun _ => le_max_right ..) (sharedFacts.2.2 _ pos)) p cheap

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
