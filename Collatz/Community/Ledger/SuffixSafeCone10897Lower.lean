import Collatz.Community.Ledger.SuffixSafeCone10897WideLower
import Collatz.Community.Ledger.SuffixSafeConeSmallChecked
import Collatz.Community.Ledger.SuffixSafeConeSmallRoots

/-! The three conclusions quantify over all literal walks under their strict price caps.
The certificates do not require a prior upper bound on intermediate vertices.
Uniform control of the doubling defect and either global Collatz conclusion remain open. -/

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeSeparation ConeTable ConeAbsentPrices

private theorem smallFacts : (∀ v, small v ≤ small (shortcutStep v)+1) ∧ GateClosed small 2142448273 ∧ (∀ v, 0<small v → ¬Covers shared 0 v) := by
  apply ConeCertifiedEntry.facts (eligible:=eligible) (heavy:=smallHeavy) (fun _ s => ConeAbsentPrices.original s)
  · exact fun _ => Nat.le_of_lt (lookup_bound ..)
  · exact smallRoots
  · apply all_entries (test:=ConeCertifiedEntry.entry eligible small shared 2142448273 smallHeavy) (by decide)
    exact smallChecked

private theorem shared_small : GateClosed shared 2142448273 := by
  intro B positive sparse cheap k
  exact sharedFacts.2.1 B positive sparse (by omega) k

/-- At the smaller cap, every literal wallet walk from the double needs at least 101 columns. -/
theorem restricted (p : Walk 21794 1) (cheap : p.allBelow 2142448273) : 101 ≤ p.length := by
  exact lower_of_atlases (a:=51) (b:=49) smallFacts.1 sharedFacts.1 smallFacts.2.1 shared_small
    (by rw [small_root]; decide) (by rw [shared_root]; decide) smallFacts.2.2
    (fun _ pos => no_cover_of_le (fun _ => le_max_left ..) (sharedFacts.2.2 _ pos)) p cheap

/-- The original source has no walk of fewer than 100 columns below its strict cutoff. -/
theorem original_source (p : Walk 10897 1) (cheap : p.allBelow 2142448273) : 100 ≤ p.length :=
  smaller_of_restricted restricted p cheap

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
