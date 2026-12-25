import Collatz.Community.Ledger.K16aOwnerMergeShard1
import Collatz.Community.Ledger.K16aOwnerMergeShard2
import Collatz.Community.Ledger.K16aOwnerMergeShard3
import Collatz.Community.Ledger.K16aOwnerMergeShard4
import Collatz.Community.Ledger.K16aOwnerMergeShard5
import Collatz.Community.Ledger.K16aOwnerMergeShard6
import Collatz.Community.Ledger.K16aOwnerMergeShard7

/-! # k16a owner-Merge certificate: 34424 buyer-open depth-25 classes (part lean-5b96dbc7f9b7)

Claim of n-2db125debe / n-7948fa5a9d: "Guard all s, Six/special never, owner-Merge removes
34424 of the 26003797 buyer-open classes at depth 25". Proved here: a list of exactly 34424
distinct residues `r < 2^25` such that, for every `s ≡ r mod 2^25`, the buyer class is open
for the affine Merge test at clock 59, and the owner `h(s) = 305561767 + 4076863488 s` of the
k16a line is Merged (hence `Paid` at every weight, hence not `Residual`); Guard, not Six and
not special hold for every `s`. That the list is all such residues among the 2^25 classes
(and the total 26003797) is an exhaustive computation (n-2e6f27310d), not part of this file. -/

namespace CollatzConjecture.K16aOwnerMerge

open Row314CommonRank (Guard Paid)

set_option maxRecDepth 200000

def residues : List ℕ :=
  Shard1.shard ++ Shard2.shard ++ Shard3.shard ++ Shard4.shard ++ Shard5.shard ++
    Shard6.shard ++ Shard7.shard

theorem residues_good : residues.all good = true := by
  rw [residues, List.all_append, List.all_append, List.all_append, List.all_append,
    List.all_append, List.all_append, Shard1.shard_ok, Shard2.shard_ok, Shard3.shard_ok,
    Shard4.shard_ok, Shard5.shard_ok, Shard6.shard_ok, Shard7.shard_ok]
  rfl

theorem residues_length : residues.length = 34424 := by decide +kernel

theorem residues_incr : incr residues = true := by decide +kernel

/-- The certificate. -/
theorem certificate :
    residues.length = 34424 ∧ residues.Nodup ∧
    (∀ r ∈ residues, r < 2^25 ∧ buyerOpen r = true) ∧
    (∀ s, s % 2^25 ∈ residues →
      (∀ W, Paid W (ownerH s)) ∧ Guard (ownerH s) ∧ ¬ Row314CompSixCuts.Six (ownerH s) ∧
        ownerH s % 32768 ≠ 20871) ∧
    (∀ s, Guard (ownerH s) ∧ ¬ Row314CompSixCuts.Six (ownerH s) ∧ ownerH s % 32768 ≠ 20871) :=
  ⟨residues_length, nodup_of_incr residues_incr,
    fun r hr => let g := List.all_eq_true.mp residues_good r hr; ⟨lt_of_good g, buyerOpen_of_good g⟩,
    fun _ hs => owner_of_mem residues_good hs,
    fun s => ⟨guard s, not_six s, not_special s⟩⟩

/-- Spot check of the erratum on n-63130fc1c1 / n-d4e26e6154: at the owner nodes `h(0)` and
`h(1)` the selector `Row314CompFiveLocate.pick (h/8)` (used by `Row314CostedPointed.terminal`)
returns DAG index 3247, not the primitive 143. Two points only; not a statement for all `s`. -/
theorem pick_owner_zero :
    (Row314CompFiveLocate.pick (ownerH 0 / 8)).map (fun z => z.index) = some 3247 := by
  decide +kernel

theorem pick_owner_one :
    (Row314CompFiveLocate.pick (ownerH 1 / 8)).map (fun z => z.index) = some 3247 := by
  decide +kernel

#print axioms certificate
end CollatzConjecture.K16aOwnerMerge
