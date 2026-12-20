import Mathlib
import Collatz.Community.Ledger.B19KeepAssembly
import Collatz.Community.Ledger.B19KeepFootShard0
import Collatz.Community.Ledger.B19KeepFootShard1
import Collatz.Community.Ledger.B19KeepFootShard2
import Collatz.Community.Ledger.B19KeepFootShard3
import Collatz.Community.Ledger.B19KeepFootShard4
import Collatz.Community.Ledger.B19KeepFootShard5
import Collatz.Community.Ledger.B19KeepFootShard6
import Collatz.Community.Ledger.B19KeepFootShard7
import Collatz.Community.Ledger.B19KeepFootShard8
import Collatz.Community.Ledger.B19KeepLowShard
import Collatz.Community.Ledger.B19KeepJointShard
import Collatz.Community.Ledger.B19KeepSmallShard

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 Keep catalogue ten zero-hits (stage 6 final draft,
do not submit until all shards + assembly land)

Concatenates the mapped Int catalogues of the 9 foot shards
(10542 gates), low shard (485), joint shard (576) and small
shard (15): 11618 gates total. No gate is hit by any of the
ten non-survivor founder forms.

Not proved: that this concatenation is a Keep superset
(FootCallerCheap.Called / JointCheap / JointInterior /
DirectSupport inclusion), occurrence completeness,
exclusion, MarkedRows i=18. Suspects: foundersNat defeq
across shard/assembly namespaces, Gate form projection
inference in c/d lambdas.
-/

namespace CollatzConjecture.B19KeepFinal

open CollatzConjecture.B19OccurrenceForms
open CollatzConjecture.B19KeepAssembly

def footCatalogue : List (ℤ × ℤ) :=
  (CollatzConjecture.B19KeepFootShard0.shardGates.map
    (fun g => ((g.form.constant : ℤ), (g.form.slope : ℤ))))
  ++ (CollatzConjecture.B19KeepFootShard1.shardGates.map
    (fun g => ((g.form.constant : ℤ), (g.form.slope : ℤ))))
  ++ (CollatzConjecture.B19KeepFootShard2.shardGates.map
    (fun g => ((g.form.constant : ℤ), (g.form.slope : ℤ))))
  ++ (CollatzConjecture.B19KeepFootShard3.shardGates.map
    (fun g => ((g.form.constant : ℤ), (g.form.slope : ℤ))))
  ++ (CollatzConjecture.B19KeepFootShard4.shardGates.map
    (fun g => ((g.form.constant : ℤ), (g.form.slope : ℤ))))
  ++ (CollatzConjecture.B19KeepFootShard5.shardGates.map
    (fun g => ((g.form.constant : ℤ), (g.form.slope : ℤ))))
  ++ (CollatzConjecture.B19KeepFootShard6.shardGates.map
    (fun g => ((g.form.constant : ℤ), (g.form.slope : ℤ))))
  ++ (CollatzConjecture.B19KeepFootShard7.shardGates.map
    (fun g => ((g.form.constant : ℤ), (g.form.slope : ℤ))))
  ++ (CollatzConjecture.B19KeepFootShard8.shardGates.map
    (fun g => ((g.form.constant : ℤ), (g.form.slope : ℤ))))

def keepCatalogue : List (ℤ × ℤ) :=
  footCatalogue
  ++ (CollatzConjecture.B19KeepLowShard.shardGates.map
    (fun g => ((g.form.constant : ℤ), (g.form.slope : ℤ))))
  ++ (CollatzConjecture.B19KeepJointShard.shardGates.map
    (fun g => ((g.1.form.constant : ℤ), (g.1.form.slope : ℤ))))
  ++ (CollatzConjecture.B19KeepSmallShard.shardPairs.map
    (fun g => ((g.1 : ℤ), (g.2 : ℤ))))

theorem keepCatalogue_length : keepCatalogue.length = 11618 := by
  simp [keepCatalogue, footCatalogue,
    CollatzConjecture.B19KeepFootShard0.shardGates_length,
    CollatzConjecture.B19KeepFootShard1.shardGates_length,
    CollatzConjecture.B19KeepFootShard2.shardGates_length,
    CollatzConjecture.B19KeepFootShard3.shardGates_length,
    CollatzConjecture.B19KeepFootShard4.shardGates_length,
    CollatzConjecture.B19KeepFootShard5.shardGates_length,
    CollatzConjecture.B19KeepFootShard6.shardGates_length,
    CollatzConjecture.B19KeepFootShard7.shardGates_length,
    CollatzConjecture.B19KeepFootShard8.shardGates_length,
    CollatzConjecture.B19KeepLowShard.shardGates_length,
    CollatzConjecture.B19KeepJointShard.shardGates_length,
    CollatzConjecture.B19KeepSmallShard.shardPairs_length]

/-- Ten zero-hits on the full 11618-gate mapped catalogue. -/
theorem ten_no_hit_keepCatalogue :
    ∀ AM ∈ nonSurvivorFounders, ∀ p ∈ keepCatalogue,
      ∀ u v : ℤ, AM.1 + AM.2 * u ≠ p.1 + p.2 * v := by
  intro AM hAM p hp
  have h := hp
  repeat' first
    | exact ten_no_hit_of_all_fail CollatzConjecture.B19KeepFootShard0.shard_all_fail AM hAM p h
    | exact ten_no_hit_of_all_fail CollatzConjecture.B19KeepFootShard1.shard_all_fail AM hAM p h
    | exact ten_no_hit_of_all_fail CollatzConjecture.B19KeepFootShard2.shard_all_fail AM hAM p h
    | exact ten_no_hit_of_all_fail CollatzConjecture.B19KeepFootShard3.shard_all_fail AM hAM p h
    | exact ten_no_hit_of_all_fail CollatzConjecture.B19KeepFootShard4.shard_all_fail AM hAM p h
    | exact ten_no_hit_of_all_fail CollatzConjecture.B19KeepFootShard5.shard_all_fail AM hAM p h
    | exact ten_no_hit_of_all_fail CollatzConjecture.B19KeepFootShard6.shard_all_fail AM hAM p h
    | exact ten_no_hit_of_all_fail CollatzConjecture.B19KeepFootShard7.shard_all_fail AM hAM p h
    | exact ten_no_hit_of_all_fail CollatzConjecture.B19KeepFootShard8.shard_all_fail AM hAM p h
    | exact ten_no_hit_of_all_fail CollatzConjecture.B19KeepLowShard.shard_all_fail AM hAM p h
    | exact ten_no_hit_of_all_fail CollatzConjecture.B19KeepJointShard.shard_all_fail AM hAM p h
    | exact ten_no_hit_of_all_fail CollatzConjecture.B19KeepSmallShard.shard_all_fail AM hAM p h
    | obtain h | h := List.mem_append.mp h

end CollatzConjecture.B19KeepFinal
