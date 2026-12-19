import Collatz.Community.Ledger.SupportedRep217W12Pool
import Collatz.Community.Ledger.SupportedRep217W12T1
import Collatz.Community.Ledger.SupportedRep217W12T2
import Collatz.Community.Ledger.SupportedRep217W12C1
import Collatz.Community.Ledger.SupportedRep217W12C2
import Collatz.Community.Ledger.SupportedRep217W12C3
import Collatz.Community.Ledger.SupportedRep217W12C4

set_option maxHeartbeats 32000000
set_option maxRecDepth 60000

namespace CollatzConjecture.SupportedRep217W12
open CollatzConjecture.NativeUpperPathAPI (Form Tree verify upper)
open CollatzConjecture.SupportedRep217W12Pool (buyer pool)

theorem ready_all {f : Form} (hf : f ∈ pool) : NativeProfileFlow.Ready 16036736130074320210 19967499960663932928 f.a f.s := by
  have h : f ∈ SupportedRep217W12C1.chunk ++ SupportedRep217W12C2.chunk ++ SupportedRep217W12C3.chunk ++ SupportedRep217W12C4.chunk := hf
  simp only [List.mem_append, or_assoc] at h
  rcases h with h|h|h|h
  · exact SupportedRep217W12C1.ready_chunk h
  · exact SupportedRep217W12C2.ready_chunk h
  · exact SupportedRep217W12C3.ready_chunk h
  · exact SupportedRep217W12C4.ready_chunk h
theorem tree_ok : ∃ t : Tree, verify pool.toArray buyer (upper buyer) 0 0 t = true :=
  ⟨_, (CollatzConjecture.SupportedRep217W12Pool.fork_ok (CollatzConjecture.SupportedRep217W12T1.ok_0).choose_spec (CollatzConjecture.SupportedRep217W12Pool.fork_ok (CollatzConjecture.SupportedRep217W12Pool.fork_ok (CollatzConjecture.SupportedRep217W12Pool.fork_ok (CollatzConjecture.SupportedRep217W12Pool.fork_ok (CollatzConjecture.SupportedRep217W12Pool.fork_ok (CollatzConjecture.SupportedRep217W12T1.ok_100000).choose_spec (CollatzConjecture.SupportedRep217W12Pool.fork_ok (CollatzConjecture.SupportedRep217W12T1.ok_1000010).choose_spec (CollatzConjecture.SupportedRep217W12T1.ok_1000011).choose_spec)) (CollatzConjecture.SupportedRep217W12T1.ok_10001).choose_spec) (CollatzConjecture.SupportedRep217W12T2.ok_1001).choose_spec) (CollatzConjecture.SupportedRep217W12T2.ok_101).choose_spec) (CollatzConjecture.SupportedRep217W12T2.ok_11).choose_spec))⟩
/-- `Supported` at the representative w = 12 of the class w ≡ 12 (mod 16), v = 217+256w. -/
theorem supported : NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (217 + 256 * 12)) := by
  obtain ⟨t, ht⟩ := tree_ok
  have h := NativeProfileFlow.assemble (b := buyer) (fs := pool) (by decide) ready_all
    (fun {P H} inv fund => NativeUpperPathAPI.sound inv fund ht) 0
  have e : (3262650918149458 + 4874877920083968 * (217 + 256 * 12) : ℕ) = NativeUpperPathAPI.value buyer 0 := by
    simp [buyer, NativeUpperPathAPI.value]
  rw [e]
  exact h
#print axioms supported
end CollatzConjecture.SupportedRep217W12
