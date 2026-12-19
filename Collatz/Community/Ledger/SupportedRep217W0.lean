import Collatz.Community.Ledger.SupportedRep217W0Pool
import Collatz.Community.Ledger.SupportedRep217W0T1
import Collatz.Community.Ledger.SupportedRep217W0T2
import Collatz.Community.Ledger.SupportedRep217W0T3
import Collatz.Community.Ledger.SupportedRep217W0T4
import Collatz.Community.Ledger.SupportedRep217W0T5
import Collatz.Community.Ledger.SupportedRep217W0T6
import Collatz.Community.Ledger.SupportedRep217W0T7
import Collatz.Community.Ledger.SupportedRep217W0T8
import Collatz.Community.Ledger.SupportedRep217W0C1
import Collatz.Community.Ledger.SupportedRep217W0C2
import Collatz.Community.Ledger.SupportedRep217W0C3
import Collatz.Community.Ledger.SupportedRep217W0C4
import Collatz.Community.Ledger.SupportedRep217W0C5
import Collatz.Community.Ledger.SupportedRep217W0C6

set_option maxHeartbeats 32000000
set_option maxRecDepth 60000

namespace CollatzConjecture.SupportedRep217W0
open CollatzConjecture.NativeUpperPathAPI (Form Tree verify upper)
open CollatzConjecture.SupportedRep217W0Pool (buyer pool)

theorem ready_all {f : Form} (hf : f ∈ pool) : NativeProfileFlow.Ready 1061111159576370514 19967499960663932928 f.a f.s := by
  have h : f ∈ SupportedRep217W0C1.chunk ++ SupportedRep217W0C2.chunk ++ SupportedRep217W0C3.chunk ++ SupportedRep217W0C4.chunk ++ SupportedRep217W0C5.chunk ++ SupportedRep217W0C6.chunk := hf
  simp only [List.mem_append, or_assoc] at h
  rcases h with h|h|h|h|h|h
  · exact SupportedRep217W0C1.ready_chunk h
  · exact SupportedRep217W0C2.ready_chunk h
  · exact SupportedRep217W0C3.ready_chunk h
  · exact SupportedRep217W0C4.ready_chunk h
  · exact SupportedRep217W0C5.ready_chunk h
  · exact SupportedRep217W0C6.ready_chunk h
theorem tree_ok : ∃ t : Tree, verify pool.toArray buyer (upper buyer) 0 0 t = true :=
  ⟨_, (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0T1.ok_000).choose_spec (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0T1.ok_001000).choose_spec (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0T1.ok_0010010).choose_spec (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0T1.ok_00100110).choose_spec (CollatzConjecture.SupportedRep217W0T1.ok_00100111).choose_spec))) (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0T1.ok_0010100).choose_spec (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0T1.ok_0010101000).choose_spec (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0T1.ok_001010100100).choose_spec (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0T2.ok_00101010010100).choose_spec (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0T2.ok_001010100101010).choose_spec (CollatzConjecture.SupportedRep217W0T3.ok_001010100101011).choose_spec)) (CollatzConjecture.SupportedRep217W0T3.ok_0010101001011).choose_spec)) (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0T3.ok_0010101001100).choose_spec (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0T3.ok_00101010011010).choose_spec (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0T4.ok_001010100110110).choose_spec (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0T4.ok_0010101001101110).choose_spec (CollatzConjecture.SupportedRep217W0T5.ok_0010101001101111).choose_spec)))) (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0T5.ok_001010100111000).choose_spec (CollatzConjecture.SupportedRep217W0Pool.fork_ok (CollatzConjecture.SupportedRep217W0T6.ok_0010101001110010).choose_spec (CollatzConjecture.SupportedRep217W0T6.ok_0010101001110011).choose_spec)) (CollatzConjecture.SupportedRep217W0T6.ok_00101010011101).choose_spec) (CollatzConjecture.SupportedRep217W0T7.ok_0010101001111).choose_spec)))) (CollatzConjecture.SupportedRep217W0T7.ok_001010101).choose_spec) (CollatzConjecture.SupportedRep217W0T8.ok_00101011).choose_spec)) (CollatzConjecture.SupportedRep217W0T8.ok_001011).choose_spec)) (CollatzConjecture.SupportedRep217W0T8.ok_0011).choose_spec)) (CollatzConjecture.SupportedRep217W0T8.ok_01).choose_spec) (CollatzConjecture.SupportedRep217W0T8.ok_1).choose_spec)⟩
/-- `Supported` at the representative w = 0 of the class w ≡ 0 (mod 16), v = 217+256w. -/
theorem supported : NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (217 + 256 * 0)) := by
  obtain ⟨t, ht⟩ := tree_ok
  have h := NativeProfileFlow.assemble (b := buyer) (fs := pool) (by decide) ready_all
    (fun {P H} inv fund => NativeUpperPathAPI.sound inv fund ht) 0
  have e : (3262650918149458 + 4874877920083968 * (217 + 256 * 0) : ℕ) = NativeUpperPathAPI.value buyer 0 := by
    simp [buyer, NativeUpperPathAPI.value]
  rw [e]
  exact h
#print axioms supported
end CollatzConjecture.SupportedRep217W0
