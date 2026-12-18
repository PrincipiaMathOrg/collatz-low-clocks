import Collatz.Community.Ledger.NativeUpper217W15Tree
import Collatz.Community.Ledger.NativeUpper217W15Chunk1
import Collatz.Community.Ledger.NativeUpper217W15Chunk2
import Collatz.Community.Ledger.NativeUpper217W15Chunk3
import Collatz.Community.Ledger.NativeUpper217W15Chunk4
import Collatz.Community.Ledger.NativeUpper217W15Chunk5
import Collatz.Community.Ledger.NativeUpper217W15Chunk6
import Collatz.Community.Ledger.NativeProfileFlow

namespace CollatzConjecture.NativeUpper217W15
set_option maxHeartbeats 32000000
set_option maxRecDepth 60000
def buyer : CollatzConjecture.NativeUpperPathAPI.Form := CollatzConjecture.NativeUpper217W15TreeOnly.buyer
def pool : List CollatzConjecture.NativeUpperPathAPI.Form := CollatzConjecture.NativeUpper217W15TreeOnly.pool
theorem buyer_eq : 19780642372698807634 = 3262650918149458 + 4874877920083968 * (217 + 256 * 15) := rfl
theorem ready_all {f : CollatzConjecture.NativeUpperPathAPI.Form} (hf : f ∈ pool) : CollatzConjecture.NativeProfileFlow.Ready 19780642372698807634 19967499960663932928 f.a f.s := by
  have hf2 : f ∈ CollatzConjecture.NativeUpper217W15C1.chunk ++ CollatzConjecture.NativeUpper217W15C2.chunk ++ CollatzConjecture.NativeUpper217W15C3.chunk ++ CollatzConjecture.NativeUpper217W15C4.chunk ++ CollatzConjecture.NativeUpper217W15C5.chunk ++ CollatzConjecture.NativeUpper217W15C6.chunk := hf
  rcases List.mem_append.mp hf2 with h|h
  · rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · rcases List.mem_append.mp h with h|h
        · rcases List.mem_append.mp h with h|h
          · exact CollatzConjecture.NativeUpper217W15C1.ready_chunk h
          · exact CollatzConjecture.NativeUpper217W15C2.ready_chunk h
        · exact CollatzConjecture.NativeUpper217W15C3.ready_chunk h
      · exact CollatzConjecture.NativeUpper217W15C4.ready_chunk h
    · exact CollatzConjecture.NativeUpper217W15C5.ready_chunk h
  · exact CollatzConjecture.NativeUpper217W15C6.ready_chunk h
theorem supported_w15 : CollatzConjecture.NativeProfileFlow.Supported 19780642372698807634 := by
  have h := CollatzConjecture.NativeProfileFlow.assemble (b := buyer) (fs := pool) (by decide) ready_all (fun {P H} inv fund => CollatzConjecture.NativeUpperPathAPI.sound inv fund CollatzConjecture.NativeUpper217W15TreeOnly.tree_ok) 0
  simpa [buyer, CollatzConjecture.NativeUpper217W15TreeOnly.buyer, CollatzConjecture.NativeUpperPathAPI.value] using h
end CollatzConjecture.NativeUpper217W15
