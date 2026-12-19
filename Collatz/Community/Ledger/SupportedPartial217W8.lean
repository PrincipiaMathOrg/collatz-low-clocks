import Collatz.Community.Ledger.SupportedPartial217W8Pool
import Collatz.Community.Ledger.SupportedPartial217W8T1
import Collatz.Community.Ledger.SupportedPartial217W8T2
import Collatz.Community.Ledger.SupportedPartial217W8T3
import Collatz.Community.Ledger.SupportedPartial217W8T4
import Collatz.Community.Ledger.SupportedPartial217W8T5
import Collatz.Community.Ledger.SupportedPartial217W8T6
import Collatz.Community.Ledger.SupportedPartial217W8T7
import Collatz.Community.Ledger.SupportedPartial217W8T8
import Collatz.Community.Ledger.SupportedPartial217W8T9
import Collatz.Community.Ledger.SupportedPartial217W8T10
import Collatz.Community.Ledger.SupportedPartial217W8T11
import Collatz.Community.Ledger.SupportedPartial217W8C1
import Collatz.Community.Ledger.SupportedPartial217W8C2
import Collatz.Community.Ledger.SupportedPartial217W8C3
import Collatz.Community.Ledger.SupportedPartial217W8C4
import Collatz.Community.Ledger.SupportedPartial217W8C5
import Collatz.Community.Ledger.SupportedPartial217W8C6

set_option maxHeartbeats 32000000
set_option maxRecDepth 60000

namespace CollatzConjecture.SupportedPartial217W8
open CollatzConjecture.NativeUpperPathAPI (Form upper value)
open CollatzConjecture.NativeUpperPartial (PTree pverify Covered)
open CollatzConjecture.SupportedPartial217W8Pool (buyer pool)

theorem ready_all {f : Form} (hf : f ∈ pool) : NativeProfileFlow.Ready 11044861139908336978 19967499960663932928 f.a f.s := by
  have h : f ∈ SupportedPartial217W8C1.chunk ++ SupportedPartial217W8C2.chunk ++ SupportedPartial217W8C3.chunk ++ SupportedPartial217W8C4.chunk ++ SupportedPartial217W8C5.chunk ++ SupportedPartial217W8C6.chunk := hf
  simp only [List.mem_append, or_assoc] at h
  rcases h with h|h|h|h|h|h
  · exact SupportedPartial217W8C1.ready_chunk h
  · exact SupportedPartial217W8C2.ready_chunk h
  · exact SupportedPartial217W8C3.ready_chunk h
  · exact SupportedPartial217W8C4.ready_chunk h
  · exact SupportedPartial217W8C5.ready_chunk h
  · exact SupportedPartial217W8C6.ready_chunk h
/-- The partial certificate for w ≡ 8 (mod 16): paid leaves of the depth-26 t-tree
  (w-depth 30) of the n-ca568b5626 pool; `gap` marks the unpaid addresses. -/
def tree : PTree := (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W8T1.t_0 (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W8T1.t_100 (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W8T1.t_1010000 CollatzConjecture.SupportedPartial217W8T2.t_1010001) CollatzConjecture.SupportedPartial217W8T2.t_101001) CollatzConjecture.SupportedPartial217W8T2.t_10101) (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W8T2.t_10110 (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W8T2.t_10111000 CollatzConjecture.SupportedPartial217W8T2.t_10111001) (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W8T3.t_101110100000 (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W8T3.t_1011101000010 (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W8T3.t_10111010000110 CollatzConjecture.SupportedPartial217W8T3.t_10111010000111))) (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W8T4.t_10111010001000 CollatzConjecture.SupportedPartial217W8T4.t_10111010001001) CollatzConjecture.SupportedPartial217W8T5.t_1011101000101) CollatzConjecture.SupportedPartial217W8T5.t_101110100011)) (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W8T5.t_10111010010000 CollatzConjecture.SupportedPartial217W8T6.t_10111010010001) CollatzConjecture.SupportedPartial217W8T6.t_1011101001001) CollatzConjecture.SupportedPartial217W8T6.t_101110100101) CollatzConjecture.SupportedPartial217W8T6.t_10111010011)) (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W8T7.t_1011101010 CollatzConjecture.SupportedPartial217W8T7.t_1011101011)) (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W8T7.t_101110110 CollatzConjecture.SupportedPartial217W8T8.t_101110111))) (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W8T8.t_1011110 (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W8T9.t_10111110 CollatzConjecture.SupportedPartial217W8T9.t_10111111)))))) (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W8T9.t_110 (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W8T9.t_111000000 (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W8T9.t_11100000100 CollatzConjecture.SupportedPartial217W8T10.t_11100000101) CollatzConjecture.SupportedPartial217W8T10.t_1110000011)) CollatzConjecture.SupportedPartial217W8T10.t_11100001) CollatzConjecture.SupportedPartial217W8T10.t_1110001) (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W8T10.t_11100100 CollatzConjecture.SupportedPartial217W8T11.t_11100101) CollatzConjecture.SupportedPartial217W8T11.t_1110011)) CollatzConjecture.SupportedPartial217W8T11.t_11101) CollatzConjecture.SupportedPartial217W8T11.t_1111))))
theorem tree_ok : pverify pool.toArray buyer (upper buyer) 0 0 tree = true :=
  (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W8T1.ok_0 (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W8T1.ok_100 (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W8T1.ok_1010000 CollatzConjecture.SupportedPartial217W8T2.ok_1010001) CollatzConjecture.SupportedPartial217W8T2.ok_101001) CollatzConjecture.SupportedPartial217W8T2.ok_10101) (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W8T2.ok_10110 (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W8T2.ok_10111000 CollatzConjecture.SupportedPartial217W8T2.ok_10111001) (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W8T3.ok_101110100000 (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W8T3.ok_1011101000010 (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W8T3.ok_10111010000110 CollatzConjecture.SupportedPartial217W8T3.ok_10111010000111))) (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W8T4.ok_10111010001000 CollatzConjecture.SupportedPartial217W8T4.ok_10111010001001) CollatzConjecture.SupportedPartial217W8T5.ok_1011101000101) CollatzConjecture.SupportedPartial217W8T5.ok_101110100011)) (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W8T5.ok_10111010010000 CollatzConjecture.SupportedPartial217W8T6.ok_10111010010001) CollatzConjecture.SupportedPartial217W8T6.ok_1011101001001) CollatzConjecture.SupportedPartial217W8T6.ok_101110100101) CollatzConjecture.SupportedPartial217W8T6.ok_10111010011)) (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W8T7.ok_1011101010 CollatzConjecture.SupportedPartial217W8T7.ok_1011101011)) (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W8T7.ok_101110110 CollatzConjecture.SupportedPartial217W8T8.ok_101110111))) (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W8T8.ok_1011110 (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W8T9.ok_10111110 CollatzConjecture.SupportedPartial217W8T9.ok_10111111)))))) (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W8T9.ok_110 (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W8T9.ok_111000000 (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W8T9.ok_11100000100 CollatzConjecture.SupportedPartial217W8T10.ok_11100000101) CollatzConjecture.SupportedPartial217W8T10.ok_1110000011)) CollatzConjecture.SupportedPartial217W8T10.ok_11100001) CollatzConjecture.SupportedPartial217W8T10.ok_1110001) (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W8T10.ok_11100100 CollatzConjecture.SupportedPartial217W8T11.ok_11100101) CollatzConjecture.SupportedPartial217W8T11.ok_1110011)) CollatzConjecture.SupportedPartial217W8T11.ok_11101) CollatzConjecture.SupportedPartial217W8T11.ok_1111))))
/-- `Supported` at every paid (positive) leaf of class w ≡ 8 (mod 16), v = 217+256w, w = 8+16z. -/
theorem supported_covered (z : ℕ) (hz : Covered tree 0 0 z) :
    NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (217 + 256 * (8 + 16 * z))) := by
  have h := NativeUpperPartial.supported_of_covered (b := buyer) (fs := pool) (by decide) ready_all tree_ok hz
  have e : (3262650918149458 + 4874877920083968 * (217 + 256 * (8 + 16 * z)) : ℕ) = value buyer z := by
    simp only [buyer, value]; ring
  rw [e]
  exact h
#print axioms supported_covered
end CollatzConjecture.SupportedPartial217W8
