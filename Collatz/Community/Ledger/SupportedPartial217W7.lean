import Collatz.Community.Ledger.SupportedPartial217W7Pool
import Collatz.Community.Ledger.SupportedPartial217W7T1
import Collatz.Community.Ledger.SupportedPartial217W7T2
import Collatz.Community.Ledger.SupportedPartial217W7T3
import Collatz.Community.Ledger.SupportedPartial217W7T4
import Collatz.Community.Ledger.SupportedPartial217W7T5
import Collatz.Community.Ledger.SupportedPartial217W7T6
import Collatz.Community.Ledger.SupportedPartial217W7T7
import Collatz.Community.Ledger.SupportedPartial217W7T8
import Collatz.Community.Ledger.SupportedPartial217W7C1
import Collatz.Community.Ledger.SupportedPartial217W7C2
import Collatz.Community.Ledger.SupportedPartial217W7C3
import Collatz.Community.Ledger.SupportedPartial217W7C4
import Collatz.Community.Ledger.SupportedPartial217W7C5

set_option maxHeartbeats 32000000
set_option maxRecDepth 60000

namespace CollatzConjecture.SupportedPartial217W7
open CollatzConjecture.NativeUpperPathAPI (Form upper value)
open CollatzConjecture.NativeUpperPartial (PTree pverify Covered)
open CollatzConjecture.SupportedPartial217W7Pool (buyer pool)

theorem ready_all {f : Form} (hf : f ∈ pool) : NativeProfileFlow.Ready 9796892392366841170 19967499960663932928 f.a f.s := by
  have h : f ∈ SupportedPartial217W7C1.chunk ++ SupportedPartial217W7C2.chunk ++ SupportedPartial217W7C3.chunk ++ SupportedPartial217W7C4.chunk ++ SupportedPartial217W7C5.chunk := hf
  simp only [List.mem_append, or_assoc] at h
  rcases h with h|h|h|h|h
  · exact SupportedPartial217W7C1.ready_chunk h
  · exact SupportedPartial217W7C2.ready_chunk h
  · exact SupportedPartial217W7C3.ready_chunk h
  · exact SupportedPartial217W7C4.ready_chunk h
  · exact SupportedPartial217W7C5.ready_chunk h
/-- The partial certificate for w ≡ 7 (mod 16): paid leaves of the depth-26 t-tree
  (w-depth 30) of the n-ca568b5626 pool; `gap` marks the unpaid addresses. -/
def tree : PTree := (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W7T1.t_0 (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W7T1.t_1000 (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W7T1.t_10010 (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W7T1.t_1001100 CollatzConjecture.SupportedPartial217W7T2.t_1001101) (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W7T2.t_10011100 (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W7T2.t_10011101000 (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W7T2.t_1001110100100 CollatzConjecture.SupportedPartial217W7T2.t_1001110100101) CollatzConjecture.SupportedPartial217W7T3.t_100111010011)) CollatzConjecture.SupportedPartial217W7T3.t_1001110101) CollatzConjecture.SupportedPartial217W7T3.t_100111011)) CollatzConjecture.SupportedPartial217W7T3.t_1001111)))) CollatzConjecture.SupportedPartial217W7T3.t_101) (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W7T3.t_110000 (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W7T3.t_1100010 (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W7T3.t_1100011000 (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W7T4.t_110001100100 CollatzConjecture.SupportedPartial217W7T4.t_110001100101) CollatzConjecture.SupportedPartial217W7T4.t_11000110011)) (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W7T5.t_1100011010 (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W7T5.t_11000110110 (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W7T5.t_110001101110 CollatzConjecture.SupportedPartial217W7T5.t_110001101111)))) CollatzConjecture.SupportedPartial217W7T6.t_11000111))) CollatzConjecture.SupportedPartial217W7T6.t_11001) (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W7T6.t_1101000 (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W7T6.t_11010010 (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W7T6.t_1101001100 (NativeUpperPartial.PTree.fork (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W7T6.t_110100110100 (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W7T6.t_1101001101010 CollatzConjecture.SupportedPartial217W7T7.t_1101001101011)) CollatzConjecture.SupportedPartial217W7T7.t_11010011011)) CollatzConjecture.SupportedPartial217W7T7.t_110100111))) (NativeUpperPartial.PTree.fork CollatzConjecture.SupportedPartial217W7T7.t_1101010 CollatzConjecture.SupportedPartial217W7T8.t_1101011)) CollatzConjecture.SupportedPartial217W7T8.t_11011)) CollatzConjecture.SupportedPartial217W7T8.t_111)))
theorem tree_ok : pverify pool.toArray buyer (upper buyer) 0 0 tree = true :=
  (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W7T1.ok_0 (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W7T1.ok_1000 (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W7T1.ok_10010 (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W7T1.ok_1001100 CollatzConjecture.SupportedPartial217W7T2.ok_1001101) (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W7T2.ok_10011100 (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W7T2.ok_10011101000 (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W7T2.ok_1001110100100 CollatzConjecture.SupportedPartial217W7T2.ok_1001110100101) CollatzConjecture.SupportedPartial217W7T3.ok_100111010011)) CollatzConjecture.SupportedPartial217W7T3.ok_1001110101) CollatzConjecture.SupportedPartial217W7T3.ok_100111011)) CollatzConjecture.SupportedPartial217W7T3.ok_1001111)))) CollatzConjecture.SupportedPartial217W7T3.ok_101) (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W7T3.ok_110000 (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W7T3.ok_1100010 (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W7T3.ok_1100011000 (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W7T4.ok_110001100100 CollatzConjecture.SupportedPartial217W7T4.ok_110001100101) CollatzConjecture.SupportedPartial217W7T4.ok_11000110011)) (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W7T5.ok_1100011010 (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W7T5.ok_11000110110 (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W7T5.ok_110001101110 CollatzConjecture.SupportedPartial217W7T5.ok_110001101111)))) CollatzConjecture.SupportedPartial217W7T6.ok_11000111))) CollatzConjecture.SupportedPartial217W7T6.ok_11001) (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W7T6.ok_1101000 (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W7T6.ok_11010010 (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W7T6.ok_1101001100 (NativeUpperPartial.pverify_fork (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W7T6.ok_110100110100 (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W7T6.ok_1101001101010 CollatzConjecture.SupportedPartial217W7T7.ok_1101001101011)) CollatzConjecture.SupportedPartial217W7T7.ok_11010011011)) CollatzConjecture.SupportedPartial217W7T7.ok_110100111))) (NativeUpperPartial.pverify_fork CollatzConjecture.SupportedPartial217W7T7.ok_1101010 CollatzConjecture.SupportedPartial217W7T8.ok_1101011)) CollatzConjecture.SupportedPartial217W7T8.ok_11011)) CollatzConjecture.SupportedPartial217W7T8.ok_111)))
/-- `Supported` at every paid (positive) leaf of class w ≡ 7 (mod 16), v = 217+256w, w = 7+16z. -/
theorem supported_covered (z : ℕ) (hz : Covered tree 0 0 z) :
    NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (217 + 256 * (7 + 16 * z))) := by
  have h := NativeUpperPartial.supported_of_covered (b := buyer) (fs := pool) (by decide) ready_all tree_ok hz
  have e : (3262650918149458 + 4874877920083968 * (217 + 256 * (7 + 16 * z)) : ℕ) = value buyer z := by
    simp only [buyer, value]; ring
  rw [e]
  exact h
#print axioms supported_covered
end CollatzConjecture.SupportedPartial217W7
