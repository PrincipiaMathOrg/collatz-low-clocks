import Collatz.Community.Ledger.Row314PhysicalPool
import Collatz.Community.Ledger.Row314PhaseGraph

namespace CollatzConjecture.Row314PhysicalReserve
open Row314PhysicalPool (Stock)
open Row314CriticalTransfer (Inv)
open Row314PositiveFloor (Pool)
open Row314CostedPointed (K)
open ThreeLowPairRank (Q)

set_option exponentiation.threshold 2048
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

/-- Fund the required live comparisons from one original pool. -/
theorem stock {P : ℕ → Prop} {R H S : ℕ} (pool : Pool P R)
    (size : 2^68*H ≤ 81*S) (room : K*(2^1119*S) ≤ R) : Stock P H := by
  intro c live small
  have tag := live.2
  have less : c < S := by omega
  apply pool c (by omega) (by omega)
  exact (Row314PhaseGraph.cap live).trans_lt ((Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left less (Nat.two_pow_pos _))
    (show 0 < K from Nat.succ_pos _)).trans_le room)

/-- A height-five comparison selected by the ternary address 52 modulo 81. -/
theorem pay {P : ℕ → Prop} {R : ℕ} (j : ℕ) (inv : Inv P) (pool : Pool P R)
    (cash : K*(2^1175*(52+81*j+1)) ≤ R) : Q P (10+288*(52+81*j)) := by
  let d := 189451+294912*j
  let H := 81*d/2^34+1
  have size : 2^68*H ≤ 81*(2^56*(52+81*j+1)) := by
    dsimp [H,d]
    norm_num <;> omega
  have haveStock : Stock P H := stock pool size (by
    rw [←Nat.mul_assoc (2^1119), ←pow_add]
    exact cash)
  have ok : Q P d := Row314PhysicalPool.height5 inv haveStock
    (by dsimp [d]; omega) (by dsimp [H,d]; norm_num <;> omega)
  have both := Row314DyadicAnchor.align inv ⟨189451,294912⟩ ⟨14986,23328⟩
    ⟨134873,209952⟩ 15 15 5 5 j (by decide +kernel) ok
  unfold Q
  rw [show 10+288*(52+81*j)=14986+23328*j by omega,
    show 9*(14986+23328*j)-1=134873+209952*j by omega]
  exact both

#print axioms stock
#print axioms pay
end CollatzConjecture.Row314PhysicalReserve
