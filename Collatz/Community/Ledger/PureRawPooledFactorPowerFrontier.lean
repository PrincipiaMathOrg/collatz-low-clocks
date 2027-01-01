import Collatz.Community.Ledger.PureRawSafeOddWord

namespace CollatzConjecture.PureRawPooledFactorPowerFrontier
open PureRawInverseComposition PureRawSafeOddWord

set_option maxRecDepth 20000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 20000

def head : Block := ⟨99,92,262219134576531249010731366491,134152032620607530766496844829786504749093525,true⟩
def tail : List Block := [⟨35,13,23433114356,8823416036,true⟩]
def first : ℕ := 214555558239675777100050176686211095773562083392117

private theorem valid (u : Block) (mem : u∈head::tail) : Valid u := by
  simp only [tail,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> constructor <;> decide +kernel

private theorem modularPower (n m target : ℕ) (h : Nat.powMod 2 n m=target%m) :
    Nat.ModEq m ((2:ℕ)^n) target := by
  simpa only [Nat.ModEq,Nat.powMod_def] using h

theorem clocks : totalClock (head::tail)=134 ∧ scale (head::tail)=3^105 := by decide

private theorem checked (t v : ℕ) (length : 168≤812+66*t+totalClock (head::tail))
    (numeric : Nat.powMod 2 (812+66*t+totalClock (head::tail)) (9*scale (head::tail)) =
      (deficit (head::tail)+scale (head::tail))%(9*scale (head::tail))) :
    ∃ C, Pays (head::tail) (t+3^105*v) 4294967296 C := by
  have phase : Nat.ModEq (9*scale (head::tail)) (coordinatePower (head::tail) t)
      (deficit (head::tail)+scale (head::tail)) := modularPower _ _ _ numeric
  rw [←clocks.2]
  exact onProgression head tail t 4294967296 valid (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by
      unfold coordinatePower
      exact (show deficit (head::tail)+scale (head::tail)≤(2:ℕ)^168 by decide +kernel).trans
        (Nat.pow_le_pow_right (by decide) length)) phase v

theorem atPhase (v : ℕ) : ∃ C, Pays (head::tail) (first+3^105*v) 4294967296 C :=
  checked first v (by decide) (by decide +kernel)

#print axioms atPhase
end CollatzConjecture.PureRawPooledFactorPowerFrontier
