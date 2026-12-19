import Collatz.Community.Ledger.PureRawSafeOddWord

namespace CollatzConjecture.PureRawSafeOddTwoBlock
open PureRawInverseComposition PureRawSafeOddWord

set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

def head : Block := ⟨66,59,47144842321440477851,22891613145059318544185399623,true⟩
private def inner : Block := ⟨23,16,1554523,74826725,true⟩
private def evenRun : Block := ⟨58,47,73387875409341428,406211963354006378803972,true⟩
private def seed : Block := ⟨30,10,630743156,130030444,true⟩
def tail : List Block := [inner,evenRun,seed]

def first : ℕ := 807410049697264387746368554009086978101009633021954344378493646

private theorem valid (u : Block) (mem : u∈head::tail) : Valid u := by
  simp only [tail,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> constructor <;> decide +kernel

private theorem modularPower (n m target : ℕ) (h : Nat.powMod 2 n m=target%m) :
    Nat.ModEq m ((2:ℕ)^n) target := by
  simpa only [Nat.ModEq,Nat.powMod_def] using h

theorem clocks : totalClock (head::tail)=177 ∧ scale (head::tail)=3^132 := by decide

private theorem checked (t v : ℕ)
    (numeric : Nat.powMod 2 (812+66*t+totalClock (head::tail)) (9*scale (head::tail)) =
      (deficit (head::tail)+scale (head::tail))%(9*scale (head::tail))) :
    ∃ C, Pays (head::tail) (t+3^132*v) (2^32) C := by
  have phase : Nat.ModEq (9*scale (head::tail))
      (coordinatePower (head::tail) t) (deficit (head::tail)+scale (head::tail)) :=
    modularPower _ _ _ numeric
  rw [←clocks.2]
  exact onProgression head tail t (2^32) valid (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by
      unfold coordinatePower
      exact (show deficit (head::tail)+scale (head::tail)≤(2:ℕ)^256 by decide +kernel).trans
        (Nat.pow_le_pow_right (by decide) (by omega))) phase v

theorem atPhase (v : ℕ) : ∃ C, Pays (head::tail) (first+3^132*v) (2^32) C :=
  checked first v (by decide +kernel)

#print axioms atPhase
end CollatzConjecture.PureRawSafeOddTwoBlock
