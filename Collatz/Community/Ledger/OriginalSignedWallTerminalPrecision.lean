import Collatz.Community.Ledger.OriginalSignedWallIterationRealization
import Collatz.Community.Ledger.OriginalSignedWallChildGrade

/-! # Binary precision acquired at the rational fixed point of the repeated rule

Each ordinary stationary descent spends 24 ternary digits and adds exactly
38 binary digits at the fixed rational center. The first paid child starts
with exactly 16 such binary digits, even though C+6 has 23.
-/
namespace CollatzConjecture.OriginalSignedWallTerminalPrecision

open OriginalSignedWallIteration (A Q centered Run ExactChain)
open OriginalSignedWallJointRank (Step)
open private val from Collatz.Community.Ledger.OriginalReturnClockBarrier
open private pos from Collatz.Community.Ledger.OriginalSignedWallIteration

theorem initial {B C : ℕ} (step : Step B C) : (centered C).factorization 2=16 := by
  have depth := @OriginalSignedWallChildGrade.chart_grade .profileTen B C step.same_pair
  change (C+6).factorization 2=23 at depth
  have div : 2^17∣C+6 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : C+6≠0)).mpr (by omega)
  obtain ⟨v,eq⟩:=div
  let w:=2*7551629537*v+25980763
  have odd : Odd w := ⟨7551629537*v+12990381,by dsimp only [w];ring⟩
  have form : centered C=2^16*w := by
    change 7551629537*C+1747985061190=65536*(2*7551629537*v+25980763)
    change C+6=131072*v at eq
    omega
  exact val odd form

/-- This identity holds for all integral runs independently of sparsity
and of whether their last point has another integral child. -/
theorem transported {k x y : ℕ} (run : Run k x y) :
    (centered y).factorization 2=38*k+(centered x).factorization 2 := by
  have h:=congrArg (fun n : ℕ => n.factorization 2) run.balance
  change ((Q^k)*(centered y)).factorization 2=((A^k)*(centered x)).factorization 2 at h
  have odd : ¬2∣Q^k := (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp ((by decide : Odd Q).pow)))
  rw [Nat.factorization_mul (by positivity) (pos y).ne',
    Nat.factorization_mul (by positivity) (pos x).ne',Finsupp.add_apply,
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd odd,zero_add,
    show A^k=2^(38*k) by rw [pow_mul],Nat.factorization_pow_self Nat.prime_two] at h
  exact h

/-- This is the exact binary depth of the terminal original pair at
center −1747985061190/7551629537. -/
theorem terminal {d k w B C Z : ℕ} (chain : ExactChain d k w B C Z) :
    (centered Z).factorization 2=16+38*k := by
  rw [transported chain.run,initial chain.first,Nat.add_comm]

#print axioms terminal
end CollatzConjecture.OriginalSignedWallTerminalPrecision
