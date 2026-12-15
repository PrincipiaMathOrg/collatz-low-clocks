import Collatz.Community.Ledger.OriginalComponentMinimumCount
import Collatz.Community.Ledger.OriginalBadRepresentatives
namespace CollatzConjecture.OriginalRepresentativeCount
open Finset
open OriginalPhysicalComponents (bad rep)
open OriginalComponentMinimumCount (reps)

theorem at_scale {N n : ℕ} (size : N<2^(20*n)) : (bad N).card≤11*2^(19*n) :=by
  classical
  have inc : bad N⊆reps (2^(20*n)) :=by
    intro a ha
    obtain ⟨_,bound,fix,_⟩:=OriginalBadRepresentatives.mem.mp ha
    change a∈(range (2^(20*n))).filter fun x=>rep x=x
    exact mem_filter.mpr ⟨mem_range.mpr (bound.trans_lt size),fix⟩
  exact (card_le_card inc).trans (OriginalComponentMinimumCount.count _)

/-- Uniform integer form of a power saving at every positive cap. -/
theorem all_sizes {N : ℕ} (pos : 0<N) : (bad N).card^20 ≤ (11*2^19)^20*N^19 :=by
  let j:=N.log2/20
  have low : 2^(20*j)≤N :=(Nat.pow_le_pow_right (by decide) (by dsimp [j];omega)).trans
    (Nat.log2_self_le pos.ne')
  have high : N<2^(20*(j+1)) := (Nat.lt_log2_self (n:=N)).trans_le
    (Nat.pow_le_pow_right (by decide) (by dsimp [j];omega))
  have x:=Nat.pow_le_pow_left (at_scale high) 20
  have factor : (11*2^(19*(j+1)))^20=(11*2^19)^20*(2^(20*j))^19 :=by
    rw [Nat.mul_succ,pow_add]
    rw [mul_pow,mul_pow,mul_pow,←pow_mul,←pow_mul]
    ring
  rw [factor] at x
  exact x.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 19))
#print axioms at_scale
#print axioms all_sizes
end CollatzConjecture.OriginalRepresentativeCount
