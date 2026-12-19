import Collatz.Community.Ledger.TriplingMersenneClockCore
import Collatz.Community.Ledger.TriplingMersenneSupport

/-! # No uniform purchase-free bound on actual sparse one-family parents

The comparison of (2;1,4) uses the ordinary arms u and 81*u. The sparse
predicate below is the physical-parent predicate from the one-family packet,
with its actual request rows and Nat.size survival fuel. -/

namespace CollatzConjecture.TriplingMersenneSparseClock
open TriplingMersenneArithmetic TriplingPurchaseFreeMeet

/-- Every horizon misses a pair of ordinary orbits, including at unequal clocks,
on the specified Mersenne subfamily in the actual paper support. -/
theorem no_uniform_clock (H : ℕ) :
    ∃ j J k : ℕ, J=253+4374*j ∧ k=(2^(J+1)-4)/27 ∧
      TriplingMersenneSupport.S (10+144*k) ∧
      ∀ i ≤ H, ∀ g ≤ H,
        shortcutStep^[i] (5+72*k) ≠ shortcutStep^[g] (81*(5+72*k)) := by
  refine ⟨H,exponent H,parentIndex H,rfl,rfl,TriplingMersenneSupport.in_sparse H,?_⟩
  intro i hi g hg
  apply TriplingMersenneClockCore.no_meeting (H:=H) _ hi hg
  have := TriplingMersenneClockCore.sufficient_index H
  omega

/-- The same sparse witness defeats all pairs of bounded-length legal words in
the six-letter purchase-free grammar, including the forward and reverse forks. -/
theorem no_uniform_words (L : ℕ) :
    ∃ j J k : ℕ, J=253+4374*j ∧ k=(2^(J+1)-4)/27 ∧
      TriplingMersenneSupport.S (10+144*k) ∧
      ∀ (wx wy : List Letter) (v : ℕ), wx.length≤L → wy.length≤L →
        follow wx (5+72*k)=some v → follow wy (81*(5+72*k)) ≠ some v := by
  refine ⟨L,exponent L,parentIndex L,rfl,rfl,TriplingMersenneSupport.in_sparse L,?_⟩
  intro wx wy v lx ly hx
  exact TriplingMersenneClockCore.no_word_pair (TriplingMersenneClockCore.sufficient_index L)
    lx ly hx

#print axioms no_uniform_clock
#print axioms no_uniform_words
end CollatzConjecture.TriplingMersenneSparseClock
