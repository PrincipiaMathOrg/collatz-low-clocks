import Collatz.Community.Ledger.PureFixedHelperNext

namespace CollatzConjecture.PureFixedHelperThrough48
open Function MixedLateSquare TriplingNineStackedThree PureFixedHelperEarly
open private certify from Collatz.Community.Ledger.PureFixedHelperEarly
open private label from Collatz.Community.Ledger.HeightThreeCurrentWallet

set_option exponentiation.threshold 7500
set_option maxRecDepth 160000
set_option maxHeartbeats 22000000

private theorem row32 : Cycles 32 := certify 32 3071 2116 2 1 (by decide +kernel) (by decide +kernel)
private theorem row33 : Cycles 33 := certify 33 3457 2124 1 3 (by decide +kernel) (by decide +kernel)
private theorem row34 : Cycles 34 := certify 34 3465 2287 3 6 (by decide +kernel) (by decide +kernel)
private theorem row35 : Cycles 35 := certify 35 3473 2337 5 0 (by decide +kernel) (by decide +kernel)
private theorem row36 : Cycles 36 := certify 36 3484 2345 2 2 (by decide +kernel) (by decide +kernel)
private theorem row37 : Cycles 37 := certify 37 3624 2353 2 4 (by decide +kernel) (by decide +kernel)
private theorem row38 : Cycles 38 := certify 38 3632 2361 4 6 (by decide +kernel) (by decide +kernel)
private theorem row39 : Cycles 39 := certify 39 3640 2540 6 0 (by decide +kernel) (by decide +kernel)
private theorem row40 : Cycles 40 := certify 40 3649 2548 0 2 (by decide +kernel) (by decide +kernel)
private theorem row41 : Cycles 41 := certify 41 3657 2620 2 4 (by decide +kernel) (by decide +kernel)
private theorem row42 : Cycles 42 := certify 42 3846 2628 0 6 (by decide +kernel) (by decide +kernel)
private theorem row43 : Cycles 43 := certify 43 3854 2637 2 0 (by decide +kernel) (by decide +kernel)
private theorem row44 : Cycles 44 := certify 44 4070 2834 1 2 (by decide +kernel) (by decide +kernel)
private theorem row45 : Cycles 45 := certify 45 4078 2653 3 4 (by decide +kernel) (by decide +kernel)
private theorem row46 : Cycles 46 := certify 46 4236 2850 0 6 (by decide +kernel) (by decide +kernel)
private theorem row47 : Cycles 47 := certify 47 4325 2859 7 0 (by decide +kernel) (by decide +kernel)

private theorem rows (i : Fin 16) : Cycles (32+i.val) := by
  fin_cases i
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47

theorem convergesThrough (t : ℕ) (small : t<48) : Cycles t := by
  by_cases early : t<32
  · exact PureFixedHelperNext.convergesThrough t early
  · let i : Fin 16 := ⟨t-32, by omega⟩
    have h : 32+i.val=t := by dsimp [i]; omega
    simpa only [h] using rows i

/-- The two actual parent orbits agree for every shortcut-invariant predicate. -/
theorem comparisonThrough (t : ℕ) (small : t<48) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) : P (source t) ↔ P (9*source t-1) := by
  obtain ⟨l,u,L,U⟩ := convergesThrough t small
  have lo := label inv l (source t)
  have hi := label inv u (9*source t-1)
  rw [L] at lo
  rw [U] at hi
  exact lo.trans hi.symm

#print axioms convergesThrough
#print axioms comparisonThrough
end CollatzConjecture.PureFixedHelperThrough48
