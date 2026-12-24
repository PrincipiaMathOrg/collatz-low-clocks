import Collatz.Community.Ledger.PureFixedHelperThrough48

namespace CollatzConjecture.PureFixedHelperThrough64
open Function MixedLateSquare TriplingNineStackedThree PureFixedHelperEarly
open private certify from Collatz.Community.Ledger.PureFixedHelperEarly
open private label from Collatz.Community.Ledger.HeightThreeCurrentWallet

set_option exponentiation.threshold 7500
set_option maxRecDepth 160000
set_option maxHeartbeats 22000000

private theorem row48 : Cycles 48 := certify 48 4419 2867 1 2 (by decide +kernel) (by decide +kernel)
private theorem row49 : Cycles 49 := certify 49 4427 2971 3 3 (by decide +kernel) (by decide +kernel)
private theorem row50 : Cycles 50 := certify 50 4435 2975 5 7 (by decide +kernel) (by decide +kernel)
private theorem row51 : Cycles 51 := certify 51 4481 3247 1 5 (by decide +kernel) (by decide +kernel)
private theorem row52 : Cycles 52 := certify 52 4489 2992 3 3 (by decide +kernel) (by decide +kernel)
private theorem row53 : Cycles 53 := certify 53 4782 3060 1 5 (by decide +kernel) (by decide +kernel)
private theorem row54 : Cycles 54 := certify 54 4790 3252 3 6 (by decide +kernel) (by decide +kernel)
private theorem row55 : Cycles 55 := certify 55 4869 3280 6 5 (by decide +kernel) (by decide +kernel)
private theorem row56 : Cycles 56 := certify 56 4878 3269 0 2 (by decide +kernel) (by decide +kernel)
private theorem row57 : Cycles 57 := certify 57 4886 3365 2 7 (by decide +kernel) (by decide +kernel)
private theorem row58 : Cycles 58 := certify 58 5163 3374 6 1 (by decide +kernel) (by decide +kernel)
private theorem row59 : Cycles 59 := certify 59 5172 3671 0 5 (by decide +kernel) (by decide +kernel)
private theorem row60 : Cycles 60 := certify 60 5180 3679 2 7 (by decide +kernel) (by decide +kernel)
private theorem row61 : Cycles 61 := certify 61 5188 3688 4 1 (by decide +kernel) (by decide +kernel)
private theorem row62 : Cycles 62 := certify 62 5343 3696 6 3 (by decide +kernel) (by decide +kernel)
private theorem row63 : Cycles 63 := certify 63 5317 3704 1 5 (by decide +kernel) (by decide +kernel)

private theorem rows (i : Fin 16) : Cycles (48+i.val) := by
  fin_cases i
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63

theorem convergesThrough (t : ℕ) (small : t<64) : Cycles t := by
  by_cases early : t<48
  · exact PureFixedHelperThrough48.convergesThrough t early
  · let i : Fin 16 := ⟨t-48, by omega⟩
    have h : 48+i.val=t := by dsimp [i]; omega
    simpa only [h] using rows i

/-- The two actual parent orbits agree for every shortcut-invariant predicate. -/
theorem comparisonThrough (t : ℕ) (small : t<64) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) : P (source t) ↔ P (9*source t-1) := by
  obtain ⟨l,u,L,U⟩ := convergesThrough t small
  have lo := label inv l (source t)
  have hi := label inv u (9*source t-1)
  rw [L] at lo
  rw [U] at hi
  exact lo.trans hi.symm

#print axioms convergesThrough
#print axioms comparisonThrough
end CollatzConjecture.PureFixedHelperThrough64
