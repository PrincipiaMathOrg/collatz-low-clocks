import Collatz.Community.Ledger.TriplingOriginalBudgetIntervalRoute

namespace CollatzConjecture.TriplingTiedWidthSixSeventeen
open Function TriplingOriginalBudgetIntervalRoute

private theorem reach {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a b h : ℕ} (hit : shortcutStep^[h] a=b) : P a ↔ P b := by
  subst b
  induction h generalizing a with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply];exact (hp a).trans ih

private theorem walk : checkBudgetRoute 73799 531441 4 38
    [0,0,0,0,0,0,3,3,3,0,3,0,3,3,3,0,5,2,2,2,1,1,1,2,2,2,2,1,2,0,0,3,3,3,5,1,1,1]=true := by
  decide +kernel

private theorem paid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (m : ℕ) (below : TriplingAgreementBelowWith W P (327619+2359296*m)) :
    P (327619+2359296*m) ↔ P (9*(327619+2359296*m)-1) := by
  let U := 327619+2359296*m
  have rank : U≤W U := (extendedTriplingWeight_ge _).trans (hw.1 _)
  have cap : 4*(73799+531441*m)≤W U := (show _≤U by dsimp [U];omega).trans rank
  obtain ⟨y,hy,cost,link⟩ := interval_route_sound_of_budget hp hw walk m cap below
  have y1 := TriplingInitialInterval38.initial_interval hp hw below hy (cost.trans_le cap)
  have other := TriplingInitialInterval38.initial_interval hp hw below
    (show 0<8200+59049*m by omega) ((show 38*(8200+59049*m)<U by dsimp [U];omega).trans_le rank)
  have lower : shortcutStep^[18] U=73799+531441*m := by
    rw [show U=327619+2^18*(9*m) by dsimp [U];ring,shortcutIterate_add_pow,
      show shortcutStep^[18] 327619=73799 by decide,show shortcutSlope 18 327619=59049 by decide];ring
  have upper : shortcutStep^[18] (9*U-1)=8200+59049*m := by
    rw [show 9*U-1=2948570+2^18*(81*m) by dsimp [U];omega, shortcutIterate_add_pow,
      show shortcutStep^[18] 2948570=8200 by decide, show shortcutSlope 18 2948570=729 by decide];ring
  exact (reach hp lower).trans (link.trans (y1.trans (other.symm.trans (reach hp upper).symm)))

/-- The width-six diagonal reduces at original rank throughout the 2031 charge. -/
theorem agreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (t : ℕ) (admitted : (3+64*t)%9=1) (charge : (1+18*t)%8192=2031)
    (below : TriplingAgreementBelowWith W P (3+64*t)) :
    P (3+64*t) ↔ P (9*(3+64*t)-1) := by
  have h : t%4096=1023 := by omega
  have eqn : 3+64*t=327619+2359296*(t/36864) := by omega
  rw [eqn] at below ⊢
  exact paid hp hw _ below

#print axioms agreement
end CollatzConjecture.TriplingTiedWidthSixSeventeen
