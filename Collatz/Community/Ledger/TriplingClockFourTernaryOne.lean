import Collatz.Community.Ledger.TriplingDepthOneClockFour

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
namespace CollatzConjecture
open Function

private theorem clockFourTernaryOne_iterateLabel {P : ℕ→Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (h n : ℕ) : P n ↔ P (shortcutStep^[h] n) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- A light comparison connects the upper arm to a paid ordinary donor on the whole row. -/
theorem triplingClockFour_ternaryOne_upperPaid {P : ℕ→Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ→ℕ}
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (h1 : (8002+9216*j)%4782969≠1) (hm : (8002+9216*j)%4782969≠4782952)
    (below : TriplingAgreementBelowWith W P (96022+110592*j)) :
    P (30383+34992*j) ↔ P 1 := by
  have small (n : ℕ) : n ≤ W n := (extendedTriplingWeight_ge n).trans (hw.1 n)
  have price : W (8002+9216*j) ≤ 8002+9216*j := by
    apply hw.2.2 _ _ (Or.inl (by omega)) (by omega)
    simp only [extendedTriplingWeight]
    split_ifs <;> omega
  have gate := below (8002+9216*j) (by omega) (by omega)
    (price.trans_lt ((show 8002+9216*j<96022+110592*j by omega).trans_le (small _)))
  have low : shortcutStep^[10] (8002+9216*j)=1900+2187*j := by
    rw [show 8002+9216*j=8002+2^10*(9*j) by ring,shortcutIterate_add_pow,
      show shortcutStep^[10] 8002=1900 by decide,show shortcutSlope 10 8002=243 by decide]
    ring
  have up : shortcutStep^[6] (9*(8002+9216*j)-1)=30383+34992*j := by
    rw [show 9*(8002+9216*j)-1=72017+2^6*(1296*j) by omega,shortcutIterate_add_pow,
      show shortcutStep^[6] 72017=30383 by decide,show shortcutSlope 6 72017=27 by decide]
    ring
  have hl := clockFourTernaryOne_iterateLabel hp 10 (8002+9216*j)
  have hu := clockFourTernaryOne_iterateLabel hp 6 (9*(8002+9216*j)-1)
  rw [low] at hl
  rw [up] at hu
  have donor := TriplingInitialInterval38.initial_interval hp hw below
    (show 0<1900+2187*j by omega)
    ((show 38*(1900+2187*j)<96022+110592*j by omega).trans_le (small _))
  exact hu.symm.trans (gate.symm.trans (hl.trans donor))

/-- An explicit ternary slice closes at every binary depth, outside the two stated helper charges. -/
theorem triplingClockFour_ternaryOne_deepParent {P : ℕ→Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ→ℕ}
    (hw : TriplingRaisedWeightCompatible W) (k : ℕ) (hk : k%3=1)
    (deep : 32 ∣ 34+81*k)
    (h1 : (8002+9216*(k/12))%4782969≠1) (hm : (8002+9216*(k/12))%4782969≠4782952)
    (below : TriplingAgreementBelowWith W P (3862+9216*k)) :
    P (3862+9216*k) ↔ P (9*(3862+9216*k)-1) := by
  let j := k/12
  have ek : k=10+12*j := by dsimp [j]; omega
  have upper : P (1223+2916*k) ↔ P 1 := by
    have ep : 3862+9216*k=96022+110592*j := by omega
    have eu : 1223+2916*k=30383+34992*j := by omega
    rw [ep] at below
    rw [eu]
    exact triplingClockFour_ternaryOne_upperPaid hp hw j h1 hm below
  have hv : Odd (6517+15552*k) := ⟨3258+7776*k,by omega⟩
  have h := (triplingAgreement_iff_lowClockSecondaryWidthOne hp
    (d:=1) (δ:=0) (g:=3) (s:=4) (u:=1931+4608*k) (v:=6517+15552*k) (w:=611+1458*k)
    (by decide) (by decide) (by decide) (by decide) hv (by omega) (by omega)
    (by decide) (by decide)).mpr
  have labels := upper.trans (TriplingDepthOneClockFour.lower_deep hp hw k deep below).symm
  rw [show 1223+2916*k=1+2*(611+1458*k) by omega] at labels
  simpa only [show 2^1*(1931+4608*k)=3862+9216*k by omega] using h labels

#print axioms triplingClockFour_ternaryOne_upperPaid
#print axioms triplingClockFour_ternaryOne_deepParent
end CollatzConjecture
