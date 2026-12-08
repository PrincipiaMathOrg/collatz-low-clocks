import Collatz.Ledger.TriplingAffineCofactorCharts
import Collatz.Ledger.TriplingPositiveClockOffset

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private def eightyOneFamily : TriplingAffineCofactorFamily :=
  ⟨81, 79, 2 ^ 30, 3, 0, 9, 0⟩

private def eightyOneChart : TriplingAffineCofactorChart :=
  ⟨1, 0, [⟨712, 1, 0, 0, false, 1, 1, true⟩, ⟨364428, 10, 0, 2, false, 0, 9, true⟩, ⟨25624, 3, 2, 0, true, 7, 0, true⟩, ⟨91053, 8, 0, 2, false, 3, 8, true⟩, ⟨182097, 9, 0, 2, false, 2, 3, true⟩], (9, 1)⟩

private theorem eightyOneChart_checked : eightyOneChart.checked eightyOneFamily = true := by
  decide

/-- The first positive phase at ternary residue 79 joins the full-cap window. -/
theorem triplingLateClockEightyOne_lowPhase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b s : ℕ} (ho : Odd s) (hres : s % 81 = 79) (hprice : 2 ^ 30 * s ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 * s) ↔ P (9 * s) := by
  have hidx : 0 = (s / 81) % 2 := by
    have hs := Nat.mod_add_div s 81
    have hodd := Nat.odd_iff.mp ho
    omega
  exact triplingAgreement_of_affineCofactorChart hp hW eightyOneChart_checked hres hidx hprice hbelow

private theorem eightyOneLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {l x y : ℕ} (h : shortcutStep^[l] x = y) : P x ↔ P y := by
  subst y
  induction l with
  | zero => rfl
  | succ l ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The entire binary-depth-one cofactor progression at clock 81. -/
theorem triplingLateClockEightyOneValuationOne {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hres : w % 729 = 693) (hval : w % 4 = 2) (hprice : 2 ^ 26 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w + 4) ↔ P (54 * w + 1) := by
  let j := w / 729
  let s := 79 + 162 * (j / 4)
  have hj : w = 693 + 729 * j := by dsimp [j]; have := Nat.mod_add_div w 729; omega
  have hmod4 : j % 4 = 1 := by omega
  have hw : w = 18 * s := by dsimp only [s]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp [s]; omega)
  have hsRes : s % 81 = 79 := by
    rw [show s = 79 + 81 * (2 * (j / 4)) by dsimp [s]; omega, Nat.add_mul_mod_self_left]
  have hsMin : 79 ≤ s := by dsimp [s]; omega
  have hcost : 2 ^ 30 * s ≤ b :=
    (show 2 ^ 30 * s ≤ 2 ^ 26 * w by omega).trans hprice
  have hlow := triplingLateClockEightyOne_lowPhase hp hW hsOdd hsRes hcost hbelow
  have hwindowPrice : 1048576 * triplingPositiveSmallPhaseBase s (10 - 1) < W b := by
    have hbase : triplingPositiveSmallPhaseBase s (10 - 1) = 1 + 648 * s := by
      change 1 + 24 * (3 ^ 3 * s) = _
      ring
    rw [hbase]
    exact (show 1048576 * (1 + 648 * s) < 2 ^ 30 * s by omega).trans_le
      (hcost.trans ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have hwindow := triplingPositive_smallPhaseCapWindow hp hW.2.1 hsOdd
    (by decide : 4 ≤ 4) (by decide : 4 < 10) hwindowPrice hbelow
  change P (9 * s) ↔ P (243 * s) at hwindow
  have hleft := eightyOneLabel hp (shortcutFork_halvings 2 (1 + 9 * s))
  rw [show 2 ^ 2 * (1 + 9 * s) = 2 * w + 4 by rw [hw]; ring] at hleft
  have hl := triplingRationalBridgePhase hp (n := 0) (E := 2) (i := 1) hsOdd (by decide)
  rw [pow_zero, one_mul] at hl
  change P (1 + 9 * s) ↔ P (3 * s) at hl
  have hrightStep : shortcutStep (54 * w + 1) = 2 ^ 1 * (1 + 729 * s) := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]
    omega
  have hright := (eightyOneLabel hp (l := 1) hrightStep).trans
    (eightyOneLabel hp (shortcutFork_halvings 1 (1 + 729 * s)))
  have hr := triplingRationalBridgePhase hp (n := 0) (E := 6) (i := 5) hsOdd (by decide)
  rw [pow_zero, one_mul] at hr
  change P (1 + 729 * s) ↔ P (243 * s) at hr
  exact (hleft.trans hl).trans (hlow.trans (hwindow.trans (hright.trans hr).symm))

private def eightyLowFamily : TriplingAffineCofactorFamily :=
  ⟨2187, 292, 2 ^ 29, 2, 9, 54, 29⟩

private def eightyLowCharts : List TriplingAffineCofactorChart := [
  ⟨1, 1, [⟨423630, 10, 0, 4, false, 0, 8, true⟩, ⟨847179, 11, 0, 4, false, 3, 4, true⟩, ⟨54165510, 17, 0, 4, true, 11, 17, true⟩], (15, 0)⟩,
  ⟨2, 2, [⟨398529, 10, 0, 2, true, 0, 7, true⟩, ⟨199269, 9, 0, 2, true, 3, 2, true⟩, ⟨398547, 10, 0, 3, true, 1, 2, true⟩, ⟨199287, 9, 0, 3, true, 3, 2, true⟩, ⟨24867, 6, 0, 4, false, 5, 2, true⟩, ⟨796149, 11, 0, 4, false, 6, 11, true⟩, ⟨37333, 5, 1, 0, false, 11, 5, true⟩, ⟨74665, 6, 1, 0, false, 2, 3, true⟩, ⟨111997, 5, 2, 0, false, 2, 1, true⟩], (2, 0)⟩,
  ⟨3, 0, [⟨25299, 11, 0, 3, true, 3, 10, true⟩, ⟨12663, 10, 0, 3, true, 3, 2, true⟩, ⟨12474, 10, 0, 4, false, 5, 5, true⟩, ⟨49899, 12, 0, 1, true, 4, 6, true⟩, ⟨99801, 13, 0, 2, true, 1, 2, true⟩, ⟨42121, 7, 3, 0, true, 13, 7, true⟩, ⟨37441, 10, 1, 0, true, 0, 3, true⟩], (9, 3)⟩
]

private theorem eightyLowCharts_checked : eightyLowCharts.all (·.checked eightyLowFamily) = true := by
  decide

private theorem eightyLowCharts_find : ∀ i : Fin 8, (292 + 2187 * i.val) % 8 ≠ 0 →
    (eightyLowCharts.any fun r => decide (r.index = i.val % 2 ^ r.precision ∧ 2 ^ r.precision ∣ 8)) = true := by
  decide

/-- The first three binary depths at clock 80 under the forced ternary residue. -/
theorem triplingLateClockEightyLowCharts_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hres : w % 2187 = 292) (h8 : w % 8 ≠ 0)
    (hprice : 2 ^ 29 * w ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w + 9) ↔ P (54 * w + 29) := by
  let n := w / 2187
  let i : Fin 8 := ⟨n % 8, Nat.mod_lt _ (by decide)⟩
  have hw : w = 292 + 2187 * n := by dsimp [n]; have := Nat.mod_add_div w 2187; omega
  have hmod8 : (292 + 2187 * i.val) % 8 = w % 8 := by
    have hs := Nat.mod_add_div n 8
    change (292 + 2187 * (n % 8)) % 8 = w % 8
    omega
  obtain ⟨r, hmem, hfind⟩ := List.any_eq_true.mp (eightyLowCharts_find i (by rwa [hmod8]))
  obtain ⟨hidx, hdvd⟩ := of_decide_eq_true hfind
  have hidx' : r.index = n % 2 ^ r.precision := by
    rw [hidx]
    exact Nat.mod_mod_of_dvd n hdvd
  exact triplingAgreement_of_affineCofactorChart hp hW ((List.all_eq_true.mp eightyLowCharts_checked) _ hmem)
    hres hidx' hprice hbelow

#print axioms triplingLateClockEightyOne_lowPhase
#print axioms triplingLateClockEightyOneValuationOne
#print axioms triplingLateClockEightyLowCharts_cofactor

end CollatzConjecture
