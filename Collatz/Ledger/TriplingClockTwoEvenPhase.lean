import Collatz.Ledger.TriplingPositiveTailLowGap
import Collatz.Ledger.TriplingClockFortyFiveShallow

namespace CollatzConjecture

open Function

private theorem clockTwoEvenPhaseLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

def triplingClockTwoQ (x : ℕ) : ℕ := 9 * x - 1

private theorem clockTwo_evenPhaseQIterate {x : ℕ} (hx : 0 < x) :
    ∀ n : ℕ, 0 < (triplingClockTwoQ^[n]) x ∧
      8 * (triplingClockTwoQ^[n]) x + 9 ^ n = 9 ^ n * (8 * x) + 1 := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    obtain ⟨hpos, he⟩ := ih
    rw [iterate_succ_apply']
    constructor
    · change 0 < 9 * (triplingClockTwoQ^[n]) x - 1
      omega
    · let y := (triplingClockTwoQ^[n]) x
      change 8 * (9 * y - 1) + 9 ^ (n + 1) = 9 ^ (n + 1) * (8 * x) + 1
      calc
        _ = 9 * (8 * y + 9 ^ n) - 8 := by rw [pow_succ']; omega
        _ = _ := by
          change 8 * y + 9 ^ n = 9 ^ n * (8 * x) + 1 at he
          rw [he, mul_add, pow_succ', mul_assoc 9 (9 ^ n) (8 * x), mul_one]
          omega

/-- For any even phase at upper clock two, the ordinary labels reduce to
the cofactor of the first odd step and its iterated comparison map. -/
theorem triplingClockTwo_evenPhaseQCoordinates {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {d n u v : ℕ}
    (hphase : 2 * n = d + 2 ∨ 2 * n = d + 3)
    (hshape : 3 ^ (2 * n) * u = 1 + 4 * v) (hv : Odd v) :
    ∃ x : ℕ, 3 * u + 1 = 8 * x ∧
      (P (2 ^ d * u) ↔ P x) ∧
      (P (9 * (2 ^ d * u) - 1) ↔ P ((triplingClockTwoQ^[n]) x)) := by
  have hpow : (3 : ℕ) ^ (2 * n) = 9 ^ n := by rw [pow_mul]; rfl
  have hm (m : ℕ) : (9 : ℕ) ^ m % 8 = 1 := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
  have hu8 : u % 8 = 5 := by
    have he := congrArg (· % 8) hshape
    change (3 ^ (2 * n) * u) % 8 = (1 + 4 * v) % 8 at he
    rw [hpow, Nat.mul_mod, hm n, one_mul, Nat.mod_mod] at he
    have hv2 := Nat.odd_iff.mp hv
    omega
  have hu : 0 < u := by omega
  let k := u / 8
  let x := 2 + 3 * k
  have hu' : u = 5 + 2 ^ 3 * k := by
    rw [← hu8]
    exact (Nat.mod_add_div u 8).symm
  have hx : 3 * u + 1 = 8 * x := by rw [hu']; dsimp only [x]; omega
  have hL : shortcutStep^[3] u = x := by
    rw [hu', shortcutIterate_add_pow, show shortcutStep^[3] 5 = 2 by decide,
      show shortcutSlope 3 5 = 3 by decide]
  have hupper := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 2) hphase
    (show 3 ^ (2 * n) * u = 1 + 2 ^ 2 * v from hshape)
  have hv' : 2 * shortcutStep v = 3 * v + 1 := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]
    have hv2 := Nat.odd_iff.mp hv
    omega
  have hf : 8 * shortcutStep v + 9 ^ n = 9 ^ n * (8 * x) + 1 := by
    calc
      _ = 3 * (9 ^ n * u) + 1 + 9 ^ n := by rw [← hpow, hshape]; omega
      _ = 9 ^ n * (3 * u + 1) + 1 := by ring
      _ = _ := by rw [hx]
  have hQ := (clockTwo_evenPhaseQIterate (by dsimp only [x]; positivity : 0 < x) n).2
  have hR : shortcutStep v = (triplingClockTwoQ^[n]) x := by omega
  exact ⟨x, hx, (clockTwoEvenPhaseLabel hp (shortcutFork_halvings d u)).trans
    (clockTwoEvenPhaseLabel hp hL), hupper.trans ((hp v).trans (by rw [hR]))⟩

/-- The offset four commutes through one shortcut as offset two. -/
theorem shortcutStep_nine_add_four (a : ℕ) :
    shortcutStep (9 * a + 4) = 9 * shortcutStep a + 2 := by
  by_cases he : a % 2 = 0
  · have ht : (9 * a + 4) % 2 = 0 := by omega
    simp only [shortcutStep, Nat.even_iff, ite_eq_left he, ite_eq_left ht]
    omega
  · have ht : (9 * a + 4) % 2 ≠ 0 := by omega
    simp only [shortcutStep, Nat.even_iff, ite_eq_right he, ite_eq_right ht]
    omega

/-- On the even cofactor branch at depth one and phase four, one smaller
comparison at the half cofactor leaves a gap-two label. -/
theorem triplingClockTwo_fourEvenGap {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (hpaid : P (1 + 27 * k) ↔ P (9 * (1 + 27 * k) - 1)) :
    let b := 10 + 288 * k
    let z := shortcutStep (9 * (1 + 27 * k) - 1)
    (P b ↔ P (9 * b - 1)) ↔ (P z ↔ P (9 * z + 2)) := by
  let c := 1 + 27 * k
  let u := 5 + 144 * k
  let v := 101 + 2916 * k
  let b := 10 + 288 * k
  have hshape : 3 ^ (2 * 2) * u = 1 + 4 * v := by dsimp only [u, v]; norm_num; omega
  have hodd : Odd v := Nat.odd_iff.mpr (by dsimp only [v]; omega)
  obtain ⟨x, hx, hL, hR⟩ := triplingClockTwo_evenPhaseQCoordinates hp
    (d := 1) (n := 2) (Or.inr (by decide)) hshape hodd
  have hx' : x = 2 * c := by dsimp only [u, c] at *; omega
  have hb : 2 ^ 1 * u = b := by dsimp only [u, b]; norm_num; omega
  have hQ : (triplingClockTwoQ^[2]) x = 2 ^ 1 * (9 * (9 * c - 1) + 4) := by
    rw [hx', iterate_succ_apply', iterate_one]
    dsimp only [triplingClockTwoQ]
    have hc : 0 < c := by dsimp only [c]; positivity
    omega
  rw [hb, hx'] at hL
  rw [hb, hQ] at hR
  have hleft := hL.trans ((clockTwoEvenPhaseLabel hp (shortcutFork_halvings 1 c)).trans
    (hpaid.trans (hp _)))
  have hright := hR.trans ((clockTwoEvenPhaseLabel hp (shortcutFork_halvings 1 (9 * (9 * c - 1) + 4))).trans (hp _))
  rw [shortcutStep_nine_add_four] at hright
  exact iff_congr hleft hright

/-- The quarter terminal matches a second affordable comparison, with both
strict prices expressed at the original base. -/
theorem triplingAgreement_of_clockTwoFourQuarterPrices {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (hfirst : W (82 + 432 * j) < W (874 + 4608 * j))
    (hsecond : W (415 + 2187 * j) < W (874 + 4608 * j))
    (hbelow : TriplingAgreementBelowWith W P (874 + 4608 * j)) :
    P (874 + 4608 * j) ↔ P (9 * (874 + 4608 * j) - 1) := by
  have hpaid := hbelow (82 + 432 * j) (by omega) (by omega) hfirst
  have ht := triplingClockTwo_fourEvenGap hp (3 + 16 * j) (by
    simpa only [show 1 + 27 * (3 + 16 * j) = 82 + 432 * j by ring] using hpaid)
  dsimp only at ht
  rw [show 10 + 288 * (3 + 16 * j) = 874 + 4608 * j by ring,
    show 1 + 27 * (3 + 16 * j) = 82 + 432 * j by ring] at ht
  have hz : shortcutStep (9 * (82 + 432 * j) - 1) = 1106 + 5832 * j := by
    rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  rw [hz] at ht
  apply ht.mpr
  apply (triplingGapTwo_iff_evenQuarter hp (w := 1106 + 5832 * j)
    (c := 415 + 2187 * j) (by omega) (by omega)).mpr
  exact hbelow _ (by omega) (by omega) hsecond

def TriplingClockTwoFourQuarterCovered (b : ℕ) : Prop :=
  ∃ j : ℕ, b = 874 + 4608 * j ∧ j % 3 ≠ 0 ∧
    (j % 8 = 1 ∨ j % 8 = 5 ∨ j % 8 = 7)

theorem triplingAgreement_of_clockTwoFourQuarterCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingClockTwoFourQuarterCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨j, rfl, hj3, hj8⟩ := hc
  have hfirst : W (82 + 432 * j) = 82 + 432 * j := by
    apply triplingEvenHelper_weight_of_residues hW (by omega) (by omega) (by omega) <;> omega
  have hsecond : W (415 + 2187 * j) = 415 + 2187 * j := by
    apply triplingEvenHelper_weight_of_residues hW
    · rcases hj8 with h | h | h <;> omega
    · rcases hj8 with h | h | h <;> omega
    · rcases hj8 with h | h | h <;> omega
    · omega
    · omega
  have hb := (extendedTriplingWeight_ge (874 + 4608 * j)).trans (hW.1 _)
  apply triplingAgreement_of_clockTwoFourQuarterPrices hp j _ _ hbelow
  · rw [hfirst]; exact (show 82 + 432 * j < 874 + 4608 * j by omega).trans_le hb
  · rw [hsecond]; exact (show 415 + 2187 * j < 874 + 4608 * j by omega).trans_le hb

#print axioms triplingClockTwo_evenPhaseQCoordinates
#print axioms shortcutStep_nine_add_four
#print axioms triplingClockTwo_fourEvenGap
#print axioms triplingAgreement_of_clockTwoFourQuarterCovered

end CollatzConjecture
