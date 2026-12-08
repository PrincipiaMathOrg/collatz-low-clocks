import Collatz.Ledger.TriplingPositiveTailLowGap

namespace CollatzConjecture

open Function

private theorem gapFold_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {i x y : ℕ} (h : shortcutStep^[i] x = y) : P x ↔ P y := by
  subst y
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem gapFold_phase_iff {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (w : ℕ) :
    (P (4 * w) ↔ P (12 * w + 2)) ↔ (P w ↔ P (9 * w + 2)) := by
  have hL : shortcutStep^[2] (4 * w) = w := shortcutFork_halvings 2 w
  have hR : shortcutStep^[2] (12 * w + 2) = 9 * w + 2 := by
    rw [show 12 * w + 2 = 2 + 2 ^ 2 * (3 * w) by ring, shortcutIterate_add_pow,
      show shortcutStep^[2] 2 = 2 by decide, show shortcutSlope 2 2 = 3 by decide]
    ring
  exact iff_congr (gapFold_label hp hL) (gapFold_label hp hR)

def triplingGapTwoFoldStep (w : ℕ) : ℕ := (81 * w + 11) / 64

def triplingGapTwoFoldHelper (w : ℕ) : ℕ := (3 * w + 1) / 16

theorem triplingGapTwoFold_arithmetic {w : ℕ} (hw : w % 64 = 37) :
    let t := triplingGapTwoFoldHelper w
    let z := triplingGapTwoFoldStep w
    16 * t = 3 * w + 1 ∧ t % 4 = 3 ∧ 27 * t = 4 * z + 1 ∧ z % 81 = 47 ∧
      64 * (17 * z + 11) = 81 * (17 * w + 11) := by
  dsimp only [triplingGapTwoFoldHelper, triplingGapTwoFoldStep]
  omega

theorem triplingGapTwoFold_helperResidue {w : ℕ} (h27 : w % 27 = 20) (hw : w % 64 = 37) :
    triplingGapTwoFoldHelper w % 81 = 19 := by
  have hrep : 16 * triplingGapTwoFoldHelper w = 61 + 81 * (w / 27) := by
    have h := (triplingGapTwoFold_arithmetic hw).1
    omega
  have hm : Nat.ModEq 81 (16 * triplingGapTwoFoldHelper w) (16 * 19) := by
    change (16 * triplingGapTwoFoldHelper w) % 81 = 61
    rw [hrep]
    omega
  exact hm.cancel_left_of_coprime (by decide : Nat.Coprime 81 16)

/-- Pay at the admissible cofactor of an odd gap-two arm. The two outer phase
adjacencies are free and the middle phase becomes a single new gap-two pair. -/
theorem triplingGapTwo_iff_fold {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} {b w : ℕ} (h27 : w % 27 = 20) (hw : w % 64 = 37)
    (hbudget : W (triplingGapTwoFoldHelper w) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    let z := triplingGapTwoFoldStep w
    (P w ↔ P (9 * w + 2)) ↔ (P z ↔ P (9 * z + 2)) := by
  let t := triplingGapTwoFoldHelper w
  let z := triplingGapTwoFoldStep w
  obtain ⟨ht, ht4, hz, _, _⟩ := triplingGapTwoFold_arithmetic hw
  have ht81 := triplingGapTwoFold_helperResidue h27 hw
  change 16 * t = 3 * w + 1 at ht
  change t % 4 = 3 at ht4
  change 27 * t = 4 * z + 1 at hz
  change t % 81 = 19 at ht81
  have hpos : 0 < t := by omega
  have hoddL : ¬ Even w := by rw [Nat.even_iff]; omega
  have hoddR : ¬ Even (9 * w + 2) := by rw [Nat.even_iff]; omega
  have hL : shortcutStep w = 2 ^ 3 * t := by
    rw [shortcutStep, ite_eq_right hoddL]
    omega
  have hR : shortcutStep (9 * w + 2) = 2 ^ 3 * (9 * t) - 1 := by
    rw [shortcutStep, ite_eq_right hoddR]
    omega
  have hPL : P w ↔ P t := by
    have h := hp w
    rw [hL] at h
    exact h.trans (gapFold_label hp (shortcutFork_halvings 3 t))
  have hPR : P (9 * w + 2) ↔ P (243 * t - 1) := by
    have h := hp (9 * w + 2)
    rw [hR] at h
    have hodd := adaptive_odd_shift 3 (9 * t) (by positivity)
    rw [show 3 ^ 3 * (9 * t) = 243 * t by ring] at hodd
    exact h.trans (gapFold_label hp hodd)
  have hpay : P t ↔ P (9 * t - 1) := hbelow t hpos (by omega) hbudget
  have hfreeL : P (9 * t - 1) ↔ P (27 * t - 1) := by
    simpa only [show 3 * (9 * t) = 27 * t by ring] using
      (adaptive_free_phase hp (x := 9 * t) (by omega))
  have hfreeR : P (81 * t - 1) ↔ P (243 * t - 1) := by
    simpa only [show 3 * (81 * t) = 243 * t by ring] using
      (adaptive_free_phase hp (x := 81 * t) (by omega))
  have hmid : (P (27 * t - 1) ↔ P (81 * t - 1)) ↔ (P z ↔ P (9 * z + 2)) := by
    rw [show 27 * t - 1 = 4 * z by omega, show 81 * t - 1 = 12 * z + 2 by omega]
    exact gapFold_phase_iff hp z
  exact (iff_congr (hPL.trans (hpay.trans hfreeL)) (hPR.trans hfreeR.symm)).trans hmid

private theorem gapFold_transferDiv {w n : ℕ} (h : 64 ^ (n + 1) ∣ 17 * w + 11) :
    w % 64 = 37 ∧ 64 ^ n ∣ 17 * triplingGapTwoFoldStep w + 11 := by
  obtain ⟨u, hu⟩ := h
  have hu' : 17 * w + 11 = 64 * (64 ^ n * u) := by rw [hu, pow_succ]; ring
  have hm : (17 * w + 11) % 64 = 0 := by rw [hu']; omega
  have hw : w % 64 = 37 := by omega
  have hmetric := (triplingGapTwoFold_arithmetic hw).2.2.2.2
  rw [hu', mul_left_comm 81 64 (64 ^ n * u)] at hmetric
  have hDiv : 17 * triplingGapTwoFoldStep w + 11 = 81 * (64 ^ n * u) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 64) hmetric
  exact ⟨hw, 81 * u, by rw [hDiv]; ring⟩

/-- Each usable fold consumes exactly six binary exponents of the signed affine metric. -/
theorem triplingGapTwoFold_metric {w n : ℕ} (h : 64 ^ n ∣ 17 * w + 11) :
    64 ^ n * (17 * (triplingGapTwoFoldStep^[n] w) + 11) = 81 ^ n * (17 * w + 11) := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
      obtain ⟨hw, hd⟩ := gapFold_transferDiv h
      have hm := (triplingGapTwoFold_arithmetic hw).2.2.2.2
      rw [iterate_succ_apply]
      calc
        _ = 64 * (64 ^ n * (17 * (triplingGapTwoFoldStep^[n] (triplingGapTwoFoldStep w)) + 11)) := by
          rw [pow_succ]
          ring
        _ = 64 * (81 ^ n * (17 * triplingGapTwoFoldStep w + 11)) := by rw [ih hd]
        _ = 81 ^ n * (64 * (17 * triplingGapTwoFoldStep w + 11)) := by ring
        _ = _ := by rw [hm, pow_succ]; ring

/-- The metric selects all required odd folds. Only their strict comparison prices remain to check. -/
theorem triplingGapTwo_iff_iteratedFold {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} {b w n : ℕ} (h27 : w % 27 = 20) (hdiv : 64 ^ n ∣ 17 * w + 11)
    (hbudget : ∀ i < n, W (triplingGapTwoFoldHelper (triplingGapTwoFoldStep^[i] w)) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    let z := triplingGapTwoFoldStep^[n] w
    (P w ↔ P (9 * w + 2)) ↔ (P z ↔ P (9 * z + 2)) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
      obtain ⟨hw, hd⟩ := gapFold_transferDiv hdiv
      have hbudget0 := hbudget 0 (Nat.zero_lt_succ n)
      simp only [iterate_zero, id_eq] at hbudget0
      have hz81 := (triplingGapTwoFold_arithmetic hw).2.2.2.1
      have hz27 : triplingGapTwoFoldStep w % 27 = 20 := by omega
      change (P w ↔ P (9 * w + 2)) ↔
        (P (triplingGapTwoFoldStep^[n + 1] w) ↔ P (9 * (triplingGapTwoFoldStep^[n + 1] w) + 2))
      rw [iterate_succ_apply]
      refine (triplingGapTwo_iff_fold hp h27 hw hbudget0 hbelow).trans (ih hz27 hd ?_)
      intro i hi
      simpa only [iterate_succ_apply] using hbudget (i + 1) (Nat.succ_lt_succ hi)

private theorem gapFold_endResidue {w n : ℕ} (h27 : w % 27 = 20) (hdiv : 64 ^ n ∣ 17 * w + 11) :
    (triplingGapTwoFoldStep^[n] w) % 27 = 20 := by
  induction n generalizing w with
  | zero => exact h27
  | succ n ih =>
      obtain ⟨hw, hd⟩ := gapFold_transferDiv hdiv
      have h81 := (triplingGapTwoFold_arithmetic hw).2.2.2.1
      rw [iterate_succ_apply]
      exact ih (by omega) hd

private theorem gapFold_monoClock (w : ℕ) : Monotone (fun i => triplingGapTwoFoldStep^[i] w) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [iterate_succ_apply']
  unfold triplingGapTwoFoldStep
  omega

private theorem gapFold_initialResidue {j v w : ℕ} (hj : 1 ≤ j)
    (hz : 3 ^ (j + 2) * v = 4 * w + 1) : w % 27 = 20 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [show k + 1 + 2 = k + 3 by omega, pow_add, show (3 : ℕ) ^ 3 = 27 by decide,
    mul_assoc, mul_left_comm (3 ^ k) 27 v] at hz
  omega

/-- The terminal quarter helper bounds the size of all intermediate helpers.
At a fully charged target the global rank cap pays for the complete chain. -/
theorem triplingAgreement_of_G10FoldEvenQuarter_atFullBudget {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {W : ℕ → ℕ} {b j v w n c : ℕ}
    (hcap : ∀ x, W x ≤ 1048576 * x) (htarget : W b = 1048576 * b)
    (hb : b % 18432 = 5221) (hj : 1 ≤ j) (hv : Odd v)
    (hS : 9 * b + 115 = 1024 * (2 ^ j * v)) (hz : 3 ^ (j + 2) * v = 4 * w + 1)
    (hdiv : 64 ^ n ∣ 17 * w + 11) (hw : (triplingGapTwoFoldStep^[n] w) % 8 = 2)
    (hc : 3 * (triplingGapTwoFoldStep^[n] w) + 2 = 8 * c) (hprice : c < b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  let z := triplingGapTwoFoldStep^[n] w
  change z % 8 = 2 at hw
  change 3 * z + 2 = 8 * c at hc
  have h27 := gapFold_initialResidue hj hz
  have hz27 : z % 27 = 20 := gapFold_endResidue h27 hdiv
  have hc81 := triplingG10_evenQuarterResidue (j := 1) (v := (4 * z + 1) / 27) (by decide)
    (by omega : 3 ^ (1 + 2 : ℕ) * ((4 * z + 1) / 27) = 4 * z + 1) hc
  have hcheap {x : ℕ} (hx : x ≤ c) : W x < W b := by
    rw [htarget]
    exact (hcap x).trans_lt (Nat.mul_lt_mul_of_pos_left (hx.trans_lt hprice) (by decide))
  have hfold : ∀ i < n, W (triplingGapTwoFoldHelper (triplingGapTwoFoldStep^[i] w)) < W b := by
    intro i hi
    have hsize : triplingGapTwoFoldStep^[i] w ≤ z := gapFold_monoClock w hi.le
    apply hcheap
    unfold triplingGapTwoFoldHelper
    omega
  have hlast : P z ↔ P (9 * z + 2) :=
    (triplingGapTwo_iff_evenQuarter hp hw hc).mpr (hbelow c (by omega) (by omega) (hcheap le_rfl))
  exact (triplingG10_gapTwo_iff hp hb hv hS hz).mpr
    ((triplingGapTwo_iff_iteratedFold hp h27 hdiv hfold hbelow).mpr hlast)

/-- Rank-saturated coverage is independent of charges at the individual helpers. -/
def TriplingG10FoldEvenQuarterCovered (b : ℕ) : Prop :=
  b % 18432 = 5221 ∧ ∃ j v w n c, 1 ≤ j ∧ Odd v ∧
    9 * b + 115 = 1024 * (2 ^ j * v) ∧ 3 ^ (j + 2) * v = 4 * w + 1 ∧
    64 ^ n ∣ 17 * w + 11 ∧ (triplingGapTwoFoldStep^[n] w) % 8 = 2 ∧
    3 * (triplingGapTwoFoldStep^[n] w) + 2 = 8 * c ∧ c < b

theorem triplingAgreement_of_G10FoldEvenQuarterCovered {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (htarget : W b = 1048576 * b) (h : TriplingG10FoldEvenQuarterCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨hb, j, v, w, n, c, hj, hv, hS, hz, hdiv, hw, hc, hprice⟩ := h
  exact triplingAgreement_of_G10FoldEvenQuarter_atFullBudget hp hW.2.1 htarget hb hj hv hS hz
    hdiv hw hc hprice hbelow

/-- The dyadic cofactor of the metric selects the exit without tracing intermediate arms. -/
theorem triplingGapTwoFold_terminal_iff {w n u : ℕ} (hm : 17 * w + 11 = 64 ^ n * u) :
    (triplingGapTwoFoldStep^[n] w) % 8 = 2 ↔ u % 8 = 5 := by
  have hmetric := triplingGapTwoFold_metric (w := w) (n := n) ⟨u, hm⟩
  rw [hm, mul_left_comm (81 ^ n)] at hmetric
  have hu : 17 * (triplingGapTwoFoldStep^[n] w) + 11 = 81 ^ n * u :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (64 : ℕ) ^ n) hmetric
  have h81 : (81 : ℕ) ^ n % 8 = 1 := by
    rw [Nat.pow_mod, show (81 : ℕ) % 8 = 1 by decide, one_pow, show (1 : ℕ) % 8 = 1 by decide]
  have hmod := congrArg (fun x : ℕ => x % 8) hu
  change (17 * (triplingGapTwoFoldStep^[n] w) + 11) % 8 = (81 ^ n * u) % 8 at hmod
  rw [Nat.mul_mod, h81, one_mul, Nat.mod_mod] at hmod
  omega

/-- A single inequality in the fold count and initial odd run bounds the
terminal helper for every positive cofactor. -/
theorem triplingG10Fold_evenQuarterPrice {b j v w n c : ℕ} (hv : 0 < v)
    (hS : 9 * b + 115 = 1024 * (2 ^ j * v)) (hz : 3 ^ (j + 2) * v = 4 * w + 1)
    (hdiv : 64 ^ n ∣ 17 * w + 11) (hc : 3 * (triplingGapTwoFoldStep^[n] w) + 2 = 8 * c)
    (hrate : 4131 * 81 ^ n * 3 ^ j + 729 * 81 ^ n + 62596 * 64 ^ n < 557056 * 64 ^ n * 2 ^ j) :
    c < b := by
  let A := (64 : ℕ) ^ n
  let B := (81 : ℕ) ^ n
  let z := triplingGapTwoFoldStep^[n] w
  change 3 * z + 2 = 8 * c at hc
  change 4131 * B * 3 ^ j + 729 * B + 62596 * A < 557056 * A * 2 ^ j at hrate
  have hm : A * (17 * z + 11) = B * (17 * w + 11) := triplingGapTwoFold_metric hdiv
  have hc' : 544 * c = 12 * (17 * z + 11) + 4 := by omega
  have hw' : 12 * (17 * w + 11) = 459 * (3 ^ j * v) + 81 := by
    rw [pow_add, show (3 : ℕ) ^ 2 = 9 by decide, mul_assoc, mul_left_comm (3 ^ j) 9 v] at hz
    omega
  have hLeft : (4896 * A) * c + 62560 * A =
      4131 * B * (3 ^ j * v) + (729 * B + 62596 * A) := calc
    _ = 9 * (A * (544 * c)) + 62560 * A := by ring
    _ = 9 * (A * (12 * (17 * z + 11) + 4)) + 62560 * A := by rw [hc']
    _ = 9 * (12 * (A * (17 * z + 11))) + 62596 * A := by ring
    _ = 9 * (12 * (B * (17 * w + 11))) + 62596 * A := by rw [hm]
    _ = 9 * (B * (12 * (17 * w + 11))) + 62596 * A := by ring
    _ = _ := by rw [hw']; ring
  have hRight : (4896 * A) * b + 62560 * A = 557056 * A * (2 ^ j * v) := calc
    _ = (544 * A) * (9 * b + 115) := by ring
    _ = _ := by rw [hS]; ring
  have hv' : 729 * B + 62596 * A ≤ (729 * B + 62596 * A) * v := by
    have hv1 : 1 ≤ v := hv
    simpa only [mul_one] using Nat.mul_le_mul_left (729 * B + 62596 * A) hv1
  have hbound : 4131 * B * (3 ^ j * v) + ((729 * B + 62596 * A) * v) <
      557056 * A * (2 ^ j * v) := by
    simpa only [add_mul, mul_assoc, add_assoc] using Nat.mul_lt_mul_of_pos_right hrate hv
  have hlt := (Nat.add_le_add_left hv' (4131 * B * (3 ^ j * v))).trans_lt hbound
  rw [← hLeft, ← hRight] at hlt
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right hlt)

theorem triplingG10FoldEvenQuarterCovered_of_metric {b j v w n u : ℕ}
    (hb : b % 18432 = 5221) (hj : 1 ≤ j) (hv : Odd v)
    (hS : 9 * b + 115 = 1024 * (2 ^ j * v)) (hz : 3 ^ (j + 2) * v = 4 * w + 1)
    (hm : 17 * w + 11 = 64 ^ n * u) (hu : u % 8 = 5)
    (hrate : 4131 * 81 ^ n * 3 ^ j + 729 * 81 ^ n + 62596 * 64 ^ n < 557056 * 64 ^ n * 2 ^ j) :
    TriplingG10FoldEvenQuarterCovered b := by
  let z := triplingGapTwoFoldStep^[n] w
  let c := (3 * z + 2) / 8
  have hw : z % 8 = 2 := (triplingGapTwoFold_terminal_iff hm).mpr hu
  have hc : 3 * z + 2 = 8 * c := by dsimp only [c]; omega
  have hdiv : 64 ^ n ∣ 17 * w + 11 := ⟨u, hm⟩
  exact ⟨hb, j, v, w, n, c, hj, hv, hS, hz, hdiv, hw, hc,
    triplingG10Fold_evenQuarterPrice hv.pos hS hz hdiv hc hrate⟩

/-- At odd run one, this progression requires an odd fold before the quarter-step. -/
theorem triplingG10FoldEvenQuarterCovered_mod1019215872 {b : ℕ} (hb : b % 1019215872 = 757191781) :
    TriplingG10FoldEvenQuarterCovered b := by
  let k := b / 1019215872
  have hb' : b = 757191781 + 1019215872 * k := by
    simpa only [k, hb] using (Nat.mod_add_div b 1019215872).symm
  let v := 3327503 + 4478976 * k
  let w := 22460645 + 30233088 * k
  let u := 5966109 + 8030664 * k
  have hv : Odd v := by rw [Nat.odd_iff]; dsimp only [v]; omega
  have hS : 9 * b + 115 = 1024 * (2 ^ (1 : ℕ) * v) := by rw [hb']; dsimp only [v]; omega
  have hz : 3 ^ (1 + 2 : ℕ) * v = 4 * w + 1 := by dsimp only [v, w]; omega
  have hm : 17 * w + 11 = 64 ^ (1 : ℕ) * u := by dsimp only [w, u]; omega
  apply triplingG10FoldEvenQuarterCovered_of_metric (by omega) (by decide) hv hS hz hm _ (by decide)
  dsimp only [u]
  omega

#print axioms triplingGapTwoFold_arithmetic
#print axioms triplingGapTwoFold_helperResidue
#print axioms triplingGapTwo_iff_fold
#print axioms triplingGapTwoFold_metric
#print axioms triplingGapTwo_iff_iteratedFold
#print axioms triplingAgreement_of_G10FoldEvenQuarter_atFullBudget
#print axioms triplingAgreement_of_G10FoldEvenQuarterCovered
#print axioms triplingGapTwoFold_terminal_iff
#print axioms triplingG10Fold_evenQuarterPrice
#print axioms triplingG10FoldEvenQuarterCovered_of_metric
#print axioms triplingG10FoldEvenQuarterCovered_mod1019215872

end CollatzConjecture
