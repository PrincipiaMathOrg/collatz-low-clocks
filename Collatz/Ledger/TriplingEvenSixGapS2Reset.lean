import Collatz.Ledger.TriplingEvenSixGapNegativeExit
import Collatz.Ledger.TriplingPhaseSixThreeHighGap

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1400000

private theorem evenSixGapS2_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

def triplingEvenSixGapS2ResetBase (A : ℕ) : ℕ :=
  if A % 4 = 1 then (A - 1) / 4 else (3 * A - 1) / 4

/-- The exact secondary odd run followed by two shortcuts sends the third
minus-five exit to an upper gap-two label in both terminal parities. -/
theorem triplingEvenSixGapS2_reset {x l a : ℕ} (hx : x = 1 + 2 ^ l * a)
    (hl : 1 ≤ l) (ha : Odd a) :
    let z := triplingEvenSixGapS2ResetBase (3 ^ l * a)
    shortcutStep^[l + 2] (9 * x - 10) = 9 * z + 2 ∧
      4 * z ≤ 3 ^ (l + 1) * a ∧ z % 3 = 2 := by
  let A := 3 ^ l * a
  let z := triplingEvenSixGapS2ResetBase A
  have hrun : shortcutStep^[l] (9 * x - 10) = 9 * A - 1 := by
    have h := adaptive_odd_shift l (9 * a) (Nat.mul_pos (by decide) ha.pos)
    rw [show 2 ^ l * (9 * a) - 1 = 9 * x - 10 by
        rw [hx, mul_add, show (2 : ℕ) ^ l * (9 * a) = 9 * (2 ^ l * a) by ring]
        omega,
      show 3 ^ l * (9 * a) = 9 * A by dsimp [A]; ring] at h
    exact h
  have hA : Odd A := ((by decide : Odd (3 : ℕ)).pow).mul ha
  have hA2 := Nat.odd_iff.mp hA
  have hA3 : A % 3 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact (Nat.pow_dvd_pow 3 hl).trans (dvd_mul_right _ _)
  have hprice : 3 * A = 3 ^ (l + 1) * a := by dsimp [A]; rw [pow_succ']; ring
  change shortcutStep^[l + 2] (9 * x - 10) = 9 * z + 2 ∧
    4 * z ≤ 3 ^ (l + 1) * a ∧ z % 3 = 2
  rw [Nat.add_comm l 2, iterate_add_apply, hrun, ← hprice]
  by_cases h : A % 4 = 1
  · have he : A = 4 * z + 1 := by dsimp [z, triplingEvenSixGapS2ResetBase]; rw [ite_eq_left h]; omega
    have htwo : 9 * A - 1 = 2 ^ 2 * (9 * z + 2) := by omega
    rw [htwo, shortcutFork_halvings]
    exact ⟨rfl, by omega, by omega⟩
  · let u := A / 4
    have hmod : A % 4 = 3 := by omega
    have he : A = 4 * u + 3 := by dsimp [u]; omega
    have hz : z = 3 * u + 2 := by dsimp [z, triplingEvenSixGapS2ResetBase]; rw [ite_eq_right h, he]; omega
    have htwo : 9 * A - 1 = 2 ^ 1 * (18 * u + 13) := by omega
    have ho : Odd (18 * u + 13) := ⟨9 * u + 6, by omega⟩
    have hstep : shortcutStep (18 * u + 13) = 9 * z + 2 := by
      rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho), hz]
      omega
    rw [show (2 : ℕ) = 1 + 1 by decide, iterate_add_apply, htwo, shortcutFork_halvings,
      iterate_one, hstep]
    exact ⟨rfl, by omega, by omega⟩

private theorem evenSixGapS2_powerBudget {k j l : ℕ} (hk : j + 2 * l + 22 ≤ k) :
    2 ^ 15 * (3 ^ (k - 4) * 3 ^ (l + 5 + 2 * j)) ≤ 44 * (8 ^ j * 2 ^ (2 * k + l + 2)) := by
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hk
  have h3 : (3 : ℕ) ^ (k - 4) * 3 ^ (l + 5 + 2 * j) =
      3 ^ 23 * (27 ^ j * (27 ^ l * 3 ^ v)) := by
    rw [← pow_add, show k - 4 + (l + 5 + 2 * j) = 23 + 3 * j + 3 * l + v by omega]
    norm_num [pow_add, pow_mul, mul_assoc]
  have h2 : (2 : ℕ) ^ 15 * (2 ^ 31 * (32 ^ j * (32 ^ l * 4 ^ v))) =
      8 ^ j * 2 ^ (2 * k + l + 2) := by
    rw [show (32 : ℕ) = 2 ^ 5 by decide, show (4 : ℕ) = 2 ^ 2 by decide,
      show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  have hpow := Nat.mul_le_mul (by decide : (3 : ℕ) ^ 23 ≤ 44 * 2 ^ 31)
    (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : (27 : ℕ) ≤ 32) j)
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : (27 : ℕ) ≤ 32) l)
        (Nat.pow_le_pow_left (by decide : (3 : ℕ) ≤ 4) v)))
  calc
    _ = 2 ^ 15 * (3 ^ 23 * (27 ^ j * (27 ^ l * 3 ^ v))) := by rw [h3]
    _ ≤ 2 ^ 15 * ((44 * 2 ^ 31) * (32 ^ j * (32 ^ l * 4 ^ v))) := Nat.mul_le_mul_left _ hpow
    _ = 44 * (8 ^ j * 2 ^ (2 * k + l + 2)) := by rw [← h2]; ring

private theorem evenSixGapS2_windowBudget {H j l w q : ℕ} (hcone : j + 2 * l + 22 ≤ H / 2)
    (hsize : 2 ^ (H + l + 2) * q ≤ 3 ^ (l + 5 + 2 * j) * w) :
    let price := triplingPositiveNineteenWindowPrice (triplingPositiveLightTailEnd (H - 1 + 2 * 2))
    2 ^ 33 * q ≤ 44 * (8 ^ j * w) ∧ price * q ≤ 44 * (8 ^ j * w) := by
  let k := H / 2
  let D := 2 ^ (2 * k + l + 2)
  have hk : j + 2 * l + 22 ≤ k := hcone
  have hD : 0 < D := by dsimp [D]; positivity
  have hkl : 2 * k ≤ H := by dsimp [k]; omega
  have hmeasure : D * q ≤ 3 ^ (l + 5 + 2 * j) * w := by
    have he : 2 * k + l + 2 ≤ H + l + 2 := by omega
    exact (Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) he)).trans hsize
  have hcoeff := evenSixGapS2_powerBudget hk
  have hbound : 2 ^ 15 * 3 ^ (k - 4) * q ≤ 44 * (8 ^ j * w) := by
    refine Nat.le_of_mul_le_mul_left (c := D) ?_ hD
    calc
      _ = (2 ^ 15 * 3 ^ (k - 4)) * (D * q) := by ring
      _ ≤ (2 ^ 15 * 3 ^ (k - 4)) * (3 ^ (l + 5 + 2 * j) * w) :=
        Nat.mul_le_mul_left _ hmeasure
      _ = (2 ^ 15 * (3 ^ (k - 4) * 3 ^ (l + 5 + 2 * j))) * w := by ring
      _ ≤ (44 * (8 ^ j * D)) * w := Nat.mul_le_mul_right _ hcoeff
      _ = D * (44 * (8 ^ j * w)) := by ring
  have he : triplingPositiveLightTailEnd (H - 1 + 2 * 2) = k + 1 := by
    dsimp [triplingPositiveLightTailEnd, k]
    omega
  have hp : triplingPositiveNineteenWindowPrice (triplingPositiveLightTailEnd (H - 1 + 2 * 2)) =
      20 + 2 ^ 14 * 3 ^ (k - 4) := by
    rw [he, triplingPositiveNineteenWindowPrice, show k + 1 - 5 = k - 4 by omega]
  have hsmall : 20 ≤ 2 ^ 14 * 3 ^ (k - 4) :=
    (show 20 ≤ (2 : ℕ) ^ 14 by decide).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hlarge : 2 ^ 33 ≤ 2 ^ 14 * 3 ^ (k - 4) :=
    (show (2 : ℕ) ^ 33 ≤ 2 ^ 14 * 3 ^ 18 by decide).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega)))
  have hent : (2 : ℕ) ^ 33 ≤ 20 + 2 ^ 14 * 3 ^ (k - 4) := by omega
  have hwindow : (20 + 2 ^ 14 * 3 ^ (k - 4)) * q ≤ 44 * (8 ^ j * w) :=
    (Nat.mul_le_mul_right q (show 20 + 2 ^ 14 * 3 ^ (k - 4) ≤ 2 ^ 15 * 3 ^ (k - 4) by
      rw [show (2 : ℕ) ^ 15 = 2 * 2 ^ 14 by decide, mul_assoc]
      omega)).trans hbound
  dsimp only
  rw [hp]
  exact ⟨(Nat.mul_le_mul_right q hent).trans hwindow, hwindow⟩

/-- The two labels at the actual second odd exit and their exact raw size
bounds. Both terminal parity lanes use the same budget inequalities. -/
theorem triplingEvenSixGapS2_outer {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {r j w l a : ℕ} (hv : 729 * r + 364 = 2 ^ (6 + 3 * j + 2) * w)
    (hw : Odd w) (hx : 3 ^ (4 + 2 * j) * w = 1 + 2 ^ l * a) (hl : 1 ≤ l) (ha : Odd a) :
    let z := triplingEvenSixGapS2ResetBase (3 ^ l * a)
    (P (729 * r + 364) ↔ P w) ∧ (P (3 * (729 * r + 364) - 13) ↔ P (9 * z + 2)) ∧
      z % 3 = 2 ∧ 2 ^ (l + 2) * z ≤ 3 ^ (l + 5 + 2 * j) * w ∧
      44 * (8 ^ j * w) ≤ 32 * (4 * r + 2) - 1 := by
  let V := 729 * r + 364
  let x := 3 ^ (4 + 2 * j) * w
  let z := triplingEvenSixGapS2ResetBase (3 ^ l * a)
  obtain ⟨hreset, hsize, hz3⟩ := triplingEvenSixGapS2_reset hx hl ha
  change shortcutStep^[l + 2] (9 * x - 10) = 9 * z + 2 at hreset
  change 4 * z ≤ 3 ^ (l + 1) * a at hsize
  change z % 3 = 2 at hz3
  have hX : 2 ^ l * a ≤ x := by change x = _ at hx; rw [hx]; omega
  have hmeasure : 2 ^ (l + 2) * z ≤ 3 ^ (l + 5 + 2 * j) * w := by
    calc
      _ = 2 ^ l * (4 * z) := by rw [pow_add]; ring
      _ ≤ 2 ^ l * (3 ^ (l + 1) * a) := Nat.mul_le_mul_left _ hsize
      _ = 3 ^ (l + 1) * (2 ^ l * a) := by ring
      _ ≤ 3 ^ (l + 1) * x := Nat.mul_le_mul_left _ hX
      _ = _ := by dsimp [x]; rw [show l + 5 + 2 * j = (l + 1) + (4 + 2 * j) by ring, pow_add]; ring
  have hbase : 44 * (8 ^ j * w) ≤ 32 * (4 * r + 2) - 1 := by
    have he : 2 ^ (6 + 3 * j + 2) * w = 256 * (8 ^ j * w) := by
      rw [show 6 + 3 * j + 2 = 8 + 3 * j by ring, pow_add, pow_mul]
      norm_num [mul_assoc]
    rw [he] at hv
    have hpos : 0 < 8 ^ j * w := Nat.mul_pos (by positivity) hw.pos
    omega
  have hleftStep : shortcutStep^[6 + 3 * j + 2] V = w := by
    rw [show V = 2 ^ (6 + 3 * j + 2) * w from hv]
    exact shortcutFork_halvings _ _
  have hrightStep := triplingEvenSixGapNegative_signedExit (j := j) (s := 2) (by decide) hw.pos
  rw [← hv] at hrightStep
  have hrightLabel : P (3 * V - 13) ↔ P (9 * x - 10) := by
    exact evenSixGapS2_label hp hrightStep
  exact ⟨evenSixGapS2_label hp hleftStep, hrightLabel.trans (evenSixGapS2_label hp hreset),
    hz3, hmeasure, hbase⟩

def TriplingEvenSixGapS2ResetCovered (t : ℕ) : Prop :=
  ∃ r j w l a H q : ℕ, t = 4 * r + 2 ∧ 729 * r + 364 = 2 ^ (6 + 3 * j + 2) * w ∧
    Odd w ∧ 3 ^ (4 + 2 * j) * w = 1 + 2 ^ l * a ∧ 1 ≤ l ∧ Odd a ∧
    triplingEvenSixGapS2ResetBase (3 ^ l * a) = 2 ^ H * q ∧ Odd q ∧ j + 2 * l + 22 ≤ H / 2

/-- On the whole stated cone of lower halving depths, the checked gap-two
window and its ordinary visitor fit inside the original six-gap allowance. -/
theorem triplingAgreement_of_evenSixGapS2ResetCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b t : ℕ} (h : TriplingEvenSixGapS2ResetCovered t) (hbudget : 32 * t - 1 ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (243 * t - 7) ↔ P (243 * t - 1) := by
  obtain ⟨r, j, w, l, a, H, q, rfl, hv, hw, hx, hl, ha, hz, hq, hcone⟩ := h
  let z := triplingEvenSixGapS2ResetBase (3 ^ l * a)
  obtain ⟨hlow, hupp, hz3, hsize, hbase⟩ := triplingEvenSixGapS2_outer hp hv hw hx hl ha
  have hq3 : q % 3 ≠ 0 := by
    intro he
    have hdz : 3 ∣ z := by
      rw [show z = 2 ^ H * q from hz]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero he) _
    have hz0 := Nat.mod_eq_zero_of_dvd hdz
    change z % 3 = 2 at hz3
    omega
  have hmeasure : 2 ^ (H + l + 2) * q ≤ 3 ^ (l + 5 + 2 * j) * w := by
    change 2 ^ (l + 2) * z ≤ _ at hsize
    rw [show z = 2 ^ H * q from hz, ← mul_assoc, ← pow_add,
      show l + 2 + H = H + l + 2 by ring] at hsize
    exact hsize
  obtain ⟨hentry, hwindow⟩ := evenSixGapS2_windowBudget hcone hmeasure
  have hraw := hbase.trans hbudget
  have hH : 1 ≤ H := by omega
  have hgap := triplingAgreement_of_scaledEvenGapPositive hp hW (E := 2) hH (by omega)
    hq hq3 (hentry.trans hraw) (hwindow.trans hraw) hbelow
  have hgap' : P z ↔ P (9 * z + 2) := by
    rw [show z = 2 ^ H * q from hz]
    exact hgap
  have hWb := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have hwalk : 38 * w < W b := by
    have hsmall : 38 * w < 44 * (8 ^ j * w) :=
      (Nat.mul_lt_mul_of_pos_right (by decide : 38 < 44) hw.pos).trans_le
        (Nat.mul_le_mul_left 44 (Nat.le_mul_of_pos_left _ (by positivity)))
    exact hsmall.trans_le (hraw.trans hWb)
  have hvisit : 38 * q < W b :=
    (Nat.mul_lt_mul_of_pos_right (by decide : 38 < 2 ^ 33) hq.pos).trans_le
      (hentry.trans (hraw.trans hWb))
  have hqStep : shortcutStep^[H] z = q := by
    rw [show z = 2 ^ H * q from hz]
    exact shortcutFork_halvings _ _
  have hleft := hlow.trans
    (TriplingInitialInterval38.initial_interval hp hW hbelow hw.pos hwalk)
  have hright := hupp.trans (hgap'.symm.trans ((evenSixGapS2_label hp hqStep).trans
    (TriplingInitialInterval38.initial_interval hp hW hbelow hq.pos hvisit)))
  exact (triplingEvenSixGapNegative_coordinates hp r).mpr (hleft.trans hright.symm)

#print axioms triplingEvenSixGapS2_reset
#print axioms triplingEvenSixGapS2_outer
#print axioms triplingAgreement_of_evenSixGapS2ResetCovered

end CollatzConjecture
