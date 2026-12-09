import Collatz.Ledger.TriplingResonantPhaseThreePairedRuns
import Collatz.Community.Ledger.TriplingInitialInterval38

namespace CollatzConjecture

open Function

private theorem contractingHalved_label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {h x y : ℕ}
    (he : shortcutStep^[h] x = y) : P x ↔ P y := by
  subst y
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Even replays of either arm may use the interval of the original parent. -/
theorem triplingAgreement_of_contractingHalvedInterval38 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x r h k u v : ℕ} (hx : 0 < x) (hr : 8 ^ r ∣ 5 * x - 1)
    (hl : triplingContractingStep^[r] x = 2 ^ h * u)
    (hu : 9 * triplingContractingStep^[r] x - 1 = 2 ^ k * v)
    (hprice : 38 * max u v < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (9 * x - 1) := by
  have hy := (triplingContractingStep_iterateMetric hx hr).1
  have huPos : 0 < u := by by_contra! h; rw [Nat.eq_zero_of_le_zero h, mul_zero] at hl; omega
  have hvPos : 0 < v := by by_contra! h; rw [Nat.eq_zero_of_le_zero h, mul_zero] at hu; omega
  have hU := (Nat.mul_le_mul_left 38 (le_max_left u v)).trans_lt hprice
  have hV := (Nat.mul_le_mul_left 38 (le_max_right u v)).trans_lt hprice
  have hI {n : ℕ} (hn : 0 < n) (hbudget : 38 * n < W b) : P n ↔ P 1 :=
    TriplingInitialInterval38.initial_interval hp hW hbelow hn hbudget
  apply (triplingAgreement_iff_contractingSteps hp hx hr).mpr
  rw [hu, hl]
  exact (contractingHalved_label hp (shortcutFork_halvings h u)).trans
    ((hI huPos hU).trans ((hI hvPos hV).symm.trans
      (contractingHalved_label hp (shortcutFork_halvings k v)).symm))

def TriplingContractingHalvedIntervalCovered (b x : ℕ) : Prop :=
  ∃ r h k u v : ℕ, 0 < x ∧ 8 ^ r ∣ 5 * x - 1 ∧
    triplingContractingStep^[r] x = 2 ^ h * u ∧
    9 * triplingContractingStep^[r] x - 1 = 2 ^ k * v ∧ 38 * max u v < b

theorem triplingAgreement_of_contractingHalvedIntervalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x : ℕ} (h : TriplingContractingHalvedIntervalCovered b x)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (9 * x - 1) := by
  obtain ⟨r, h, k, u, v, hx, hr, hleft, hright, hprice⟩ := h
  exact triplingAgreement_of_contractingHalvedInterval38 hp hW hx hr hleft hright
    (hprice.trans_le ((extendedTriplingWeight_ge _).trans (hW.1 _))) hbelow

/-- Three upper halvings suffice at the indicated raw slope, with no
ternary terminal guard. The case of terminal value one is included. -/
theorem triplingContractingHalvedIntervalCovered_of_three {b x r : ℕ} (hx : 0 < x)
    (hr : 8 ^ r ∣ 5 * x - 1) (hb : 38 < b)
    (hy8 : triplingContractingStep^[r] x % 8 = 1)
    (hbudget : 45 * 3 ^ r * x ≤ 8 ^ r * b) : TriplingContractingHalvedIntervalCovered b x := by
  let y := triplingContractingStep^[r] x
  let v := (9 * y - 1) / 8
  obtain ⟨hy, _, hmetric⟩ := triplingContractingStep_iterateMetric hx hr
  change 0 < y at hy
  change y % 8 = 1 at hy8
  have hv : 9 * y - 1 = 2 ^ 3 * v := by dsimp only [v]; omega
  have hmax : max y v = v := max_eq_right (by omega)
  refine ⟨r, 0, 3, y, v, hx, hr, by simp [y], hv, ?_⟩
  rw [hmax]
  by_cases hy1 : y = 1
  · have hv1 : v = 1 := by omega
    simpa [hv1] using hb
  · have hy9 : 9 ≤ y := by omega
    have hyCoeff : 44 * y ≤ 9 * (5 * y - 1) := by omega
    have hraw : 44 * y ≤ b := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (8 : ℕ) ^ r)
      calc
        8 ^ r * (44 * y) ≤ 8 ^ r * (9 * (5 * y - 1)) := Nat.mul_le_mul_left _ hyCoeff
        _ = 9 * (8 ^ r * (5 * y - 1)) := by ring
        _ = 9 * (3 ^ r * (5 * x - 1)) := by rw [hmetric]
        _ ≤ 9 * (3 ^ r * (5 * x)) := by gcongr; exact Nat.sub_le _ _
        _ = 45 * 3 ^ r * x := by ring
        _ ≤ 8 ^ r * b := hbudget
    exact (show 38 * v < 44 * y by omega).trans_le hraw

def TriplingLowClockContractingHalvedCovered (b : ℕ) : Prop :=
  TriplingLowClockContractingEntry TriplingContractingHalvedIntervalCovered b

theorem triplingAgreement_of_lowClockContractingHalvedCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb9 : b % 9 = 1) (h : TriplingLowClockContractingHalvedCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) :=
  triplingAgreement_of_lowClockContractingEntry hp hW
    (fun h hb => triplingAgreement_of_contractingHalvedIntervalCovered hp hW h hb) hb9 h hbelow

def TriplingPhaseThreeEvenHalvedCovered (b : ℕ) : Prop :=
  ∃ d L q : ℕ, (d = 0 ∨ d = 1) ∧ Odd q ∧
    b = 2 ^ d * (3 + 32 * (2 ^ (2 * L + 2) * q)) ∧
    TriplingContractingHalvedIntervalCovered b (triplingPhaseThreeEvenCoordinate L q)

/-- A short even-width prefix can pay the three-halving upper exit at either
shallow depth, independently of the cofactor and the remaining run length. -/
theorem triplingPhaseThreeEvenHalvedCovered_of_prefix {d L q r : ℕ} (hq : Odd q)
    (hd : (d = 0 ∧ 2 ≤ r) ∨ (d = 1 ∧ 1 ≤ r))
    (hr : 8 ^ r ∣ 5 * triplingPhaseThreeEvenCoordinate L q - 1)
    (hy : triplingContractingStep^[r] (triplingPhaseThreeEvenCoordinate L q) % 8 = 1) :
    TriplingPhaseThreeEvenHalvedCovered (2 ^ d * (3 + 32 * (2 ^ (2 * L + 2) * q))) := by
  let x := triplingPhaseThreeEvenCoordinate L q
  let u := 3 + 32 * (2 ^ (2 * L + 2) * q)
  have hqPos := hq.pos
  have hpow : (2 : ℕ) ^ (2 * L + 2) = 4 * 4 ^ L := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  have hu : u = 3 + 128 * (4 ^ L * q) := by dsimp only [u]; rw [hpow]; ring
  have hX : 2 * x ≤ 1 + 27 * (3 ^ L * q) := Nat.mul_div_le _ _
  have hx : 0 < x := by
    have hp : 0 < (3 : ℕ) ^ L * q := by positivity
    dsimp [x, triplingPhaseThreeEvenCoordinate]
    omega
  have hZ : (3 : ℕ) ^ L * q ≤ 4 ^ L * q := Nat.mul_le_mul_right q (Nat.pow_le_pow_left (by decide) _)
  have hV : 0 < (4 : ℕ) ^ L * q := by positivity
  have hentry : 9 * x ≤ u := by clear * - hu hX hZ hV; omega
  have hs : 38 < 2 ^ d * u := by
    have huBig : 38 < u := by clear * - hu hV; omega
    exact huBig.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have hratio : 45 * 3 ^ r ≤ (9 * 2 ^ d) * 8 ^ r := by
    have extend {k : ℕ} (hr : k ≤ r) (h : 45 * 3 ^ k ≤ (9 * 2 ^ d) * 8 ^ k) :
        45 * 3 ^ r ≤ (9 * 2 ^ d) * 8 ^ r := by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
      simpa only [pow_add, mul_assoc] using
        (Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide : (3 : ℕ) ≤ 8) s))
    rcases hd with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact extend h (by decide)
    · exact extend h (by decide)
  have hb : 45 * 3 ^ r * x ≤ 8 ^ r * (2 ^ d * u) := by
    calc
      45 * 3 ^ r * x ≤ (9 * 2 ^ d) * 8 ^ r * x := Nat.mul_le_mul_right x hratio
      _ = 8 ^ r * (2 ^ d * (9 * x)) := by ring
      _ ≤ 8 ^ r * (2 ^ d * u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hentry)
  exact ⟨d, L, q, hd.imp And.left And.left, hq, rfl,
    triplingContractingHalvedIntervalCovered_of_three hx hr hs hy hb⟩

theorem triplingAgreement_of_phaseThreeEvenHalvedCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingPhaseThreeEvenHalvedCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, L, q, hd, hq, rfl, hinterval⟩ := h
  exact (triplingAgreement_iff_phaseThreeEvenPrecision hp hd hq).mpr
    (triplingAgreement_of_contractingHalvedIntervalCovered hp hW hinterval hbelow)

#print axioms triplingAgreement_of_contractingHalvedInterval38
#print axioms triplingAgreement_of_contractingHalvedIntervalCovered
#print axioms triplingContractingHalvedIntervalCovered_of_three
#print axioms triplingAgreement_of_lowClockContractingHalvedCovered
#print axioms triplingAgreement_of_phaseThreeEvenHalvedCovered
#print axioms triplingPhaseThreeEvenHalvedCovered_of_prefix

end CollatzConjecture
