import Collatz.Ledger.TriplingRevisedRank

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 700

structure EarlySignedAffine where
  seed : ℕ
  stride : ℕ

def EarlySignedAffine.value (a : EarlySignedAffine) (j : ℕ) : ℕ :=
  a.seed + a.stride * j

private def EarlySignedAffine.upper (a : EarlySignedAffine) : EarlySignedAffine :=
  ⟨9 * a.seed - 1, 9 * a.stride⟩

private theorem EarlySignedAffine.upper_value {a : EarlySignedAffine} (h : 0 < a.seed) (j : ℕ) :
    a.upper.value j = 9 * a.value j - 1 := by
  simp only [EarlySignedAffine.upper, EarlySignedAffine.value]
  rw [mul_assoc, mul_add]
  omega

private theorem EarlySignedAffine.label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n x y : ℕ} (he : shortcutStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem EarlySignedAffine.iterate_value (a : EarlySignedAffine) (cl j : ℕ)
    (hstride : 2 ^ cl ∣ a.stride) :
    shortcutStep^[cl] (a.value j) =
      shortcutStep^[cl] a.seed + (shortcutSlope cl a.seed * (a.stride / 2 ^ cl)) * j := by
  obtain ⟨q, hq⟩ := hstride
  rw [EarlySignedAffine.value, hq, mul_assoc, shortcutIterate_add_pow, Nat.mul_div_cancel_left q (by positivity), mul_assoc]

private def EarlySignedAffine.Join (a b : EarlySignedAffine) (i j : ℕ) : Prop :=
  2 ^ i ∣ a.stride ∧ 2 ^ j ∣ b.stride ∧ shortcutStep^[i] a.seed = shortcutStep^[j] b.seed ∧
  shortcutSlope i a.seed * (a.stride / 2 ^ i) = shortcutSlope j b.seed * (b.stride / 2 ^ j)

private instance (a b : EarlySignedAffine) (i j : ℕ) : Decidable (a.Join b i j) := by
  unfold EarlySignedAffine.Join
  infer_instance

private theorem EarlySignedAffine.join_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a b : EarlySignedAffine} {i j : ℕ} (he : a.Join b i j) (k : ℕ) : P (a.value k) ↔ P (b.value k) := by
  obtain ⟨ha, hb, hm, hs⟩ := he
  have h : shortcutStep^[i] (a.value k) = shortcutStep^[j] (b.value k) := by
    rw [a.iterate_value i k ha, b.iterate_value j k hb, hm, hs]
  exact (EarlySignedAffine.label hp h).trans (EarlySignedAffine.label hp (rfl :
    shortcutStep^[j] (b.value k) = shortcutStep^[j] (b.value k))).symm

private theorem EarlySignedAffine.mod_value (a : EarlySignedAffine) {m : ℕ} (hm : m ∣ a.stride) (j : ℕ) :
    a.value j % m = a.seed % m := by
  have hz := Nat.mod_eq_zero_of_dvd (hm.trans (dvd_mul_right _ j))
  rw [EarlySignedAffine.value, Nat.add_mod, hz, add_zero, Nat.mod_mod]

private def EarlySignedAffine.Avoid (a : EarlySignedAffine) (m r : ℕ) : Prop :=
  a.seed % Nat.gcd a.stride m ≠ r % Nat.gcd a.stride m

private instance (a : EarlySignedAffine) (m r : ℕ) : Decidable (a.Avoid m r) := by
  unfold EarlySignedAffine.Avoid
  infer_instance

private theorem EarlySignedAffine.avoid_value {a : EarlySignedAffine} {m r : ℕ}
    (h : a.Avoid m r) (j : ℕ) : a.value j % m ≠ r := by
  intro he
  apply h
  have hs := a.mod_value (Nat.gcd_dvd_left a.stride m) j
  rw [← Nat.mod_mod_of_dvd (a.value j) (Nat.gcd_dvd_right a.stride m), he] at hs
  exact hs.symm

private def EarlySignedAffine.Light (a : EarlySignedAffine) : Prop :=
  a.Avoid 4 1 ∧ a.Avoid 8192 2031 ∧ a.Avoid 1099511627776 0 ∧ a.Avoid 1099511627776 1099511627775 ∧
    a.Avoid 1099511627776 1099511627768 ∧ a.Avoid 1099511627776 1099511627759 ∧
    a.Avoid 4782969 1 ∧ a.Avoid 4782969 4782952 ∧ a.Avoid 262144 194543

private instance (a : EarlySignedAffine) : Decidable a.Light := by
  unfold EarlySignedAffine.Light
  infer_instance

private theorem EarlySignedAffine.light_price {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {a : EarlySignedAffine} (h : a.Light) (j : ℕ) : W (a.value j) ≤ a.value j := by
  obtain ⟨h4, h13, h0, hneg, h8, h17, h1, ht, he⟩ := h
  have hb := EarlySignedAffine.avoid_value h4 j
  have h16 : a.value j % 16 ≠ 1 := by
    intro h1
    apply hb
    rw [← Nat.mod_mod_of_dvd (a.value j) (by decide : 4 ∣ 16), h1]
  have hs : extendedTriplingWeight (a.value j) = a.value j := by
    simp only [extendedTriplingWeight, h16, EarlySignedAffine.avoid_value h13 j,
      EarlySignedAffine.avoid_value h0 j, EarlySignedAffine.avoid_value hneg j,
      EarlySignedAffine.avoid_value h8 j, EarlySignedAffine.avoid_value h17 j,
      EarlySignedAffine.avoid_value h1 j, EarlySignedAffine.avoid_value ht j, ite_false, one_mul]
  exact hW.2.2 _ hs (Or.inl hb) (EarlySignedAffine.avoid_value he j)

/-- An exact rational seed and the two clocks joining its selected arm.
The shift is the binary precision at the smallest allowed upper run. -/
structure EarlySignedStep where
  offset : ℤ
  binary : ℕ
  ternary : ℕ
  denominator : ℕ
  reverse : Bool
  leftClock : ℕ
  rightClock : ℕ
  cap : Bool

private def EarlySignedStep.helper (a : EarlySignedStep) (x : ℕ) : EarlySignedAffine :=
  let coeff := (2 : ℕ) ^ a.binary * 3 ^ a.ternary
  let den := (3 : ℕ) ^ a.denominator
  ⟨((↑(coeff * x) + a.offset) / (den : ℤ)).toNat, (coeff * 729) / den⟩

private def EarlySignedStep.entry (a : EarlySignedStep) (x : ℕ) : EarlySignedAffine :=
  if a.reverse then (a.helper x).upper else a.helper x

private def EarlySignedStep.exit (a : EarlySignedStep) (x : ℕ) : EarlySignedAffine :=
  if a.reverse then a.helper x else (a.helper x).upper

private def EarlySignedStep.multiplier (a : EarlySignedStep) : ℕ := if a.cap then 1048576 else 1

private def EarlySignedStep.Paid (a : EarlySignedStep) (b : EarlySignedAffine) (x : ℕ) : Prop :=
  let c := a.helper x
  0 < c.seed ∧ c.seed % 9 = 1 ∧ 9 ∣ c.stride ∧
    a.multiplier * c.seed < b.seed ∧ a.multiplier * c.stride ≤ b.stride ∧ (a.cap = true ∨ c.Light)

private instance (a : EarlySignedStep) (b : EarlySignedAffine) (x : ℕ) : Decidable (a.Paid b x) := by
  unfold EarlySignedStep.Paid
  infer_instance

private theorem EarlySignedStep.paid_label {P : ℕ → Prop} {W : ℕ → ℕ}
    (hW : TriplingRaisedWeightCompatible W) {a : EarlySignedStep} {b : EarlySignedAffine} {x bound : ℕ}
    (h : a.Paid b x) (j : ℕ) (hbound : b.value j ≤ bound)
    (hbelow : TriplingAgreementBelowWith W P bound) :
    P ((a.entry x).value j) ↔ P ((a.exit x).value j) := by
  obtain ⟨hpos, hres, hstride, hcost, hslope, hguard⟩ := h
  let c := a.helper x
  have hnum : a.multiplier * c.value j < b.value j := by
    rw [EarlySignedAffine.value, EarlySignedAffine.value, mul_add, ← mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le hcost (Nat.mul_le_mul_right j hslope)
  have hm : W (c.value j) ≤ a.multiplier * c.value j := by
    cases he : a.cap
    · rcases hguard with hbad | hl
      · simp [he] at hbad
      simpa [EarlySignedStep.multiplier, he] using EarlySignedAffine.light_price hW hl j
    · simpa [EarlySignedStep.multiplier, he] using hW.2.1 (c.value j)
  have hpay := hbelow (c.value j) (hpos.trans_le (Nat.le_add_right _ _))
    ((c.mod_value hstride j).trans hres)
    (hm.trans_lt (hnum.trans_le (hbound.trans ((extendedTriplingWeight_ge _).trans (hW.1 _)))))
  rw [← c.upper_value hpos j] at hpay
  cases he : a.reverse
  · simpa [EarlySignedStep.entry, EarlySignedStep.exit, he, c] using hpay
  · simpa [EarlySignedStep.entry, EarlySignedStep.exit, he, c] using hpay.symm

/-- Check affine joins, admissibility, and strict prices along a comparison chain. -/
def earlySignedCheck (b target : EarlySignedAffine) (x : ℕ) (finish : ℕ × ℕ) :
    EarlySignedAffine → List EarlySignedStep → Bool
  | start, [] => decide (start.Join target finish.1 finish.2)
  | start, a :: rest =>
      decide (start.Join (a.entry x) a.leftClock a.rightClock ∧ a.Paid b x) &&
        earlySignedCheck b target x finish (a.exit x) rest

/-- A verified chain supplies a comparison at any target that funds its affine budget. -/
theorem earlySignedCheck_sound {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b target : EarlySignedAffine} {x : ℕ} {finish : ℕ × ℕ} {start : EarlySignedAffine}
    {path : List EarlySignedStep} (h : earlySignedCheck b target x finish start path = true)
    (j : ℕ) {bound : ℕ} (hbound : b.value j ≤ bound)
    (hbelow : TriplingAgreementBelowWith W P bound) : P (start.value j) ↔ P (target.value j) := by
  induction path generalizing start with
  | nil => exact EarlySignedAffine.join_label hp (of_decide_eq_true h) j
  | cons a rest ih =>
      change (decide _ && _) = true at h
      rw [Bool.and_eq_true] at h
      obtain ⟨hm, hc⟩ := h
      obtain ⟨he, ha⟩ := of_decide_eq_true hm
      exact (EarlySignedAffine.join_label hp he j).trans
        ((EarlySignedStep.paid_label hW ha j hbound hbelow).trans (ih hc))

private structure EarlySignedRow where
  depth : ℕ
  phase : ℕ
  residue : ℕ
  path : List EarlySignedStep
  finish : ℕ × ℕ

private def EarlySignedRow.x (r : EarlySignedRow) : ℕ := (421 * r.residue) % 729

private def EarlySignedRow.base (r : EarlySignedRow) : EarlySignedAffine :=
  ⟨2 ^ r.depth * ((1 + 2 ^ 50 * r.x) / 3 ^ r.phase),
    2 ^ r.depth * ((2 ^ 50 * 729) / 3 ^ r.phase)⟩

private def EarlySignedRow.Valid (r : EarlySignedRow) : Prop :=
  0 < r.base.seed ∧
    3 ^ r.phase * r.base.seed = 2 ^ r.depth * (1 + 2 ^ 50 * r.x) ∧
    3 ^ r.phase * r.base.stride = 2 ^ r.depth * (2 ^ 50 * 729) ∧
    earlySignedCheck r.base r.base.upper r.x r.finish r.base r.path = true

private instance (r : EarlySignedRow) : Decidable r.Valid := by
  unfold EarlySignedRow.Valid
  infer_instance

private theorem EarlySignedRow.agreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {r : EarlySignedRow} (hr : r.Valid) {u X : ℕ}
    (hu : 3 ^ r.phase * u = 1 + 2 ^ 50 * X) (hres : (2 ^ 50 * X) % 729 = r.residue)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ r.depth * u)) :
    P (2 ^ r.depth * u) ↔ P (9 * (2 ^ r.depth * u) - 1) := by
  obtain ⟨hpos, hs0, hs1, hchain⟩ := hr
  have hx : X % 729 = r.x := by
    have hm : Nat.ModEq 729 (2 ^ 50 * X) r.residue := by
      unfold Nat.ModEq
      rw [hres, Nat.mod_eq_of_lt (hres ▸ Nat.mod_lt _ (by decide : 0 < 729))]
    have hmul := hm.mul_left 421
    have hi : Nat.ModEq 729 (421 * 2 ^ 50) 1 := by decide
    have hx := hi.mul_right X
    rw [mul_assoc, one_mul] at hx
    exact hx.symm.trans hmul
  let j := X / 729
  have hxj : X = r.x + 729 * j := by dsimp [j]; have := Nat.mod_add_div X 729; omega
  have hbase : r.base.value j = 2 ^ r.depth * u := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (3 : ℕ) ^ r.phase by positivity)
    calc
      3 ^ r.phase * r.base.value j = 2 ^ r.depth * (1 + 2 ^ 50 * (r.x + 729 * j)) := by
        rw [EarlySignedAffine.value, mul_add, ← mul_assoc, hs0, hs1]
        ring
      _ = 3 ^ r.phase * (2 ^ r.depth * u) := by rw [← hxj, ← hu]; ring
  rw [← hbase] at hbelow ⊢
  rw [← r.base.upper_value hpos j]
  exact earlySignedCheck_sound hp hW hchain j le_rfl hbelow

private def row_0_2_8 : EarlySignedRow :=
  ⟨0, 2, 8, [
    ⟨32, 46, 0, 0, true, 32, 28, false⟩,
    ⟨(-224), 50, 0, 3, false, 5, 9, false⟩,
    ⟨(-10), 41, 0, 2, true, 22, 13, false⟩], ⟨3, 12⟩⟩

private theorem row_0_2_8_valid : row_0_2_8.Valid := by decide

private def row_0_2_89 : EarlySignedRow :=
  ⟨0, 2, 89, [
    ⟨32, 46, 0, 0, true, 32, 28, false⟩,
    ⟨(-56), 48, 0, 3, false, 5, 7, false⟩,
    ⟨(-76), 49, 0, 2, true, 10, 11, false⟩], ⟨7, 8⟩⟩

private theorem row_0_2_89_valid : row_0_2_89.Valid := by decide

private def row_0_2_170 : EarlySignedRow :=
  ⟨0, 2, 170, [
    ⟨19, 15, 17, 0, false, 48, 13, false⟩,
    ⟨40, 42, 1, 0, true, 8, 35, false⟩,
    ⟨(-32), 46, 0, 2, false, 6, 10, false⟩,
    ⟨(-134), 48, 0, 1, false, 0, 2, false⟩,
    ⟨(-35), 42, 0, 1, true, 26, 20, false⟩,
    ⟨(-16), 41, 0, 1, true, 7, 6, false⟩], ⟨5, 14⟩⟩

private theorem row_0_2_170_valid : row_0_2_170.Valid := by decide

private def row_0_2_251 : EarlySignedRow :=
  ⟨0, 2, 251, [
    ⟨42, 43, 0, 0, true, 48, 41, false⟩,
    ⟨494, 41, 0, 3, true, 34, 32, false⟩,
    ⟨10, 22, 3, 0, true, 39, 20, false⟩,
    ⟨40, 26, 0, 1, true, 18, 22, false⟩,
    ⟨(-8), 26, 0, 2, false, 8, 8, false⟩,
    ⟨(-26), 17, 7, 0, false, 14, 5, false⟩,
    ⟨(-46), 23, 0, 3, true, 11, 17, false⟩], ⟨5, 32⟩⟩

private theorem row_0_2_251_valid : row_0_2_251.Valid := by decide

private def row_0_2_332 : EarlySignedRow :=
  ⟨0, 2, 332, [
    ⟨19, 15, 17, 0, false, 48, 13, false⟩,
    ⟨40, 42, 1, 0, true, 8, 35, false⟩,
    ⟨(-548), 50, 0, 3, false, 6, 14, false⟩,
    ⟨(-44), 40, 4, 0, false, 13, 3, false⟩,
    ⟨(-26), 19, 17, 0, false, 26, 5, false⟩,
    ⟨(-28), 35, 0, 2, true, 11, 27, false⟩], ⟨5, 20⟩⟩

private theorem row_0_2_332_valid : row_0_2_332.Valid := by decide

private def row_0_2_413 : EarlySignedRow :=
  ⟨0, 2, 413, [
    ⟨32, 46, 0, 0, true, 32, 28, false⟩,
    ⟨(-14), 46, 0, 3, false, 5, 5, false⟩,
    ⟨(-58), 49, 0, 3, true, 6, 9, false⟩], ⟨5, 6⟩⟩

private theorem row_0_2_413_valid : row_0_2_413.Valid := by decide

private def row_0_2_494 : EarlySignedRow :=
  ⟨0, 2, 494, [
    ⟨19, 15, 17, 0, false, 48, 13, false⟩,
    ⟨40, 42, 1, 0, true, 8, 35, false⟩,
    ⟨(-704), 48, 0, 3, false, 6, 12, false⟩,
    ⟨(-26), 13, 19, 0, false, 43, 8, false⟩,
    ⟨0, 23, 0, 0, true, 11, 21, true⟩], ⟨0, 27⟩⟩

private theorem row_0_2_494_valid : row_0_2_494.Valid := by decide

private def row_0_2_575 : EarlySignedRow :=
  ⟨0, 2, 575, [
    ⟨19, 15, 17, 0, false, 48, 13, false⟩,
    ⟨40, 42, 1, 0, true, 8, 35, false⟩,
    ⟨(-32), 46, 0, 2, false, 6, 10, false⟩,
    ⟨(-134), 48, 0, 1, false, 0, 2, false⟩,
    ⟨(-44), 34, 6, 0, false, 26, 12, false⟩,
    ⟨(-1108), 47, 0, 3, true, 20, 33, false⟩], ⟨11, 14⟩⟩

private theorem row_0_2_575_valid : row_0_2_575.Valid := by decide

private def row_0_2_656 : EarlySignedRow :=
  ⟨0, 2, 656, [
    ⟨19, 15, 17, 0, false, 48, 13, false⟩,
    ⟨40, 42, 1, 0, true, 8, 35, false⟩,
    ⟨(-544), 49, 0, 3, false, 6, 13, false⟩,
    ⟨(-26), 24, 13, 0, true, 32, 7, false⟩,
    ⟨(-298), 47, 0, 3, true, 5, 28, false⟩], ⟨9, 12⟩⟩

private theorem row_0_2_656_valid : row_0_2_656.Valid := by decide

private def row_0_3_26 : EarlySignedRow :=
  ⟨0, 3, 26, [
    ⟨19, 15, 16, 0, false, 48, 13, false⟩,
    ⟨40, 40, 1, 0, true, 6, 31, false⟩,
    ⟨94, 38, 0, 1, true, 30, 28, false⟩,
    ⟨494, 35, 0, 3, true, 35, 32, false⟩,
    ⟨19, 15, 5, 0, false, 33, 13, false⟩,
    ⟨4, 20, 1, 0, true, 8, 13, false⟩,
    ⟨116, 23, 0, 2, true, 19, 22, false⟩,
    ⟨(-8), 20, 0, 2, false, 7, 4, false⟩,
    ⟨(-26), 11, 7, 0, false, 14, 5, false⟩,
    ⟨(-46), 17, 0, 3, true, 11, 17, false⟩], ⟨5, 38⟩⟩

private theorem row_0_3_26_valid : row_0_3_26.Valid := by decide

private def row_0_3_269 : EarlySignedRow :=
  ⟨0, 3, 269, [
    ⟨48, 45, 0, 0, true, 32, 27, false⟩,
    ⟨40, 36, 1, 0, true, 42, 33, false⟩,
    ⟨40, 34, 0, 2, true, 24, 22, false⟩,
    ⟨(-104), 34, 0, 3, false, 6, 6, false⟩,
    ⟨0, 23, 0, 0, true, 13, 2, true⟩], ⟨0, 27⟩⟩

private theorem row_0_3_269_valid : row_0_3_269.Valid := by decide

private def row_0_3_512 : EarlySignedRow :=
  ⟨0, 3, 512, [
    ⟨10, 22, 11, 0, true, 48, 20, false⟩,
    ⟨32, 40, 0, 0, true, 10, 28, false⟩,
    ⟨(-224), 44, 0, 3, false, 5, 9, false⟩,
    ⟨(-10), 35, 0, 2, true, 22, 13, false⟩], ⟨3, 18⟩⟩

private theorem row_0_3_512_valid : row_0_3_512.Valid := by decide

private def row_1_3_134 : EarlySignedRow :=
  ⟨1, 3, 134, [
    ⟨48, 45, 0, 0, true, 33, 27, false⟩,
    ⟨40, 36, 1, 0, true, 42, 33, false⟩,
    ⟨(-274), 43, 0, 3, false, 6, 13, false⟩,
    ⟨(-32), 44, 0, 1, true, 23, 24, false⟩], ⟨6, 13⟩⟩

private theorem row_1_3_134_valid : row_1_3_134.Valid := by decide

private def row_1_3_377 : EarlySignedRow :=
  ⟨1, 3, 377, [
    ⟨10, 22, 11, 0, true, 49, 20, false⟩,
    ⟨32, 40, 0, 0, true, 10, 28, false⟩,
    ⟨(-128), 48, 0, 3, false, 5, 13, false⟩,
    ⟨(-44), 34, 6, 0, false, 26, 12, false⟩,
    ⟨(-4), 39, 0, 1, true, 20, 25, false⟩], ⟨3, 15⟩⟩

private theorem row_1_3_377_valid : row_1_3_377.Valid := by decide

private def row_1_3_620 : EarlySignedRow :=
  ⟨1, 3, 620, [
    ⟨10, 22, 11, 0, true, 49, 20, false⟩,
    ⟨32, 40, 0, 0, true, 10, 28, false⟩,
    ⟨(-7), 39, 0, 3, false, 5, 4, false⟩,
    ⟨(-44), 40, 2, 0, false, 6, 7, false⟩,
    ⟨(-4), 39, 0, 1, true, 20, 19, false⟩], ⟨3, 15⟩⟩

private theorem row_1_3_620_valid : row_1_3_620.Valid := by decide

private def row_1_4_404 : EarlySignedRow :=
  ⟨1, 4, 404, [
    ⟨19, 15, 14, 0, false, 49, 13, false⟩,
    ⟨40, 36, 1, 0, true, 12, 33, false⟩,
    ⟨(-2), 36, 0, 2, false, 6, 6, false⟩,
    ⟨(-44), 34, 6, 0, false, 9, 7, false⟩,
    ⟨(-4), 39, 0, 1, true, 20, 25, false⟩], ⟨3, 15⟩⟩

private theorem row_1_4_404_valid : row_1_4_404.Valid := by decide

private def row_2_4_566 : EarlySignedRow :=
  ⟨2, 4, 566, [
    ⟨19, 15, 14, 0, false, 50, 13, false⟩,
    ⟨40, 36, 1, 0, true, 12, 33, false⟩,
    ⟨(-2), 36, 0, 2, false, 6, 6, false⟩,
    ⟨(-44), 31, 9, 0, false, 12, 7, false⟩,
    ⟨(-722), 48, 0, 3, true, 20, 37, false⟩], ⟨10, 14⟩⟩

private theorem row_2_4_566_valid : row_2_4_566.Valid := by decide

private def row_2_5_242 : EarlySignedRow :=
  ⟨2, 5, 242, [
    ⟨19, 15, 14, 0, false, 50, 13, false⟩,
    ⟨40, 36, 1, 0, true, 12, 33, false⟩,
    ⟨(-128), 42, 0, 2, false, 6, 12, false⟩,
    ⟨(-26), 22, 13, 0, true, 31, 11, false⟩,
    ⟨(-4), 39, 0, 1, true, 5, 22, false⟩], ⟨3, 16⟩⟩

private theorem row_2_5_242_valid : row_2_5_242.Valid := by decide

private def earlySignedRows : List EarlySignedRow :=
  [row_0_2_8, row_0_2_89, row_0_2_170, row_0_2_251, row_0_2_332, row_0_2_413, row_0_2_494, row_0_2_575, row_0_2_656, row_0_3_26, row_0_3_269, row_0_3_512, row_1_3_134, row_1_3_377, row_1_3_620, row_1_4_404, row_2_4_566, row_2_5_242]

private theorem earlySignedRows_valid {r : EarlySignedRow} (hr : r ∈ earlySignedRows) : r.Valid := by
  simp only [earlySignedRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_0_2_8_valid
  · exact row_0_2_89_valid
  · exact row_0_2_170_valid
  · exact row_0_2_251_valid
  · exact row_0_2_332_valid
  · exact row_0_2_413_valid
  · exact row_0_2_494_valid
  · exact row_0_2_575_valid
  · exact row_0_2_656_valid
  · exact row_0_3_26_valid
  · exact row_0_3_269_valid
  · exact row_0_3_512_valid
  · exact row_1_3_134_valid
  · exact row_1_3_377_valid
  · exact row_1_3_620_valid
  · exact row_1_4_404_valid
  · exact row_2_4_566_valid
  · exact row_2_5_242_valid

/-- The six shallow phase rows with the highest old slope thresholds. -/
def TriplingEarlySignedCutoffProfile (d D : ℕ) : Prop :=
  (d = 0 ∧ D = 2) ∨ (d = 0 ∧ D = 3) ∨ (d = 1 ∧ D = 3) ∨
    (d = 1 ∧ D = 4) ∨ (d = 2 ∧ D = 4) ∨ (d = 2 ∧ D = 5)

private theorem earlySignedResidue {p u R a : ℕ} (hp : 0 < p) (ha : 0 < a)
    (h : p * u = 1 + R) (hu : u % 9 = a) : R % (9 * p) = p * a - 1 := by
  have hquo := Nat.mod_add_div u 9
  rw [hu] at hquo
  have hm : p * u = p * a + (9 * p) * (u / 9) := by
    calc
      _ = p * (a + 9 * (u / 9)) := by rw [hquo]
      _ = _ := by ring
  have hpa : 0 < p * a := Nat.mul_pos hp ha
  have hR : R = (p * a - 1) + (9 * p) * (u / 9) := by omega
  have hal : a < 9 := hu ▸ Nat.mod_lt _ (by decide)
  have hrem : p * a - 1 < 9 * p :=
    (Nat.sub_le _ _).trans_lt (by rw [mul_comm 9 p]; exact Nat.mul_lt_mul_of_pos_left hal hp)
  rw [hR, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]

private def earlySignedFind (d D r : ℕ) : Bool :=
  earlySignedRows.any fun q => decide (q.depth = d ∧ q.phase = D ∧ q.residue = r)

private theorem earlySignedFind_depthZeroTwo (r : ℕ) (hr : r < 729) (hm : r % 81 = 8) :
    earlySignedFind 0 2 r = true := by
  let i := r / 81
  have hi : i < 9 := by dsimp [i]; omega
  have hr' : r = 8 + 81 * i := by dsimp [i]; have := Nat.mod_add_div r 81; omega
  rw [hr']
  interval_cases i <;> decide

private theorem earlySignedFind_depthZeroThree (r : ℕ) (hr : r < 729) (hm : r % 243 = 26) :
    earlySignedFind 0 3 r = true := by
  let i := r / 243
  have hi : i < 3 := by dsimp [i]; omega
  have hr' : r = 26 + 243 * i := by dsimp [i]; have := Nat.mod_add_div r 243; omega
  rw [hr']
  interval_cases i <;> decide

private theorem earlySignedFind_depthOneThree (r : ℕ) (hr : r < 729) (hm : r % 243 = 134) :
    earlySignedFind 1 3 r = true := by
  let i := r / 243
  have hi : i < 3 := by dsimp [i]; omega
  have hr' : r = 134 + 243 * i := by dsimp [i]; have := Nat.mod_add_div r 243; omega
  rw [hr']
  interval_cases i <;> decide

private theorem earlySignedFind_of_base {d D u R : ℕ} (hprofile : TriplingEarlySignedCutoffProfile d D)
    (h9 : (2 ^ d * u) % 9 = 1) (hR : 3 ^ D * u = 1 + R) : earlySignedFind d D (R % 729) = true := by
  have hres : R % 729 < 729 := Nat.mod_lt _ (by decide)
  rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hu : u % 9 = 1 := by simpa using h9
    have hh : R % 81 = 8 := earlySignedResidue (p := 9) (by decide) (by decide) hR hu
    exact earlySignedFind_depthZeroTwo _ hres (by rwa [Nat.mod_mod_of_dvd R (by decide : 81 ∣ 729)])
  · have hu : u % 9 = 1 := by simpa using h9
    have hh : R % 243 = 26 := earlySignedResidue (p := 27) (by decide) (by decide) hR hu
    exact earlySignedFind_depthZeroThree _ hres (by rwa [Nat.mod_mod_of_dvd R (by decide : 243 ∣ 729)])
  · have hu : u % 9 = 5 := by change (2 * u) % 9 = 1 at h9; omega
    have hh : R % 243 = 134 := earlySignedResidue (p := 27) (by decide) (by decide) hR hu
    exact earlySignedFind_depthOneThree _ hres (by rwa [Nat.mod_mod_of_dvd R (by decide : 243 ∣ 729)])
  · have hu : u % 9 = 5 := by change (2 * u) % 9 = 1 at h9; omega
    have hh : R % 729 = 404 := earlySignedResidue (p := 81) (by decide) (by decide) hR hu
    rw [hh]
    decide
  · have hu : u % 9 = 7 := by change (4 * u) % 9 = 1 at h9; omega
    have hh : R % 729 = 566 := earlySignedResidue (p := 81) (by decide) (by decide) hR hu
    rw [hh]
    decide
  · have hu : u % 9 = 7 := by change (4 * u) % 9 = 1 at h9; omega
    have hh : R % 2187 = 1700 := earlySignedResidue (p := 243) (by decide) (by decide) hR hu
    have he : R % 729 = 242 := by rw [← Nat.mod_mod_of_dvd R (by decide : 729 ∣ 2187), hh]
    rw [he]
    decide

/-- Early signed detours cover each of the six highest-budget shallow
profiles from precision fifty, with every comparison priced in the same rank. -/
theorem triplingAgreement_of_earlySignedCutoff {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u g v : ℕ} (hprofile : TriplingEarlySignedCutoffProfile d D) (hg : 50 ≤ g)
    (h9 : (2 ^ d * u) % 9 = 1) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hm := earlySignedFind_of_base hprofile h9 hshape
  obtain ⟨r, hr, hrow⟩ := List.any_eq_true.mp hm
  obtain ⟨hd, hD, hres⟩ := of_decide_eq_true hrow
  let X := 2 ^ (g - 50) * v
  have he : 2 ^ g * v = 2 ^ 50 * X := by
    change 2 ^ g * v = 2 ^ 50 * (2 ^ (g - 50) * v)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hg]
  rw [← hD, he] at hshape
  rw [← hd] at hbelow ⊢
  exact EarlySignedRow.agreement hp hW (earlySignedRows_valid hr) hshape (by rw [← he, hres]) hbelow

#print axioms triplingAgreement_of_earlySignedCutoff
#print axioms earlySignedCheck_sound

end CollatzConjecture
