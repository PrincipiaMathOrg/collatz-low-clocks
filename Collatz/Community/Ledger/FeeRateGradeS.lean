import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Fee/rate/grade case table on family S (abstract core)

Formalizes jackrichardson's note `n-0b59976860` (Theorems 1-3).
This is verification/formalization of that argument, not a new
mechanism, and it discharges neither row-314 callback.

Family S, for `u ≥ 0`:
`B1 u = 22957714 + 42467328u`, `B2 u = 103309714 + 191102976u`,
with `2 * B2 u = 9 * B1 u + 2`, `B_i % 576 = 82`, `B_i % 9 = 1`.
The index is `idx b = ((b % 419904) - 82) / 576`, and
`idx (B1 u) = (491 + 99u) % 729`, `idx (B2 u) = (23 + 81u) % 729`.

The ledger notions enter through their exact shapes, as explicit
hypotheses (the same abstraction pattern as the other post-triage
cores): `Shield`, `Disc` (Discounted) and `Cert` (Certificate) are
Boolean predicates, `grade` is the grade table, and the hypotheses
`hg1`/`hg2` identify `grade (idx (B1 u))` / `grade (idx (B2 u))`
with the explicit period-81 / period-9 lists of the note.  The fee
is `2^30` on Shield points and `2^(96 + 32 * grade (idx b))`
otherwise (the `B_i % 4608 ≠ 946` and `B_i % 576 = 82` clauses of
`Row314FlexiblePrice.price`); the rate is `1` on Discounted points
and `K * fee b` otherwise, `K ≥ 2`; `prev b = b` under Certificate
and `rate b * b` otherwise.

Conclusions: grade periods and the 57/24/28 comparison counts;
`rate (B1 u) ≤ 4 ↔ Disc (B1 u)`; the fee comparison
`fee (B1 u) ≤ 4 * fee (B2 u)` iff not
(`¬Shield (B1 u) ∧ (Shield (B2 u) ∨ grade2 u < grade1 u)`), with
the bad case giving `32 * fee (B2 u) ≤ fee (B1 u)`; and the complete
prev comparison case table: `prev (B1 u) < prev (B2 u)` iff
`Cert (B1 u) ∨ Disc (B1 u) ∨ (¬Cert (B2 u) ∧ ¬Disc (B2 u) ∧ ¬bad)`.

Connection to Collatz: this serves `noDivergentOrbit` /
`noNontrivialCycle` only through the row-314 `Q (B)` obligation at
`Row314ResidualBuyerRank.rank` (`open_steps_iff`): it gives the exact
conditions for removing the explicit family S.  Remaining explicit
links: identification of `Shield`/`Disc`/`Cert`/`grade`/`fee`/`rate`/
`prev`/`K` with the landed ledger definitions
(`Row314CarrySixShield.Shield`, `Row314CrossedFloorBatchCriterion`,
`Row314FlexiblePrice.price`, `Row314OwnOneFullGradeTable.grade`,
`Row314PrepaidFrontier.rank`), evaluation of Disc/Shield/Cert at
`B1`/`B2`, Live/Source fields, both callbacks, and ChartAsk.
Neither callback is discharged and Collatz is not proved.
-/

namespace FeeRateGradeS

def B1 (u : ℕ) : ℕ := 22957714 + 42467328 * u

def B2 (u : ℕ) : ℕ := 103309714 + 191102976 * u

def idx (b : ℕ) : ℕ := ((b % 419904) - 82) / 576

/-- Grade of `idx (B1 u)`, period 81 (note `n-0b59976860`). -/
def grade1List : List ℕ :=
  [1, 1, 3, 1, 1, 1, 1, 4, 1, 1, 1, 1, 3, 1, 3, 6, 1, 2, 2, 1, 1, 2,
   4, 1, 3, 1, 1, 1, 3, 3, 2, 1, 2, 2, 1, 1, 1, 1, 1, 3, 6, 2, 6, 2,
   1, 2, 3, 1, 2, 1, 1, 1, 1, 4, 2, 6, 1, 1, 1, 1, 6, 3, 1, 2, 1, 1,
   2, 1, 2, 1, 1, 2, 1, 6, 1, 1, 1, 6, 1, 1, 4]

/-- Grade of `idx (B2 u)`, period 9 (note `n-0b59976860`). -/
def grade2List : List ℕ := [1, 6, 1, 1, 3, 6, 1, 1, 3]

def grade1 (u : ℕ) : ℕ := grade1List.getD (u % 81) 0

def grade2 (u : ℕ) : ℕ := grade2List.getD (u % 9) 0

/-- Fee in the exact `Row314FlexiblePrice.price` shape on `B_i`:
`2^30` if Shield, else `2^(96 + 32 * grade (idx b))`. -/
def fee (Shield : ℕ → Bool) (grade : ℕ → ℕ) (b : ℕ) : ℕ :=
  if Shield b then 2 ^ 30 else 2 ^ (96 + 32 * grade (idx b))

/-- Rate: `1` if Discounted, else `K * fee b`. -/
def rate (Disc Shield : ℕ → Bool) (grade : ℕ → ℕ) (K b : ℕ) : ℕ :=
  if Disc b then 1 else K * fee Shield grade b

/-- Previous rank: `b` under Certificate, else `rate b * b`. -/
def prev (Cert Disc Shield : ℕ → Bool) (grade : ℕ → ℕ) (K b : ℕ) : ℕ :=
  if Cert b then b else rate Disc Shield grade K b * b

theorem two_mul_B2 (u : ℕ) : 2 * B2 u = 9 * B1 u + 2 := by
  unfold B1 B2; ring

theorem B1_lt_B2 (u : ℕ) : B1 u < B2 u := by unfold B1 B2; omega

theorem four_mul_B1_lt_B2 (u : ℕ) : 4 * B1 u < B2 u := by
  unfold B1 B2; omega

theorem B2_lt_five_mul_B1 (u : ℕ) : B2 u < 5 * B1 u := by
  unfold B1 B2; omega

theorem B1_pos (u : ℕ) : 0 < B1 u := by unfold B1; omega

theorem B1_mod_576 (u : ℕ) : B1 u % 576 = 82 := by unfold B1; omega

theorem B2_mod_576 (u : ℕ) : B2 u % 576 = 82 := by unfold B2; omega

theorem B1_mod_nine (u : ℕ) : B1 u % 9 = 1 := by unfold B1; omega

theorem B2_mod_nine (u : ℕ) : B2 u % 9 = 1 := by unfold B2; omega

theorem B1_mod_4608_ne (u : ℕ) : B1 u % 4608 ≠ 946 := by
  unfold B1; omega

theorem B2_mod_4608_ne (u : ℕ) : B2 u % 4608 ≠ 946 := by
  unfold B2; omega

theorem idx_eq (m : ℕ) : idx (82 + 576 * m) = m % 729 := by
  unfold idx
  have h : (82 + 576 * m) % 419904 = 82 + 576 * (m % 729) := by omega
  rw [h]; omega

theorem idx_B1 (u : ℕ) : idx (B1 u) = (491 + 99 * u) % 729 := by
  have h : B1 u = 82 + 576 * (39857 + 73728 * u) := by unfold B1; ring
  rw [h, idx_eq]; omega

theorem idx_B2 (u : ℕ) : idx (B2 u) = (23 + 81 * u) % 729 := by
  have h : B2 u = 82 + 576 * (179357 + 331776 * u) := by unfold B2; ring
  rw [h, idx_eq]; omega

theorem grade1_period (u : ℕ) : grade1 (u + 81) = grade1 u := by
  unfold grade1
  rw [Nat.add_mod_right]

theorem grade2_period (u : ℕ) : grade2 (u + 9) = grade2 u := by
  unfold grade2
  rw [Nat.add_mod_right]

theorem grade1_bounds (u : ℕ) : 1 ≤ grade1 u ∧ grade1 u ≤ 6 := by
  have h : ∀ v < 81, 1 ≤ grade1 v ∧ grade1 v ≤ 6 := by decide
  have hmod : grade1 u = grade1 (u % 81) := by
    unfold grade1; rw [Nat.mod_mod]
  rw [hmod]
  exact h (u % 81) (Nat.mod_lt u (by norm_num))

theorem grade2_bounds (u : ℕ) : 1 ≤ grade2 u ∧ grade2 u ≤ 6 := by
  have h : ∀ v < 9, 1 ≤ grade2 v ∧ grade2 v ≤ 6 := by decide
  have hmod : grade2 u = grade2 (u % 9) := by
    unfold grade2; rw [Nat.mod_mod]
  rw [hmod]
  exact h (u % 9) (Nat.mod_lt u (by norm_num))

/-- Exactly 57 of the 81 classes have `grade1 ≤ grade2`, 24 have
`grade1 > grade2`, and 28 are equal. -/
theorem grade_counts :
    (List.range 81).countP (fun u => grade1 u ≤ grade2 u) = 57 ∧
    (List.range 81).countP (fun u => grade2 u < grade1 u) = 24 ∧
    (List.range 81).countP (fun u => grade1 u = grade2 u) = 28 := by
  decide

theorem fee_ge (Shield : ℕ → Bool) (grade : ℕ → ℕ) (b : ℕ) :
    2 ^ 30 ≤ fee Shield grade b := by
  unfold fee
  cases Shield b with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem fee_pos (Shield : ℕ → Bool) (grade : ℕ → ℕ) (b : ℕ) :
    0 < fee Shield grade b :=
  lt_of_lt_of_le (by norm_num) (fee_ge Shield grade b)

theorem fee_B1 {Shield : ℕ → Bool} {grade : ℕ → ℕ} {u : ℕ}
    (hg1 : grade (idx (B1 u)) = grade1 u) :
    fee Shield grade (B1 u) =
      if Shield (B1 u) then 2 ^ 30 else 2 ^ (96 + 32 * grade1 u) := by
  unfold fee; rw [hg1]

theorem fee_B2 {Shield : ℕ → Bool} {grade : ℕ → ℕ} {u : ℕ}
    (hg2 : grade (idx (B2 u)) = grade2 u) :
    fee Shield grade (B2 u) =
      if Shield (B2 u) then 2 ^ 30 else 2 ^ (96 + 32 * grade2 u) := by
  unfold fee; rw [hg2]

/-- The bad fee case of Theorem 2: `¬Shield B1` and
(`Shield B2` or `grade1 > grade2`). -/
def Bad (Shield : ℕ → Bool) (u : ℕ) : Prop :=
  Shield (B1 u) = false ∧ (Shield (B2 u) = true ∨ grade2 u < grade1 u)

/-- Good case: `fee B1 ≤ 4 * fee B2`. -/
theorem fee_le_of_not_bad {Shield : ℕ → Bool} {grade : ℕ → ℕ} {u : ℕ}
    (hg1 : grade (idx (B1 u)) = grade1 u)
    (hg2 : grade (idx (B2 u)) = grade2 u)
    (hbad : ¬ Bad Shield u) :
    fee Shield grade (B1 u) ≤ 4 * fee Shield grade (B2 u) := by
  rw [fee_B1 hg1, fee_B2 hg2]
  cases hs1 : Shield (B1 u) with
  | true =>
    simp only [hs1, ite_true]
    have h := fee_ge Shield grade (B2 u)
    rw [fee_B2 hg2] at h
    omega
  | false =>
    cases hs2 : Shield (B2 u) with
    | true =>
      exact absurd ⟨hs1, Or.inl hs2⟩ hbad
    | false =>
      simp only [hs1, hs2, Bool.false_eq_true, ite_false]
      have hle : grade1 u ≤ grade2 u := by
        by_contra hgt
        exact hbad ⟨hs1, Or.inr (by omega)⟩
      calc 2 ^ (96 + 32 * grade1 u)
          ≤ 2 ^ (96 + 32 * grade2 u) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 4 * 2 ^ (96 + 32 * grade2 u) := by
            have hpos : 0 < 2 ^ (96 + 32 * grade2 u) :=
              pow_pos (by norm_num) _
            omega

/-- Bad case: `32 * fee B2 ≤ fee B1` (in fact the ratio is at
least `2^32`, and at least `2^98` when `Shield B2`). -/
theorem fee_ge_of_bad {Shield : ℕ → Bool} {grade : ℕ → ℕ} {u : ℕ}
    (hg1 : grade (idx (B1 u)) = grade1 u)
    (hg2 : grade (idx (B2 u)) = grade2 u)
    (hbad : Bad Shield u) :
    32 * fee Shield grade (B2 u) ≤ fee Shield grade (B1 u) := by
  obtain ⟨hs1, hs2 | hgt⟩ := hbad
  · rw [fee_B1 hg1, fee_B2 hg2, hs1, hs2]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    have h1 : (32 : ℕ) * 2 ^ 30 = 2 ^ 35 := by norm_num
    rw [h1]
    exact Nat.pow_le_pow_right (by norm_num)
      (by have := (grade1_bounds u).1; omega)
  · rw [fee_B1 hg1, fee_B2 hg2, hs1]
    cases hs2 : Shield (B2 u) with
    | true =>
      simp only [Bool.false_eq_true, ite_false, ite_true]
      have h1 : (32 : ℕ) * 2 ^ 30 = 2 ^ 35 := by norm_num
      rw [h1]
      exact Nat.pow_le_pow_right (by norm_num)
        (by have := (grade1_bounds u).1; omega)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have h1 : (32 : ℕ) * 2 ^ (96 + 32 * grade2 u) =
          2 ^ (101 + 32 * grade2 u) := by
        rw [show (32 : ℕ) = 2 ^ 5 from rfl, ← pow_add]
        congr 1; ring
      rw [h1]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem fee_le_iff_not_bad {Shield : ℕ → Bool} {grade : ℕ → ℕ} {u : ℕ}
    (hg1 : grade (idx (B1 u)) = grade1 u)
    (hg2 : grade (idx (B2 u)) = grade2 u) :
    fee Shield grade (B1 u) ≤ 4 * fee Shield grade (B2 u) ↔
      ¬ Bad Shield u := by
  constructor
  · intro hle hbad
    have hge := fee_ge_of_bad hg1 hg2 hbad
    have hpos := fee_pos Shield grade (B2 u)
    omega
  · exact fee_le_of_not_bad hg1 hg2

theorem rate_eq_one_iff {Disc Shield : ℕ → Bool} {grade : ℕ → ℕ}
    {K b : ℕ} (hK : 2 ≤ K) :
    rate Disc Shield grade K b = 1 ↔ Disc b = true := by
  unfold rate
  cases hd : Disc b with
  | true => simp [hd]
  | false =>
    simp only [hd, Bool.false_eq_true, ite_false]
    constructor
    · intro h
      have hge : 2 * 2 ^ 30 ≤ K * fee Shield grade b :=
        Nat.mul_le_mul hK (fee_ge Shield grade b)
      omega
    · intro h; simp at h

theorem rate_B1_le_four_iff {Disc Shield : ℕ → Bool} {grade : ℕ → ℕ}
    {K u : ℕ} (hK : 2 ≤ K) :
    rate Disc Shield grade K (B1 u) ≤ 4 ↔ Disc (B1 u) = true := by
  unfold rate
  cases hd : Disc (B1 u) with
  | true => simp [hd]
  | false =>
    simp only [hd, Bool.false_eq_true, ite_false]
    constructor
    · intro h
      have hge : 2 * 2 ^ 30 ≤ K * fee Shield grade (B1 u) :=
        Nat.mul_le_mul hK (fee_ge Shield grade (B1 u))
      omega
    · intro h; simp at h

theorem rate_pos {Disc Shield : ℕ → Bool} {grade : ℕ → ℕ} {K b : ℕ}
    (hK : 2 ≤ K) : 0 < rate Disc Shield grade K b := by
  unfold rate
  cases Disc b with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact Nat.mul_pos (by omega) (fee_pos Shield grade b)

theorem prev_eq_B1_of {Cert Disc Shield : ℕ → Bool} {grade : ℕ → ℕ}
    {K u : ℕ}
    (h : Cert (B1 u) = true ∨ Disc (B1 u) = true) :
    prev Cert Disc Shield grade K (B1 u) = B1 u := by
  unfold prev rate
  rcases h with hc | hd
  · rw [hc]; simp
  · cases Cert (B1 u) with
    | true => simp
    | false => simp [hd]

theorem prev_eq_B2_of {Cert Disc Shield : ℕ → Bool} {grade : ℕ → ℕ}
    {K u : ℕ}
    (h : Cert (B2 u) = true ∨ Disc (B2 u) = true) :
    prev Cert Disc Shield grade K (B2 u) = B2 u := by
  unfold prev rate
  rcases h with hc | hd
  · rw [hc]; simp
  · cases Cert (B2 u) with
    | true => simp
    | false => simp [hd]

theorem B2_le_prev_B2 {Cert Disc Shield : ℕ → Bool} {grade : ℕ → ℕ}
    {K u : ℕ} (hK : 2 ≤ K) :
    B2 u ≤ prev Cert Disc Shield grade K (B2 u) := by
  unfold prev
  cases Cert (B2 u) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have h := rate_pos (Disc := Disc) (Shield := Shield)
      (grade := grade) (K := K) (b := B2 u) hK
    calc B2 u = 1 * B2 u := (one_mul _).symm
      _ ≤ rate Disc Shield grade K (B2 u) * B2 u :=
          Nat.mul_le_mul_right _ h

/-- With neither Certificate nor Discounted at `B1`, the previous
rank at `B1` already exceeds `B2`. -/
theorem B2_lt_prev_B1_of_not {Cert Disc Shield : ℕ → Bool}
    {grade : ℕ → ℕ} {K u : ℕ} (hK : 2 ≤ K)
    (hc : Cert (B1 u) = false) (hd : Disc (B1 u) = false) :
    B2 u < prev Cert Disc Shield grade K (B1 u) := by
  unfold prev rate
  rw [hc, hd]
  simp only [Bool.false_eq_true, ite_false]
  have hrate : 5 ≤ K * fee Shield grade (B1 u) := by
    have hge : 2 * 2 ^ 30 ≤ K * fee Shield grade (B1 u) :=
      Nat.mul_le_mul hK (fee_ge Shield grade (B1 u))
    omega
  calc B2 u < 5 * B1 u := B2_lt_five_mul_B1 u
    _ ≤ (K * fee Shield grade (B1 u)) * B1 u :=
        Nat.mul_le_mul_right _ hrate

/-- Both ends uncertified and undiscounted: the prev comparison is
exactly the fee comparison. -/
theorem prev_lt_iff_not_bad_of_not {Cert Disc Shield : ℕ → Bool}
    {grade : ℕ → ℕ} {K u : ℕ} (hK : 2 ≤ K)
    (hg1 : grade (idx (B1 u)) = grade1 u)
    (hg2 : grade (idx (B2 u)) = grade2 u)
    (hc1 : Cert (B1 u) = false) (hd1 : Disc (B1 u) = false)
    (hc2 : Cert (B2 u) = false) (hd2 : Disc (B2 u) = false) :
    prev Cert Disc Shield grade K (B1 u) <
        prev Cert Disc Shield grade K (B2 u) ↔
      ¬ Bad Shield u := by
  have hprev1 : prev Cert Disc Shield grade K (B1 u) =
      (K * fee Shield grade (B1 u)) * B1 u := by
    unfold prev rate; rw [hc1, hd1]; simp
  have hprev2 : prev Cert Disc Shield grade K (B2 u) =
      (K * fee Shield grade (B2 u)) * B2 u := by
    unfold prev rate; rw [hc2, hd2]; simp
  rw [hprev1, hprev2]
  constructor
  · intro hlt hbad
    have hge := fee_ge_of_bad hg1 hg2 hbad
    have hf2 := fee_pos Shield grade (B2 u)
    have hB := B1_pos u
    nlinarith [Nat.mul_le_mul_left K hge,
      Nat.mul_pos hf2 hB, B2_lt_five_mul_B1 u,
      Nat.mul_le_mul_left (K * fee Shield grade (B2 u))
        (B2_lt_five_mul_B1 u)]
  · intro hbad
    have hle := fee_le_of_not_bad hg1 hg2 hbad
    have hf2 := fee_pos Shield grade (B2 u)
    have hKpos : 0 < K * fee Shield grade (B2 u) :=
      Nat.mul_pos (by omega) hf2
    calc (K * fee Shield grade (B1 u)) * B1 u
        ≤ (K * (4 * fee Shield grade (B2 u))) * B1 u :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K hle)
      _ = (K * fee Shield grade (B2 u)) * (4 * B1 u) := by ring
      _ < (K * fee Shield grade (B2 u)) * B2 u :=
          (Nat.mul_lt_mul_left hKpos).mpr (four_mul_B1_lt_B2 u)

/-- Theorem 3, the complete prev comparison case table on S. -/
theorem prev_lt_iff {Cert Disc Shield : ℕ → Bool} {grade : ℕ → ℕ}
    {K u : ℕ} (hK : 2 ≤ K)
    (hg1 : grade (idx (B1 u)) = grade1 u)
    (hg2 : grade (idx (B2 u)) = grade2 u) :
    prev Cert Disc Shield grade K (B1 u) <
        prev Cert Disc Shield grade K (B2 u) ↔
      Cert (B1 u) = true ∨ Disc (B1 u) = true ∨
        (Cert (B2 u) = false ∧ Disc (B2 u) = false ∧
          ¬ Bad Shield u) := by
  have hB1lt : prev Cert Disc Shield grade K (B1 u) <
      prev Cert Disc Shield grade K (B2 u) →
      Cert (B1 u) = true ∨ Disc (B1 u) = true ∨
        (Cert (B2 u) = false ∧ Disc (B2 u) = false ∧
          ¬ Bad Shield u) := by
    intro hlt
    by_cases hc1 : Cert (B1 u) = true
    · exact Or.inl hc1
    by_cases hd1 : Disc (B1 u) = true
    · exact Or.inr (Or.inl hd1)
    have hc1f : Cert (B1 u) = false := by
      cases h : Cert (B1 u) <;> simp_all
    have hd1f : Disc (B1 u) = false := by
      cases h : Disc (B1 u) <;> simp_all
    have hgt := B2_lt_prev_B1_of_not (Cert := Cert) (Disc := Disc)
      (Shield := Shield) (grade := grade) (K := K) (u := u) hK hc1f hd1f
    have hc2f : Cert (B2 u) = false := by
      by_contra hne
      have hc2 : Cert (B2 u) = true := by
        cases h : Cert (B2 u) <;> simp_all
      rw [prev_eq_B2_of (Or.inl hc2)] at hlt
      omega
    have hd2f : Disc (B2 u) = false := by
      by_contra hne
      have hd2 : Disc (B2 u) = true := by
        cases h : Disc (B2 u) <;> simp_all
      rw [prev_eq_B2_of (Or.inr hd2)] at hlt
      omega
    exact Or.inr (Or.inr ⟨hc2f, hd2f,
      (prev_lt_iff_not_bad_of_not hK hg1 hg2 hc1f hd1f hc2f hd2f).mp
        hlt⟩)
  constructor
  · exact hB1lt
  · rintro (hc1 | hd1 | ⟨hc2f, hd2f, hbad⟩)
    · rw [prev_eq_B1_of (Or.inl hc1)]
      have h1 := B1_lt_B2 u
      have h2 := B2_le_prev_B2 (Cert := Cert) (Disc := Disc)
        (Shield := Shield) (grade := grade) (K := K) (u := u) hK
      omega
    · rw [prev_eq_B1_of (Or.inr hd1)]
      have h1 := B1_lt_B2 u
      have h2 := B2_le_prev_B2 (Cert := Cert) (Disc := Disc)
        (Shield := Shield) (grade := grade) (K := K) (u := u) hK
      omega
    · by_cases hc1 : Cert (B1 u) = true
      · rw [prev_eq_B1_of (Or.inl hc1)]
        have h1 := B1_lt_B2 u
        have h2 := B2_le_prev_B2 (Cert := Cert) (Disc := Disc)
          (Shield := Shield) (grade := grade) (K := K) (u := u) hK
        omega
      by_cases hd1 : Disc (B1 u) = true
      · rw [prev_eq_B1_of (Or.inr hd1)]
        have h1 := B1_lt_B2 u
        have h2 := B2_le_prev_B2 (Cert := Cert) (Disc := Disc)
          (Shield := Shield) (grade := grade) (K := K) (u := u) hK
        omega
      have hc1f : Cert (B1 u) = false := by
        cases h : Cert (B1 u) <;> simp_all
      have hd1f : Disc (B1 u) = false := by
        cases h : Disc (B1 u) <;> simp_all
      exact (prev_lt_iff_not_bad_of_not hK hg1 hg2 hc1f hd1f hc2f
        hd2f).mpr hbad

/-- The bad case: failure of the prev comparison forces
`¬Cert B1`, `¬Disc B1`, and (`Cert B2` or `Disc B2` or bad fee). -/
theorem not_prev_lt_iff {Cert Disc Shield : ℕ → Bool} {grade : ℕ → ℕ}
    {K u : ℕ} (hK : 2 ≤ K)
    (hg1 : grade (idx (B1 u)) = grade1 u)
    (hg2 : grade (idx (B2 u)) = grade2 u) :
    ¬ prev Cert Disc Shield grade K (B1 u) <
        prev Cert Disc Shield grade K (B2 u) ↔
      Cert (B1 u) = false ∧ Disc (B1 u) = false ∧
        (Cert (B2 u) = true ∨ Disc (B2 u) = true ∨ Bad Shield u) := by
  rw [prev_lt_iff hK hg1 hg2]
  cases Cert (B1 u) <;> cases Disc (B1 u) <;> cases Cert (B2 u) <;>
    cases Disc (B2 u) <;> simp

theorem prev_lt_of_cert_B1 {Cert Disc Shield : ℕ → Bool}
    {grade : ℕ → ℕ} {K u : ℕ} (hK : 2 ≤ K)
    (hg1 : grade (idx (B1 u)) = grade1 u)
    (hg2 : grade (idx (B2 u)) = grade2 u)
    (hc : Cert (B1 u) = true) :
    prev Cert Disc Shield grade K (B1 u) <
      prev Cert Disc Shield grade K (B2 u) :=
  (prev_lt_iff hK hg1 hg2).mpr (Or.inl hc)

theorem prev_lt_of_disc_B1 {Cert Disc Shield : ℕ → Bool}
    {grade : ℕ → ℕ} {K u : ℕ} (hK : 2 ≤ K)
    (hg1 : grade (idx (B1 u)) = grade1 u)
    (hg2 : grade (idx (B2 u)) = grade2 u)
    (hd : Disc (B1 u) = true) :
    prev Cert Disc Shield grade K (B1 u) <
      prev Cert Disc Shield grade K (B2 u) :=
  (prev_lt_iff hK hg1 hg2).mpr (Or.inr (Or.inl hd))

#print axioms idx_B1
#print axioms idx_B2
#print axioms grade_counts
#print axioms fee_le_iff_not_bad
#print axioms rate_B1_le_four_iff
#print axioms prev_lt_iff
#print axioms not_prev_lt_iff

end FeeRateGradeS
