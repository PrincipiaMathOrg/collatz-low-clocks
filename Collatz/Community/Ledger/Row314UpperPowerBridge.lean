import Collatz.Community.Ledger.Row314GapSidePersistent
import Collatz.Community.Ledger.ShortcutBasics

/-!
# Gap arm selection and the upper-power bridge exclusion on row 314

The Lean target of part lean-6b366144720b, from note n-25d780d5d9 (@kelvinleung).

* `gap_upper_of_lower_path`, `gap_lower_of_upper_path` and the `Meets` forms
  `gap_upper_of_lower_contact`, `gap_lower_of_upper_contact`: at a `Gap` buyer `b`, a positive
  contact of one arm inside the funded interval `a ≤ previous b / intervalCost` (a literal
  `Row314FundedBasin.Path`, or an orbit contact with independent clocks) leaves the other arm
  without any `Path` contact in that interval.
* The phase bound `b % 576 = 82 → b ≤ previous b` used by `Row314ResidualBuyerRank.menu` is
  already on the ledger as `Row314GapSidePersistent.physical`; it is used here, not restated.
* `bridgeClockLower`, `bridgeClockUpper`: for `B = parent (2^24 t) = 82 + 288·2^24 t`,
  `T^29 B = 566 + 3^22 t` and `T^29 (9B - 1) = 182 + 3^21 t`.
* `lower_contact_odd`: for odd `j ≥ 9` with `182 + 3^21 t = 2^j`, the signed tail gives
  `T^(j+28) B = 2·3^((j-3)/2) + 1`; `upper_hits_one`: `T^(j+29) (9B - 1) = 1`.
* `cost_mul_le_odd`: `intervalCost · (2·3^((j-3)/2) + 1) ≤ B` for odd `j ≥ 21001`, by exact
  integer powers and `3^5 < 2^8`.
* `covered_of_power`, `not_gap_of_power`, `not_source_of_power`: on that family the funded basin
  covers `B` at its own price, so `B` is not a `Gap` buyer and `¬ Source (2^24 t)`.

The power condition is kept as an equation between exponents, so no modular lifting is needed.
Which `t` satisfy it (a discrete logarithm of `182` modulo `3^21`) is not formalized here.
Nothing here proves a link of the open steps.
-/

namespace CollatzConjecture.Row314UpperPowerBridge

open Function
open Row314CommonRank (parent)
open Row314ExternalBudget (previous)
open Row314ExternalFrontier (Gap intervalCost gap_iff)
open Row314FundedBasin (Path Covered of_meets of_inside)
open Row314SmallerTransfers (Meets)
open Row314ResidualBuyerRank (Source)

/-! ### Arm selection at a `Gap` buyer -/

/-- `Gap` with its `let` unfolded. -/
theorem gap_cases {b : ℕ} (gap : Gap b) :
    (∀ a, 0 < a → a ≤ previous b / intervalCost → ¬Path previous (previous b) b a) ∨
      (∀ a, 0 < a → a ≤ previous b / intervalCost →
        ¬Path previous (previous b) (9 * b - 1) a) :=
  gap

/-- A funded lower-arm contact in the interval makes the upper arm the blocked side. -/
theorem gap_upper_of_lower_path {b a : ℕ} (gap : Gap b) (ap : 0 < a)
    (fit : a ≤ previous b / intervalCost) (route : Path previous (previous b) b a) :
    ∀ c, 0 < c → c ≤ previous b / intervalCost →
      ¬Path previous (previous b) (9 * b - 1) c := by
  rcases gap_cases gap with lower | upper
  · exact absurd route (lower a ap fit)
  · exact upper

/-- A funded upper-arm contact in the interval makes the lower arm the blocked side. -/
theorem gap_lower_of_upper_path {b a : ℕ} (gap : Gap b) (ap : 0 < a)
    (fit : a ≤ previous b / intervalCost) (route : Path previous (previous b) (9 * b - 1) a) :
    ∀ c, 0 < c → c ≤ previous b / intervalCost → ¬Path previous (previous b) b c := by
  rcases gap_cases gap with lower | upper
  · exact lower
  · exact absurd route (upper a ap fit)

/-- Orbit form, independent clocks: `T^i b = T^k a` with `0 < a ≤ previous b / intervalCost`. -/
theorem gap_upper_of_lower_contact {b a : ℕ} (gap : Gap b) (ap : 0 < a)
    (fit : a ≤ previous b / intervalCost) (meet : Meets b a) :
    ∀ c, 0 < c → c ≤ previous b / intervalCost →
      ¬Path previous (previous b) (9 * b - 1) c :=
  gap_upper_of_lower_path gap ap fit (of_meets meet)

theorem gap_lower_of_upper_contact {b a : ℕ} (gap : Gap b) (ap : 0 < a)
    (fit : a ≤ previous b / intervalCost) (meet : Meets (9 * b - 1) a) :
    ∀ c, 0 < c → c ≤ previous b / intervalCost → ¬Path previous (previous b) b c :=
  gap_lower_of_upper_path gap ap fit (of_meets meet)

/-! ### The bridge buyer `B = 82 + 288 · 2^24 t` -/

/-- n-25d780d5d9: `T^29 B = 566 + 3^22 t` at `B = 82 + 288 · 2^24 t`. -/
theorem bridgeClockLower (t : ℕ) :
    shortcutStep^[29] (82 + 288 * 2 ^ 24 * t) = 566 + 3 ^ 22 * t := by
  rw [show 82 + 288 * 2 ^ 24 * t = 82 + 2 ^ 29 * (9 * t) by ring, shortcutIterate_add_pow]
  rw [show shortcutStep^[29] 82 = 566 by decide +kernel,
    show shortcutSlope 29 82 = 3 ^ 20 by decide +kernel]
  ring

/-- n-25d780d5d9: `T^29 (9B - 1) = 182 + 3^21 t`. -/
theorem bridgeClockUpper (t : ℕ) :
    shortcutStep^[29] (9 * (82 + 288 * 2 ^ 24 * t) - 1) = 182 + 3 ^ 21 * t := by
  rw [show 9 * (82 + 288 * 2 ^ 24 * t) - 1 = 737 + 2 ^ 29 * (81 * t) by omega,
    shortcutIterate_add_pow]
  rw [show shortcutStep^[29] 737 = 182 by decide +kernel,
    show shortcutSlope 29 737 = 3 ^ 17 by decide +kernel]
  ring

/-- `T^2 (4m + 1) = 3m + 1`, the statement of `NearNeighborDescent.two`, restated here to keep
21 further modules out of this file's closure. -/
theorem signedPlusStep (m : ℕ) : shortcutStep^[2] (4 * m + 1) = 3 * m + 1 := by
  have odd : ¬Even (4 * m + 1) := by rw [Nat.even_iff]; omega
  have even : Even (6 * m + 2) := by rw [Nat.even_iff]; omega
  have first : shortcutStep (4 * m + 1) = 6 * m + 2 := by
    rw [shortcutStep, ite_eq_right odd]
    omega
  rw [iterate_succ_apply, iterate_one, first, shortcutStep, ite_eq_left even]
  omega

/-- The signed `+1` tail: `T^(2n) (3^a 2^(2n+1) + 1) = 2 · 3^(a+n) + 1`. -/
theorem plus_tail (n a : ℕ) :
    shortcutStep^[2 * n] (3 ^ a * 2 ^ (2 * n + 1) + 1) = 2 * 3 ^ (a + n) + 1 := by
  induction n generalizing a with
  | zero => simp only [mul_zero, iterate_zero, id_eq, zero_add, pow_one, add_zero]; ring
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, iterate_add_apply,
      show 3 ^ a * 2 ^ (2 * n + 2 + 1) + 1 = 4 * (3 ^ a * 2 ^ (2 * n + 1)) + 1 by ring,
      signedPlusStep, show 3 * (3 ^ a * 2 ^ (2 * n + 1)) + 1 = 3 ^ (a + 1) * 2 ^ (2 * n + 1) + 1 by
        ring, ih]
    ring_nf

/-- The eight-clock prefix `3 · 2^(2n+9) + 20 ↦ 27 · 2^(2n+1) + 1`. -/
theorem lower_prefix (n : ℕ) :
    shortcutStep^[8] (3 * 2 ^ (2 * n + 9) + 20) = 3 ^ 3 * 2 ^ (2 * n + 1) + 1 := by
  rw [show 3 * 2 ^ (2 * n + 9) + 20 = 20 + 2 ^ 8 * (6 * 2 ^ (2 * n)) by ring,
    shortcutIterate_add_pow, show shortcutStep^[8] 20 = 1 by decide +kernel,
    show shortcutSlope 8 20 = 9 by decide +kernel]
  ring

/-- The lower arm from clock 29: `T^(8+2n) (3 · 2^(2n+9) + 20) = D`, `D = 2 · 3^(n+3) + 1`. -/
theorem lower_tail (n : ℕ) :
    shortcutStep^[2 * n + 8] (3 * 2 ^ (2 * n + 9) + 20) = 2 * 3 ^ (n + 3) + 1 := by
  rw [iterate_add_apply, lower_prefix, plus_tail, add_comm 3 n]

/-- Upper arm on the upper-power family: `T^(29 + j) (9B - 1) = 1` when `182 + 3^21 t = 2^j`. -/
theorem upper_hits_one {t j : ℕ} (hpow : 182 + 3 ^ 21 * t = 2 ^ j) :
    shortcutStep^[j + 29] (9 * (82 + 288 * 2 ^ 24 * t) - 1) = 1 := by
  rw [iterate_add_apply, bridgeClockUpper, hpow, shortcutIterate_two_pow]

/-- Lower arm on the upper-power family: `T^(2n + 37) B = 2 · 3^(n+3) + 1` when
`182 + 3^21 t = 2^(2n+9)` (clock `j + 28`, `j = 2n + 9`). -/
theorem lower_contact {t n : ℕ} (hpow : 182 + 3 ^ 21 * t = 2 ^ (2 * n + 9)) :
    shortcutStep^[2 * n + 8 + 29] (82 + 288 * 2 ^ 24 * t) = 2 * 3 ^ (n + 3) + 1 := by
  rw [iterate_add_apply, bridgeClockLower,
    show 566 + 3 ^ 22 * t = 3 * (182 + 3 ^ 21 * t) + 20 by ring, hpow, lower_tail]

/-- `3^(n+4) ≤ 2^(2n - 4108)` for `n ≥ 10496`, from `3^5 < 2^8`. -/
theorem three_pow_le (n : ℕ) (hn : 10496 ≤ n) : 3 ^ (n + 4) ≤ 2 ^ (2 * n - 4108) := by
  obtain ⟨q, r, hr, hqr⟩ : ∃ q r, r < 5 ∧ n + 4 = 5 * q + r :=
    ⟨(n + 4) / 5, (n + 4) % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod _ _).symm⟩
  rw [hqr, pow_add, pow_mul]
  calc (3 ^ 5) ^ q * 3 ^ r ≤ (2 ^ 8) ^ q * 2 ^ 7 := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) q)
        calc 3 ^ r ≤ 3 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ 2 ^ 7 := by norm_num
    _ = 2 ^ (8 * q + 7) := by rw [pow_add, pow_mul]
    _ ≤ 2 ^ (2 * n - 4108) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The upper estimate with the factor `E = 2^4096` kept abstract. -/
theorem cost_upper (E n : ℕ) (hn : 10496 ≤ n) :
    3 ^ 21 * (E * (196609 * (2 * 3 ^ (n + 3) + 1))) ≤
      2 ^ 34 * (E * (2 ^ 18 * 2 ^ (2 * n - 4108))) := by
  have hD : 2 * 3 ^ (n + 3) + 1 ≤ 3 ^ (n + 4) := by
    rw [show 3 ^ (n + 4) = 3 ^ (n + 3) * 3 from pow_succ 3 (n + 3)]
    have := Nat.one_le_pow (n + 3) 3 (by norm_num)
    omega
  have h21 : (3 : ℕ) ^ 21 ≤ 2 ^ 34 := by norm_num
  have h18 : (196609 : ℕ) ≤ 2 ^ 18 := by norm_num
  have inner : 196609 * (2 * 3 ^ (n + 3) + 1) ≤ 2 ^ 18 * 2 ^ (2 * n - 4108) :=
    Nat.mul_le_mul h18 (hD.trans (three_pow_le n hn))
  exact Nat.mul_le_mul h21 (Nat.mul_le_mul_left E inner)

theorem cost_exponent (n : ℕ) (hn : 10496 ≤ n) :
    2 ^ 34 * (2 ^ 4096 * (2 ^ 18 * 2 ^ (2 * n - 4108))) = 2 ^ (2 * n + 40) := by
  have hexp : 34 + (4096 + (18 + (2 * n - 4108))) = 2 * n + 40 := by omega
  rw [← pow_add, ← pow_add, ← pow_add, hexp]

theorem cost_lower {t n : ℕ} (hpow : 182 + 3 ^ 21 * t = 2 ^ (2 * n + 9)) :
    2 ^ (2 * n + 40) ≤ 3 ^ 21 * (82 + 288 * 2 ^ 24 * t) := by
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ (2 * n + 8) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = 3 ^ 21 * t := ⟨_, rfl⟩
  have h2 : 2 ^ (2 * n + 9) = 2 * P := by rw [hP, ← pow_succ']
  have h182 : 182 ≤ P := by
    have mono : 2 ^ 8 ≤ 2 ^ (2 * n + 8) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 8 (2 * n))
    have : (182 : ℕ) ≤ 2 ^ 8 := by norm_num
    exact hP ▸ this.trans mono
  have e40 : 2 ^ (2 * n + 40) = 2 ^ 32 * P := by rw [hP, ← pow_add]; ring_nf
  have e : 3 ^ 21 * (82 + 288 * 2 ^ 24 * t) = 3 ^ 21 * 82 + 288 * 2 ^ 24 * X := by
    rw [hX]; ring
  rw [← hX, h2] at hpow
  -- `omega` would try to unfold the power atoms in `hP`, `hX`; clear them first.
  have hPX : P ≤ X := by clear hP hX e40 e h2; omega
  rw [e40, e]
  calc 2 ^ 32 * P ≤ 288 * 2 ^ 24 * X := Nat.mul_le_mul (by norm_num) hPX
    _ ≤ 3 ^ 21 * 82 + 288 * 2 ^ 24 * X := Nat.le_add_left _ _

/-- **The interval bound** `intervalCost · D ≤ B` on the upper-power family, with
`intervalCost = 2^4096 · 196609`, `D = 2 · 3^(n+3) + 1`, `B = 82 + 288 · 2^24 t`
(n-25d780d5d9; `j = 2n + 9 ≥ 21001`). -/
theorem cost_mul_le {t n : ℕ} (hn : 10496 ≤ n) (hpow : 182 + 3 ^ 21 * t = 2 ^ (2 * n + 9)) :
    2 ^ 4096 * (196609 * (2 * 3 ^ (n + 3) + 1)) ≤ 82 + 288 * 2 ^ 24 * t := by
  have h := ((cost_upper (2 ^ 4096) n hn).trans (cost_exponent n hn).le).trans (cost_lower hpow)
  exact Nat.le_of_mul_le_mul_left h (by positivity)

theorem parent_eq (t : ℕ) : parent (2 ^ 24 * t) = 82 + 288 * 2 ^ 24 * t := by
  show 82 + 288 * (2 ^ 24 * t) = 82 + 288 * 2 ^ 24 * t
  ring

theorem phase (t : ℕ) : (82 + 288 * 2 ^ 24 * t) % 576 = 82 := by
  rw [show 82 + 288 * 2 ^ 24 * t = 82 + 576 * (2 ^ 23 * t) by ring, Nat.add_mul_mod_self_left]

/-- The signed lower tail at clock `j + 28`, `D = 2 · 3^((j-3)/2) + 1` (n-25d780d5d9). -/
theorem lower_contact_odd {t j : ℕ} (hj : Odd j) (h9 : 9 ≤ j)
    (hpow : 182 + 3 ^ 21 * t = 2 ^ j) :
    shortcutStep^[j + 28] (82 + 288 * 2 ^ 24 * t) = 2 * 3 ^ ((j - 3) / 2) + 1 := by
  obtain ⟨k, rfl⟩ := hj
  have e1 : 2 * k + 1 = 2 * (k - 4) + 9 := by clear hpow; omega
  have e2 : 2 * k + 1 + 28 = 2 * (k - 4) + 8 + 29 := by clear hpow; omega
  have e3 : (2 * k + 1 - 3) / 2 = k - 4 + 3 := by clear hpow; omega
  rw [e1] at hpow
  rw [e2, e3, lower_contact hpow]

/-- `cost_mul_le` in the exponent `j` of the part statement. -/
theorem cost_mul_le_odd {t j : ℕ} (hj : Odd j) (big : 21001 ≤ j)
    (hpow : 182 + 3 ^ 21 * t = 2 ^ j) :
    2 ^ 4096 * (196609 * (2 * 3 ^ ((j - 3) / 2) + 1)) ≤ 82 + 288 * 2 ^ 24 * t := by
  obtain ⟨k, rfl⟩ := hj
  have e1 : 2 * k + 1 = 2 * (k - 4) + 9 := by clear hpow; omega
  have e3 : (2 * k + 1 - 3) / 2 = k - 4 + 3 := by clear hpow; omega
  have hn : 10496 ≤ k - 4 := by clear hpow; omega
  rw [e1] at hpow
  rw [e3]
  exact cost_mul_le hn hpow

/-- The same bound with `intervalCost` folded. -/
theorem intervalCost_mul_le {t j : ℕ} (hj : Odd j) (big : 21001 ≤ j)
    (hpow : 182 + 3 ^ 21 * t = 2 ^ j) :
    intervalCost * (2 * 3 ^ ((j - 3) / 2) + 1) ≤ 82 + 288 * 2 ^ 24 * t := by
  show 2 ^ 4096 * 196609 * _ ≤ _
  rw [Nat.mul_assoc]
  exact cost_mul_le_odd hj big hpow

/-- On the upper-power family the funded basin covers the bridge buyer at its own price. -/
theorem covered_of_power {t j : ℕ} (hj : Odd j) (big : 21001 ≤ j)
    (hpow : 182 + 3 ^ 21 * t = 2 ^ j) :
    Covered previous (82 + 288 * 2 ^ 24 * t) (previous (82 + 288 * 2 ^ 24 * t)) := by
  have h9 : 9 ≤ j := by clear hpow; omega
  apply of_inside
  refine ⟨2 * 3 ^ ((j - 3) / 2) + 1, 1, ⟨j + 28, 0, ?_⟩, ⟨j + 29, 0, ?_⟩,
    Nat.succ_pos _, Nat.one_pos, ?_⟩
  · rw [lower_contact_odd hj h9 hpow, iterate_zero_apply]
  · rw [upper_hits_one hpow, iterate_zero_apply]
  · rw [max_eq_left (Nat.le_add_left 1 _)]
    exact (cost_mul_le_odd hj big hpow).trans (Row314GapSidePersistent.physical (phase t))

theorem not_gap_of_power {t j : ℕ} (hj : Odd j) (big : 21001 ≤ j)
    (hpow : 182 + 3 ^ 21 * t = 2 ^ j) : ¬Gap (82 + 288 * 2 ^ 24 * t) :=
  fun gap => gap_iff.mp gap (covered_of_power hj big hpow)

/-- **Upper-power bridge exclusion.** For odd `j ≥ 21001` with `182 + 3^21 t = 2^j`,
`h = 2^24 t` is not a residual row-314 `Source`. -/
theorem not_source_of_power {t j : ℕ} (hj : Odd j) (big : 21001 ≤ j)
    (hpow : 182 + 3 ^ 21 * t = 2 ^ j) : ¬Source (2 ^ 24 * t) := by
  intro src
  have gap := src.gap
  rw [parent_eq] at gap
  exact not_gap_of_power hj big hpow gap

#print axioms gap_upper_of_lower_path
#print axioms gap_lower_of_upper_path
#print axioms gap_upper_of_lower_contact
#print axioms gap_lower_of_upper_contact
#print axioms bridgeClockLower
#print axioms bridgeClockUpper
#print axioms lower_contact_odd
#print axioms upper_hits_one
#print axioms cost_mul_le
#print axioms intervalCost_mul_le
#print axioms covered_of_power
#print axioms not_source_of_power

end CollatzConjecture.Row314UpperPowerBridge
