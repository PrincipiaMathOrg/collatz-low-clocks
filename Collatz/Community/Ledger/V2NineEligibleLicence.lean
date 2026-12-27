import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# v2 = 9 witness-none Eligible classification and D = 50 licence (abstract core)

Formalizes jackrichardson's note `n-4287776f81`.  This is
verification/formalization of that argument, not a new mechanism, and it
discharges neither row-314 callback.

`Clauses c S` below is the exact conjunction of congruence clauses in the
ledger's witness-none `Eligible` definition
(`Row314FootInterior.lean`, with `Safe`'s third disjunct from
`ThreeHeightSixGateCertificates.lean` and `LowForm` from
`Row314FootCore.lean`), restated standalone so this file needs no ledger
imports: `Safe` third disjunct, `c % 288 = 82`, `S % 288 = 0`, `LowForm`,
`Avoids c S 4608 946`, and the witness-none clause `Avoids c S 576 82`,
with `Avoids a b m r` meaning `a % gcd b m ≠ r % gcd b m` as in the ledger.

Results:

* `classification`: for `S = 9 * 2 ^ v` with `5 ≤ v ≤ 9` and `c < 9216`,
  the clauses hold only at `v = 9` with `c ∈ {4402, 9010}`.  So
  witness-none Eligible congruence clauses force `v2(S) ≥ 9` (in this
  range), not `≥ 10`.
* `form_clauses`, `form_cap`, `form_legal`: the form `(4402, 4608)`
  satisfies the clauses, the cap clauses `4402 < 2^30 * fc`,
  `4608 ≤ 2^30 * fs` for every source with `fc ≥ 1`, `fs ≥ 1`
  (witness-none cap is `1`, `low = 2^30`), and the per-gate Legal clauses
  `0 < 4402`, `2^j ∣ 4608` for `j ≤ 9`.
* `licence_chart`: `T^[9] (9 * (4402 + 4608 * n) - 1) = 6268 + 6561 * n`
  for the shortcut map `T`.
* `licence_progression`: the explicit progressions of `n-4287776f81`
  satisfy the priced licence equation
  `3^46 * (6268 + 6561 * n + 1) = 2^46 * (2^24 * (737 + 2592 * h) + 1)`
  with donor below buyer, `4402 + 4608 * n < 82 + 288 * h`;
  `priced` is `2^79 < 3^50`, depth `D = 46 + 4 + 2 - 2 = 50`.

Connection to Collatz: this serves `noDivergentOrbit` /
`noNontrivialCycle` only through the row-314 `Q (B)`, `B = 82 + 288 * h`,
obligation at `Row314ResidualBuyerRank.rank` (`open_steps_iff_callbacks`).
It shows the shallowest abstract Interior tariff-1 form passes every Book
clause except `connects` and carries a priced solvable upper-arm licence.
Remaining explicit links: identification of `Clauses`/`T` with the ledger
`Eligible`/`Safe`/`LowForm`/`shortcutStep` definitions, a multi-gate
`connects` path through a v2 = 9 receipt, lower-arm contact, both
callbacks, and ChartAsk.  Neither callback is discharged and Collatz is
not proved.
-/

namespace V2NineEligibleLicence

set_option exponentiation.threshold 2048

/-- Ledger `Avoids`: the progression `a + b * k` never hits `residue`
modulo `modulus`, stated via the gcd. -/
def Avoids (a b modulus residue : ℕ) : Prop :=
  a % (Nat.gcd b modulus) ≠ residue % (Nat.gcd b modulus)

instance (a b modulus residue : ℕ) : Decidable (Avoids a b modulus residue) := by
  unfold Avoids
  infer_instance

/-- Witness-none Eligible congruence clauses for a form `(c, S)`, exactly
as in the ledger definitions (see file header). -/
def Clauses (c S : ℕ) : Prop :=
  c % 288 = 82 ∧ S % 288 = 0 ∧ 278 ≤ 3 * c ∧
  Avoids (9 * c) (9 * S) 1024 2 ∧ Avoids (3 * c) (3 * S) 512 22 ∧
  Avoids (3 * c) (3 * S) 4194304 278 ∧
  Avoids c S 2304 1522 ∧ Avoids c S 4608 370 ∧
  Avoids c S 9216 2674 ∧ Avoids c S 9437184 6010930 ∧
  Avoids c S 4608 946 ∧ Avoids c S 576 82

instance (c S : ℕ) : Decidable (Clauses c S) := by
  unfold Clauses
  infer_instance

/-- Classification: with `S = 9 * 2 ^ v`, `5 ≤ v ≤ 9`, the witness-none
Eligible congruence clauses have no solutions for `v = 5, 6, 7, 8` and
exactly `c ∈ {4402, 9010}` modulo `9216` at `v = 9`. -/
theorem classification {v c : ℕ} (hv1 : 5 ≤ v) (hv2 : v ≤ 9) (hc : c < 9216)
    (h : Clauses c (9 * 2 ^ v)) : v = 9 ∧ (c = 4402 ∨ c = 9010) := by
  have hc288 : c % 288 = 82 := h.1
  obtain ⟨t, rfl, ht32⟩ : ∃ t, c = 82 + 288 * t ∧ t < 32 :=
    ⟨c / 288, by omega, by omega⟩
  interval_cases v <;> interval_cases t <;> revert h <;> decide

/-- Both v2 = 9 classes satisfy the clauses. -/
theorem clauses_at_nine : Clauses 4402 4608 ∧ Clauses 9010 4608 := by decide

/-- The form `(4402, 4608)` satisfies the Eligible congruence clauses. -/
theorem form_clauses : Clauses 4402 4608 := clauses_at_nine.1

/-- Cap clauses for `(4402, 4608)` with witness none (cap `1`,
`low = 2 ^ 30`): they hold for every source form with constant and slope
at least `1`. -/
theorem form_cap {fc fs : ℕ} (hfc : 1 ≤ fc) (hfs : 1 ≤ fs) :
    4402 < 2 ^ 30 * fc ∧ 4608 ≤ 2 ^ 30 * fs := by
  constructor
  · calc 4402 < 2 ^ 30 * 1 := by norm_num
      _ ≤ 2 ^ 30 * fc := Nat.mul_le_mul_left _ hfc
  · calc 4608 ≤ 2 ^ 30 * 1 := by norm_num
      _ ≤ 2 ^ 30 * fs := Nat.mul_le_mul_left _ hfs

/-- Per-gate Legal clauses for `(4402, 4608)`: positive constant and
`2 ^ j ∣ 4608` for every gate clock `j ≤ 9 = v2(4608)`. -/
theorem form_legal : 0 < 4402 ∧ ∀ j : ℕ, j ≤ 9 → 2 ^ j ∣ 4608 := by
  refine ⟨by norm_num, fun j hj => ?_⟩
  have h : (2 : ℕ) ^ j ∣ 2 ^ 9 := pow_dvd_pow 2 hj
  exact h.trans ⟨9, by norm_num⟩

/-- The shortcut Collatz map. -/
def T (x : ℕ) : ℕ := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

/-- Chart identity: nine shortcut steps send the upper arm
`9 * (4402 + 4608 * n) - 1` to `6268 + 6561 * n`. -/
theorem licence_chart (n : ℕ) :
    T^[9] (9 * (4402 + 4608 * n) - 1) = 6268 + 6561 * n := by
  have h1 : T (39617 + 41472 * n) = 59426 + 62208 * n := by
    unfold T; split_ifs <;> omega
  have h2 : T (59426 + 62208 * n) = 29713 + 31104 * n := by
    unfold T; split_ifs <;> omega
  have h3 : T (29713 + 31104 * n) = 44570 + 46656 * n := by
    unfold T; split_ifs <;> omega
  have h4 : T (44570 + 46656 * n) = 22285 + 23328 * n := by
    unfold T; split_ifs <;> omega
  have h5 : T (22285 + 23328 * n) = 33428 + 34992 * n := by
    unfold T; split_ifs <;> omega
  have h6 : T (33428 + 34992 * n) = 16714 + 17496 * n := by
    unfold T; split_ifs <;> omega
  have h7 : T (16714 + 17496 * n) = 8357 + 8748 * n := by
    unfold T; split_ifs <;> omega
  have h8 : T (8357 + 8748 * n) = 12536 + 13122 * n := by
    unfold T; split_ifs <;> omega
  have h9 : T (12536 + 13122 * n) = 6268 + 6561 * n := by
    unfold T; split_ifs <;> omega
  have h0 : 9 * (4402 + 4608 * n) - 1 = 39617 + 41472 * n := by omega
  rw [h0]
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- The licence is priced: `2 ^ (9 + 46 + 24) < 3 ^ (46 + 4)`, i.e.
`2 ^ 79 < 3 ^ 50`, at depth `D = 46 + 4 + 2 - 2 = 50`. -/
theorem priced : 2 ^ 79 < 3 ^ 50 := by norm_num

/-- Explicit solvable licence progression (`n-4287776f81`): for every
`k`, the stated `n, h` satisfy the licence equation for the upper arm
`737 + 2592 * h` and the donor `4402 + 4608 * n` is below the buyer
`82 + 288 * h`. -/
theorem licence_progression (k : ℕ) :
    3 ^ 46 * (6268 + 6561 * (35647167294720631363235
        + 37778931862957161709568 * k) + 1)
      = 2 ^ 46 * (2 ^ 24 * (737 + 2592 * (677388915087013616695558
        + 717897987691852588770249 * k)) + 1)
    ∧ 4402 + 4608 * (35647167294720631363235
        + 37778931862957161709568 * k)
      < 82 + 288 * (677388915087013616695558
        + 717897987691852588770249 * k) := by
  constructor
  · ring
  · ring_nf
    omega

#print axioms classification
#print axioms form_clauses
#print axioms form_cap
#print axioms form_legal
#print axioms licence_chart
#print axioms priced
#print axioms licence_progression

end V2NineEligibleLicence
