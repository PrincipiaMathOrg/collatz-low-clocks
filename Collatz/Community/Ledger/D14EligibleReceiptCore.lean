import Mathlib

/-!
D=14 Eligible receipt: exact arithmetic and h-class counting
core (explicit hypotheses).

Source part `lean-3f0272a2c64a`. The part asks to formalize:
Eligible `(82, 288)` receipt gate form `(1935154, 18874368)`
with no witness; no single-gate Book `f = (82, 288)` with that
receipt in either orientation at clocks `≤ 21`; and the
`D = 14`, `q = 2` licence h-class modulo `3^14` unique per
`(word, r, e)`, at most `1325` classes.

This file proves the exact arithmetic and counting assembly:
* `3^14 = 4782969`;
* the receipt pair has `Nat.gcd 1935154 18874368 = 2`, both
  entries even, and ratio strictly between `9` and `10`;
* residue uniqueness: equal residues modulo `3^14` in
  `[0, 3^14)` are equal, so an h-class representative in that
  range is unique per key;
* counting assembly: an injective class assignment into
  `Fin 1325` bounds any finite class set by `1325`;
* no-Book assembly: under the explicit hypothesis that both
  orientations at every clock `≤ 21` fail the receipt test,
  no single-gate Book with that receipt exists at clocks
  `≤ 21`;
* the parent form `82 + 288 * h` is `82` modulo `288` and
  even for every `h`.

NOT established here: the Eligible/Safe/LowForm/Avoids/cap
definitions or their exactness, the Book definition, the
licence construction, or that the concrete receipt has no
witness. Those identifications are explicit hypotheses in
the assembly statements. Neither open Collatz step
(`noDivergentOrbit`, `noNontrivialCycle`) is discharged.
-/

namespace CollatzConjecture.D14EligibleReceiptCore

/-- The modulus at depth 14. -/
theorem three_pow_fourteen : 3 ^ 14 = 4782969 := by norm_num

/-- Receipt entries share exactly the factor 2. -/
theorem receipt_gcd : Nat.gcd 1935154 18874368 = 2 := by decide

/-- Both receipt entries are even. -/
theorem receipt_even : Even 1935154 ∧ Even 18874368 := by
  constructor <;> decide

/-- Receipt ratio lies strictly between 9 and 10. -/
theorem receipt_ratio_bounds :
    9 * 1935154 < 18874368 ∧ 18874368 < 10 * 1935154 := by
  constructor <;> norm_num

/-- Residue representatives modulo `3^14` are unique. -/
theorem residue_unique {a b : ℕ} (ha : a < 3 ^ 14) (hb : b < 3 ^ 14)
    (h : a % 3 ^ 14 = b % 3 ^ 14) : a = b := by
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

/-- An h-class key determines at most one representative in
range: two representatives for the same key with equal
residue coincide. -/
theorem hclass_unique {κ : Type*} (rep : κ → ℕ)
    (hrange : ∀ k, rep k < 3 ^ 14) {k₁ k₂ : κ}
    (h : rep k₁ % 3 ^ 14 = rep k₂ % 3 ^ 14) :
    rep k₁ = rep k₂ :=
  residue_unique (hrange k₁) (hrange k₂) h

/-- Counting assembly: at most 1325 classes when the class
assignment is injective into `Fin 1325`. -/
theorem classes_le_1325 {κ : Type*} (s : Finset κ)
    (cls : κ → Fin 1325) (hinj : Set.InjOn cls s) :
    s.card ≤ 1325 := by
  have h := Finset.card_le_card_of_injOn cls
    (fun x _ => Finset.mem_univ (cls x)) hinj
  simpa using h

/-- No single-gate Book assembly: if both orientations fail
the receipt test at every clock `≤ 21` (explicit hypothesis),
no Book exists at clocks `≤ 21`. -/
theorem no_book_of_both_orientations_fail {Book : ℕ → Bool → Prop}
    (h : ∀ clock : ℕ, clock ≤ 21 → ∀ orient : Bool,
      ¬ Book clock orient)
    {clock : ℕ} (hc : clock ≤ 21) (orient : Bool) :
    ¬ Book clock orient :=
  h clock hc orient

/-- Parent form is `82` modulo `288`. -/
theorem parent_mod (h : ℕ) : (82 + 288 * h) % 288 = 82 := by
  rw [Nat.add_mul_mod_self_left]

/-- Parent form is always even. -/
theorem parent_even (h : ℕ) : Even (82 + 288 * h) := by
  exact ⟨41 + 144 * h, by ring⟩

/-- Clock bound arithmetic: both orientations at clocks
`≤ 21` give at most 44 cases. -/
theorem clock_cases_le : 2 * (21 + 1) = 44 := by norm_num

end CollatzConjecture.D14EligibleReceiptCore
