import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Arithmetic core of the four-arm price obstruction
(part `lean-59175e808c2f`, triage classification `n-0b16f3c3b0`).

The original four-arm caller, gate and donor lie in residue classes
`91`, `10` and `244` modulo `288`, none of which is the row-314
parent class `82`.  At the protected weight the multiplier is at
least `2^640`, against the original coefficient `81000 < 2^17`, a
ratio above `2^623`.  A cheaper donor call needs
`parent > L * donor` with `L > 2^77`, and a guarded buyer needs
ratio `R > 2^546`.  The tile upper interval is `(3585, 3612]`, not
`[3584, 3611]`, with gap `513 * 2^(E-12)`.  Shifted arms need
`c <= C * (1 + r)` with `r >= 108`, count `2^s - 108`, `m >= 3`.

Identifying these quantities with
`Row314MiddleFootprints.weight L`, the landed
`FourArmFreeDigits.paired_from`/`many`, and an actual guarded buyer
remains an explicit hypothesis of the consumer theorem.  No
callback is discharged.
-/

set_option exponentiation.threshold 5000

namespace FourArmPriceObstruction

/-- None of the three original residue classes is the parent class. -/
theorem residues_not_parent {B gate donor : Nat}
    (hB : B % 288 = 91) (hgate : gate % 288 = 10)
    (hdonor : donor % 288 = 244) :
    B % 288 ≠ 82 ∧ gate % 288 ≠ 82 ∧ donor % 288 ≠ 82 := by
  omega

/-- The three original classes are pairwise distinct. -/
theorem residues_pairwise_distinct {B gate donor : Nat}
    (hB : B % 288 = 91) (hgate : gate % 288 = 10)
    (hdonor : donor % 288 = 244) :
    B % 288 ≠ gate % 288 ∧ B % 288 ≠ donor % 288 ∧
      gate % 288 ≠ donor % 288 := by
  omega

/-- A row-314 parent `82 + 288 * h` is in class `82`, so none of
the original caller, gate or donor has parent form. -/
theorem not_parent_form {B gate donor : Nat}
    (hB : B % 288 = 91) (hgate : gate % 288 = 10)
    (hdonor : donor % 288 = 244) :
    (∀ h : Nat, B ≠ 82 + 288 * h) ∧
    (∀ h : Nat, gate ≠ 82 + 288 * h) ∧
    (∀ h : Nat, donor ≠ 82 + 288 * h) := by
  refine ⟨fun h hh => ?_, fun h hh => ?_, fun h hh => ?_⟩ <;> omega

/-- The original coefficient is below `2^17`. -/
theorem coefficient_lt : 81000 < 2 ^ 17 := by decide

/-- Protected multiplier `2^640` exceeds the original coefficient
by a factor above `2^623`. -/
theorem multiplier_ratio : 81000 * 2 ^ 623 < 2 ^ 640 := by
  have h : (81000 : Nat) < 2 ^ 17 := by decide
  calc 81000 * 2 ^ 623 < 2 ^ 17 * 2 ^ 623 :=
        (Nat.mul_lt_mul_right (by positivity)).mpr h
    _ = 2 ^ 640 := by rw [← pow_add]

/-- Any protected multiplier at least `2^640` beats `81000` by the
same factor. -/
theorem protected_beats_coefficient {mult : Nat}
    (hmult : 2 ^ 640 ≤ mult) : 81000 * 2 ^ 623 < mult :=
  lt_of_lt_of_le multiplier_ratio hmult

/-- With `L > 2^77` and a positive donor, the cheaper-call
requirement `parent > L * donor` forces `parent > 2^77 * donor`. -/
theorem cheaper_parent_gt {L parent donor : Nat}
    (hL : 2 ^ 77 < L) (hdonor : 0 < donor)
    (hcheap : L * donor < parent) :
    2 ^ 77 * donor < parent :=
  lt_trans ((Nat.mul_lt_mul_right hdonor).mpr hL) hcheap

/-- Contrapositive form: a parent at most `L * donor` cannot make
the cheaper donor call. -/
theorem not_cheaper_of_parent_le {L parent donor : Nat}
    (hparent : parent ≤ L * donor) :
    ¬ L * donor < parent :=
  Nat.not_lt.mpr hparent

/-- A ratio at most `2^546` does not meet the guarded-buyer
requirement `R > 2^546`. -/
theorem ratio_not_guarded_of_le {R : Nat} (hR : R ≤ 2 ^ 546) :
    ¬ 2 ^ 546 < R :=
  Nat.not_lt.mpr hR

/-- Mesh parameter `a ≥ 345` gives `2^a ≥ 2^345`. -/
theorem mesh_pow_ge {a : Nat} (ha : 345 ≤ a) : 2 ^ 345 ≤ 2 ^ a :=
  Nat.pow_le_pow_right (by decide) ha

/-- Tile correction: the upper interval is `(3585, 3612]`.  In
particular `3584` and `3585` are excluded and `3612` is included,
unlike the goal interval `[3584, 3611]`. -/
theorem tile_upper_correction :
    ¬ (3585 < 3584 ∧ 3584 ≤ 3612) ∧
    ¬ (3585 < 3585 ∧ 3585 ≤ 3612) ∧
    (3585 < 3612 ∧ 3612 ≤ 3612) ∧
    ¬ (3584 ≤ 3612 ∧ 3612 ≤ 3611) := by
  decide

/-- The tile parameter range `[3072, 3098]` has width `26`, and
shifting by the base gap `513` lands in `[3585, 3611]`. -/
theorem tile_shift {u : Nat} (hu1 : 3072 ≤ u) (hu2 : u ≤ 3098) :
    3585 ≤ u + 513 ∧ u + 513 ≤ 3611 := by
  omega

/-- Gap `513 * 2^(E-12)` is at least `513` once `E ≥ 12`, and
doubles when `E` increases by one. -/
theorem gap_ge {E : Nat} (hE : 12 ≤ E) :
    513 ≤ 513 * 2 ^ (E - 12) := by
  have h : 1 ≤ 2 ^ (E - 12) := Nat.one_le_two_pow
  calc (513 : Nat) = 513 * 1 := by ring
    _ ≤ 513 * 2 ^ (E - 12) := Nat.mul_le_mul_left 513 h

theorem gap_succ {E : Nat} (hE : 12 ≤ E) :
    513 * 2 ^ (E + 1 - 12) = 2 * (513 * 2 ^ (E - 12)) := by
  have h : E + 1 - 12 = (E - 12) + 1 := by omega
  rw [h, pow_succ]
  ring

/-- Shifted arms: `r ≥ 108` and `c ≤ C * (1 + r)` give
`c ≤ C * (1 + r)` with `109 ≤ 1 + r`; for positive `C` the bound
is at least `109 * C` in the sense `109 * C ≤ C * (1 + r)`. -/
theorem shifted_arm_bound {c C r : Nat}
    (hr : 108 ≤ r) (hc : c ≤ C * (1 + r)) :
    c ≤ C * (1 + r) ∧ 109 * C ≤ C * (1 + r) := by
  refine ⟨hc, ?_⟩
  have h : 109 ≤ 1 + r := by omega
  calc 109 * C = C * 109 := by ring
    _ ≤ C * (1 + r) := Nat.mul_le_mul_left C h

/-- Shifted-arm count `2^s - 108` satisfies
`(2^s - 108) + 108 = 2^s` once `2^s ≥ 108`, e.g. `s ≥ 7`. -/
theorem shifted_count_add {s : Nat} (hs : 7 ≤ s) :
    (2 ^ s - 108) + 108 = 2 ^ s := by
  have h1 : (2 : Nat) ^ 7 ≤ 2 ^ s :=
    Nat.pow_le_pow_right (by decide) hs
  have h2 : (108 : Nat) ≤ 2 ^ s := by
    calc (108 : Nat) ≤ 2 ^ 7 := by decide
      _ ≤ 2 ^ s := h1
  omega

/-- The count is positive once `s ≥ 7`. -/
theorem shifted_count_pos {s : Nat} (hs : 7 ≤ s) :
    0 < 2 ^ s - 108 := by
  have h1 : (2 : Nat) ^ 7 ≤ 2 ^ s :=
    Nat.pow_le_pow_right (by decide) hs
  omega

/-- Consumer: a replay at the protected weight requiring parent
form for the donor, a cheaper call `parent > L * donor`, and
guarded ratio `R > 2^546` cannot be supplied by the original
four-arm donor when the parent is at most `L * donor` or the ratio
is at most `2^546`; and in all cases the donor is not in parent
form.  Identification with the landed weight and four-arm
construction is an explicit hypothesis. -/
theorem no_replay_of_interfaces {donor parent L R : Nat}
    (hdonor : donor % 288 = 244)
    (hparent : parent ≤ L * donor ∨ R ≤ 2 ^ 546) :
    (∀ h : Nat, donor ≠ 82 + 288 * h) ∧
      ¬ (L * donor < parent ∧ 2 ^ 546 < R) := by
  refine ⟨fun h hh => by omega, ?_⟩
  rintro ⟨hcheap, hratio⟩
  rcases hparent with h | h
  · exact Nat.not_lt.mpr h hcheap
  · exact Nat.not_lt.mpr h hratio

end FourArmPriceObstruction

#print axioms FourArmPriceObstruction.residues_not_parent
#print axioms FourArmPriceObstruction.not_parent_form
#print axioms FourArmPriceObstruction.multiplier_ratio
#print axioms FourArmPriceObstruction.cheaper_parent_gt
#print axioms FourArmPriceObstruction.tile_upper_correction
#print axioms FourArmPriceObstruction.gap_succ
#print axioms FourArmPriceObstruction.shifted_count_add
#print axioms FourArmPriceObstruction.no_replay_of_interfaces
