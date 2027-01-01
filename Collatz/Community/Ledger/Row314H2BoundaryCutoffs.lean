import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Sharp h=2 boundary price cutoffs: arithmetic core.

Formalization of kelvinleung's checked arithmetic in findings
n-b6bd916fd3 (part lean-79eb1d8d1965), triage n-0b16f3c3b0.

The canonical chart identities are explicit hypotheses here:
* `affine`: 43046721 * B + 56191594094 = 17592186044416 * t
  (landed as `Row314H2Shadow.chart_buyer_affine` in
  Row314H2ShadowPrice.lean, with t = resetInput v, B = buyer v);
* `eq`: t + 1 = 2 ^ (10 + 11 * m) * q;
* `shadow`: y + 17 = 3 ^ (9 + 7 * m) * q
  (landed `boundary_shadow` for
  y = shortcutStep^[10 + 11 * m] (27 * t + 2)).

Under those, y < B ↔ m < 152 and y < (exactK * 2^30) * B ↔ m < 3940.
The canonical Mark/Shield tariff wrapper
(old y < old B ↔ (Mark y ∧ m < 3940) ∨ (Shield y ∧ m < 152))
is NOT proved here; it remains the explicit remaining link, together
with identifying exactK with Row314CostedPointed.K.
No callback is discharged by this file alone.
-/

namespace Row314H2BoundaryCutoffs

theorem exceeds_multiple {m t B y q F : ℕ} (positive : 0 < F)
    (affine : 43046721 * B + 56191594094 = 17592186044416 * t)
    (eq : t + 1 = 2 ^ (10 + 11 * m) * q)
    (shadow : y + 17 = 3 ^ (9 + 7 * m) * q)
    (coefficient : F * 2 ^ (54 + 11 * m) ≤ 3 ^ (25 + 7 * m)) :
    F * B < y := by
  have strictConst : 17 * 43046721 < F * 56191594094 :=
    (by decide : 17 * 43046721 < (56191594094 : ℕ)).trans_le
      (Nat.le_mul_of_pos_left _ positive)
  have bound : 43046721 * (F * B + 17) < 43046721 * (y + 17) := calc
    _ = F * (43046721 * B) + 17 * 43046721 := by ring
    _ < F * (43046721 * B) + F * 56191594094 :=
        Nat.add_lt_add_left strictConst _
    _ = F * (43046721 * B + 56191594094) := by ring
    _ = F * (17592186044416 * t) := by rw [affine]
    _ ≤ F * (17592186044416 * (t + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    _ = (F * 2 ^ (54 + 11 * m)) * q := by
        rw [eq, show 54 + 11 * m = 44 + (10 + 11 * m) by omega, pow_add]
        ring
    _ ≤ 3 ^ (25 + 7 * m) * q := Nat.mul_le_mul_right q coefficient
    _ = _ := by
        rw [shadow, show 25 + 7 * m = 16 + (9 + 7 * m) by omega, pow_add]
        ring
  exact Nat.lt_of_add_lt_add_right (Nat.lt_of_mul_lt_mul_left bound)

theorem coefficient_mono {m₀ m F : ℕ} (after : m₀ ≤ m)
    (first : F * 2 ^ (54 + 11 * m₀) ≤ 3 ^ (25 + 7 * m₀)) :
    F * 2 ^ (54 + 11 * m) ≤ 3 ^ (25 + 7 * m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le after
  have perLap : ((2 : ℕ) ^ 11) ^ d ≤ ((3 : ℕ) ^ 7) ^ d :=
    Nat.pow_le_pow_left (by decide) d
  calc
    _ = (F * 2 ^ (54 + 11 * m₀)) * ((2 : ℕ) ^ 11) ^ d := by
        rw [show 54 + 11 * (m₀ + d) = (54 + 11 * m₀) + 11 * d by omega,
          pow_add, pow_mul]
        ring
    _ ≤ 3 ^ (25 + 7 * m₀) * ((3 : ℕ) ^ 7) ^ d := Nat.mul_le_mul first perLap
    _ = _ := by
        rw [show 25 + 7 * (m₀ + d) = (25 + 7 * m₀) + 7 * d by omega]
        simp only [pow_add, pow_mul, Nat.mul_assoc]

set_option exponentiation.threshold 8192 in
theorem exceeds_buyer_from_152 {m t B y q : ℕ} (after : 152 ≤ m)
    (affine : 43046721 * B + 56191594094 = 17592186044416 * t)
    (eq : t + 1 = 2 ^ (10 + 11 * m) * q)
    (shadow : y + 17 = 3 ^ (9 + 7 * m) * q) :
    B < y := by
  have first : 1 * (2 : ℕ) ^ (54 + 11 * 152) ≤ 3 ^ (25 + 7 * 152) := by
    decide +kernel
  simpa only [one_mul] using
    exceeds_multiple (F := 1) (by decide) affine eq shadow
      (coefficient_mono after first)

/-- The exact original K of the draft in n-b6bd916fd3, as a literal.
Identifying this with `Row314CostedPointed.K` is part of the remaining
canonical wrapper link. -/
abbrev exactK : ℕ :=
  985396197313679713038786429090260988109145643333612735294308052108841611566674913189537905706532864 + 1

set_option exponentiation.threshold 60000 in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem exceeds_discount_budget_from_3940 {m t B y q : ℕ} (after : 3940 ≤ m)
    (affine : 43046721 * B + 56191594094 = 17592186044416 * t)
    (eq : t + 1 = 2 ^ (10 + 11 * m) * q)
    (shadow : y + 17 = 3 ^ (9 + 7 * m) * q) :
    (exactK * 2 ^ 30) * B < y := by
  have first : (exactK * 2 ^ 30) * 2 ^ (54 + 11 * 3940) ≤
      3 ^ (25 + 7 * 3940) := by
    decide +kernel
  exact exceeds_multiple (by decide) affine eq shadow
    (coefficient_mono after first)

theorem coefficient_back {m m₀ F : ℕ} (before : m ≤ m₀)
    (last : 32 * 3 ^ (25 + 7 * m₀) ≤ 31 * (F * 2 ^ (54 + 11 * m₀))) :
    32 * 3 ^ (25 + 7 * m) ≤ 31 * (F * 2 ^ (54 + 11 * m)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le before
  have perLap : ((2 : ℕ) ^ 11) ^ d ≤ ((3 : ℕ) ^ 7) ^ d :=
    Nat.pow_le_pow_left (by decide) d
  apply Nat.le_of_mul_le_mul_right (c := ((2 : ℕ) ^ 11) ^ d) _ (by positivity)
  calc
    _ ≤ (32 * 3 ^ (25 + 7 * m)) * ((3 : ℕ) ^ 7) ^ d :=
        Nat.mul_le_mul_left _ perLap
    _ = 32 * 3 ^ (25 + 7 * (m + d)) := by
        rw [show 25 + 7 * (m + d) = (25 + 7 * m) + 7 * d by omega]
        simp only [pow_add, pow_mul, Nat.mul_assoc]
    _ ≤ 31 * (F * 2 ^ (54 + 11 * (m + d))) := last
    _ = _ := by
        rw [show 54 + 11 * (m + d) = (54 + 11 * m) + 11 * d by omega]
        simp only [pow_add, pow_mul, Nat.mul_assoc]

theorem below_multiple {m t B y q F : ℕ} (positive : 0 < F) (qPos : 0 < q)
    (affine : 43046721 * B + 56191594094 = 17592186044416 * t)
    (eq : t + 1 = 2 ^ (10 + 11 * m) * q)
    (shadow : y + 17 = 3 ^ (9 + 7 * m) * q)
    (coefficient : 32 * 3 ^ (25 + 7 * m) ≤ 31 * (F * 2 ^ (54 + 11 * m))) :
    y < F * B := by
  let A := (F * 2 ^ (54 + 11 * m)) * q
  let Y := 43046721 * (y + 17)
  let Bc := 43046721 * (F * B)
  let J := F * (17592186044416 + 56191594094)
  have clear : Bc + J = A := calc
    _ = F * ((43046721 * B + 56191594094) + 17592186044416) := by
        unfold Bc J
        ring
    _ = F * (17592186044416 * (t + 1)) := by rw [affine]; ring
    _ = A := by
        unfold A
        rw [eq, show 54 + 11 * m = 44 + (10 + 11 * m) by omega, pow_add]
        ring
  have sourceY : Y = 3 ^ (25 + 7 * m) * q := by
    unfold Y
    rw [shadow, show 25 + 7 * m = 16 + (9 + 7 * m) by omega, pow_add]
    ring
  have scaled : 32 * Y ≤ 31 * A := by
    rw [sourceY]
    unfold A
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right q coefficient
  have margin : 32 * J < A := calc
    _ = F * (32 * (17592186044416 + 56191594094)) := by unfold J; ring
    _ < F * 2 ^ 54 := Nat.mul_lt_mul_of_pos_left (by decide) positive
    _ ≤ F * 2 ^ (54 + 11 * m) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ A := by
        unfold A
        simpa only [Nat.mul_one] using
          Nat.mul_le_mul_left (F * 2 ^ (54 + 11 * m)) (show 1 ≤ q by omega)
  have comparison : Y < Bc := by omega
  exact (Nat.lt_add_of_pos_right (by decide : 0 < (17 : ℕ))).trans
    (Nat.lt_of_mul_lt_mul_left comparison)

set_option exponentiation.threshold 8192 in
theorem below_buyer_iff {m t B y q : ℕ} (qPos : 0 < q)
    (affine : 43046721 * B + 56191594094 = 17592186044416 * t)
    (eq : t + 1 = 2 ^ (10 + 11 * m) * q)
    (shadow : y + 17 = 3 ^ (9 + 7 * m) * q) :
    y < B ↔ m < 152 := by
  constructor
  · intro cheap
    by_contra h
    exact (Nat.not_lt_of_ge
      (exceeds_buyer_from_152 (by omega) affine eq shadow).le) cheap
  · intro h
    have last : 32 * (3 : ℕ) ^ (25 + 7 * 151) ≤
        31 * (1 * 2 ^ (54 + 11 * 151)) := by
      decide +kernel
    simpa only [one_mul] using below_multiple (F := 1) (by decide) qPos
      affine eq shadow (coefficient_back (show m ≤ 151 by omega) last)

set_option exponentiation.threshold 60000 in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem below_discount_budget_iff {m t B y q : ℕ} (qPos : 0 < q)
    (affine : 43046721 * B + 56191594094 = 17592186044416 * t)
    (eq : t + 1 = 2 ^ (10 + 11 * m) * q)
    (shadow : y + 17 = 3 ^ (9 + 7 * m) * q) :
    y < (exactK * 2 ^ 30) * B ↔ m < 3940 := by
  constructor
  · intro cheap
    by_contra h
    exact (Nat.not_lt_of_ge
      (exceeds_discount_budget_from_3940 (by omega) affine eq shadow).le)
      cheap
  · intro h
    have last : 32 * (3 : ℕ) ^ (25 + 7 * 3939) ≤
        31 * ((exactK * 2 ^ 30) * 2 ^ (54 + 11 * 3939)) := by
      decide +kernel
    exact below_multiple (F := exactK * 2 ^ 30) (by decide) qPos affine eq
      shadow (coefficient_back (show m ≤ 3939 by omega) last)

#print axioms below_buyer_iff
#print axioms below_discount_budget_iff

end Row314H2BoundaryCutoffs
