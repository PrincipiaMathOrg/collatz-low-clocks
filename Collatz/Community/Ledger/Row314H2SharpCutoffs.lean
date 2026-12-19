import Collatz.Community.Ledger.Row314H2ShadowPrice

namespace CollatzConjecture.Row314H2Shadow

open Function
open Row314H2ResetEndpoint (buyer chartX resetInput)

theorem boundary_exceeds_multiple {m v q F : ℕ} (positive : 0 < F)
    (chart : 2048 * resetInput v = 27 * chartX v + 1)
    (eq : resetInput v + 1 = 2 ^ (10 + 11 * m) * q)
    (coefficient : F * 2 ^ (54 + 11 * m) ≤ 3 ^ (25 + 7 * m)) :
    let y := (shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2)
    F * buyer v < y := by
  let y := (shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2)
  have affine := chart_buyer_affine v chart
  have shadow : y + 17 = 3 ^ (9 + 7 * m) * q := boundary_shadow eq
  have strictConst : 17 * 43046721 < F * 56191594094 :=
    (by decide : 17 * 43046721 < (56191594094 : ℕ)).trans_le (Nat.le_mul_of_pos_left _ positive)
  have bound : 43046721 * (F * buyer v + 17) < 43046721 * (y + 17) := calc
    _ = F * (43046721 * buyer v) + 17 * 43046721 := by ring
    _ < F * (43046721 * buyer v) + F * 56191594094 := Nat.add_lt_add_left strictConst _
    _ = F * (43046721 * buyer v + 56191594094) := by ring
    _ = F * (17592186044416 * resetInput v) := by rw [affine]
    _ ≤ F * (17592186044416 * (resetInput v + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    _ = (F * 2 ^ (54 + 11 * m)) * q := by
      rw [eq, show 54 + 11 * m = 44 + (10 + 11 * m) by omega, pow_add]
      ring
    _ ≤ 3 ^ (25 + 7 * m) * q := Nat.mul_le_mul_right q coefficient
    _ = _ := by
      rw [shadow, show 25 + 7 * m = 16 + (9 + 7 * m) by omega, pow_add]
      ring
  exact Nat.lt_of_add_lt_add_right (Nat.lt_of_mul_lt_mul_left bound)

theorem boundary_coefficient_mono {m₀ m F : ℕ} (after : m₀ ≤ m)
    (first : F * 2 ^ (54 + 11 * m₀) ≤ 3 ^ (25 + 7 * m₀)) :
    F * 2 ^ (54 + 11 * m) ≤ 3 ^ (25 + 7 * m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le after
  have perLap : ((2 : ℕ) ^ 11) ^ d ≤ ((3 : ℕ) ^ 7) ^ d := Nat.pow_le_pow_left (by decide) d
  calc
    _ = (F * 2 ^ (54 + 11 * m₀)) * ((2 : ℕ) ^ 11) ^ d := by
      rw [show 54 + 11 * (m₀ + d) = (54 + 11 * m₀) + 11 * d by omega, pow_add, pow_mul]
      ring
    _ ≤ 3 ^ (25 + 7 * m₀) * ((3 : ℕ) ^ 7) ^ d := Nat.mul_le_mul first perLap
    _ = _ := by
      rw [show 25 + 7 * (m₀ + d) = (25 + 7 * m₀) + 7 * d by omega]
      simp only [pow_add, pow_mul, Nat.mul_assoc]

set_option exponentiation.threshold 8192 in
theorem boundary_exceeds_buyer_from_152 {m v q : ℕ} (after : 152 ≤ m)
    (chart : 2048 * resetInput v = 27 * chartX v + 1)
    (eq : resetInput v + 1 = 2 ^ (10 + 11 * m) * q) :
    buyer v < (shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2) := by
  have first : 1 * (2 : ℕ) ^ (54 + 11 * 152) ≤ 3 ^ (25 + 7 * 152) := by decide +kernel
  simpa only [one_mul] using
    boundary_exceeds_multiple (F := 1) (by decide) chart eq (boundary_coefficient_mono after first)

private abbrev exactK : ℕ :=
  985396197313679713038786429090260988109145643333612735294308052108841611566674913189537905706532864 + 1

set_option exponentiation.threshold 60000 in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem boundary_exceeds_discount_budget_from_3940 {m v q : ℕ} (after : 3940 ≤ m)
    (chart : 2048 * resetInput v = 27 * chartX v + 1)
    (eq : resetInput v + 1 = 2 ^ (10 + 11 * m) * q) :
    (exactK * 2 ^ 30) * buyer v < (shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2) := by
  have first : (exactK * 2 ^ 30) * 2 ^ (54 + 11 * 3940) ≤ 3 ^ (25 + 7 * 3940) := by
    decide +kernel
  exact boundary_exceeds_multiple (by decide) chart eq (boundary_coefficient_mono after first)

private theorem boundary_coefficient_back {m m₀ F : ℕ} (before : m ≤ m₀)
    (last : 32 * 3 ^ (25 + 7 * m₀) ≤ 31 * (F * 2 ^ (54 + 11 * m₀))) :
    32 * 3 ^ (25 + 7 * m) ≤ 31 * (F * 2 ^ (54 + 11 * m)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le before
  have perLap : ((2 : ℕ) ^ 11) ^ d ≤ ((3 : ℕ) ^ 7) ^ d :=
    Nat.pow_le_pow_left (by decide) d
  apply Nat.le_of_mul_le_mul_right (c := ((2 : ℕ) ^ 11) ^ d) _ (by positivity)
  calc
    _ ≤ (32 * 3 ^ (25 + 7 * m)) * ((3 : ℕ) ^ 7) ^ d := Nat.mul_le_mul_left _ perLap
    _ = 32 * 3 ^ (25 + 7 * (m + d)) := by
      rw [show 25 + 7 * (m + d) = (25 + 7 * m) + 7 * d by omega]
      simp only [pow_add, pow_mul, Nat.mul_assoc]
    _ ≤ 31 * (F * 2 ^ (54 + 11 * (m + d))) := last
    _ = _ := by
      rw [show 54 + 11 * (m + d) = (54 + 11 * m) + 11 * d by omega]
      simp only [pow_add, pow_mul, Nat.mul_assoc]

private theorem boundary_below_multiple {m v q F : ℕ} (positive : 0 < F) (qPos : 0 < q)
    (chart : 2048 * resetInput v = 27 * chartX v + 1)
    (eq : resetInput v + 1 = 2 ^ (10 + 11 * m) * q)
    (coefficient : 32 * 3 ^ (25 + 7 * m) ≤ 31 * (F * 2 ^ (54 + 11 * m))) :
    let y := (shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2)
    y < F * buyer v := by
  let y := (shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2)
  let A := (F * 2 ^ (54 + 11 * m)) * q
  let Y := 43046721 * (y + 17)
  let B := 43046721 * (F * buyer v)
  let J := F * (17592186044416 + 56191594094)
  have affine := chart_buyer_affine v chart
  have shadow : y + 17 = 3 ^ (9 + 7 * m) * q := boundary_shadow eq
  have clear : B + J = A := calc
    _ = F * ((43046721 * buyer v + 56191594094) + 17592186044416) := by
      unfold B J
      ring
    _ = F * (17592186044416 * (resetInput v + 1)) := by rw [affine]; ring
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
    _ < F * 2 ^ 54 :=
      Nat.mul_lt_mul_of_pos_left (by decide) positive
    _ ≤ F * 2 ^ (54 + 11 * m) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ A := by
      unfold A
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (F * 2 ^ (54 + 11 * m))
        (show 1 ≤ q by omega)
  have comparison : Y < B := by omega
  exact (Nat.lt_add_of_pos_right (by decide : 0 < (17 : ℕ))).trans
    (Nat.lt_of_mul_lt_mul_left comparison)

set_option exponentiation.threshold 8192 in
theorem boundary_below_buyer_iff {m v q : ℕ} (qPos : 0 < q)
    (chart : 2048 * resetInput v = 27 * chartX v + 1)
    (eq : resetInput v + 1 = 2 ^ (10 + 11 * m) * q) :
    (shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2) < buyer v ↔ m < 152 := by
  constructor
  · intro cheap
    by_contra h
    exact (Nat.not_lt_of_ge (boundary_exceeds_buyer_from_152 (by omega) chart eq).le) cheap
  · intro h
    have last : 32 * (3 : ℕ) ^ (25 + 7 * 151) ≤ 31 * (1 * 2 ^ (54 + 11 * 151)) := by
      decide +kernel
    simpa only [one_mul] using boundary_below_multiple (F := 1) (by decide) qPos chart eq
      (boundary_coefficient_back (show m ≤ 151 by omega) last)

set_option exponentiation.threshold 60000 in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem boundary_below_discount_budget_iff {m v q : ℕ} (qPos : 0 < q)
    (chart : 2048 * resetInput v = 27 * chartX v + 1)
    (eq : resetInput v + 1 = 2 ^ (10 + 11 * m) * q) :
    (shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2) < (exactK * 2 ^ 30) * buyer v ↔
      m < 3940 := by
  constructor
  · intro cheap
    by_contra h
    exact (Nat.not_lt_of_ge (boundary_exceeds_discount_budget_from_3940 (by omega) chart eq).le) cheap
  · intro h
    have last : 32 * (3 : ℕ) ^ (25 + 7 * 3939) ≤
        31 * ((exactK * 2 ^ 30) * 2 ^ (54 + 11 * 3939)) := by decide +kernel
    exact boundary_below_multiple (F := exactK * 2 ^ 30) (by decide) qPos chart eq
      (boundary_coefficient_back (show m ≤ 3939 by omega) last)

#print axioms boundary_below_buyer_iff
#print axioms boundary_below_discount_budget_iff
end CollatzConjecture.Row314H2Shadow

namespace CollatzConjecture.Row314H2Shadow

open Function
open Row314H2ResetEndpoint (buyer chartX resetInput)
open Ray40IntervalCorePrice (old rayBuyer)
open private Mark stock from Collatz.Community.Ledger.Ray40IntervalOriginalCore
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314OwnOneFullGradeTable (grade)

private theorem sharp_buyer_price (v : ℕ) : old (buyer v) = K * (2 ^ 30 * buyer v) := by
  rw [show buyer v = rayBuyer (1 + 8 * v) by unfold buyer rayBuyer; ring,
    Ray40IntervalCorePrice.buyer_fee]

private theorem retained_shield_price {y : ℕ} (phase : y % 576 = 82)
    (kept : ¬Mark y) (shield : Shield y) : old y = K * (2 ^ 30 * y) := by
  classical
  have live : ThreeRow224Price.Live y := by
    have address : y = 82 + 576 * (y / 576) := by omega
    rw [address]
    exact Original54HeightOneRank.live _
  have fee_eq : fee y = 2 ^ 30 := by
    change Row314TwoFamilyPrice.price _ _ _ _ grade y = _
    rw [Row314TwoFamilyPrice.off_six grade (by omega), Row314FlexiblePrice.at_low grade phase shield]
    <;> rfl
  have stock_eq : stock y = fee y * y :=
    ThreeRow314Price.at_open314 live (by omega)
  have retained : old y = K * stock y := Row314CostlyTerminalLift.at_retained kept
  rw [retained, stock_eq, fee_eq]

/-- Exact original affordability of a boundary endpoint on the open row. -/
theorem boundary_price_iff {m v q : ℕ} (qPos : 0 < q)
    (chart : 2048 * resetInput v = 27 * chartX v + 1)
    (eq : resetInput v + 1 = 2 ^ (10 + 11 * m) * q)
    (phase : ((shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2)) % 576 = 82) :
    let y := (shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2)
    old y < old (buyer v) ↔ (Mark y ∧ m < 3940) ∨ (Shield y ∧ m < 152) := by
  classical
  let y := (shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2)
  change old y < old (buyer v) ↔ (Mark y ∧ m < 3940) ∨ (Shield y ∧ m < 152)
  by_cases marked : Mark y
  · have price : old y = y := Row314CostlyTerminalLift.at_discount marked
    rw [price, sharp_buyer_price, ← Nat.mul_assoc]
    change (y < (exactK * 2 ^ 30) * buyer v) ↔ (Mark y ∧ m < 3940) ∨ (Shield y ∧ m < 152)
    rw [boundary_below_discount_budget_iff qPos chart eq]
    exact ⟨fun h => .inl ⟨marked, h⟩, fun h => h.elim And.right (fun s => by omega)⟩
  · constructor
    · intro paid
      have shield : Shield y := (boundary_price_requires_shield_or_discount chart eq phase paid).resolve_left marked
      have gap : y < buyer v := by
        rw [retained_shield_price phase marked shield, sharp_buyer_price] at paid
        exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left paid)
      exact .inr ⟨shield, (boundary_below_buyer_iff qPos chart eq).mp gap⟩
    · rintro (⟨bad, _⟩ | ⟨shield, h⟩)
      · exact (marked bad).elim
      · rw [retained_shield_price phase marked shield, sharp_buyer_price]
        exact Nat.mul_lt_mul_of_pos_left
          (Nat.mul_lt_mul_of_pos_left ((boundary_below_buyer_iff qPos chart eq).mpr h) (by decide))
          (Nat.succ_pos _)

-- The discount cutoff stated with the actual original `Row314CostedPointed.K`.
set_option exponentiation.threshold 60000 in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem boundary_below_K_budget_iff {m v q : ℕ} (qPos : 0 < q)
    (chart : 2048 * resetInput v = 27 * chartX v + 1)
    (eq : resetInput v + 1 = 2 ^ (10 + 11 * m) * q) :
    (shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2) < (K * 2 ^ 30) * buyer v ↔
      m < 3940 :=
  boundary_below_discount_budget_iff qPos chart eq

#print axioms boundary_price_iff
#print axioms boundary_below_K_budget_iff
end CollatzConjecture.Row314H2Shadow
