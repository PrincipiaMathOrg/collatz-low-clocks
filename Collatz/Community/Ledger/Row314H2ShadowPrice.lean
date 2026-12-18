import Collatz.Community.Ledger.Row314H2Shadow
import Collatz.Community.Ledger.Row314H2ResetEndpoint
import Mathlib.Data.ZMod.Basic

/-!
The first forced right-arm unit at clock ten, the exact original fee
cutoff, and the open-row boundary class on the h=2 chart.
-/

namespace CollatzConjecture.Row314H2Shadow

open Function
open Row314H2ResetEndpoint (buyer chartX resetInput)

theorem chart_buyer_affine (v : ℕ) (chart : 2048 * resetInput v = 27 * chartX v + 1) :
    43046721 * buyer v + 56191594094 = 17592186044416 * resetInput v := by
  calc
    _ = 8589934592 * (27 * chartX v + 1) := by unfold buyer chartX; ring
    _ = _ := by rw [← chart, ← Nat.mul_assoc]

private theorem linear_price_bracket {B t y : ℕ}
    (positive : 0 < t) (chart : 43046721 * B + 56191594094 = 17592186044416 * t)
    (clock : 1024 * y = 19683 * t + 2275) : 16384 * y < B ∧ B < 32768 * y := by
  have lowConst : 16 * 43046721 * 19683 + (16 * 43046721 * 2275 + 56191594094) <
      17592186044416 := by decide +kernel
  have highConst : 17592186044416 < 32 * 43046721 * 19683 := by decide +kernel
  have lowScaled : 43046721 * (16384 * y) + 56191594094 < 43046721 * B + 56191594094 := calc
    _ = 16 * 43046721 * (1024 * y) + 56191594094 := by ring
    _ = (16 * 43046721 * 19683) * t + (16 * 43046721 * 2275 + 56191594094) := by
      rw [clock]
      ring
    _ ≤ (16 * 43046721 * 19683) * t + (16 * 43046721 * 2275 + 56191594094) * t :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_right _ positive) _
    _ = (16 * 43046721 * 19683 + (16 * 43046721 * 2275 + 56191594094)) * t := by ring
    _ < 17592186044416 * t := Nat.mul_lt_mul_of_pos_right lowConst positive
    _ = _ := chart.symm
  have highScaled : 43046721 * B < 43046721 * (32768 * y) := calc
    _ ≤ 43046721 * B + 56191594094 := Nat.le_add_right _ _
    _ = 17592186044416 * t := chart
    _ < (32 * 43046721 * 19683) * t := Nat.mul_lt_mul_of_pos_right highConst positive
    _ ≤ (32 * 43046721 * 19683) * t + 32 * 43046721 * 2275 := Nat.le_add_right _ _
    _ = 32 * 43046721 * (1024 * y) := by rw [clock]; ring
    _ = _ := by ring
  exact ⟨Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right lowScaled),
    Nat.lt_of_mul_lt_mul_left highScaled⟩

theorem clock_ten_price_bracket {N v q : ℕ}
    (chart : 2048 * resetInput v = 27 * chartX v + 1)
    (eq : resetInput v + 1 = 2 ^ N * q) (late : 10 ≤ N) :
    let y := (shortcutStep^[10]) (27 * resetInput v + 2)
    2 ^ 44 * y < 2 ^ 30 * buyer v ∧ 2 ^ 30 * buyer v < 2 ^ 45 * y := by
  obtain ⟨clock, _⟩ := clock_ten eq late
  have positive : 0 < resetInput v := by unfold resetInput chartX; omega
  obtain ⟨lo, hi⟩ := linear_price_bracket positive (chart_buyer_affine v chart) clock
  constructor
  · simpa only [← Nat.mul_assoc, show (2 : ℕ) ^ 30 * 16384 = 2 ^ 44 by decide] using
      Nat.mul_lt_mul_of_pos_left lo (by decide : 0 < (2 : ℕ) ^ 30)
  · simpa only [← Nat.mul_assoc, show (2 : ℕ) ^ 30 * 32768 = 2 ^ 45 by decide] using
      Nat.mul_lt_mul_of_pos_left hi (by decide : 0 < (2 : ℕ) ^ 30)

theorem boundary_not_below_clock_ten {m t q : ℕ} (eq : t + 1 = 2 ^ (10 + 11 * m) * q) :
    19683 * t + 2275 ≤ 1024 * (shortcutStep^[10 + 11 * m]) (27 * t + 2) := by
  have shadow := boundary_shadow eq
  have first : (2 : ℕ) ^ (10 + 11 * m) = 1024 * (2 ^ 11) ^ m := by
    rw [pow_add, pow_mul]
    rfl
  have second : (3 : ℕ) ^ (9 + 7 * m) = 19683 * (3 ^ 7) ^ m := by
    rw [pow_add, pow_mul]
    rfl
  have ratio : (2 ^ 11 : ℕ) ^ m ≤ (3 ^ 7) ^ m := Nat.pow_le_pow_left (by decide) m
  have size : 19683 * (t + 1) ≤ 1024 * ((shortcutStep^[10 + 11 * m]) (27 * t + 2) + 17) := calc
    _ = (19683 * 1024) * ((2 ^ 11) ^ m * q) := by rw [eq, first]; ring
    _ ≤ (19683 * 1024) * ((3 ^ 7) ^ m * q) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ratio)
    _ = _ := by rw [shadow, second]; ring
  omega

/-- The integer comparison behind the approximate 44.376-bit fee ceiling. -/
theorem strict_fee_cutoff {v y f : ℕ}
    (chart : 2048 * resetInput v = 27 * chartX v + 1)
    (clockLower : 19683 * resetInput v + 2275 ≤ 1024 * y)
    (affordable : f * y < 2 ^ 30 * buyer v) :
    3 ^ 25 * f < 2 ^ 84 ∧ f < 2 ^ 45 := by
  have affine := chart_buyer_affine v chart
  have ratioInt : 847288609443 * buyer v < 18014398509481984 * y := calc
    _ < 847288609443 * buyer v + 19683 * 56191594094 :=
      Nat.lt_add_of_pos_right (by decide)
    _ = 19683 * (43046721 * buyer v + 56191594094) := by ring
    _ = 17592186044416 * (19683 * resetInput v) := by rw [affine]; ring
    _ ≤ 17592186044416 * (19683 * resetInput v + 2275) :=
      Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    _ ≤ 17592186044416 * (1024 * y) := Nat.mul_le_mul_left _ clockLower
    _ = _ := by ring
  have ratio : 3 ^ 25 * buyer v < 2 ^ 54 * y := ratioInt
  have scaled : 3 ^ 25 * f * y < 2 ^ 84 * y := calc
    _ = 3 ^ 25 * (f * y) := by ring
    _ < 3 ^ 25 * (2 ^ 30 * buyer v) :=
      Nat.mul_lt_mul_of_pos_left affordable (by decide)
    _ = 2 ^ 30 * (3 ^ 25 * buyer v) := by ring
    _ < 2 ^ 30 * (2 ^ 54 * y) := Nat.mul_lt_mul_of_pos_left ratio (by decide)
    _ = _ := by rw [← Nat.mul_assoc, ← pow_add]
  have cutoff : 3 ^ 25 * f < 2 ^ 84 := Nat.lt_of_mul_lt_mul_right scaled
  refine ⟨cutoff, lt_of_not_ge ?_⟩
  intro tooBig
  have numerical : (2 : ℕ) ^ 84 ≤ 3 ^ 25 * 2 ^ 45 := by decide +kernel
  exact (Nat.not_lt_of_ge (numerical.trans (Nat.mul_le_mul_left _ tooBig))) cutoff

theorem boundary_open_row_iff {m t q : ℕ} (eq : t + 1 = 2 ^ (10 + 11 * m) * q) :
    let y := (shortcutStep^[10 + 11 * m]) (27 * t + 2)
    y % 576 = 82 ↔ (3 ^ (9 + 7 * m) * q) % 64 = 35 := by
  let y := (shortcutStep^[10 + 11 * m]) (27 * t + 2)
  have factor : y + 17 = 3 ^ (9 + 7 * m) * q := boundary_shadow eq
  have nineDvd : 9 ∣ (3 : ℕ) ^ (9 + 7 * m) := by
    simpa using Nat.pow_dvd_pow 3 (show 2 ≤ 9 + 7 * m by omega)
  have modNine : (y + 17) % 9 = 0 := by
    rw [factor]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left nineDvd _)
  have unit : y % 9 = 1 := by omega
  rw [← factor]
  have equivalent : (y + 17) % 64 = 35 ↔ y % 64 = 18 := by omega
  rw [equivalent]
  have nine : y ≡ 82 [MOD 9] := unit
  exact ⟨fun row => (show y ≡ 82 [MOD 576] from row).of_dvd (by decide : 64 ∣ 576),
    fun low => (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 64 9)).mp
      ⟨show y ≡ 82 [MOD 64] from low, nine⟩⟩

open private affine_hit from Collatz.Community.Ledger.Row314H2ResetEndpoint

private theorem odd_mul_mod_cancel {b x y n : ℕ} (odd : Odd b)
    (equal : b * x ≡ b * y [MOD 2 ^ n]) : x ≡ y [MOD 2 ^ n] := by
  let u := ZMod.unitOfCoprime b (odd.coprime_two_right.pow_right n)
  have asCast := (ZMod.natCast_eq_natCast_iff (b * x) (b * y) (2 ^ n)).mpr equal
  push_cast at asCast
  have multiplied := congrArg (fun z : ZMod (2 ^ n) => ↑(u⁻¹) * z) asCast
  have unit_mul : (↑(u⁻¹) : ZMod (2 ^ n)) * b = 1 := by
    simpa only [u, ZMod.coe_unitOfCoprime] using u.inv_mul
  exact (ZMod.natCast_eq_natCast_iff ..).mp
    (by simpa only [← mul_assoc, unit_mul, one_mul] using multiplied)

/-- Exactly one of the 32 odd residues modulo 64 meets the boundary row. -/
theorem unique_boundary_cofactor (m : ℕ) :
    ∃! r : ℕ, r < 64 ∧ Odd r ∧ (3 ^ (9 + 7 * m) * r) % 64 = 35 := by
  let b := 3 ^ (9 + 7 * m)
  have oddB : Odd b := (by decide : Odd (3 : ℕ)).pow
  obtain ⟨r, lt, hit⟩ := affine_hit 0 b 6 35 oddB
  have hit' : (b * r) % 64 = 35 := by
    change (0 + b * r) % 64 = 35 % 64 at hit
    simpa only [zero_add, show 35 % 64 = 35 by decide] using hit
  have modTwo := (show b * r ≡ 35 [MOD 64] from hit').of_dvd (by decide : 2 ∣ 64)
  have rOdd : Odd r := by
    rw [Nat.odd_iff] at oddB ⊢
    simpa [Nat.ModEq, Nat.mul_mod, oddB] using modTwo
  refine ⟨r, ⟨lt, rOdd, hit'⟩, ?_⟩
  intro k hk
  have left : b * k ≡ 35 [MOD 2 ^ 6] := hk.2.2
  have right : b * r ≡ 35 [MOD 2 ^ 6] := hit'
  have cong := odd_mul_mod_cancel oddB (left.trans right.symm)
  change k % (2 ^ 6) = r % (2 ^ 6) at cong
  exact (Nat.mod_eq_of_lt hk.1).symm.trans (cong.trans (Nat.mod_eq_of_lt lt))

private theorem unique_boundary_affine_index (m a b : ℕ) (oddA : Odd a) (oddB : Odd b) :
    ∃! j : ℕ, j < 32 ∧ (3 ^ (9 + 7 * m) * (a + 2 * b * j)) % 64 = 35 := by
  obtain ⟨r, ⟨_, rOdd, rHit⟩, _⟩ := unique_boundary_cofactor m
  obtain ⟨u, ha⟩ := oddA
  obtain ⟨w, hr⟩ := rOdd
  obtain ⟨j, jLt, jHit⟩ := affine_hit u b 5 w oddB
  let f := 3 ^ (9 + 7 * m)
  have oddF : Odd f := (by decide : Odd (3 : ℕ)).pow
  have identity (i : ℕ) : a + 2 * b * i = 2 * (u + b * i) + 1 := by rw [ha]; ring
  have toR : a + 2 * b * j ≡ r [MOD 2 ^ 6] := by
    rw [identity, hr]
    exact (jHit.mul_left' 2).add_right 1
  have rMod : f * r ≡ 35 [MOD 2 ^ 6] := rHit
  have jMod := ((Nat.ModEq.refl f).mul toR).trans rMod
  refine ⟨j, ⟨jLt, jMod⟩, ?_⟩
  intro i hi
  have iMod : f * (a + 2 * b * i) ≡ 35 [MOD 2 ^ 6] := hi.2
  have iCof := odd_mul_mod_cancel oddF (iMod.trans rMod.symm)
  rw [identity, hr] at iCof
  have iHit : u + b * i ≡ w [MOD 2 ^ 5] :=
    Nat.ModEq.mul_left_cancel' (by decide : (2 : ℕ) ≠ 0) (Nat.ModEq.add_right_cancel' 1 iCof)
  have linear := Nat.ModEq.add_left_cancel' u (iHit.trans jHit.symm)
  have indices := odd_mul_mod_cancel oddB linear
  change i % (2 ^ 5) = j % (2 ^ 5) at indices
  exact (Nat.mod_eq_of_lt hi.1).symm.trans (indices.trans (Nat.mod_eq_of_lt jLt))

private theorem chart_cofactor_shift {N v q : ℕ} (j : ℕ)
    (chart : 2048 * resetInput v = 27 * chartX v + 1) (eq : resetInput v + 1 = 2 ^ N * q) :
    resetInput (v + 2 ^ (N + 12) * j) + 1 = 2 ^ N * (q + 2 * 3 ^ 25 * j) := by
  have linear :
      27 * chartX (v + 2 ^ (N + 12) * j) + 1 =
        27 * chartX v + 1 + 3 ^ 25 * 2 ^ (N + 12) * j := by
    unfold chartX
    ring
  have numerator : 27 * chartX (v + 2 ^ (N + 12) * j) + 1 =
      2048 * (resetInput v + 2 ^ N * (2 * 3 ^ 25 * j)) := by
    rw [linear, ← chart, pow_add]
    ring
  have reset : resetInput (v + 2 ^ (N + 12) * j) =
      resetInput v + 2 ^ N * (2 * 3 ^ 25 * j) := by
    change (27 * chartX (v + 2 ^ (N + 12) * j) + 1) / 2048 = _
    rw [numerator, Nat.mul_div_cancel_left _ (by decide)]
  rw [reset, Nat.add_right_comm, eq, Nat.mul_add]

/-- In the actual fixed-valuation chart progression, exactly one of
the 32 index residues meets the open physical row at the boundary. -/
theorem unique_boundary_chart_index {m v q : ℕ}
    (chart : 2048 * resetInput v = 27 * chartX v + 1)
    (eq : resetInput v + 1 = 2 ^ (10 + 11 * m) * q) (odd : Odd q) :
    ∃! j : ℕ, j < 32 ∧
      ((shortcutStep^[10 + 11 * m])
        (27 * resetInput (v + 2 ^ (10 + 11 * m + 12) * j) + 2)) % 576 = 82 := by
  obtain ⟨j, ⟨lt, hit⟩, unique⟩ :=
    unique_boundary_affine_index m q (3 ^ 25) odd ((by decide : Odd (3 : ℕ)).pow)
  have row (i : ℕ) :
      ((shortcutStep^[10 + 11 * m])
        (27 * resetInput (v + 2 ^ (10 + 11 * m + 12) * i) + 2)) % 576 = 82 ↔
        (3 ^ (9 + 7 * m) * (q + 2 * 3 ^ 25 * i)) % 64 = 35 :=
    boundary_open_row_iff (chart_cofactor_shift i chart eq)
  exact ⟨j, ⟨lt, (row j).mpr hit⟩, fun i hi => unique i ⟨hi.1, (row i).mp hi.2⟩⟩

#print axioms chart_buyer_affine
#print axioms clock_ten_price_bracket
#print axioms boundary_not_below_clock_ten
#print axioms strict_fee_cutoff
#print axioms boundary_open_row_iff
#print axioms unique_boundary_cofactor
#print axioms unique_boundary_chart_index
end CollatzConjecture.Row314H2Shadow

namespace CollatzConjecture.Row314H2Shadow

open Function
open Row314H2ResetEndpoint (buyer chartX resetInput)
open Ray40IntervalCorePrice (old rayBuyer)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314OwnOneFullGradeTable (grade)
open ThreeRow224Closed (scale)
open private Mark stock from Collatz.Community.Ledger.Ray40IntervalOriginalCore
open private cap off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_old from Collatz.Community.Ledger.ThreeLowPairRank
open private live_bottom from Collatz.Community.Ledger.ThreeRow224Price

set_option exponentiation.threshold 8192
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem buyer_old_price (v : ℕ) : old (buyer v) = K * (2 ^ 30 * buyer v) := by
  rw [show buyer v = rayBuyer (1 + 8 * v) by unfold buyer rayBuyer; ring,
    Ray40IntervalCorePrice.buyer_fee]

private theorem rank_floor (x : ℕ) : x ≤ TriplingNineStackedThree.rank x := by
  have tier_positive : 0 < TriplingNineStackedThree.weight (TriplingNineStackedThree.tier x) := by
    unfold TriplingNineStackedThree.tier
    split_ifs <;> decide +kernel
  unfold TriplingNineStackedThree.rank
  split
  · exact Nat.le_mul_of_pos_left _ tier_positive
  · exact (Nat.le_mul_of_pos_left x (by decide : 0 < (152 : ℕ))).trans
      (Nat.le_mul_of_pos_left _ (by decide +kernel : 0 < TriplingNineStackedThree.weight 5))

private theorem stock_floor_at_559 {x : ℕ} (phase : x % 576 = 559) :
    2 ^ 45 * x ≤ stock x := by
  classical
  have off : ¬TriplingNineStackedThree.Bottom x := by
    rintro (p | p | p) <;> omega
  have noLive : ¬ThreeRow224Price.Live x := fun yes => off (live_bottom yes)
  have cheap : ¬ThreeCompanionSevenRank.Cheap7 x := by
    rintro (⟨p, _⟩ | ⟨p, _, _, _⟩ | ⟨p, _, _, _⟩)
    · exact off (.inl p)
    · exact off (.inr (.inl p))
    · exact off (.inr (.inr p))
  have roof : Row314TariffBottom.ceiling Row314FootRank.high * scale ^ 4 = 2 ^ 1119 := by
    decide +kernel
  have floor : x ≤ ThreeLowPairRank.W ThreeRow303Closed.budget x := by
    rw [ThreeLowPairRank.W, factor_old ThreeRow303Closed.budget x (Or.inl cheap), off_price x off]
    exact ((rank_floor x).trans (Nat.le_mul_of_pos_left _ (by decide +kernel : 0 < cap))).trans
      (Nat.le_mul_of_pos_left _ (by decide +kernel : 0 < ThreeLowPairRank.step ThreeRow303Closed.budget *
        ThreeLowPairRank.step ThreeRow303Closed.budget))
  change 2 ^ 45 * x ≤ ThreeRow224Price.W
    (ThreeRow314Price.coefficient scale fee (Row314TariffBottom.ceiling Row314FootRank.high))
    (Row314TariffBottom.ceiling Row314FootRank.high * scale ^ 4) x
  rw [ThreeRow224Price.W, ite_eq_right noLive, roof]
  exact Nat.mul_le_mul (by decide) floor

/-- Clock ten is an eligible unit, but its original price is too high
on the stabilized deep row. -/
theorem clock_ten_too_dear {N v q : ℕ} (late : 16 ≤ N)
    (chart : 2048 * resetInput v = 27 * chartX v + 1)
    (eq : resetInput v + 1 = 2 ^ N * q) :
    let y := (shortcutStep^[10]) (27 * resetInput v + 2)
    old (buyer v) < old y := by
  classical
  let y := (shortcutStep^[10]) (27 * resetInput v + 2)
  have row : y % 576 = 559 := clock_ten_row eq late
  have noDiscount : ¬Mark y := by
    intro discount
    have phase := discount.1.1
    omega
  have retained : old y = K * stock y := Row314CostlyTerminalLift.at_retained noDiscount
  have priceBracket := (clock_ten_price_bracket chart eq (show 10 ≤ N by omega)).2
  have gap : 2 ^ 30 * buyer v < stock y := priceBracket.trans_le (stock_floor_at_559 row)
  change old (buyer v) < old y
  rw [buyer_old_price v, retained]
  exact Nat.mul_lt_mul_of_pos_left gap (Nat.succ_pos _)

/-- An affordable open-row boundary hit needs the Shield fee unless it
already qualifies for the original discount. -/
theorem boundary_price_requires_shield_or_discount {m v q : ℕ}
    (chart : 2048 * resetInput v = 27 * chartX v + 1)
    (eq : resetInput v + 1 = 2 ^ (10 + 11 * m) * q) :
    let y := (shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2)
    y % 576 = 82 → old y < old (buyer v) → Mark y ∨ Shield y := by
  classical
  let y := (shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2)
  change y % 576 = 82 → old y < old (buyer v) → Mark y ∨ Shield y
  intro phase cheaper
  by_cases discounted : Mark y
  · exact .inl discounted
  refine .inr ?_
  by_contra unshielded
  have row : y % 288 = 82 := by omega
  have live : ThreeRow224Price.Live y := by
    have address : y = 82 + 576 * (y / 576) := by omega
    rw [address]
    exact Original54HeightOneRank.live _
  have retained : old y = K * stock y := Row314CostlyTerminalLift.at_retained discounted
  have stock_eq : stock y = fee y * y := ThreeRow314Price.at_open314 live row
  have cheap : fee y * y < 2 ^ 30 * buyer v := by
    change old y < old (buyer v) at cheaper
    rw [retained, stock_eq, buyer_old_price v] at cheaper
    exact Nat.lt_of_mul_lt_mul_left cheaper
  have capped := (strict_fee_cutoff chart (boundary_not_below_clock_ten eq) cheap).2
  have fee_eq : fee y = Row314FootRank.factor (grade (Row314FootRank.idx y)) := by
    change Row314TwoFamilyPrice.price _ _ _ _ grade y = _
    rw [Row314TwoFamilyPrice.off_six grade (by omega),
      Row314FlexiblePrice.at_grade grade phase unshielded]
  have minimum : 2 ^ 96 ≤ fee y := by
    rw [fee_eq]
    change (2 : ℕ) ^ 96 ≤ 2 ^ (96 + 32 * min 15 (grade (Row314FootRank.idx y)))
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  exact (Nat.not_lt_of_ge ((by decide : (2 : ℕ) ^ 45 ≤ 2 ^ 96).trans minimum)) capped

#print axioms clock_ten_too_dear
#print axioms boundary_price_requires_shield_or_discount
end CollatzConjecture.Row314H2Shadow

namespace CollatzConjecture.Row314H2Shadow

open Function
open Row314H2ResetEndpoint (chartX resetInput)

/-- The literal depth-eight chart member is outside the clock-ten formula's scope. -/
theorem clock_ten_depth_eight_example :
    let v := 230841
    let t := resetInput v
    2048 * t = 27 * chartX v + 1 ∧
      (∃ q, Odd q ∧ t + 1 = 2 ^ 8 * q) ∧
      ((shortcutStep^[10]) (27 * t + 2)) % 9 = 8 := by
  refine ⟨by decide +kernel, ⟨373056776481, by decide +kernel, by decide +kernel⟩,
    by decide +kernel⟩

/-- A literal depth-nine chart member also fails to give a unit at clock ten. -/
theorem clock_ten_depth_nine_example :
    let v := 1803705
    let t := resetInput v
    2048 * t = 27 * chartX v + 1 ∧
      (∃ q, Odd q ∧ t + 1 = 2 ^ 9 * q) ∧
      ((shortcutStep^[10]) (27 * t + 2)) % 9 = 8 := by
  refine ⟨by decide +kernel, ⟨1457461302405, by decide +kernel, by decide +kernel⟩,
    by decide +kernel⟩

#print axioms clock_ten_depth_eight_example
#print axioms clock_ten_depth_nine_example
end CollatzConjecture.Row314H2Shadow
