import Collatz.Community.Ledger.Ray40IntervalOriginalCore
import Mathlib.Data.ZMod.Basic

/-!
On the actual h=2 chart, an odd dyadic congruence chooses an entire
progression with a fixed odd-then-even shortcut itinerary. Its endpoint
is a positive unit and is cheaper than the buyer at the original price.
-/


namespace CollatzConjecture.Row314H2ResetEndpoint

open Function

def buyer (v : ℕ) : ℕ := 48158230212370 + 169075682574336 * v
def originalHelper (v : ℕ) : ℕ := 31780771939 + 111577100832 * v
def chartX (v : ℕ) : ℕ := 8938342108 + 31381059609 * v
def resetInput (v : ℕ) : ℕ := (27 * chartX v + 1) / 2048

private theorem affine_hit (a b k r : ℕ) (odd : Odd b) :
    ∃ v, v < 2 ^ k ∧ a + b * v ≡ r [MOD 2 ^ k] := by
  haveI : NeZero ((2 : ℕ) ^ k) := ⟨by positivity⟩
  let u := ZMod.unitOfCoprime b (odd.coprime_two_right.pow_right k)
  let q : ZMod (2 ^ k) := ↑(u⁻¹) * ((r : ZMod (2 ^ k)) - a)
  refine ⟨q.val, ZMod.val_lt q, (ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  have unit_mul : (b : ZMod (2 ^ k)) * (↑(u⁻¹) : ZMod (2 ^ k)) = 1 := by
    simpa only [u, ZMod.coe_unitOfCoprime] using u.mul_inv
  change (a : ZMod (2 ^ k)) + (b : ZMod (2 ^ k)) * q = r
  simp only [q, ← mul_assoc, unit_mul, one_mul]
  ring

private theorem odd_step (q : ℕ) (positive : 0 < q) :
    shortcutStep (2 * q - 1) = 3 * q - 1 := by
  have noEven : ¬Even (2 * q - 1) := by
    rintro ⟨r, hr⟩
    omega
  rw [shortcutStep, ite_eq_right noEven]
  omega

private theorem iterate_odd_run (n u : ℕ) (positive : 0 < u) :
    (shortcutStep^[n]) (2 ^ n * u - 1) = 3 ^ n * u - 1 := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rw [show (2 : ℕ) ^ (n + 1) * u = 2 ^ n * (2 * u) by rw [pow_succ]; ring]
    rw [ih (2 * u) (by omega)]
    rw [show (3 : ℕ) ^ n * (2 * u) = 2 * (3 ^ n * u) by ring]
    rw [odd_step _ (by positivity)]
    rw [show 3 * ((3 : ℕ) ^ n * u) = 3 ^ (n + 1) * u by rw [pow_succ]; ring]

private theorem iterate_even_run (n y : ℕ) :
    (shortcutStep^[n]) (2 ^ n * y) = y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    rw [show (2 : ℕ) ^ (n + 1) * y = 2 * (2 ^ n * y) by rw [pow_succ]; ring]
    have ev (a : ℕ) : shortcutStep (2 * a) = a := by
      have he : Even (2 * a) := ⟨a, by omega⟩
      rw [shortcutStep, ite_eq_left he]
      omega
    exact (congrArg (shortcutStep^[n]) (ev _)).trans ih

private theorem clock_pow_mod9 (q : ℕ) : 2 ^ (6 * q + 3) ≡ 8 [MOD 9] := by
  have base : 2 ^ 6 ≡ 1 [MOD 9] := by decide
  have tail : 2 ^ 3 ≡ 8 [MOD 9] := by decide
  simpa only [pow_add, pow_mul, one_pow, one_mul] using (base.pow q).mul tail

private theorem unit_of_mod9_factor {a p y : ℕ}
    (factor : a = 1 + p * y) (left : a % 9 = 0) (right : p % 9 = 8) : y % 9 = 1 := by
  have congruence := congrArg (fun n : ℕ => n % 9) factor
  change a % 9 = (1 + p * y) % 9 at congruence
  rw [left, Nat.add_mod, Nat.mul_mod, right] at congruence
  norm_num at congruence
  omega

private theorem chart_helper_facts (v : ℕ) :
    0 < originalHelper v ∧ originalHelper v % 9 = 1 ∧ originalHelper v < buyer v := by
  unfold originalHelper buyer
  omega

private theorem reset_input_bound (v : ℕ) : resetInput v + 1 ≤ buyer v := by
  unfold resetInput chartX buyer
  omega

private theorem affine_growth (a b v m z : ℕ) :
    a + b * (v + m + m * z) = a + b * v + m * (b + b * z) := by ring

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
/-- The actual chart admits an exact valuation-N progression along the t arm
whose fixed shortcut endpoint is a positive unit and beats the global old-price bound. -/
theorem bound_on_subprogression (N : ℕ) (large : 8 ≤ N) :
    ∃ v₀ stride clock : ℕ, 0 < v₀ ∧ 0 < stride ∧ ∀ z : ℕ,
      let v := v₀ + stride * z
      let y := (shortcutStep^[clock]) (resetInput v)
      (2048 * resetInput v = 27 * chartX v + 1) ∧
      (∃ u, Odd u ∧ resetInput v + 1 = 2 ^ N * u) ∧
      0 < originalHelper v ∧ originalHelper v % 9 = 1 ∧ originalHelper v < buyer v ∧
      0 < y ∧ y % 9 = 1 ∧ 2 ^ 4096 * y < buyer v := by
  let q := N + 683
  let k := 6 * q + 3
  let d := 2048 * 2 ^ N
  let m := 2 ^ (N + 11 + k)
  have kPos : 0 < k := by dsimp [k]; omega
  have mPos : 0 < m := by positivity
  have pLt : 1 < (2 : ℕ) ^ k := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) kPos.ne'
  have mSplit : m = d * 2 ^ k := by
    dsimp [m, d]
    rw [pow_add, pow_add]
    norm_num
    ring
  obtain ⟨r, rLt, inverse⟩ := affine_hit 0 (3 ^ N) k 1 (by
    exact (by decide : Odd (3 : ℕ)).pow)
  simp only [zero_add] at inverse
  let a := 27 * 8938342108 + 2049
  let b := 27 * 31381059609
  obtain ⟨vBase, _, hit⟩ := affine_hit a b (N + 11 + k) (d * r) (by decide)
  have targetLt : d * r < m := by
    rw [mSplit]
    exact Nat.mul_lt_mul_of_pos_left rLt (by positivity)
  refine ⟨vBase + m, m, k + N, by omega, mPos, ?_⟩
  intro z
  let v := vBase + m + m * z
  have matchResidue : a + b * v ≡ d * r [MOD m] := by
    have grow := affine_growth a b vBase m z
    rw [grow]
    exact hit.add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m _))
  have numer : 27 * chartX v + 2049 = a + b * v := by dsimp [chartX, a, b]; ring
  have remainder : (27 * chartX v + 2049) % m = d * r := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt targetLt, numer] using matchResidue
  let u := r + 2 ^ k * ((27 * chartX v + 2049) / m)
  have factor : 27 * chartX v + 2049 = d * u := by
    calc
      27 * chartX v + 2049 = d * r + m * ((27 * chartX v + 2049) / m) := by
        conv_lhs => rw [← Nat.mod_add_div (27 * chartX v + 2049) m]
        rw [remainder]
      _ = d * u := by simp only [u, Nat.mul_add, ← Nat.mul_assoc, mSplit]
  have time : resetInput v + 1 = 2 ^ N * u := by
    dsimp [d] at factor
    rw [Nat.mul_assoc] at factor
    unfold resetInput
    omega
  have exactInput : 2048 * resetInput v = 27 * chartX v + 1 := by
    dsimp [d] at factor
    rw [mul_assoc] at factor
    omega
  have fullInverse : 3 ^ N * u ≡ 1 [MOD 2 ^ k] := by
    have same : u ≡ r [MOD 2 ^ k] :=
      Nat.ModEq.add (Nat.ModEq.refl r) (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
    exact ((Nat.ModEq.refl (3 ^ N)).mul same).trans inverse
  have twoDvd : 2 ∣ (2 : ℕ) ^ k := dvd_pow_self _ kPos.ne'
  have isOdd : Odd u := by
    have modTwo := (fullInverse.of_dvd twoDvd)
    have powerOdd : Odd ((3 : ℕ) ^ N) := (by decide : Odd (3 : ℕ)).pow
    rw [Nat.odd_iff] at powerOdd ⊢
    simpa [Nat.ModEq, Nat.mul_mod, powerOdd] using modTwo
  have uPos : 0 < u := isOdd.pos
  let y := 3 ^ N * u / 2 ^ k
  have resetFactor : 3 ^ N * u = 1 + 2 ^ k * y := by
    have div := Nat.mod_add_div (3 ^ N * u) (2 ^ k)
    simpa only [y, show (3 ^ N * u) % 2 ^ k = 1 by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt pLt] using fullInverse] using div.symm
  have oddRun : (shortcutStep^[N]) (resetInput v) = (3 : ℕ) ^ N * u - 1 := by
    have input : resetInput v = 2 ^ N * u - 1 := calc
      _ = (resetInput v + 1) - 1 := (Nat.add_sub_cancel _ _).symm
      _ = _ := congrArg (· - 1) time
    rw [input, iterate_odd_run _ _ uPos]
  have clockEq : (shortcutStep^[k + N]) (resetInput v) = y := by
    rw [Function.iterate_add_apply, oddRun, resetFactor]
    rw [Nat.add_comm 1, Nat.add_sub_cancel]
    exact iterate_even_run k y
  have powThree : 3 ≤ (3 : ℕ) ^ N := by simpa using
    (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show 1 ≤ N by omega))
  have yPos : 0 < y := by
    have := powThree.trans (Nat.le_mul_of_pos_right _ uPos)
    by_contra hy
    have zero : y = 0 := by omega
    rw [zero, Nat.mul_zero] at resetFactor
    omega
  have p3mod : (3 : ℕ) ^ N % 9 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    simpa using Nat.pow_dvd_pow 3 (show 2 ≤ N by omega)
  have p2mod : (2 : ℕ) ^ k % 9 = 8 := clock_pow_mod9 q
  have yUnit : y % 9 = 1 :=
    unit_of_mod9_factor resetFactor (by simp [Nat.mul_mod, p3mod]) p2mod
  have kEnough : 4096 + N ≤ k := by dsimp [k, q]; omega
  have twice : 2 ^ 4096 * (2 : ℕ) ^ N ≤ 2 ^ k := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) kEnough
  have p3le : (3 : ℕ) ^ N ≤ 2 ^ N * 2 ^ N := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) N
  have scaled : 2 ^ N * (2 ^ 4096 * y) < 2 ^ N * (resetInput v + 1) := calc
    _ = 2 ^ 4096 * 2 ^ N * y := by ring
    _ ≤ 2 ^ k * y := Nat.mul_le_mul_right y twice
    _ < 3 ^ N * u := by rw [resetFactor, Nat.add_comm]; exact Nat.lt_succ_self _
    _ ≤ (2 ^ N * 2 ^ N) * u := Nat.mul_le_mul_right u p3le
    _ = _ := by rw [time]; ring
  have pay : 2 ^ 4096 * y < buyer v := by
    have smaller : 2 ^ 4096 * y < resetInput v + 1 := Nat.lt_of_mul_lt_mul_left scaled
    exact smaller.trans_le (reset_input_bound v)
  change (2048 * resetInput v = _) ∧ _ ∧ _ ∧ _ ∧ _ ∧
    0 < (shortcutStep^[k + N]) (resetInput v) ∧ _ ∧ _
  rw [clockEq]
  obtain ⟨cp, cu, cb⟩ := chart_helper_facts v
  exact ⟨exactInput, ⟨u, isOdd, time⟩, cp, cu, cb, yPos, yUnit, pay⟩

#print axioms bound_on_subprogression
end CollatzConjecture.Row314H2ResetEndpoint

namespace CollatzConjecture.Row314H2ResetEndpoint

open Ray40IntervalCorePrice (old rayBuyer)
open Row314CostedPointed (K)
open ThreeRow224Closed (scale)
open ThreeRow303Closed (budget)
open Row314TwoFamilyIndependentPointed (fee)
open private stock from Collatz.Community.Ledger.Ray40IntervalOriginalCore
open private cap cap_bound from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_bound from Collatz.Community.Ledger.ThreeLowPairRank
open private rank_cap from Collatz.Community.Ledger.TriplingNineStackedThree
open private bound from Collatz.Community.Ledger.ThreeRow224Price
open private tariff positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

set_option exponentiation.threshold 8192
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

/-- The uniform linear bound at the original Community price. -/
theorem old_price (x : ℕ) : old x ≤ 2 ^ 4096 * x := by
  classical
  have ceiling : old x ≤ K * stock x :=
    Row314OwnTwoLift.subset_weight_le Row314CostlyTerminalLift.admissible (Nat.succ_pos _)
      (fun h _ => positive (Row314CommonRank.parent h)) x
  let base := TriplingNineStackedThree.weight 5 * 152
  have baseline : TriplingNineStackedThree.rank x ≤ base * x := by
    unfold TriplingNineStackedThree.rank
    split
    · exact Nat.mul_le_mul_right x ((rank_cap x).trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 152)))
    · exact (Nat.mul_assoc ..).symm.le
  let s := ThreeLowPairRank.step budget
  let m := Row314TariffBottom.ceiling Row314FootRank.high
  have oldRow : ThreeRow303Closed.weight x ≤ (s * s * cap * base) * x := by
    have h := Nat.mul_le_mul (factor_bound budget x) ((cap_bound x).trans (Nat.mul_le_mul_left _ baseline))
    exact h.trans_eq (by simp only [Nat.mul_assoc, s])
  have row224 : Row224FourHeights.weight scale x ≤ scale ^ 4 * ThreeRow303Closed.weight x :=
    bound _ _ (fun w => Nat.pow_le_pow_right (by decide : 0 < scale) (Row224FourHeights.grade_le w)) x
  have row314 : stock x ≤ m * Row224FourHeights.weight scale x :=
    ThreeRow314Price.weight_le tariff.bounded x
  calc
    old x ≤ K * stock x := ceiling
    _ ≤ K * (m * (scale ^ 4 * ((s * s * cap * base) * x))) :=
      Nat.mul_le_mul_left K (row314.trans (Nat.mul_le_mul_left m
        (row224.trans (Nat.mul_le_mul_left _ oldRow))))
    _ = (K * m * scale ^ 4 * (s * s * cap * base)) * x := by ac_rfl
    _ ≤ 2 ^ 4096 * x := Nat.mul_le_mul_right _ (by decide +kernel)

theorem buyer_floor (v : ℕ) : buyer v ≤ old (buyer v) := by
  rw [show buyer v = rayBuyer (1 + 8 * v) by unfold buyer rayBuyer; ring,
    Ray40IntervalCorePrice.buyer_fee]
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < (2 : ℕ) ^ 30)).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- A whole valuation-N subprogression admits a fixed-clock, originally cheap
reset endpoint on the t arm of the h=2 chart. This is a priced endpoint witness. -/
theorem priced_reset_on_subprogression (N : ℕ) (large : 8 ≤ N) :
    ∃ v₀ stride clock : ℕ, 0 < v₀ ∧ 0 < stride ∧ ∀ z : ℕ,
      let v := v₀ + stride * z
      let y := (shortcutStep^[clock]) (resetInput v)
      (2048 * resetInput v = 27 * chartX v + 1) ∧
      (∃ u, Odd u ∧ resetInput v + 1 = 2 ^ N * u) ∧
      0 < originalHelper v ∧ originalHelper v % 9 = 1 ∧ originalHelper v < buyer v ∧
      0 < y ∧ y % 9 = 1 ∧ old y < old (buyer v) := by
  obtain ⟨v₀, stride, clock, vPos, stridePos, every⟩ := bound_on_subprogression N large
  refine ⟨v₀, stride, clock, vPos, stridePos, ?_⟩
  intro z
  let v := v₀ + stride * z
  let y := (shortcutStep^[clock]) (resetInput v)
  obtain ⟨chart, valuation, cp, cu, smaller, yp, yu, bound⟩ := every z
  exact ⟨chart, valuation, cp, cu, smaller, yp, yu,
    ((old_price y).trans_lt bound).trans_le (buyer_floor v)⟩

#print axioms old_price
#print axioms buyer_floor
#print axioms priced_reset_on_subprogression
end CollatzConjecture.Row314H2ResetEndpoint
