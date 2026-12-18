import Collatz.Community.Ledger.Row314H2ResetEndpoint
import Mathlib.Data.Nat.Factorization.Basic

/-!
The t-arm priced reset persists inside any prescribed positive-stride
progression on the exact h=2 chart. A general affine refinement theorem
states the arithmetic and fixed-clock part independently of any tariff.
-/

namespace CollatzConjecture.Row314H2ResetEndpoint

open private affine_hit affine_growth iterate_odd_run iterate_even_run clock_pow_mod9
  unit_of_mod9_factor reset_input_bound from Collatz.Community.Ledger.Row314H2ResetEndpoint

open Function

private theorem shortcut_slope_odd (L a : ℕ) : Odd (shortcutSlope L a) := by
  induction L generalizing a with
  | zero => simp [shortcutSlope]
  | succ L ih =>
    rw [shortcutSlope]
    split <;> exact (by decide : Odd (_ : ℕ)).mul (ih _)

private theorem shortcut_le_double (a : ℕ) : shortcutStep a ≤ 2 * a := by
  unfold shortcutStep
  split <;> omega

private theorem shortcut_iterate_le (L a : ℕ) : (shortcutStep^[L]) a ≤ 2 ^ L * a := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [iterate_succ_apply']
    calc
      _ ≤ 2 * (shortcutStep^[L]) a := shortcut_le_double _
      _ ≤ 2 * (2 ^ L * a) := Nat.mul_le_mul_left 2 ih
      _ = _ := by rw [pow_succ]; ring

private theorem odd_inverse_factor {c u k : ℕ} (odd : Odd c) (positive : 0 < k)
    (inverse : c * u ≡ 1 [MOD 2 ^ k]) : Odd u := by
  have twoDvd : 2 ∣ (2 : ℕ) ^ k := dvd_pow_self _ positive.ne'
  have modTwo := inverse.of_dvd twoDvd
  rw [Nat.odd_iff] at odd ⊢
  simpa [Nat.ModEq, Nat.mul_mod, odd] using modTwo

private theorem odd_affine_reset (a b e : ℕ) (oddB : Odd b) :
    ∃ v₀ stride clock : ℕ, 0 < v₀ ∧ 0 < stride ∧ ∀ z : ℕ,
      let x := a + b * (v₀ + stride * z)
      let y := (shortcutStep^[clock]) x
      0 < y ∧ y % 9 = 1 ∧ 2 ^ e * y < x + 1 := by
  let q := (e + 6) / 6
  let k := 6 * q + 3
  have enough : e + 4 ≤ k := by dsimp [k, q]; omega
  have kPos : 0 < k := by dsimp [k]; omega
  have pLt : 1 < (2 : ℕ) ^ k := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) kPos.ne'
  let m := 2 ^ (k + 2)
  have mPos : 0 < m := by positivity
  have mSplit : m = 4 * 2 ^ k := by dsimp [m]; rw [pow_add]; norm_num; ring
  obtain ⟨r, rLt, inv⟩ := affine_hit 0 9 k 1 (by decide)
  simp only [zero_add] at inv
  obtain ⟨v, _, congruent⟩ := affine_hit (a + 1) b (k + 2) (4 * r) oddB
  have targetLt : 4 * r < m := by rw [mSplit]; exact Nat.mul_lt_mul_of_pos_left rLt (by decide)
  refine ⟨v + m, m, k + 2, by omega, mPos, ?_⟩
  intro z
  let x := a + b * (v + m + m * z)
  have modEq : x + 1 ≡ 4 * r [MOD m] := by
    change a + b * (v + m + m * z) + 1 ≡ 4 * r [MOD m]
    rw [Nat.add_right_comm, affine_growth]
    exact congruent.add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m _))
  have remainder : (x + 1) % m = 4 * r := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt targetLt] using modEq
  let u := r + 2 ^ k * ((x + 1) / m)
  have xFactor : x + 1 = 4 * u := calc
    _ = 4 * r + m * ((x + 1) / m) := by
      conv_lhs => rw [← Nat.mod_add_div (x + 1) m]
      rw [remainder]
    _ = _ := by simp only [u, Nat.mul_add, ← Nat.mul_assoc, mSplit]
  have uInv : 9 * u ≡ 1 [MOD 2 ^ k] := by
    have equal : u ≡ r [MOD 2 ^ k] :=
      Nat.ModEq.add (Nat.ModEq.refl r) (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
    exact ((Nat.ModEq.refl 9).mul equal).trans inv
  have uPos : 0 < u := (odd_inverse_factor (by decide : Odd 9) kPos uInv).pos
  let y := 9 * u / 2 ^ k
  have yFactor : 9 * u = 1 + 2 ^ k * y := by
    have eq := Nat.mod_add_div (9 * u) (2 ^ k)
    simpa only [y, show (9 * u) % 2 ^ k = 1 by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt pLt] using uInv] using eq.symm
  have beginRun : (shortcutStep^[2]) x = 9 * u - 1 := by
    have start : x = 4 * u - 1 := calc
      _ = (x + 1) - 1 := (Nat.add_sub_cancel _ _).symm
      _ = _ := congrArg (· - 1) xFactor
    simpa only [start, show (2 : ℕ) ^ 2 = 4 by decide, show (3 : ℕ) ^ 2 = 9 by decide]
      using iterate_odd_run 2 u uPos
  have clockEq : (shortcutStep^[k + 2]) x = y := by
    rw [iterate_add_apply, beginRun, yFactor, Nat.add_comm 1, Nat.add_sub_cancel]
    exact iterate_even_run k y
  have yPos : 0 < y := by
    by_contra h
    have zero : y = 0 := Nat.eq_zero_of_not_pos h
    rw [zero, Nat.mul_zero] at yFactor
    omega
  have yUnit : y % 9 = 1 :=
    unit_of_mod9_factor yFactor (Nat.mod_eq_zero_of_dvd (dvd_mul_right 9 u)) (clock_pow_mod9 q)
  have factorBound : 2 ^ e * 9 ≤ (2 : ℕ) ^ k := calc
    _ ≤ (2 : ℕ) ^ e * 16 := Nat.mul_le_mul_left _ (by decide)
    _ = (2 : ℕ) ^ (e + 4) := by rw [pow_add]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) enough
  have cost : 2 ^ e * y < x + 1 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 9)
    calc
      _ = 2 ^ e * 9 * y := by ring
      _ ≤ 2 ^ k * y := Nat.mul_le_mul_right y factorBound
      _ < 9 * u := by rw [yFactor, Nat.add_comm]; exact Nat.lt_succ_self _
      _ ≤ 9 * (x + 1) := by rw [xFactor]; omega
  change 0 < (shortcutStep^[k + 2]) x ∧ _ ∧ _
  rw [clockEq]
  exact ⟨yPos, yUnit, cost⟩

/-- For any finite price cap and every positive-stride arithmetic progression,
some whole refinement reaches a positive unit with that cap times its endpoint
strictly below one plus its start. -/
theorem reset_in_any_affine_progression (a b e : ℕ) (bPos : 0 < b) :
    ∃ v₀ stride clock : ℕ, 0 < v₀ ∧ 0 < stride ∧ ∀ z : ℕ,
      let x := a + b * (v₀ + stride * z)
      let y := (shortcutStep^[clock]) x
      0 < y ∧ y % 9 = 1 ∧ 2 ^ e * y < x + 1 := by
  obtain ⟨L, m, oddM, rfl⟩ := Nat.exists_eq_two_pow_mul_odd bPos.ne'
  let a' := (shortcutStep^[L]) a
  let b' := shortcutSlope L a * m
  have oddB' : Odd b' := (shortcut_slope_odd L a).mul oddM
  obtain ⟨v₀, stride, j, vp, sp, every⟩ := odd_affine_reset a' b' (e + L) oddB'
  refine ⟨v₀, stride, j + L, vp, sp, ?_⟩
  intro z
  let v := v₀ + stride * z
  let x := a + (2 ^ L * m) * v
  let x' := a' + b' * v
  let y := (shortcutStep^[j]) x'
  have transport : (shortcutStep^[L]) x = x' := by
    dsimp [x, x', a', b']
    rw [Nat.mul_assoc (2 ^ L), shortcutIterate_add_pow, Nat.mul_assoc]
  have clockEq : (shortcutStep^[j + L]) x = y := by
    rw [iterate_add_apply, transport]
  obtain ⟨yp, yu, small⟩ := every z
  have bound : x' + 1 ≤ 2 ^ L * (x + 1) := by
    rw [← transport, Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add (shortcut_iterate_le L x) (Nat.succ_le_of_lt (by positivity))
  have cost : 2 ^ e * y < x + 1 := by
    apply Nat.lt_of_mul_lt_mul_left (a := (2 : ℕ) ^ L)
    calc
      _ = (2 : ℕ) ^ (e + L) * y := by rw [pow_add]; ring
      _ < x' + 1 := small
      _ ≤ _ := bound
  change 0 < (shortcutStep^[j + L]) x ∧ _ ∧ _
  rw [clockEq]
  exact ⟨yp, yu, cost⟩

private theorem scaled_difference {a b c : ℕ} (eq : 2048 * b = 2048 * a + c) :
    2048 * (b - a) = c := by omega

set_option maxHeartbeats 900000 in
/-- Any prescribed progression on the exact valuation-N chart contains
an affine refinement with a fixed-clock positive unit endpoint. -/
theorem bound_inside_chart_progression (N a s : ℕ) (sPos : 0 < s)
    (prescribed : ∀ w : ℕ,
      let v := a + s * w
      (2048 * resetInput v = 27 * chartX v + 1) ∧
        (∃ u, Odd u ∧ resetInput v + 1 = 2 ^ N * u)) :
    ∃ w₀ stride clock : ℕ, 0 < w₀ ∧ 0 < stride ∧ ∀ z : ℕ,
      let v := a + s * (w₀ + stride * z)
      let y := (shortcutStep^[clock]) (resetInput v)
      (2048 * resetInput v = 27 * chartX v + 1) ∧
      (∃ u, Odd u ∧ resetInput v + 1 = 2 ^ N * u) ∧
      0 < y ∧ y % 9 = 1 ∧ 2 ^ 4096 * y < buyer v := by
  let t₀ := resetInput a
  let b := resetInput (a + s) - t₀
  let coeff := 27 * 31381059609 * s
  have atZero : 2048 * t₀ = 27 * chartX a + 1 := by
    simpa only [Nat.mul_zero, Nat.add_zero] using (prescribed 0).1
  have atOne : 2048 * resetInput (a + s) = 27 * chartX (a + s) + 1 := by
    simpa only [Nat.mul_one] using (prescribed 1).1
  have linear (w : ℕ) : 27 * chartX (a + s * w) + 1 = 27 * chartX a + 1 + coeff * w := by
    unfold chartX coeff
    ring
  have coeffPos : 0 < coeff := by unfold coeff; positivity
  have coeffEq : 2048 * b = coeff := by
    have identity : 27 * chartX (a + s) + 1 = 27 * chartX a + 1 + coeff := by
      simpa only [Nat.mul_one] using linear 1
    have eq := atOne.trans identity
    rw [← atZero] at eq
    exact scaled_difference eq
  have bPos : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, Nat.mul_zero] at coeffEq
    exact coeffPos.ne' coeffEq.symm
  have inputEq (w : ℕ) : resetInput (a + s * w) = t₀ + b * w := by
    have eq : 2048 * resetInput (a + s * w) = 2048 * (t₀ + b * w) := by
      rw [(prescribed w).1, linear, ← atZero, ← coeffEq, Nat.mul_add, Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left (by decide) eq
  obtain ⟨w₀, stride, clock, wPos, stridePos, every⟩ :=
    reset_in_any_affine_progression t₀ b 4096 bPos
  refine ⟨w₀, stride, clock, wPos, stridePos, ?_⟩
  intro z
  let w := w₀ + stride * z
  let v := a + s * w
  let y := (shortcutStep^[clock]) (resetInput v)
  have chosen := every z
  change 0 < (shortcutStep^[clock]) (t₀ + b * w) ∧
    (shortcutStep^[clock]) (t₀ + b * w) % 9 = 1 ∧
    2 ^ 4096 * (shortcutStep^[clock]) (t₀ + b * w) < t₀ + b * w + 1 at chosen
  rw [← inputEq w] at chosen
  obtain ⟨yPos, yUnit, bound⟩ := chosen
  exact ⟨(prescribed w).1, (prescribed w).2, yPos, yUnit, bound.trans_le (reset_input_bound v)⟩

#print axioms reset_in_any_affine_progression
#print axioms bound_inside_chart_progression
end CollatzConjecture.Row314H2ResetEndpoint

namespace CollatzConjecture.Row314H2ResetEndpoint

open Ray40IntervalCorePrice (old)

theorem priced_inside_chart_progression (N a s : ℕ) (sPos : 0 < s)
    (prescribed : ∀ w : ℕ,
      let v := a + s * w
      (2048 * resetInput v = 27 * chartX v + 1) ∧
        (∃ u, Odd u ∧ resetInput v + 1 = 2 ^ N * u)) :
    ∃ w₀ stride clock : ℕ, 0 < w₀ ∧ 0 < stride ∧ ∀ z : ℕ,
      let v := a + s * (w₀ + stride * z)
      let y := (shortcutStep^[clock]) (resetInput v)
      (2048 * resetInput v = 27 * chartX v + 1) ∧
      (∃ u, Odd u ∧ resetInput v + 1 = 2 ^ N * u) ∧
      0 < y ∧ y % 9 = 1 ∧ old y < old (buyer v) := by
  obtain ⟨w₀, stride, clock, wPos, stridePos, every⟩ :=
    bound_inside_chart_progression N a s sPos prescribed
  refine ⟨w₀, stride, clock, wPos, stridePos, ?_⟩
  intro z
  let v := a + s * (w₀ + stride * z)
  let y := (shortcutStep^[clock]) (resetInput v)
  obtain ⟨input, valuation, yp, yu, size⟩ := every z
  exact ⟨input, valuation, yp, yu, ((old_price y).trans_lt size).trans_le (buyer_floor v)⟩

#print axioms priced_inside_chart_progression
end CollatzConjecture.Row314H2ResetEndpoint
