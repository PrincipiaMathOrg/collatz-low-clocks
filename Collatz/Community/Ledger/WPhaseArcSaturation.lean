import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The w-phase arc bound and the saturation obstruction

Part lean-3f3eff62528c, from n-7104f7748a (items 2 and 3) and n-ca8b00aaaf (sections 2 and 4).
These are the two facts behind the claim that the analogue bound `1/W + 3^(-s)`
(`AnalogueDiscrepancy.analogue_discrepancy`) does not transfer to genuine high trits.

`e(t) = exp(2πit)` is `ePhase t`.

* `arc_re_lower`, `arc_norm_lower`: if all phases `t_i` lie in `[0, T]` with `2T ≤ 1`, then
  `#S · cos(2πT) ≤ Re ∑ e(t_i) ≤ ‖∑ e(t_i)‖`.
* `wPhase_arc`, `wPhase_arc_normalized` (n-7104f7748a item 2): for `2k ≤ 3^s`,
  `cos(2πk/3^s) ≤ 3^(-M) ‖∑_{w<3^M} e(k w / 3^(M+s))‖`. Summing over the complete range of
  lifts `w` gives no cancellation: the normalized sum stays near `1` when `k` is small compared with `3^s`.
* `sum_ePhase`, `indicator_eq` (orthogonality): `∑_{k<q} e(k a / q)` is `q` if `q ∣ a` and `0`
  otherwise.
* `count_eq_char_sum`, `count_eq_main_add_remainder` (n-ca8b00aaaf section 2): for any finite family of
  cylinders `c` with depth `s c` and offset `a c`,
  `#{c : 3^(s c) ∣ a c} = ∑_c 3^(-s c) + ∑_c 3^(-s c) ∑_{1 ≤ k < 3^(s c)} e(k a_c / 3^(s c))`.
  This is the main term plus character-sum error.
* `saturation_obstruction` (n-ca8b00aaaf section 4, n-7104f7748a item 3): give every lift `w < 3^M` one
  cylinder of depth `s0` with offset `0`, where `523 M ≤ 1000 s0`. Then the normalized measure is
  `3^(-s0)`, and the weighted code count of (11) holds at the `p = .631` constants
  (`3^M 3^(-.949956 s0) ≤ 3^(.948522 M)`). Yet `N0 = 3^M`, every character sum `S_{s0,k}`
  equals `3^M`, and the error term carries everything but `3^(M - s0)`. So no bound
  `N0 = o(3^M)` follows from these inputs alone.
-/

namespace CollatzConjecture.WPhaseArcSaturation

open Finset Complex Real

/-- `e(t) = exp(2πit)`. -/
noncomputable def ePhase (t : ℝ) : ℂ := Complex.exp (((2 * π * t : ℝ) : ℂ) * I)

theorem ePhase_re (t : ℝ) : (ePhase t).re = Real.cos (2 * π * t) := by
  unfold ePhase; exact exp_ofReal_mul_I_re _

theorem norm_ePhase (t : ℝ) : ‖ePhase t‖ = 1 := by
  unfold ePhase; exact norm_exp_ofReal_mul_I _

@[simp] theorem ePhase_zero : ePhase 0 = 1 := by simp [ePhase]

theorem ePhase_mul_nat (t : ℝ) (k : ℕ) : ePhase (k * t) = ePhase t ^ k := by
  unfold ePhase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem ePhase_int (n : ℤ) : ePhase n = 1 := by
  unfold ePhase
  have h : (((2 * π * n : ℝ)) : ℂ) * I = n * (2 * π * I) := by push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem exists_int_of_ePhase_eq_one {t : ℝ} (h : ePhase t = 1) : ∃ n : ℤ, t = n := by
  unfold ePhase at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨n, ?_⟩
  have h1 : ((2 * π * t : ℝ) : ℂ) = ((2 * π * n : ℝ) : ℂ) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hn]
    push_cast
    ring
  have h2 := Complex.ofReal_injective h1
  exact mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (by linarith)

/-! ## The arc bound -/

/-- **Arc bound.** If every phase `t i` lies in `[0, T]` and `2T ≤ 1`, the real part of the sum is
at least `#S · cos(2πT)`. -/
theorem arc_re_lower {ι : Type*} (S : Finset ι) (t : ι → ℝ) (T : ℝ)
    (ht0 : ∀ i ∈ S, 0 ≤ t i) (htT : ∀ i ∈ S, t i ≤ T) (hT : 2 * T ≤ 1) :
    (S.card : ℝ) * Real.cos (2 * π * T) ≤ (∑ i ∈ S, ePhase (t i)).re := by
  rw [Complex.re_sum]
  have hterm : ∀ i ∈ S, Real.cos (2 * π * T) ≤ (ePhase (t i)).re := by
    intro i hi
    rw [ePhase_re]
    have h0 := ht0 i hi
    have h1 := htT i hi
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact mul_nonneg (by positivity) h0
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  calc (S.card : ℝ) * Real.cos (2 * π * T) = ∑ _i ∈ S, Real.cos (2 * π * T) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, (ePhase (t i)).re := sum_le_sum hterm

theorem arc_norm_lower {ι : Type*} (S : Finset ι) (t : ι → ℝ) (T : ℝ)
    (ht0 : ∀ i ∈ S, 0 ≤ t i) (htT : ∀ i ∈ S, t i ≤ T) (hT : 2 * T ≤ 1) :
    (S.card : ℝ) * Real.cos (2 * π * T) ≤ ‖∑ i ∈ S, ePhase (t i)‖ :=
  (arc_re_lower S t T ht0 htT hT).trans (Complex.re_le_norm _)

/-- **w-phase arc bound** (n-7104f7748a item 2): for `2k ≤ 3^s`,
`3^M cos(2πk/3^s) ≤ ‖∑_{w<3^M} e(k w / 3^(M+s))‖`. -/
theorem wPhase_arc (M s k : ℕ) (hk : 2 * k ≤ 3 ^ s) :
    (3 : ℝ) ^ M * Real.cos (2 * π * (k / 3 ^ s)) ≤
      ‖∑ w ∈ range (3 ^ M), ePhase (k * w / 3 ^ (M + s))‖ := by
  have h3s : (0 : ℝ) < 3 ^ s := by positivity
  have h3M : (0 : ℝ) < 3 ^ M := by positivity
  have h := arc_norm_lower (range (3 ^ M)) (fun w : ℕ => (k : ℝ) * w / 3 ^ (M + s))
    ((k : ℝ) / 3 ^ s) (fun w _ => by positivity) ?_ ?_
  · rw [card_range] at h
    push_cast at h
    exact h
  · intro w hw
    rw [mem_range] at hw
    have hw' : (w : ℝ) ≤ 3 ^ M := by exact_mod_cast hw.le
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    show (k : ℝ) * w / 3 ^ (M + s) ≤ k / 3 ^ s
    rw [div_le_div_iff₀ (by positivity) h3s, pow_add]
    have := mul_le_mul_of_nonneg_left hw' hk0
    nlinarith
  · rw [← mul_div_assoc, div_le_one h3s]
    exact_mod_cast hk

/-- Normalized form: `cos(2πk/3^s) ≤ 3^(-M) ‖∑_{w<3^M} e(k w / 3^(M+s))‖`. -/
theorem wPhase_arc_normalized (M s k : ℕ) (hk : 2 * k ≤ 3 ^ s) :
    Real.cos (2 * π * (k / 3 ^ s)) ≤
      ‖∑ w ∈ range (3 ^ M), ePhase (k * w / 3 ^ (M + s))‖ / 3 ^ M := by
  rw [le_div_iff₀ (by positivity)]
  linarith [wPhase_arc M s k hk]

/-! ## Orthogonality and the character identity -/

/-- Orthogonality: `∑_{k<q} e(k a / q) = q` if `q ∣ a`, and `0` otherwise. -/
theorem sum_ePhase (q : ℕ) (hq : 0 < q) (a : ℤ) :
    ∑ k ∈ range q, ePhase (k * a / q) = if (q : ℤ) ∣ a then (q : ℂ) else 0 := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have hterm : ∀ k : ℕ, ePhase (k * a / q) = ePhase (a / q) ^ k := by
    intro k
    rw [← ePhase_mul_nat]
    congr 1
    ring
  simp only [hterm]
  split_ifs with hdvd
  · obtain ⟨n, hn⟩ := hdvd
    have h1 : ((a : ℝ) / q) = (n : ℝ) := by
      rw [hn]
      push_cast
      field_simp
    rw [h1, ePhase_int]
    simp
  · have hne : ePhase ((a : ℝ) / q) ≠ 1 := by
      intro h1
      obtain ⟨n, hn⟩ := exists_int_of_ePhase_eq_one h1
      apply hdvd
      refine ⟨n, ?_⟩
      have h2 : (a : ℝ) = q * n := by
        rw [div_eq_iff hq'] at hn
        linarith
      exact_mod_cast h2
    rw [geom_sum_eq hne, ← ePhase_mul_nat]
    have h3 : ((q : ℝ) * (a / q)) = (a : ℝ) := by field_simp
    rw [h3, ePhase_int]
    simp

/-- Indicator by orthogonality: `1_{q ∣ a} = q⁻¹ ∑_{k<q} e(k a / q)`. -/
theorem indicator_eq (q : ℕ) (hq : 0 < q) (a : ℤ) :
    (if (q : ℤ) ∣ a then (1 : ℂ) else 0) =
      (q : ℂ)⁻¹ * ∑ k ∈ range q, ePhase (k * a / q) := by
  rw [sum_ePhase q hq a]
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  split_ifs
  · field_simp
  · simp

/-- **Character identity** for any finite family of cylinders `c` with depth `s c` and offset
`a c`. -/
theorem count_eq_char_sum {ι : Type*} (R : Finset ι) (s : ι → ℕ) (a : ι → ℤ) :
    (((R.filter (fun c => ((3 ^ s c : ℕ) : ℤ) ∣ a c)).card : ℕ) : ℂ) =
      ∑ c ∈ R, ((3 ^ s c : ℕ) : ℂ)⁻¹ *
        ∑ k ∈ range (3 ^ s c), ePhase (k * a c / (3 ^ s c : ℕ)) := by
  rw [card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro c _
  rw [← indicator_eq _ (by positivity) (a c)]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- **Main term plus error** (n-ca8b00aaaf section 2):
`#{c : 3^(s c) ∣ a c} = ∑_c 3^(-s c) + ∑_c 3^(-s c) ∑_{1 ≤ k < 3^(s c)} e(k a_c / 3^(s c))`. -/
theorem count_eq_main_add_remainder {ι : Type*} (R : Finset ι) (s : ι → ℕ) (a : ι → ℤ) :
    (((R.filter (fun c => ((3 ^ s c : ℕ) : ℤ) ∣ a c)).card : ℕ) : ℂ) =
      ∑ c ∈ R, ((3 ^ s c : ℕ) : ℂ)⁻¹ +
        ∑ c ∈ R, ((3 ^ s c : ℕ) : ℂ)⁻¹ *
          ∑ k ∈ Ico (1 : ℕ) (3 ^ s c), ePhase ((k : ℝ) * a c / (3 ^ s c : ℕ)) := by
  rw [count_eq_char_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [sum_range_eq_add_Ico _ (by positivity)]
  simp only [Nat.cast_zero, zero_mul, zero_div, ePhase_zero]
  ring

/-! ## The saturation model -/

/-- The weighted code count `3^M 3^(-B s0) ≤ 3^(A M)` holds as soon as `(1 - A) M ≤ B s0`. -/
theorem weighted_code_le {A B : ℝ} (M s0 : ℕ) (h : (1 - A) * M ≤ B * s0) :
    (3 : ℝ) ^ M * (3 : ℝ) ^ (-(B * s0)) ≤ (3 : ℝ) ^ (A * M) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h' : (1 - A) * (M : ℝ) = M - A * M := by ring
  linarith

/-- At the `p = .631` constants `A_p = .948522`, `B_p = .949956`, depth `s0 ≥ .523 M` meets
`(1 - A_p) M ≤ B_p s0`. -/
theorem exponent_check (M s0 : ℕ) (hs : 523 * M ≤ 1000 * s0) :
    (1 - 0.948522 : ℝ) * M ≤ 0.949956 * s0 := by
  have h : (523 : ℝ) * M ≤ 1000 * s0 := by exact_mod_cast hs
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  linarith

/-- **Saturation obstruction** (n-ca8b00aaaf section 4, n-7104f7748a item 3). Give every lift
`w < 3^M` one cylinder of depth `s0` (with `523 M ≤ 1000 s0`) and offset `0`. Then:
the number of cylinders containing `0` is `N0 = 3^M`; every character sum
`S_{s0,k} = ∑_w e(k · 0 / 3^s0)` equals `3^M`; the normalized measure is `3^(-s0)`; and the weighted
code count of (11) holds at `p = .631`. -/
theorem saturation_obstruction (M s0 : ℕ) (hs : 523 * M ≤ 1000 * s0) :
    ((range (3 ^ M)).filter (fun _ => ((3 ^ s0 : ℕ) : ℤ) ∣ (0 : ℤ))).card = 3 ^ M ∧
    (∀ k : ℕ, ∑ _w ∈ range (3 ^ M), ePhase (k * (0 : ℤ) / (3 ^ s0 : ℕ)) = (3 : ℂ) ^ M) ∧
    (∑ _w ∈ range (3 ^ M), ((3 : ℝ) ^ s0)⁻¹) / 3 ^ M = ((3 : ℝ) ^ s0)⁻¹ ∧
    (3 : ℝ) ^ M * (3 : ℝ) ^ (-(0.949956 * s0 : ℝ)) ≤ (3 : ℝ) ^ (0.948522 * M : ℝ) := by
  refine ⟨?_, ?_, ?_, weighted_code_le M s0 (exponent_check M s0 hs)⟩
  · rw [filter_true_of_mem (fun _ _ => dvd_zero _), card_range]
  · intro k
    simp
  · rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    field_simp

/-- In the saturation model the error term of `count_eq_main_add_remainder` is
`3^M - 3^(M - s0)` in total: all but a `3^(-s0)` fraction of `N0` sits in the character sums. -/
theorem saturation_remainder (M s0 : ℕ) :
    ∑ _w ∈ range (3 ^ M), ((3 ^ s0 : ℕ) : ℂ)⁻¹ *
        ∑ k ∈ Ico (1 : ℕ) (3 ^ s0), ePhase ((k : ℝ) * (0 : ℤ) / (3 ^ s0 : ℕ)) =
      (3 : ℂ) ^ M * (1 - ((3 : ℂ) ^ s0)⁻¹) := by
  simp only [Int.cast_zero, mul_zero, zero_div, ePhase_zero, sum_const, Nat.card_Ico, card_range,
    nsmul_eq_mul, mul_one]
  have h3 : (1 : ℕ) ≤ 3 ^ s0 := Nat.one_le_pow _ _ (by norm_num)
  rw [Nat.cast_sub h3]
  push_cast
  have h3' : ((3 : ℂ) ^ s0) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

#print axioms ePhase_int
#print axioms exists_int_of_ePhase_eq_one
#print axioms arc_re_lower
#print axioms arc_norm_lower
#print axioms wPhase_arc
#print axioms wPhase_arc_normalized
#print axioms sum_ePhase
#print axioms indicator_eq
#print axioms count_eq_char_sum
#print axioms count_eq_main_add_remainder
#print axioms weighted_code_le
#print axioms exponent_check
#print axioms saturation_obstruction
#print axioms saturation_remainder

end CollatzConjecture.WPhaseArcSaturation
