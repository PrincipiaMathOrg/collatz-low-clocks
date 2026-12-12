import Collatz.Ledger.MixedResiduesMore
import Mathlib

/-!
# Quantitative Quadratic-Kraft Forward-Contact Contraction for Case B

Formalization of the exact trajectory, inverse-tree bipartite `√b` contraction,
analytic uniform weight bound `∑ G_true < 7`, and uniform Case B density bound `< 10^-9`
from `verify_forward_contact_bound.py` and Principia part `think-ff5e1810af14` / `think-8d576be8fbf5`.

## Main results
1. `forward_X0`, `forward_X1`, `forward_X2`, `forward_X_run`: Exact forward orbit
   formulas for `X_i = T^i(9B - 1)` across the `3^N` Case B block `k = k₀ + 2^L j`.
2. `odd_threshold_36`: Profitability odd-step threshold `(81 * K - 1) / 8 ≤ (3 / 2)^36` (`K = 196609`).
3. `inv_I_ge_three`, `inv_I_le_three_quarters`, `inv_D_mod3_flip`: Exact inverse-tree invariants
   on `b = -x ≥ 2`, showing `b = 1` never re-enters and `b % 3` alternates `1 ↔ 2` under `D`.
4. `stepLayer_pot_le`, `stepLayer_hit_le`, `analytic_sum_G_lt_seven`, `iter_hit_sum_lt_seven`:
   Exact bipartite potential contraction with factor `ρ = 4 * √3 / 7` (`ρ^2 = 48 / 49 < 1`)
   and uniform cumulative hit-weight bound `< 7` across ALL truncation depths `J` and horizons `R`.
5. `caseB_grand_total_lt`: Uniform Case B density upper bound `< 1 / 10^9` over `ℚ`.
-/

namespace CollatzConjecture.ForwardContactContraction

open Function

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

/-! ## Section 1: Exact Forward Trajectory on the Case B Block -/

private theorem shortcutStep_even_eq {n : ℕ} (h : n % 2 = 0) :
    shortcutStep n = n / 2 := by
  unfold shortcutStep
  rw [ite_eq_left (Nat.even_iff.mpr h)]

private theorem shortcutStep_odd_eq {n : ℕ} (h : n % 2 = 1) :
    shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  rw [ite_eq_right (by rw [Nat.even_iff]; omega)]

theorem forward_X0 (k : ℕ) :
    9 * (10 + 144 * k) - 1 = 89 + 1296 * k := by omega

theorem forward_X1 (k : ℕ) :
    shortcutStep (9 * (10 + 144 * k) - 1) = 134 + 1944 * k := by
  rw [forward_X0, shortcutStep_odd_eq (by omega)]
  omega

theorem forward_X2 (k : ℕ) :
    shortcutStep^[2] (9 * (10 + 144 * k) - 1) = 67 + 972 * k := by
  rw [Function.iterate_succ_apply', Function.iterate_one, forward_X1,
    shortcutStep_even_eq (by omega)]
  omega

theorem forward_X2_mod3 (k : ℕ) :
    (shortcutStep^[2] (9 * (10 + 144 * k) - 1)) % 3 = 1 := by
  rw [forward_X2]; omega

theorem forward_X2_form {L k0 u0 j : ℕ} (hk0 : 17 + 243 * k0 = 2 ^ L * u0) :
    shortcutStep^[2] (9 * (10 + 144 * (k0 + 2 ^ L * j)) - 1) =
      2 ^ (L + 2) * (u0 + 243 * j) - 1 := by
  rw [forward_X2]
  have h1 : 17 + 243 * (k0 + 2 ^ L * j) = 2 ^ L * (u0 + 243 * j) := by
    calc 17 + 243 * (k0 + 2 ^ L * j)
        = (17 + 243 * k0) + 2 ^ L * (243 * j) := by ring
      _ = 2 ^ L * u0 + 2 ^ L * (243 * j) := by rw [hk0]
      _ = 2 ^ L * (u0 + 243 * j) := by ring
  have h2 : 2 ^ (L + 2) * (u0 + 243 * j) = 4 * (2 ^ L * (u0 + 243 * j)) := by
    rw [pow_add]; ring
  omega

theorem forward_X_step_pow {a b V : ℕ} (_hb : 1 ≤ b) (hV : 1 ≤ V) :
    shortcutStep (3 ^ a * 2 ^ (b + 1) * V - 1) = 3 ^ (a + 1) * 2 ^ b * V - 1 := by
  have hpow2 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
  have hpos3 : 0 < 3 ^ a := Nat.pow_pos (by decide)
  have hpos2b : 0 < 2 ^ b := Nat.pow_pos (by decide)
  have hge0 : 1 ≤ 3 ^ a * 2 ^ b * V := Nat.mul_pos (Nat.mul_pos hpos3 hpos2b) hV
  have hodd : (3 ^ a * 2 ^ (b + 1) * V - 1) % 2 = 1 := by
    rw [hpow2]
    have hmul : 3 ^ a * (2 * 2 ^ b) * V = 2 * (3 ^ a * 2 ^ b * V) := by ring
    omega
  rw [shortcutStep_odd_eq hodd]
  have hge1 : 1 ≤ 3 ^ a * 2 ^ (b + 1) * V :=
    Nat.mul_pos (Nat.mul_pos hpos3 (Nat.pow_pos (by decide))) hV
  have hpos3s : 0 < 3 ^ (a + 1) := Nat.pow_pos (by decide)
  have hge2 : 1 ≤ 3 ^ (a + 1) * 2 ^ b * V := Nat.mul_pos (Nat.mul_pos hpos3s hpos2b) hV
  have hmul : 3 * (3 ^ a * 2 ^ (b + 1) * V) = 2 * (3 ^ (a + 1) * 2 ^ b * V) := by
    rw [pow_succ' 3 a, hpow2]; ring
  have hnum : 3 * (3 ^ a * 2 ^ (b + 1) * V - 1) + 1 =
      2 * (3 ^ (a + 1) * 2 ^ b * V - 1) := by omega
  rw [hnum]
  omega

theorem forward_X_run {L k0 u0 j : ℕ} (hk0 : 17 + 243 * k0 = 2 ^ L * u0) (hu0 : 1 ≤ u0) :
    ∀ r, r ≤ L →
      shortcutStep^[r + 3] (9 * (10 + 144 * (k0 + 2 ^ L * j)) - 1) =
        3 ^ (r + 1) * 2 ^ (L + 1 - r) * (u0 + 243 * j) - 1 := by
  intro r
  induction r with
  | zero =>
    intro _
    rw [show 0 + 3 = 1 + 2 by decide, Function.iterate_add_apply, Function.iterate_one,
      forward_X2_form hk0]
    have heq : L + 2 = (L + 1) + 1 := by omega
    rw [heq]
    have hstep := forward_X_step_pow (a := 0) (b := L + 1) (V := u0 + 243 * j)
      (by omega) (by omega)
    simpa using hstep
  | succ r ih =>
    intro hr
    have ih' := ih (by omega)
    rw [show r + 1 + 3 = 1 + (r + 3) by omega, Function.iterate_add_apply,
      Function.iterate_one, ih']
    have heq : L + 1 - r = (L + 1 - (r + 1)) + 1 := by omega
    rw [heq]
    have hstep := forward_X_step_pow (a := r + 1) (b := L + 1 - (r + 1)) (V := u0 + 243 * j)
      (by omega) (by omega)
    simpa [Nat.add_assoc] using hstep

theorem forward_X_odd_and_div {L k0 u0 j r : ℕ}
    (hk0 : 17 + 243 * k0 = 2 ^ L * u0) (hu0 : 1 ≤ u0) (hr : r ≤ L) :
    let Xr := shortcutStep^[r + 3] (9 * (10 + 144 * (k0 + 2 ^ L * j)) - 1)
    Xr % 2 = 1 ∧ 3 ^ (r + 1) ∣ (Xr + 1) := by
  intro Xr
  have hrun := forward_X_run (j := j) hk0 hu0 r hr
  change Xr = 3 ^ (r + 1) * 2 ^ (L + 1 - r) * (u0 + 243 * j) - 1 at hrun
  have h1 : 1 ≤ L + 1 - r := by omega
  have h2 : 2 ∣ 2 ^ (L + 1 - r) := Nat.pow_dvd_pow 2 h1
  obtain ⟨t, ht⟩ := h2
  have hpos3 : 0 < 3 ^ (r + 1) := Nat.pow_pos (by decide)
  have hpos2 : 0 < 2 ^ (L + 1 - r) := Nat.pow_pos (by decide)
  have hV : 1 ≤ u0 + 243 * j := by omega
  have hge : 1 ≤ 3 ^ (r + 1) * 2 ^ (L + 1 - r) * (u0 + 243 * j) :=
    Nat.mul_pos (Nat.mul_pos hpos3 hpos2) hV
  refine ⟨?_, ?_⟩
  · rw [hrun, ht]
    have hmul : 3 ^ (r + 1) * (2 * t) * (u0 + 243 * j) =
        2 * (3 ^ (r + 1) * t * (u0 + 243 * j)) := by ring
    have hgt : 1 ≤ 3 ^ (r + 1) * t * (u0 + 243 * j) := by
      rw [ht] at hge
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · simp at hge
      · exact Nat.mul_pos (Nat.mul_pos hpos3 htpos) hV
    omega
  · rw [hrun, Nat.sub_add_cancel hge, mul_assoc]
    exact dvd_mul_right _ _

/-! ## Section 2: Odd-Step Profitability Threshold & Inverse-Tree Invariants -/

theorem odd_threshold_36 :
    ((81 * 196609 - 1 : ℚ) / 8) ≤ (3 / 2 : ℚ) ^ 36 := by
  norm_num

theorem inv_I_ge_three {b : ℕ} (hb : 2 ≤ b) (hmod : b % 3 = 1) :
    4 ≤ b ∧ 3 ≤ (2 * b + 1) / 3 ∧ 3 * ((2 * b + 1) / 3) = 2 * b + 1 := by
  refine ⟨by omega, by omega, by omega⟩

theorem inv_I_le_three_quarters {b : ℕ} (hb : 2 ≤ b) (hmod : b % 3 = 1) :
    4 * ((2 * b + 1) / 3) ≤ 3 * b := by
  omega

theorem inv_D_mod3_flip (b : ℕ) :
    (b % 3 = 1 → (2 * b) % 3 = 2) ∧
    (b % 3 = 2 → (2 * b) % 3 = 1) ∧
    (b % 3 = 0 → (2 * b) % 3 = 0) := by
  omega

/-! ## Section 3: Exact Bipartite `√b` Contraction & Analytic Sum `< 7` -/

noncomputable def cD : ℝ := Real.sqrt 2 / 4
noncomputable def cI : ℝ := Real.sqrt 3 / 2
noncomputable def rho : ℝ := cI / (1 - cD ^ 2)

theorem cD_pos : 0 < cD := by
  unfold cD; positivity

theorem cD_sq : cD ^ 2 = 1 / 8 := by
  unfold cD
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem cD_lt_one : cD < 1 := by
  have hsq : cD ^ 2 < 1 ^ 2 := by rw [cD_sq]; norm_num
  nlinarith [cD_pos]

theorem rho_eq : rho = 4 * Real.sqrt 3 / 7 := by
  unfold rho cI
  rw [cD_sq]
  ring

theorem rho_sq : rho ^ 2 = 48 / 49 := by
  rw [rho_eq, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem rho_pos : 0 < rho := by
  rw [rho_eq]; positivity

theorem rho_lt_one : rho < 1 := by
  have hsq : rho ^ 2 < 1 ^ 2 := by rw [rho_sq]; norm_num
  nlinarith [rho_pos]

theorem analytic_sum_G_lt :
    (1 : ℝ) / 15 + (4 / 7) * ((Real.sqrt 12 / 28) / (1 - rho)) < 174 / 25 := by
  have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hinv : 1 / (1 - rho) = 7 * (7 + 4 * Real.sqrt 3) := by
    rw [rho_eq, one_div]
    apply inv_eq_of_mul_eq_one_right
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (1 - 4 * Real.sqrt 3 / 7) * (7 * (7 + 4 * Real.sqrt 3))
        = 49 - 16 * Real.sqrt 3 ^ 2 := by ring
      _ = 49 - 16 * 3 := by rw [hs3]
      _ = 1 := by norm_num
  have hsimp : (4 / 7 : ℝ) * ((Real.sqrt 12 / 28) / (1 - rho)) =
      2 * Real.sqrt 3 + 24 / 7 := by
    rw [h12, div_eq_mul_inv (2 * Real.sqrt 3 / 28) (1 - rho), ← one_div, hinv]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (4 / 7 : ℝ) * ((2 * Real.sqrt 3 / 28) * (7 * (7 + 4 * Real.sqrt 3)))
        = 2 * Real.sqrt 3 + (8 / 7) * Real.sqrt 3 ^ 2 := by ring
      _ = 2 * Real.sqrt 3 + (8 / 7) * 3 := by rw [hs3]
      _ = 2 * Real.sqrt 3 + 24 / 7 := by ring
  have hsqrt3_lt : Real.sqrt 3 < 1.7321 := by
    have hpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hsq : Real.sqrt 3 ^ 2 < (1.7321 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  rw [hsimp]
  linarith

theorem analytic_sum_G_lt_seven :
    (1 : ℝ) / 15 + (4 / 7) * ((Real.sqrt 12 / 28) / (1 - rho)) < 7 := by
  linarith [analytic_sum_G_lt]

private theorem sum_range_two_mul (f : ℕ → ℝ) (J : ℕ) :
    ∑ m ∈ Finset.range (2 * J), f m = ∑ j ∈ Finset.range J, (f (2 * j) + f (2 * j + 1)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show 2 * (J + 1) = (2 * J + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private theorem geom_sum_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
  have hmul : (∑ k ∈ Finset.range N, r ^ k) * (1 - r) = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ']
      ring
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  have hle1 : (∑ k ∈ Finset.range N, r ^ k) * (1 - r) ≤ 1 := by linarith
  exact (le_div_iff₀ hpos).mpr hle1

private theorem sum_filterMap_range_le {α : Type*} (f : ℕ → Option α) (g : α → ℝ)
    (ub : ℕ → ℝ) (hle : ∀ m x, f m = some x → g x ≤ ub m) (hub : ∀ m, 0 ≤ ub m) (J : ℕ) :
    (((List.range J).filterMap f).map g).sum ≤ ∑ m ∈ Finset.range J, ub m := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [List.range_succ, List.filterMap_append, List.map_append, List.sum_append,
      Finset.sum_range_succ]
    refine add_le_add ih ?_
    simp only [List.filterMap_cons, List.filterMap_nil]
    cases hfm : f J with
    | none => simp [hub J]
    | some x =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact hle J x hfm

private theorem sum_filterMap_range_id_le (f : ℕ → Option ℝ) (ub : ℕ → ℝ)
    (hle : ∀ m x, f m = some x → x ≤ ub m) (hub : ∀ m, 0 ≤ ub m) (J : ℕ) :
    ((List.range J).filterMap f).sum ≤ ∑ m ∈ Finset.range J, ub m := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [List.range_succ, List.filterMap_append, List.sum_append, Finset.sum_range_succ]
    refine add_le_add ih ?_
    simp only [List.filterMap_cons, List.filterMap_nil]
    cases hfm : f J with
    | none => simp [hub J]
    | some x =>
      simp only [List.sum_cons, List.sum_nil, add_zero]
      exact hle J x hfm

/-- State representation for finite inverse-tree layers: pairs `(b, weight)`. -/
abbrev StateLayer := List (ℕ × ℝ)

def LayerValid (L : StateLayer) : Prop :=
  ∀ p ∈ L, 2 ≤ p.1 ∧ 0 ≤ p.2

noncomputable def layerPot (L : StateLayer) : ℝ :=
  (L.map (fun p => p.2 * Real.sqrt (p.1 : ℝ))).sum

theorem layerPot_nonneg {L : StateLayer} (hL : LayerValid L) : 0 ≤ layerPot L := by
  unfold layerPot
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  exact mul_nonneg (hL p hp).2 (Real.sqrt_nonneg _)

noncomputable def hitStatesFrom (J b : ℕ) (w : ℝ) : StateLayer :=
  (List.range J).filterMap fun m =>
    let b' := b * 2 ^ m
    if b' % 3 = 1 then some ((2 * b' + 1) / 3, w / 4 ^ m) else none

noncomputable def hitWeightsFrom (J b : ℕ) (w : ℝ) : List ℝ :=
  (List.range J).filterMap fun m =>
    let b' := b * 2 ^ m
    if b' % 3 = 1 then some (w / 4 ^ m) else none

noncomputable def stepLayer (J : ℕ) (L : StateLayer) : StateLayer :=
  L.flatMap fun p => hitStatesFrom J p.1 p.2

noncomputable def stepHitWeight (J : ℕ) (L : StateLayer) : ℝ :=
  (L.flatMap fun p => hitWeightsFrom J p.1 p.2).sum

theorem hitStatesFrom_valid (J b : ℕ) (w : ℝ) (hb : 2 ≤ b) (hw : 0 ≤ w) :
    LayerValid (hitStatesFrom J b w) := by
  intro q hq
  unfold hitStatesFrom at hq
  rw [List.mem_filterMap] at hq
  obtain ⟨m, _, hm⟩ := hq
  dsimp only at hm
  split_ifs at hm with hmod
  injection hm with hq_eq
  subst hq_eq
  have hb' : 2 ≤ b * 2 ^ m := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    nlinarith
  have h3 := (inv_I_ge_three hb' hmod).2.1
  refine ⟨by omega, div_nonneg hw (by positivity)⟩

theorem stepLayer_valid (J : ℕ) {L : StateLayer} (hL : LayerValid L) :
    LayerValid (stepLayer J L) := by
  intro q hq
  unfold stepLayer at hq
  rw [List.mem_flatMap] at hq
  obtain ⟨p, hpL, hqp⟩ := hq
  exact hitStatesFrom_valid J p.1 p.2 (hL p hpL).1 (hL p hpL).2 q hqp

private theorem hit_sqrt_step_exact {b m : ℕ} {w : ℝ} (hb : 2 ≤ b) (hw : 0 ≤ w)
    (hmod : (b * 2 ^ m) % 3 = 1) :
    (w / (4 : ℝ) ^ m) * Real.sqrt (((2 * (b * 2 ^ m) + 1) / 3 : ℕ) : ℝ) ≤
      cI * (w * Real.sqrt (b : ℝ)) * (Real.sqrt ((2 : ℝ) ^ m) / (4 : ℝ) ^ m) := by
  have hb' : 2 ≤ b * 2 ^ m := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    nlinarith
  have hle : 4 * ((2 * (b * 2 ^ m) + 1) / 3) ≤ 3 * (b * 2 ^ m) :=
    inv_I_le_three_quarters hb' hmod
  have hleR : 4 * (((2 * (b * 2 ^ m) + 1) / 3 : ℕ) : ℝ) ≤ 3 * ((b * 2 ^ m : ℕ) : ℝ) := by
    exact_mod_cast hle
  have hdivR : (((2 * (b * 2 ^ m) + 1) / 3 : ℕ) : ℝ) ≤
      (3 / 4 : ℝ) * ((b : ℝ) * (2 : ℝ) ^ m) := by
    push_cast at hleR
    linarith
  have hsqrt : Real.sqrt (((2 * (b * 2 ^ m) + 1) / 3 : ℕ) : ℝ) ≤
      cI * (Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ m)) := by
    calc Real.sqrt (((2 * (b * 2 ^ m) + 1) / 3 : ℕ) : ℝ)
        ≤ Real.sqrt ((3 / 4 : ℝ) * ((b : ℝ) * (2 : ℝ) ^ m)) := Real.sqrt_le_sqrt hdivR
      _ = Real.sqrt (3 / 4 : ℝ) * (Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ m)) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (Nat.cast_nonneg b)]
      _ = cI * (Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ m)) := by
          have h34 : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
            rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
          rw [h34]; rfl
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  calc (w / (4 : ℝ) ^ m) * Real.sqrt (((2 * (b * 2 ^ m) + 1) / 3 : ℕ) : ℝ)
      ≤ (w / (4 : ℝ) ^ m) * (cI * (Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ m))) :=
        mul_le_mul_of_nonneg_left hsqrt (div_nonneg hw (le_of_lt h4pos))
    _ = cI * (w * Real.sqrt (b : ℝ)) * (Real.sqrt ((2 : ℝ) ^ m) / (4 : ℝ) ^ m) := by ring

private theorem hit_wt_step_exact {b m : ℕ} {w : ℝ} (hb : 2 ≤ b) (hw : 0 ≤ w)
    (hmod : (b * 2 ^ m) % 3 = 1) :
    w / (4 : ℝ) ^ m ≤
      (1 / 2 : ℝ) * (w * Real.sqrt (b : ℝ)) * (Real.sqrt ((2 : ℝ) ^ m) / (4 : ℝ) ^ m) := by
  have hb' : 4 ≤ b * 2 ^ m := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have h2 : 2 ≤ b * 2 ^ m := by nlinarith
    exact (inv_I_ge_three h2 hmod).1
  have h4R : (4 : ℝ) ≤ (b : ℝ) * (2 : ℝ) ^ m := by exact_mod_cast hb'
  have hsqrt4 : (2 : ℝ) ≤ Real.sqrt ((b : ℝ) * (2 : ℝ) ^ m) := by
    calc (2 : ℝ) = Real.sqrt (2 * 2) := (Real.sqrt_mul_self (by norm_num)).symm
      _ ≤ Real.sqrt ((b : ℝ) * (2 : ℝ) ^ m) := Real.sqrt_le_sqrt (by linarith)
  have hsqrt_mul : Real.sqrt ((b : ℝ) * (2 : ℝ) ^ m) = Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ m) :=
    Real.sqrt_mul (Nat.cast_nonneg b) _
  have h1 : (1 : ℝ) ≤ (1 / 2 : ℝ) * (Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ m)) := by
    linarith [hsqrt4, hsqrt_mul]
  calc w / (4 : ℝ) ^ m
      = (w / (4 : ℝ) ^ m) * 1 := by ring
    _ ≤ (w / (4 : ℝ) ^ m) * ((1 / 2 : ℝ) * (Real.sqrt (b : ℝ) * Real.sqrt ((2 : ℝ) ^ m))) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg hw (by positivity))
    _ = (1 / 2 : ℝ) * (w * Real.sqrt (b : ℝ)) * (Real.sqrt ((2 : ℝ) ^ m) / (4 : ℝ) ^ m) := by ring

private theorem sqrt_two_pow_even_div (j : ℕ) :
    Real.sqrt ((2 : ℝ) ^ (2 * j)) / (4 : ℝ) ^ (2 * j) = (1 / 8 : ℝ) ^ j := by
  rw [show (2 : ℝ) ^ (2 * j) = ((2 : ℝ) ^ j) ^ 2 by rw [← pow_mul, mul_comm],
    Real.sqrt_sq (by positivity),
    show (4 : ℝ) ^ (2 * j) = (16 : ℝ) ^ j by rw [pow_mul]; norm_num,
    ← div_pow]
  norm_num

private theorem sqrt_two_pow_odd_div (j : ℕ) :
    Real.sqrt ((2 : ℝ) ^ (2 * j + 1)) / (4 : ℝ) ^ (2 * j + 1) = cD * (1 / 8 : ℝ) ^ j := by
  rw [pow_succ', Real.sqrt_mul (by norm_num),
    show (2 : ℝ) ^ (2 * j) = ((2 : ℝ) ^ j) ^ 2 by rw [← pow_mul, mul_comm],
    Real.sqrt_sq (by positivity),
    pow_succ', show (4 : ℝ) ^ (2 * j) = (16 : ℝ) ^ j by rw [pow_mul]; norm_num]
  unfold cD
  calc (Real.sqrt 2 * (2 : ℝ) ^ j) / (4 * (16 : ℝ) ^ j)
      = (Real.sqrt 2 / 4) * ((2 : ℝ) / 16) ^ j := by rw [div_pow]; ring
    _ = (Real.sqrt 2 / 4) * (1 / 8 : ℝ) ^ j := by norm_num

private theorem two_pow_mod3_parity (b m : ℕ) :
    ((b * 2 ^ m) % 3 = 1) ↔
      ((b % 3 = 1 ∧ Even m) ∨ (b % 3 = 2 ∧ Odd m)) := by
  have hpow : ∀ k : ℕ, (2 ^ (2 * k)) % 3 = 1 ∧ (2 ^ (2 * k + 1)) % 3 = 2 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      constructor
      · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, Nat.mul_mod, ih.2]
      · rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, pow_succ]
        have hev : (2 ^ (2 * k + 2)) % 3 = 1 := by
          rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ, Nat.mul_mod, ih.2]
        rw [Nat.mul_mod, hev]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by ring, Nat.mul_mod, (hpow k).1]
    constructor
    · intro h
      left
      refine ⟨by omega, ⟨k, by ring⟩⟩
    · rintro (⟨h1, _⟩ | ⟨_, hodd⟩)
      · omega
      · exfalso; exact Nat.not_even_iff_odd.mpr hodd ⟨k, by ring⟩
  · rw [Nat.mul_mod, (hpow k).2]
    constructor
    · intro h
      right
      refine ⟨by omega, ⟨k, rfl⟩⟩
    · rintro (⟨_, hev⟩ | ⟨h2, _⟩)
      · exfalso; exact Nat.not_even_iff_odd.mpr ⟨k, rfl⟩ hev
      · omega

private theorem mod_three_one_sum_le (J b : ℕ) :
    ∑ m ∈ Finset.range J, (if (b * 2 ^ m) % 3 = 1 then Real.sqrt ((2 : ℝ) ^ m) / (4 : ℝ) ^ m else 0) ≤
      if b % 3 = 1 then 8 / 7
      else if b % 3 = 2 then cD * (8 / 7)
      else 0 := by
  let f : ℕ → ℝ := fun m =>
    if (b * 2 ^ m) % 3 = 1 then Real.sqrt ((2 : ℝ) ^ m) / (4 : ℝ) ^ m else 0
  have hterm_nonneg : ∀ m, 0 ≤ f m := by
    intro m; dsimp [f]; split_ifs <;> positivity
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (show J ≤ 2 * J by omega)) (fun m _ _ => hterm_nonneg m)
  refine hsub.trans ?_
  change ∑ m ∈ Finset.range (2 * J), f m ≤ _
  rw [sum_range_two_mul f J]
  have hgeom8 : ∑ j ∈ Finset.range J, (1 / 8 : ℝ) ^ j ≤ 8 / 7 := by
    have h := geom_sum_le (1 / 8 : ℝ) (by norm_num) (by norm_num) J
    linarith
  rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with h0 | h1 | h2
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hzero : ∀ j ∈ Finset.range J, f (2 * j) + f (2 * j + 1) = 0 := by
      intro j _
      have ha : ¬ ((b * 2 ^ (2 * j)) % 3 = 1) := by
        rw [two_pow_mod3_parity]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
      have hb : ¬ ((b * 2 ^ (2 * j + 1)) % 3 = 1) := by
        rw [two_pow_mod3_parity]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
      simp [f, ha, hb]
    rw [Finset.sum_eq_zero hzero]
  · rw [ite_eq_left h1]
    have hstep : ∀ j ∈ Finset.range J, f (2 * j) + f (2 * j + 1) = (1 / 8 : ℝ) ^ j := by
      intro j _
      have ha : (b * 2 ^ (2 * j)) % 3 = 1 :=
        (two_pow_mod3_parity b (2 * j)).mpr (Or.inl ⟨h1, ⟨j, by ring⟩⟩)
      have hb : ¬ ((b * 2 ^ (2 * j + 1)) % 3 = 1) := by
        rw [two_pow_mod3_parity]
        rintro (⟨_, hodd⟩ | ⟨h2', _⟩)
        · exact Nat.not_even_iff_odd.mpr ⟨j, rfl⟩ hodd
        · omega
      simp only [f, ite_eq_left ha, ite_eq_right hb, add_zero]
      exact sqrt_two_pow_even_div j
    rw [Finset.sum_congr rfl hstep]
    exact hgeom8
  · rw [ite_eq_right (by omega), ite_eq_left h2]
    have hstep : ∀ j ∈ Finset.range J, f (2 * j) + f (2 * j + 1) = cD * (1 / 8 : ℝ) ^ j := by
      intro j _
      have ha : ¬ ((b * 2 ^ (2 * j)) % 3 = 1) := by
        rw [two_pow_mod3_parity]
        rintro (⟨h1', _⟩ | ⟨_, hodd⟩)
        · omega
        · exact Nat.not_even_iff_odd.mpr hodd ⟨j, by ring⟩
      have hb : (b * 2 ^ (2 * j + 1)) % 3 = 1 :=
        (two_pow_mod3_parity b (2 * j + 1)).mpr (Or.inr ⟨h2, ⟨j, rfl⟩⟩)
      simp only [f, ite_eq_right ha, ite_eq_left hb, zero_add]
      exact sqrt_two_pow_odd_div j
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hgeom8 (le_of_lt cD_pos)

private theorem geom_term_ub (J b : ℕ) (w : ℝ) (hb : 2 ≤ b) (hw : 0 ≤ w) :
    layerPot (hitStatesFrom J b w) ≤
      (if b % 3 = 1 then rho
       else if b % 3 = 2 then cD * rho
       else 0) * (w * Real.sqrt (b : ℝ)) := by
  unfold layerPot hitStatesFrom
  let f : ℕ → Option (ℕ × ℝ) := fun m =>
    if (b * 2 ^ m) % 3 = 1 then some ((2 * (b * 2 ^ m) + 1) / 3, w / 4 ^ m) else none
  let g : (ℕ × ℝ) → ℝ := fun p => p.2 * Real.sqrt (p.1 : ℝ)
  let ub : ℕ → ℝ := fun m =>
    cI * (w * Real.sqrt (b : ℝ)) *
      (if (b * 2 ^ m) % 3 = 1 then Real.sqrt ((2 : ℝ) ^ m) / (4 : ℝ) ^ m else 0)
  have hmain := sum_filterMap_range_le f g ub
    (fun m x hx => by
      dsimp [f] at hx
      split_ifs at hx with hmod
      injection hx with hx_eq
      subst hx_eq
      dsimp [g, ub]
      rw [ite_eq_left hmod]
      exact hit_sqrt_step_exact hb hw hmod)
    (fun m => by
      dsimp [ub]; unfold cI
      split_ifs <;> positivity)
    J
  refine hmain.trans ?_
  have hsum : ∑ m ∈ Finset.range J, ub m =
      cI * (w * Real.sqrt (b : ℝ)) *
        ∑ m ∈ Finset.range J,
          (if (b * 2 ^ m) % 3 = 1 then Real.sqrt ((2 : ℝ) ^ m) / (4 : ℝ) ^ m else 0) := by
    simp only [ub, ← Finset.mul_sum]
  rw [hsum]
  have hcIpos : 0 ≤ cI * (w * Real.sqrt (b : ℝ)) := by
    unfold cI; positivity
  have hmul := mul_le_mul_of_nonneg_left (mod_three_one_sum_le J b) hcIpos
  have hrho : cI * (8 / 7 : ℝ) = rho := by
    unfold rho; rw [cD_sq]; ring
  refine hmul.trans (le_of_eq ?_)
  rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with h0 | h1 | h2
  · simp [h0]
  · simp only [h1, ↓reduceIte]
    calc cI * (w * Real.sqrt (b : ℝ)) * (8 / 7)
        = (cI * (8 / 7)) * (w * Real.sqrt (b : ℝ)) := by ring
      _ = rho * (w * Real.sqrt (b : ℝ)) := by rw [hrho]
  · simp [h2]
    calc cI * (w * Real.sqrt (b : ℝ)) * (cD * (8 / 7))
        = cD * (cI * (8 / 7)) * (w * Real.sqrt (b : ℝ)) := by ring
      _ = cD * rho * (w * Real.sqrt (b : ℝ)) := by rw [hrho]

private theorem hit_wt_single_ub (J b : ℕ) (w : ℝ) (hb : 2 ≤ b) (hw : 0 ≤ w) :
    (hitWeightsFrom J b w).sum ≤
      (if b % 3 = 1 then (4 / 7 : ℝ)
       else if b % 3 = 2 then (4 / 7 : ℝ) * cD
       else 0) * (w * Real.sqrt (b : ℝ)) := by
  unfold hitWeightsFrom
  let f : ℕ → Option ℝ := fun m =>
    if (b * 2 ^ m) % 3 = 1 then some (w / 4 ^ m) else none
  let ub : ℕ → ℝ := fun m =>
    (1 / 2 : ℝ) * (w * Real.sqrt (b : ℝ)) *
      (if (b * 2 ^ m) % 3 = 1 then Real.sqrt ((2 : ℝ) ^ m) / (4 : ℝ) ^ m else 0)
  have hmain := sum_filterMap_range_id_le f ub
    (fun m x hx => by
      dsimp [f] at hx
      split_ifs at hx with hmod
      injection hx with hx_eq
      subst hx_eq
      dsimp [ub]
      rw [ite_eq_left hmod]
      exact hit_wt_step_exact hb hw hmod)
    (fun m => by dsimp [ub]; split_ifs <;> positivity)
    J
  refine hmain.trans ?_
  have hsum : ∑ m ∈ Finset.range J, ub m =
      (1 / 2 : ℝ) * (w * Real.sqrt (b : ℝ)) *
        ∑ m ∈ Finset.range J,
          (if (b * 2 ^ m) % 3 = 1 then Real.sqrt ((2 : ℝ) ^ m) / (4 : ℝ) ^ m else 0) := by
    simp only [ub, ← Finset.mul_sum]
  rw [hsum]
  have hcoef : 0 ≤ (1 / 2 : ℝ) * (w * Real.sqrt (b : ℝ)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left (mod_three_one_sum_le J b) hcoef
  refine hmul.trans (le_of_eq ?_)
  rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with h0 | h1 | h2
  · simp [h0]
  · simp only [h1, ↓reduceIte]; ring
  · simp [h2]; ring

theorem stepLayer_pot_le (J : ℕ) {L : StateLayer} (hL : LayerValid L) :
    layerPot (stepLayer J L) ≤ rho * layerPot L := by
  induction L with
  | nil => simp [stepLayer, layerPot]
  | cons p ps ih =>
    have hp : 2 ≤ p.1 ∧ 0 ≤ p.2 := hL p List.mem_cons_self
    have hps : LayerValid ps := fun q hq => hL q (List.mem_cons_of_mem p hq)
    have hflat : stepLayer J (p :: ps) = hitStatesFrom J p.1 p.2 ++ stepLayer J ps := by
      simp [stepLayer]
    have hpot_cons : layerPot (p :: ps) = p.2 * Real.sqrt (p.1 : ℝ) + layerPot ps := by
      simp [layerPot]
    have hpot_app : layerPot (hitStatesFrom J p.1 p.2 ++ stepLayer J ps) =
        layerPot (hitStatesFrom J p.1 p.2) + layerPot (stepLayer J ps) := by
      simp [layerPot]
    rw [hflat, hpot_app, hpot_cons, mul_add]
    refine add_le_add ?_ (ih hps)
    have h1 := geom_term_ub J p.1 p.2 hp.1 hp.2
    have hcoef_le : (if p.1 % 3 = 1 then rho else if p.1 % 3 = 2 then cD * rho else 0) ≤ rho := by
      split_ifs
      · exact le_rfl
      · exact mul_le_of_le_one_left (le_of_lt rho_pos) (le_of_lt cD_lt_one)
      · exact le_of_lt rho_pos
    exact h1.trans (mul_le_mul_of_nonneg_right hcoef_le (mul_nonneg hp.2 (Real.sqrt_nonneg _)))

theorem stepLayer_hit_le (J : ℕ) {L : StateLayer} (hL : LayerValid L) :
    stepHitWeight J L ≤ (4 / 7 : ℝ) * layerPot L := by
  induction L with
  | nil => simp [stepHitWeight, layerPot]
  | cons p ps ih =>
    have hp : 2 ≤ p.1 ∧ 0 ≤ p.2 := hL p List.mem_cons_self
    have hps : LayerValid ps := fun q hq => hL q (List.mem_cons_of_mem p hq)
    have hflat : stepHitWeight J (p :: ps) =
        (hitWeightsFrom J p.1 p.2).sum + stepHitWeight J ps := by
      simp [stepHitWeight]
    have hpot_cons : layerPot (p :: ps) = p.2 * Real.sqrt (p.1 : ℝ) + layerPot ps := by
      simp [layerPot]
    rw [hflat, hpot_cons, mul_add]
    refine add_le_add ?_ (ih hps)
    have h1 := hit_wt_single_ub J p.1 p.2 hp.1 hp.2
    have hcoef_le : (if p.1 % 3 = 1 then (4 / 7 : ℝ)
        else if p.1 % 3 = 2 then (4 / 7 : ℝ) * cD else 0) ≤ 4 / 7 := by
      split_ifs
      · exact le_rfl
      · exact mul_le_of_le_one_right (by norm_num) (le_of_lt cD_lt_one)
      · norm_num
    exact h1.trans (mul_le_mul_of_nonneg_right hcoef_le (mul_nonneg hp.2 (Real.sqrt_nonneg _)))

/-- Exact initial step `D(-1) = -2`, i.e., `b = 2, w = 1/4`. -/
noncomputable def initialLayer : StateLayer := [(2, 1 / 4)]

theorem initialLayer_valid : LayerValid initialLayer := by
  intro p hp
  simp only [initialLayer, List.mem_singleton] at hp
  subst hp
  norm_num

theorem initial_hit_le_one_fifteenth (J : ℕ) :
    stepHitWeight J initialLayer ≤ 1 / 15 := by
  have heq : stepHitWeight J initialLayer = (hitWeightsFrom J 2 (1 / 4)).sum := by
    simp [stepHitWeight, initialLayer]
  rw [heq]
  unfold hitWeightsFrom
  let f : ℕ → Option ℝ := fun m =>
    if (2 * 2 ^ m) % 3 = 1 then some ((1 / 4 : ℝ) / 4 ^ m) else none
  let ub : ℕ → ℝ := fun m =>
    if (2 * 2 ^ m) % 3 = 1 then (1 / 4 : ℝ) / 4 ^ m else 0
  have hmain := sum_filterMap_range_id_le f ub
    (fun m x hx => by
      dsimp [f] at hx
      split_ifs at hx with hmod
      injection hx with hx_eq
      subst hx_eq
      dsimp [ub]
      rw [ite_eq_left hmod])
    (fun m => by dsimp [ub]; split_ifs <;> positivity)
    J
  refine hmain.trans ?_
  have hnonneg : ∀ m, 0 ≤ ub m := fun m => by dsimp [ub]; split_ifs <;> positivity
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (show J ≤ 2 * J by omega)) (fun m _ _ => hnonneg m)
  refine hsub.trans ?_
  rw [sum_range_two_mul ub J]
  have hstep : ∀ j ∈ Finset.range J, ub (2 * j) + ub (2 * j + 1) = (1 / 16 : ℝ) * (1 / 16) ^ j := by
    intro j _
    have ha : ¬ ((2 * 2 ^ (2 * j)) % 3 = 1) := by
      rw [two_pow_mod3_parity]
      rintro (⟨h1, _⟩ | ⟨_, hodd⟩)
      · omega
      · exact Nat.not_even_iff_odd.mpr hodd ⟨j, by ring⟩
    have hb : (2 * 2 ^ (2 * j + 1)) % 3 = 1 :=
      (two_pow_mod3_parity 2 (2 * j + 1)).mpr (Or.inr ⟨by decide, ⟨j, rfl⟩⟩)
    simp only [ub, ite_eq_right ha, ite_eq_left hb, zero_add]
    rw [pow_succ', pow_mul, show ((4 : ℝ) ^ 2) = 16 by norm_num, one_div_pow]
    field_simp
    ring
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
  have hgeom16 := geom_sum_le (1 / 16 : ℝ) (by norm_num) (by norm_num) J
  have h1615 : ∑ j ∈ Finset.range J, (1 / 16 : ℝ) ^ j ≤ 16 / 15 := by linarith
  linarith

theorem initial_next_pot_le (J : ℕ) :
    layerPot (stepLayer J initialLayer) ≤ Real.sqrt 12 / 28 := by
  have heq : stepLayer J initialLayer = hitStatesFrom J 2 (1 / 4) := by
    simp [stepLayer, initialLayer]
  rw [heq]
  have h1 := geom_term_ub J 2 (1 / 4) (by decide) (by norm_num)
  simp only [show (2 : ℕ) % 3 ≠ 1 by decide, ↓reduceIte] at h1
  have hval : cD * rho * ((1 / 4 : ℝ) * Real.sqrt ((2 : ℕ) : ℝ)) = Real.sqrt 12 / 28 := by
    rw [rho_eq]
    unfold cD
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h6 : Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
      calc Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 2
          = Real.sqrt 2 ^ 2 * Real.sqrt 3 := by ring
        _ = 2 * Real.sqrt 3 := by rw [hs2]
    have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
      rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [Nat.cast_ofNat, h12]
    calc (Real.sqrt 2 / 4) * (4 * Real.sqrt 3 / 7) * ((1 / 4) * Real.sqrt 2)
        = (Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 2) / 28 := by ring
      _ = 2 * Real.sqrt 3 / 28 := by rw [h6]
  exact h1.trans (le_of_eq hval)

noncomputable def layerAt (J : ℕ) : ℕ → StateLayer
  | 0 => initialLayer
  | r + 1 => stepLayer J (layerAt J r)

theorem layerAt_valid (J r : ℕ) : LayerValid (layerAt J r) := by
  induction r with
  | zero => exact initialLayer_valid
  | succ r ih => exact stepLayer_valid J ih

theorem layerAt_succ_pot (J r : ℕ) :
    layerPot (layerAt J (r + 1)) ≤ rho ^ r * (Real.sqrt 12 / 28) := by
  induction r with
  | zero =>
    simpa [layerAt] using initial_next_pot_le J
  | succ r ih =>
    have hstep := stepLayer_pot_le J (layerAt_valid J (r + 1))
    change layerPot (layerAt J (r + 2)) ≤ rho * layerPot (layerAt J (r + 1)) at hstep
    refine hstep.trans ?_
    calc rho * layerPot (layerAt J (r + 1))
        ≤ rho * (rho ^ r * (Real.sqrt 12 / 28)) :=
          mul_le_mul_of_nonneg_left ih (le_of_lt rho_pos)
      _ = rho ^ (r + 1) * (Real.sqrt 12 / 28) := by rw [pow_succ']; ring

theorem iter_hit_sum_lt (J R : ℕ) :
    (∑ r ∈ Finset.range R, stepHitWeight J (layerAt J r)) < 174 / 25 := by
  have hbound : ∑ r ∈ Finset.range R, stepHitWeight J (layerAt J r) ≤
      1 / 15 + (4 / 7) * ((Real.sqrt 12 / 28) / (1 - rho)) := by
    cases R with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have hpos : 0 < (4 / 7 : ℝ) * ((Real.sqrt 12 / 28) / (1 - rho)) := by
        have : 0 < 1 - rho := sub_pos.mpr rho_lt_one
        positivity
      linarith
    | succ R =>
      have h0 : stepHitWeight J (layerAt J 0) ≤ 1 / 15 := initial_hit_le_one_fifteenth J
      have htail : ∀ r ∈ Finset.range R,
          stepHitWeight J (layerAt J (r + 1)) ≤
            (4 / 7 : ℝ) * (rho ^ r * (Real.sqrt 12 / 28)) := by
        intro r _
        exact (stepLayer_hit_le J (layerAt_valid J (r + 1))).trans
          (mul_le_mul_of_nonneg_left (layerAt_succ_pot J r) (by norm_num))
      have hgeom := geom_sum_le rho (le_of_lt rho_pos) rho_lt_one R
      have hcoef_pos : 0 ≤ (4 / 7 : ℝ) * (Real.sqrt 12 / 28) := by positivity
      calc ∑ r ∈ Finset.range (R + 1), stepHitWeight J (layerAt J r)
          = stepHitWeight J (layerAt J 0) +
              ∑ r ∈ Finset.range R, stepHitWeight J (layerAt J (r + 1)) := by
              rw [Finset.sum_range_succ', add_comm]
        _ ≤ 1 / 15 + ∑ r ∈ Finset.range R, (4 / 7 : ℝ) * (rho ^ r * (Real.sqrt 12 / 28)) :=
            add_le_add h0 (Finset.sum_le_sum htail)
        _ = 1 / 15 + (4 / 7 : ℝ) * (Real.sqrt 12 / 28) * ∑ r ∈ Finset.range R, rho ^ r := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            ring
        _ ≤ 1 / 15 + (4 / 7 : ℝ) * (Real.sqrt 12 / 28) * (1 / (1 - rho)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hgeom hcoef_pos)
        _ = 1 / 15 + (4 / 7 : ℝ) * ((Real.sqrt 12 / 28) / (1 - rho)) := by ring
  exact hbound.trans_lt analytic_sum_G_lt

theorem iter_hit_sum_lt_seven (J R : ℕ) :
    (∑ r ∈ Finset.range R, stepHitWeight J (layerAt J r)) < 7 :=
  (iter_hit_sum_lt J R).trans (by norm_num)

/-! ## Section 4: Uniform Case B Grand Total Bound (`< 10^-9`) -/

theorem caseB_grand_total_lt :
    (81 : ℚ) / (9 * 196609 - 1) ^ 2 +
      (243 : ℚ) / 4 * (2 / (27 * 196609 - 1)) ^ 2 +
      (174 / 25 : ℚ) * (64 * 3 ^ 7 / (4 * (81 * 196609 - 1) ^ 2)) < 1 / 10 ^ 9 := by
  norm_num

#print axioms forward_X_run
#print axioms forward_X_odd_and_div
#print axioms odd_threshold_36
#print axioms stepLayer_pot_le
#print axioms stepLayer_hit_le
#print axioms analytic_sum_G_lt_seven
#print axioms iter_hit_sum_lt_seven
#print axioms caseB_grand_total_lt

end CollatzConjecture.ForwardContactContraction
