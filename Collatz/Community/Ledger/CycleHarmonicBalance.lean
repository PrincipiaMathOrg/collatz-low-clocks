import Mathlib

/-!
# What a harmonic trace can say about a cycle: the balance identity, and the sign that separates
# `3x+1` from its mirror

Let `S : ℕ → ℕ`, weights `f : ℕ → ℝ` and a function `ρ : ℕ → ℝ`. Put
`defect x = ρ (S x) - f x * ρ x`. For `IntegerTritTrace.rootValue` with the shortcut weight
`factor x = 3x/(3x+1)` (odd `x`), `1` (even `x`), `root_harmonic` says that `ρ y` is the sum of
`factor x * ρ x` over all predecessors `x` of `y`, so every defect is a sum of off-orbit
contributions and is `≥ 0`.

* `balance`: along any orbit, `ρ (S^[t] y) = (∏_{i<t} f (S^[i] y)) * ρ y + inflow t`, where
  `inflow` is the defect-weighted inflow (defined by recursion), which is `≥ 0` when defects and
  weights are `≥ 0` (`inflow_nonneg`).
* `shortcut_prod`, `mirror_prod`: for the shortcut map `T(2x)=x, T(2x+1)=3x+2` with weight
  `3x/(3x+1)`, and for the mirror `M(2x)=x, M(2x+1)=3x+1` with weight `3x/(3x-1)`,
  `(∏_{i<t} f) * S^[t] y = 3^J / 2^t * y` with `J` the number of odd steps.
* `shortcut_cycle`: on a cycle of `T` the weight product is `3^J/2^K < 1` and
  `ρ y * (1 - 3^J/2^K) = inflow K`: the identity is solvable with `ρ y > 0` for every cycle,
  so a harmonic trace alone cannot exclude a cycle of `3x+1`; its whole cycle content is
  `3^J < 2^K` (Crandall's identity).
* `mirror_cycle_vanish`: on a cycle of `M` the product is `3^J/2^K > 1`, so any nonnegative `ρ`
  with nonnegative defects vanishes there. Hence the mirror's analogue of a positive trace is
  `0` on every mirror cycle (`1`, `5 → 7 → 10`, `17 → …`), the sign `3^J > 2^K` being exactly
  what fails for `3x+1`.
-/

namespace CollatzConjecture.CycleHarmonicBalance

open Finset

section General

variable (S : ℕ → ℕ) (f ρ : ℕ → ℝ)

/-- The defect of `ρ` at `x` for transport along `S` with weight `f`. -/
def defect (x : ℕ) : ℝ := ρ (S x) - f x * ρ x

/-- The weight product along the first `t` steps of the orbit of `y`. -/
noncomputable def wprod (t y : ℕ) : ℝ := ∏ i ∈ range t, f (S^[i] y)

/-- The defect-weighted inflow collected along the first `t` steps. -/
noncomputable def inflow (y : ℕ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => f (S^[t] y) * inflow y t + defect S f ρ (S^[t] y)

/-- **Balance identity** along an orbit. -/
theorem balance (y t : ℕ) :
    ρ (S^[t] y) = wprod S f t y * ρ y + inflow S f ρ y t := by
  induction t with
  | zero => simp [wprod, inflow]
  | succ t ih =>
    rw [Function.iterate_succ_apply', wprod, prod_range_succ, inflow]
    have hd : ρ (S (S^[t] y)) = f (S^[t] y) * ρ (S^[t] y) + defect S f ρ (S^[t] y) := by
      simp [defect]
    rw [hd, ih, wprod]; ring

theorem inflow_nonneg (hf : ∀ x, 0 ≤ f x) (hd : ∀ x, 0 ≤ defect S f ρ x) (y t : ℕ) :
    0 ≤ inflow S f ρ y t := by
  induction t with
  | zero => simp [inflow]
  | succ t ih => rw [inflow]; exact add_nonneg (mul_nonneg (hf _) ih) (hd _)

/-- On a cycle, `(1 - ∏ f) * ρ y = inflow ≥ 0`. -/
theorem cycle_balance {y K : ℕ} (hc : S^[K] y = y) :
    (1 - wprod S f K y) * ρ y = inflow S f ρ y K := by
  have := balance S f ρ y K
  rw [hc] at this; linarith

/-- If the weight product around a cycle exceeds `1`, a nonnegative `ρ` with nonnegative
defects vanishes on the cycle. -/
theorem cycle_vanish (hf : ∀ x, 0 ≤ f x) (hρ : ∀ x, 0 ≤ ρ x)
    (hd : ∀ x, 0 ≤ defect S f ρ x) {y K : ℕ} (hc : S^[K] y = y) (hP : 1 < wprod S f K y) :
    ρ y = 0 := by
  have e := cycle_balance S f ρ hc
  have i := inflow_nonneg S f ρ hf hd y K
  have := hρ y
  nlinarith

end General

/-! ## The two maps and their weights -/

/-- Shortcut `3x+1` map: `T(2x) = x`, `T(2x+1) = 3x+2`. -/
def T (n : ℕ) : ℕ := if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

/-- Mirror `3x-1` map: `M(2x) = x`, `M(2x+1) = 3x+1`. -/
def M (n : ℕ) : ℕ := if n % 2 = 1 then (3 * n - 1) / 2 else n / 2

/-- The weight of `IntegerTritTrace.root_harmonic`. -/
noncomputable def factor (n : ℕ) : ℝ := if n % 2 = 1 then 3 * n / (3 * n + 1) else 1

/-- The mirror weight. -/
noncomputable def mfactor (n : ℕ) : ℝ := if n % 2 = 1 then 3 * n / (3 * n - 1) else 1

/-- Number of odd points among the first `t` points of the orbit. -/
def odds (S : ℕ → ℕ) (t y : ℕ) : ℕ := ∑ i ∈ range t, (S^[i] y) % 2

theorem factor_step (n : ℕ) : factor n * (T n : ℝ) = (3 : ℝ) ^ (n % 2) / 2 * n := by
  unfold factor T
  split_ifs with h
  · have h2 : 2 * ((3 * n + 1) / 2) = 3 * n + 1 := by omega
    have hc : (((3 * n + 1) / 2 : ℕ) : ℝ) = (3 * n + 1) / 2 := by
      have : (2 : ℝ) * (((3 * n + 1) / 2 : ℕ) : ℝ) = 3 * n + 1 := by exact_mod_cast h2
      linarith
    rw [hc, h]
    have : (0 : ℝ) < 3 * n + 1 := by positivity
    field_simp
  · have h0 : n % 2 = 0 := by omega
    have h2 : 2 * (n / 2) = n := by omega
    have hc : ((n / 2 : ℕ) : ℝ) = n / 2 := by
      have : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = n := by exact_mod_cast h2
      linarith
    rw [hc, h0]; ring

theorem mfactor_step {n : ℕ} (hn : 0 < n) :
    mfactor n * (M n : ℝ) = (3 : ℝ) ^ (n % 2) / 2 * n := by
  unfold mfactor M
  split_ifs with h
  · have h2 : 2 * ((3 * n - 1) / 2) = 3 * n - 1 := by omega
    have h3 : 1 ≤ 3 * n := by omega
    have hc : (((3 * n - 1) / 2 : ℕ) : ℝ) = (3 * n - 1) / 2 := by
      have : (2 : ℝ) * (((3 * n - 1) / 2 : ℕ) : ℝ) = ((3 * n - 1 : ℕ) : ℝ) := by
        exact_mod_cast h2
      rw [Nat.cast_sub h3] at this; push_cast at this; linarith
    rw [hc, h]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) < 3 * n - 1 := by linarith
    field_simp
  · have h0 : n % 2 = 0 := by omega
    have h2 : 2 * (n / 2) = n := by omega
    have hc : ((n / 2 : ℕ) : ℝ) = n / 2 := by
      have : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = n := by exact_mod_cast h2
      linarith
    rw [hc, h0]; ring

theorem T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by unfold T; split_ifs <;> omega

theorem M_pos {n : ℕ} (hn : 0 < n) : 0 < M n := by unfold M; split_ifs <;> omega

/-- **Weight product along a `3x+1` orbit.** -/
theorem shortcut_prod (y t : ℕ) :
    wprod T factor t y * (T^[t] y : ℝ) = (3 : ℝ) ^ odds T t y / 2 ^ t * y := by
  induction t with
  | zero => simp [wprod, odds]
  | succ t ih =>
    rw [wprod, prod_range_succ, Function.iterate_succ_apply', odds, sum_range_succ, pow_add,
      pow_succ]
    have e := factor_step (T^[t] y)
    rw [wprod, odds] at ih
    calc (∏ i ∈ range t, factor (T^[i] y)) * factor (T^[t] y) * (T (T^[t] y) : ℝ)
        = (∏ i ∈ range t, factor (T^[i] y)) * (factor (T^[t] y) * (T (T^[t] y) : ℝ)) := by ring
      _ = (∏ i ∈ range t, factor (T^[i] y)) * ((3 : ℝ) ^ (T^[t] y % 2) / 2 * (T^[t] y : ℝ)) := by
          rw [e]
      _ = (3 : ℝ) ^ (T^[t] y % 2) / 2 * ((∏ i ∈ range t, factor (T^[i] y)) * (T^[t] y : ℝ)) := by
          ring
      _ = _ := by rw [ih]; ring

/-- **Weight product along a mirror orbit** (from a positive start). -/
theorem mirror_prod {y : ℕ} (hy : 0 < y) (t : ℕ) :
    wprod M mfactor t y * (M^[t] y : ℝ) = (3 : ℝ) ^ odds M t y / 2 ^ t * y := by
  have hp : ∀ i, 0 < M^[i] y := by
    intro i; induction i with
    | zero => simpa
    | succ i ih => rw [Function.iterate_succ_apply']; exact M_pos ih
  induction t with
  | zero => simp [wprod, odds]
  | succ t ih =>
    rw [wprod, prod_range_succ, Function.iterate_succ_apply', odds, sum_range_succ, pow_add,
      pow_succ]
    have e := mfactor_step (hp t)
    rw [wprod, odds] at ih
    calc (∏ i ∈ range t, mfactor (M^[i] y)) * mfactor (M^[t] y) * (M (M^[t] y) : ℝ)
        = (∏ i ∈ range t, mfactor (M^[i] y)) * (mfactor (M^[t] y) * (M (M^[t] y) : ℝ)) := by
          ring
      _ = (∏ i ∈ range t, mfactor (M^[i] y)) * ((3 : ℝ) ^ (M^[t] y % 2) / 2 * (M^[t] y : ℝ)) := by
          rw [e]
      _ = (3 : ℝ) ^ (M^[t] y % 2) / 2 * ((∏ i ∈ range t, mfactor (M^[i] y)) * (M^[t] y : ℝ)) := by
          ring
      _ = _ := by rw [ih]; ring

theorem factor_mem (n : ℕ) : 0 ≤ factor n ∧ factor n ≤ 1 := by
  unfold factor; split_ifs
  · have : (0 : ℝ) < 3 * n + 1 := by positivity
    exact ⟨by positivity, by rw [div_le_one this]; linarith⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem one_le_mfactor {n : ℕ} (hn : 0 < n) : 1 ≤ mfactor n := by
  unfold mfactor; split_ifs
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h : (0 : ℝ) < 3 * n - 1 := by linarith
    rw [le_div_iff₀ h]; linarith
  · exact le_rfl

theorem three_pow_ne_two_pow {J K : ℕ} (hK : 0 < K) : (3 : ℝ) ^ J ≠ 2 ^ K := by
  intro h
  have h' : (3 ^ J : ℕ) = 2 ^ K := by exact_mod_cast h
  have a : (3 ^ J) % 2 = 1 := by rw [Nat.pow_mod]; simp
  have b : (2 ^ K) % 2 = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    rw [pow_succ]; simp
  omega

/-- **`3x+1` cycles**: the weight product is `3^J/2^K < 1`, and the balance identity
`ρ y (1 - 3^J/2^K) = inflow` holds; it is satisfied with `ρ y = inflow / (1 - 3^J/2^K) ≥ 0`. -/
theorem shortcut_cycle (ρ : ℕ → ℝ) {y K : ℕ} (hy : 0 < y) (hK : 0 < K) (hc : T^[K] y = y) :
    wprod T factor K y = (3 : ℝ) ^ odds T K y / 2 ^ K ∧
    (3 : ℝ) ^ odds T K y < 2 ^ K ∧
    (1 - (3 : ℝ) ^ odds T K y / 2 ^ K) * ρ y = inflow T factor ρ y K := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have e := shortcut_prod y K
  rw [hc] at e
  have hP : wprod T factor K y = (3 : ℝ) ^ odds T K y / 2 ^ K := by
    have := mul_right_cancel₀ hy'.ne' e; exact this
  have hle : wprod T factor K y ≤ 1 := by
    rw [wprod]
    exact prod_le_one₀ (fun i _ => (factor_mem _).1) (fun i _ => (factor_mem _).2)
  have h2 : (0 : ℝ) < 2 ^ K := by positivity
  have hle' : (3 : ℝ) ^ odds T K y ≤ 2 ^ K := by
    rw [hP, div_le_one h2] at hle; exact hle
  refine ⟨hP, lt_of_le_of_ne hle' (three_pow_ne_two_pow hK), ?_⟩
  rw [← hP]; exact cycle_balance T factor ρ hc

/-- **Mirror cycles**: the weight product is `3^J/2^K > 1`, so a nonnegative `ρ` with
nonnegative defects for the mirror weight vanishes at every point of every mirror cycle. -/
theorem mirror_cycle_vanish (ρ : ℕ → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    (hd : ∀ x, 0 ≤ defect M mfactor ρ x) {y K : ℕ} (hy : 0 < y) (hK : 0 < K)
    (hc : M^[K] y = y) :
    2 ^ K < (3 : ℝ) ^ odds M K y ∧ ρ y = 0 := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hp : ∀ i, 0 < M^[i] y := by
    intro i; induction i with
    | zero => simpa
    | succ i ih => rw [Function.iterate_succ_apply']; exact M_pos ih
  have e := mirror_prod hy K
  rw [hc] at e
  have hP : wprod M mfactor K y = (3 : ℝ) ^ odds M K y / 2 ^ K :=
    mul_right_cancel₀ hy'.ne' e
  have hge : 1 ≤ wprod M mfactor K y := by
    rw [wprod]; exact one_le_prod₀ (fun i _ => one_le_mfactor (hp i))
  have h2 : (0 : ℝ) < 2 ^ K := by positivity
  have hge' : (2 : ℝ) ^ K ≤ 3 ^ odds M K y := by
    rw [hP, le_div_iff₀ h2, one_mul] at hge; exact hge
  have hlt : (2 : ℝ) ^ K < 3 ^ odds M K y :=
    lt_of_le_of_ne hge' (fun h => three_pow_ne_two_pow hK h.symm)
  refine ⟨hlt, ?_⟩
  have hf : ∀ x, 0 ≤ mfactor x := fun x => by
    unfold mfactor; split_ifs with h
    · rcases Nat.eq_zero_or_pos x with rfl | hx
      · simp
      · have : (1 : ℝ) ≤ x := by exact_mod_cast hx
        have : (0 : ℝ) < 3 * x - 1 := by linarith
        positivity
    · exact zero_le_one
  apply cycle_vanish M mfactor ρ hf hρ hd hc
  rw [hP, lt_div_iff₀ h2, one_mul]; exact hlt

/-- The mirror's cycles `1`, `5 → 7 → 10`, `17 → … ` (11 points). -/
example : M 1 = 1 ∧ M^[3] 5 = 5 ∧ M^[11] 17 = 17 := by decide

/-- The trivial `3x+1` cycle `1 → 2 → 1`: weight product `3/4`. -/
example : T^[2] 1 = 1 ∧ odds T 2 1 = 1 := by decide

end CollatzConjecture.CycleHarmonicBalance
