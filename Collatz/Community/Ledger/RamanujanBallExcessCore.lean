import Mathlib.Tactic

-- Ramanujan path-pair / ball-excess finite core (lean-533e12b257e2).
-- Claim B is proved in full for a permutation of a finite index type,
-- hence for a |-> 2^H * a - xi on ZMod (3^t) once that map is supplied
-- as a permutation (2^H is a unit mod 3^t).  Claim A is formalized as
-- the finite path expectation of rho_s(u + 3 * D) with D in the stated
-- finite-sum form, alpha weights, rho values/bounds, and the path-pair
-- expansion.  Identification of this expectation with B_s * v_s(H,u)
-- for the concrete f_s shift-path unfolding, and the Ramanujan-sum
-- evaluation c_{3^s}(a)/N_s, are NOT established here; they remain the
-- explicit remaining inputs.  Collatz is not proved;
-- noDivergentOrbit/noNontrivialCycle remain open.

namespace CollatzConjecture.RamanujanBallExcessCore

open Finset

/-- Shift-path weights `alpha_{i+1} = (1/4) * (3/4)^i`. -/
noncomputable def alpha (i : ℕ) : ℝ := (1 / 4) * (3 / 4 : ℝ) ^ i

theorem alpha_pos (i : ℕ) : 0 < alpha i := by
  unfold alpha; positivity

theorem alpha_succ (i : ℕ) : alpha (i + 1) = (3 / 4) * alpha i := by
  unfold alpha; ring

/-- Partial alpha weights sum to `1 - (3/4)^n`. -/
theorem alpha_sum (n : ℕ) :
    ∑ i ∈ range n, alpha i = 1 - (3 / 4 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    unfold alpha
    have h : (3 / 4 : ℝ) ^ (n + 1) = (3 / 4) * (3 / 4) ^ n := by ring
    rw [h]; ring

/-- `rho_s` as a function of the 3-adic valuation `v`:
    `1` if `s <= v`, `-1/2` if `v = s - 1`, else `0`. -/
noncomputable def rho (s v : ℕ) : ℝ :=
  if s ≤ v then 1 else if v + 1 = s then -1 / 2 else 0

theorem rho_of_le {s v : ℕ} (h : s ≤ v) : rho s v = 1 := by
  unfold rho; rw [if_pos h]

theorem rho_of_pred {s v : ℕ} (h : v + 1 = s) : rho s v = -1 / 2 := by
  unfold rho
  rw [if_neg (by omega), if_pos h]

theorem rho_of_lt {s v : ℕ} (h : v + 1 < s) : rho s v = 0 := by
  unfold rho
  rw [if_neg (by omega), if_neg (by omega)]

theorem rho_bounds (s v : ℕ) : -1 / 2 ≤ rho s v ∧ rho s v ≤ 1 := by
  unfold rho
  split_ifs <;> norm_num

theorem rho_abs_le_one (s v : ℕ) : |rho s v| ≤ 1 := by
  have h := rho_bounds s v
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

/-- Finite displacement
    `D_s^H = sum_{k<s} 3^{k-1} (2^{H-T_k} - 2^{-S_k})`,
    with `3^{k-1}` written as `3^k / 3` and the powers supplied as
    real-valued path data `powT k = 2^{H-T_k}`, `powS k = 2^{-S_k}`. -/
noncomputable def disp (s : ℕ) (powT powS : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range s, ((3 : ℝ) ^ k / 3) * (powT k - powS k)

theorem disp_zero (powT powS : ℕ → ℝ) : disp 0 powT powS = 0 := by
  simp [disp]

theorem disp_succ (s : ℕ) (powT powS : ℕ → ℝ) :
    disp (s + 1) powT powS
      = disp s powT powS + ((3 : ℝ) ^ s / 3) * (powT s - powS s) := by
  unfold disp; rw [sum_range_succ]

/-- Finite path expectation of `rho_s` at `u + 3 * D`, where the
    valuation of the shifted point on each path is supplied as data
    `val path` (the concrete valuation computation is a remaining
    identification input). -/
noncomputable def pathExpectation {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (s : ℕ) (val : ι → ℕ) : ℝ :=
  ∑ p, w p * rho s (val p)

theorem pathExpectation_abs_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ p, 0 ≤ w p) (s : ℕ) (val : ι → ℕ) :
    |pathExpectation w s val| ≤ ∑ p, w p := by
  unfold pathExpectation
  calc |∑ p, w p * rho s (val p)|
      ≤ ∑ p, |w p * rho s (val p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p, w p := by
        apply Finset.sum_le_sum
        intro p _
        rw [abs_mul, abs_of_nonneg (hw p)]
        have h := rho_abs_le_one s (val p)
        nlinarith [hw p, h]

/-- Path-pair expansion: the square of a finite path sum is the
    double sum over ordered path pairs. -/
theorem path_pair_expand {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (∑ p, x p) ^ 2 = ∑ p, ∑ q, x p * x q := by
  rw [sq, Finset.sum_mul_sum]

/-- Claim B, abstract form: for any permutation `e` of a finite index
    type, `sum_a q a * q (e a) <= sum_a q a ^ 2`.  This is the
    ball-excess bound; on `ZMod (3^t)` it applies to
    `a |-> 2^H * a - xi`, a permutation since `2^H` is a unit mod `3^t`. -/
theorem claimB {ι : Type*} [Fintype ι] (q : ι → ℝ) (e : ι ≃ ι) :
    ∑ a, q a * q (e a) ≤ ∑ a, q a ^ 2 := by
  have h1 : ∑ a, (2 : ℝ) * (q a * q (e a)) ≤ ∑ a, (q a ^ 2 + q (e a) ^ 2) := by
    apply Finset.sum_le_sum
    intro a _
    nlinarith [sq_nonneg (q a - q (e a))]
  have h2 : ∑ a, q (e a) ^ 2 = ∑ a, q a ^ 2 :=
    Equiv.sum_comp e (fun a => q a ^ 2)
  have h3 : ∑ a, (q a ^ 2 + q (e a) ^ 2) = 2 * ∑ a, q a ^ 2 := by
    rw [Finset.sum_add_distrib, h2]; ring
  have h4 : ∑ a, (2 : ℝ) * (q a * q (e a)) = 2 * ∑ a, q a * q (e a) := by
    rw [Finset.mul_sum]
  linarith [h1, h3, h4]

/-- Claim B equality case for the identity permutation. -/
theorem claimB_id {ι : Type*} [Fintype ι] (q : ι → ℝ) :
    ∑ a, q a * q ((Equiv.refl ι) a) = ∑ a, q a ^ 2 := by
  apply Finset.sum_congr rfl
  intro a _; simp [sq]

/-- The map `a |-> c * a - xi` on `ZMod n` is a permutation when `c`
    is a unit, packaged as an equiv. -/
noncomputable def affineEquiv {n : ℕ} (c : (ZMod n)ˣ) (xi : ZMod n) :
    ZMod n ≃ ZMod n where
  toFun a := (c : ZMod n) * a - xi
  invFun a := ((c⁻¹ : (ZMod n)ˣ) : ZMod n) * (a + xi)
  left_inv a := by
    simp only
    have h : ((c⁻¹ : (ZMod n)ˣ) : ZMod n) * (c : ZMod n) = 1 := by
      exact_mod_cast Units.inv_mul c
    calc ((c⁻¹ : (ZMod n)ˣ) : ZMod n) * ((c : ZMod n) * a - xi + xi)
        = (((c⁻¹ : (ZMod n)ˣ) : ZMod n) * (c : ZMod n)) * a := by ring
      _ = a := by rw [h, one_mul]
  right_inv a := by
    simp only
    have h : (c : ZMod n) * ((c⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
      exact_mod_cast Units.mul_inv c
    calc (c : ZMod n) * (((c⁻¹ : (ZMod n)ˣ) : ZMod n) * (a + xi)) - xi
        = ((c : ZMod n) * ((c⁻¹ : (ZMod n)ˣ) : ZMod n)) * (a + xi) - xi := by ring
      _ = a := by rw [h, one_mul]; ring

theorem affineEquiv_apply {n : ℕ} (c : (ZMod n)ˣ) (xi a : ZMod n) :
    affineEquiv c xi a = (c : ZMod n) * a - xi := rfl

/-- Claim B on `ZMod n` for a unit multiplier: exactly
    `sum_a q a * q (c * a - xi) <= sum_a q a ^ 2`.  Taking
    `n = 3^t` and `c` the unit `2^H` gives the stated bound. -/
theorem claimB_zmod {n : ℕ} [NeZero n] (q : ZMod n → ℝ) (c : (ZMod n)ˣ) (xi : ZMod n) :
    ∑ a, q a * q ((c : ZMod n) * a - xi) ≤ ∑ a, q a ^ 2 := by
  have h := claimB q (affineEquiv c xi)
  simpa [affineEquiv_apply] using h

end CollatzConjecture.RamanujanBallExcessCore
