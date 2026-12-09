import Mathlib

/-!
# Finite bridge for two-logarithm separation

Ported from Eric Merle, *One Obstruction, Three Faces — Merle Lean stack*.
Source revision [cd92689908fabd161d06ffdb04b43bb83a5894e0](https://github.com/ericmerle3789/one-obstruction-three-faces-lean/tree/cd92689908fabd161d06ffdb04b43bb83a5894e0).
[Zenodo archive](https://doi.org/10.5281/zenodo.23498095).
Distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

This Lean 4.36 adaptation consolidates the finite bridge from
`logs23/Logs23/Logs23_Enonces.lean`, `Encadrements.lean`, and `Pont.lean`.
The definition of `Steiner.Lam` is copied from
`steiner1978/Steiner/Steiner_Enonces.lean`. Statements about Steiner circuits,
the all-period reduction, and their unrelated imports have been omitted.
The enclosures and integer separation argument are Merle’s.
-/

set_option maxRecDepth 16384
set_option exponentiation.threshold 500

namespace Steiner

noncomputable def Lam (k l : ℕ) : ℝ :=
  ((k + l : ℕ) : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3

end Steiner

namespace Logs23

open Steiner

/-- Numerator of the convergent of `log₂ 3` with 100-digit denominator `qBr`. -/
def pBr : ℕ :=
  7075648572877059919177282639679936234273371429152254350020918875159741651922223841987201299719166766

/-- The first denominator of a convergent of `log₂ 3` with 100 digits. -/
def qBr : ℕ :=
  4464237210443557913445974161134855053365712428483203741240064204646931348649280801574011068200682601

/-- Numerator of the next convergent. -/
def pBr' : ℕ :=
  100503145492375000798721301105204469272055612770110310199489733016535938908007507750788779148681720787

/-- Denominator of the next convergent (101 digits). -/
def qBr' : ℕ :=
  63410424818660492580825542274682247263205981867410584037516082787822549765875074521441459392200135171

/-- No `L log 2 − k log 3` with `0 < k < qBr'` is closer to `0` than `pBr log 2 − qBr log 3`. -/
def bridge_gap : Prop :=
  ∀ (k : ℕ) (L : ℤ), 0 < k → k < qBr' →
    |(pBr : ℝ) * Real.log 2 - (qBr : ℝ) * Real.log 3| ≤ |(L : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|

/-- The size of the gap. -/
def bridge_value : Prop :=
  (1 : ℝ) / 10 ^ 101 ≤ |(pBr : ℝ) * Real.log 2 - (qBr : ℝ) * Real.log 3|

/-- The lower bound for `Λ`, for `20000 < k < qBr'`. -/
def lam_lower_bridge : Prop :=
  ∀ k l : ℕ, 20000 < k → k < qBr' → 1 / ((2 : ℝ) ^ k - 1) ≤ |Lam k l|

end Logs23

/-!
# Logs23 · proofs (1): certified enclosures of `log 2` and `log 3`

`log 2 = 2 artanh(1/3)` and `log (3/2) = 2 artanh(1/5)`, with the partial sums
`∑_{i<n} x^(2i+1)/(2i+1)` and the remainder bounds of Mathlib (`Real.sum_range_le_log_div`,
`Real.log_div_le_sum_range_add`). The partial sums are rational numbers computed by `atanhSum`; the comparisons
between such rationals are checked by the kernel (`decide +kernel`). Widths: below `10^(−211)`.
-/

namespace Logs23

/-- `∑_{i<n} x^(2i+1)/(2i+1)` in `ℚ`, by recursion on `n`. -/
def atanhSum (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => atanhSum x n + x ^ (2 * n + 1) / (2 * n + 1)

theorem atanhSum_cast (x : ℚ) (n : ℕ) :
    ((atanhSum x n : ℚ) : ℝ) = ∑ i ∈ Finset.range n, (x : ℝ) ^ (2 * i + 1) / (2 * i + 1) := by
  induction n with
  | zero => simp [atanhSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [atanhSum]
    push_cast
    ring

/-- The enclosure of `(1/2) log ((1 + x)/(1 − x))` given by `n` terms, for `0 ≤ x < 1`. -/
theorem half_log_bounds {x : ℚ} (h₀ : 0 ≤ x) (h₁ : x < 1) (n : ℕ) :
    ((atanhSum x n : ℚ) : ℝ) ≤ 1 / 2 * Real.log ((1 + x) / (1 - x)) ∧
      1 / 2 * Real.log ((1 + x) / (1 - x)) ≤
        ((atanhSum x n + x ^ (2 * n + 1) / (1 - x ^ 2) : ℚ) : ℝ) := by
  have h₀' : (0 : ℝ) ≤ x := by exact_mod_cast h₀
  have h₁' : (x : ℝ) < 1 := by exact_mod_cast h₁
  refine ⟨?_, ?_⟩
  · rw [atanhSum_cast]
    exact Real.sum_range_le_log_div h₀' h₁' n
  · push_cast
    rw [atanhSum_cast]
    exact Real.log_div_le_sum_range_add h₀' h₁' n

/-- Lower end for `log 2`. -/
def L2lo : ℚ := 2 * atanhSum (1 / 3) 221
/-- Upper end for `log 2`. -/
def L2hi : ℚ := 2 * (atanhSum (1 / 3) 221 + (1 / 3) ^ (2 * 221 + 1) / (1 - (1 / 3) ^ 2))
/-- Lower end for `log (3/2)`. -/
def L32lo : ℚ := 2 * atanhSum (1 / 5) 155
/-- Upper end for `log (3/2)`. -/
def L32hi : ℚ := 2 * (atanhSum (1 / 5) 155 + (1 / 5) ^ (2 * 155 + 1) / (1 - (1 / 5) ^ 2))

theorem log_two_bounds : (L2lo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (L2hi : ℝ) := by
  obtain ⟨h1, h2⟩ := half_log_bounds (x := 1 / 3) (by norm_num) (by norm_num) 221
  have e : (1 + ((1 / 3 : ℚ) : ℝ)) / (1 - ((1 / 3 : ℚ) : ℝ)) = 2 := by norm_num
  rw [e] at h1 h2
  unfold L2lo L2hi
  push_cast at h1 h2 ⊢
  constructor <;> linarith

theorem log_three_halves_bounds : (L32lo : ℝ) ≤ Real.log (3 / 2) ∧ Real.log (3 / 2) ≤ (L32hi : ℝ) := by
  obtain ⟨h1, h2⟩ := half_log_bounds (x := 1 / 5) (by norm_num) (by norm_num) 155
  have e : (1 + ((1 / 5 : ℚ) : ℝ)) / (1 - ((1 / 5 : ℚ) : ℝ)) = 3 / 2 := by norm_num
  rw [e] at h1 h2
  unfold L32lo L32hi
  push_cast at h1 h2 ⊢
  constructor <;> linarith

theorem log_three_eq : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

theorem log_three_bounds :
    ((L2lo + L32lo : ℚ) : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ ((L2hi + L32hi : ℚ) : ℝ) := by
  obtain ⟨a, b⟩ := log_two_bounds
  obtain ⟨c, d⟩ := log_three_halves_bounds
  rw [log_three_eq]
  push_cast
  constructor <;> linarith

/-- The widths, checked by the kernel. -/
theorem widths : L2hi - L2lo < 1 / 10 ^ 211 ∧ L32hi - L32lo < 1 / 10 ^ 211 := by
  decide +kernel

end Logs23

/-!
# Logs23 · proofs (2): the bridge

Write `(L, k) = a (pBr, qBr) + b (pBr', qBr')` in the basis of the two convergents, which is unimodular
(`pBr' qBr − pBr qBr' = 1`). Then `L log 2 − k log 3 = a e₁ + b e₂` with `e₁ = pBr log 2 − qBr log 3 < 0` and
`e₂ = pBr' log 2 − qBr' log 3 > 0`. For `0 < k < qBr'`, `a ≠ 0` and `a b ≤ 0`, so `b e₂` is zero or has the sign of
`a e₁`, and `|L log 2 − k log 3| ≥ |a e₁| ≥ |e₁|`. The two signs and `|e₁| ≥ 10^(−101)` come from the enclosures of
`Logs23/Encadrements.lean`, compared by the kernel.
-/

namespace Logs23

open Steiner

/-- If `e₁ < 0 < e₂`, `a ≠ 0` and `a b ≤ 0`, then `|e₁| ≤ |a e₁ + b e₂|`. -/
theorem abs_le_of_signs {e₁ e₂ : ℝ} (h₁ : e₁ < 0) (h₂ : 0 < e₂) {a b : ℤ} (ha : a ≠ 0) (hab : a * b ≤ 0) :
    |e₁| ≤ |(a : ℝ) * e₁ + (b : ℝ) * e₂| := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hb : 0 ≤ b := by
      by_contra hb
      rw [not_le] at hb
      nlinarith
    have ha' : (a : ℝ) ≤ -1 := by exact_mod_cast (by omega : a ≤ -1)
    have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
    rw [abs_of_neg h₁, abs_of_nonneg (by nlinarith)]
    nlinarith
  · have hb : b ≤ 0 := by
      by_contra hb
      rw [not_le] at hb
      nlinarith
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
    have hb' : (b : ℝ) ≤ 0 := by exact_mod_cast hb
    rw [abs_of_neg h₁, abs_of_nonpos (by nlinarith)]
    nlinarith

/-- The gap lemma for vectors of natural numbers `(p, q)`, `(p', q')` with `p' q − p q' = 1` whose linear forms
`p log 2 − q log 3 < 0 < p' log 2 − q' log 3` have opposite signs (`q ≥ 0` is used). -/
theorem gap_of_unimodular {p q p' q' : ℕ} (hu : (p' : ℤ) * q - p * q' = 1)
    (h₁ : (p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 < 0)
    (h₂ : 0 < (p' : ℝ) * Real.log 2 - (q' : ℝ) * Real.log 3)
    (k : ℕ) (L : ℤ) (hk : 0 < k) (hk' : k < q') :
    |(p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3| ≤ |(L : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by
  set a : ℤ := p' * k - L * q' with ha
  set b : ℤ := q * L - p * k with hb
  have hk_eq : (k : ℤ) = a * q + b * q' := by
    rw [ha, hb]
    linear_combination (-(k : ℤ)) * hu
  have hq' : (0 : ℤ) < q' := by exact_mod_cast (by omega : 0 < q')
  have hq : (0 : ℤ) ≤ q := by positivity
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
  have hk1 : (k : ℤ) < q' := by exact_mod_cast hk'
  -- `a ≠ 0`
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hk_eq
    rcases lt_trichotomy b 0 with hb0 | hb0 | hb0
    · nlinarith
    · rw [hb0, zero_mul] at hk_eq; omega
    · nlinarith
  -- `a b ≤ 0`
  have hab : a * b ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    rcases lt_or_gt_of_ne ha0 with han | hap
    · have hbn : b < 0 := by
        by_contra hb0; rw [not_lt] at hb0; nlinarith
      nlinarith
    · have hbp : 0 < b := by
        by_contra hb0; rw [not_lt] at hb0; nlinarith
      nlinarith
  have hcast : ((p' : ℝ) * q - p * q') = 1 := by exact_mod_cast hu
  have hid : (L : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 =
      (a : ℝ) * ((p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3) +
        (b : ℝ) * ((p' : ℝ) * Real.log 2 - (q' : ℝ) * Real.log 3) := by
    rw [ha, hb]
    push_cast
    linear_combination (-((L : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)) * hcast
  rw [hid]
  exact abs_le_of_signs h₁ h₂ ha0 hab

/-! ## The two convergents -/

theorem unimod_br : (pBr' : ℤ) * qBr - pBr * qBr' = 1 := by decide +kernel

/-- Rational form of `e₁_le`: the upper bound `pBr·L2hi − qBr·(L2lo + L32lo)` for `pBr log 2 − qBr log 3`
is `≤ −10^(−101)` (rational comparison by the kernel). -/
theorem e₁_rat : (pBr : ℚ) * L2hi - qBr * (L2lo + L32lo) ≤ -(1 / 10 ^ 101) := by decide +kernel

/-- Rational form of `e₂_pos`: the lower bound `pBr'·L2lo − qBr'·(L2hi + L32hi)` for `pBr' log 2 − qBr' log 3`
is `> 0` (rational comparison by the kernel). -/
theorem e₂_rat : 0 < (pBr' : ℚ) * L2lo - qBr' * (L2hi + L32hi) := by decide +kernel

theorem e₁_le : (pBr : ℝ) * Real.log 2 - (qBr : ℝ) * Real.log 3 ≤ -(1 / 10 ^ 101) := by
  obtain ⟨-, h2⟩ := log_two_bounds
  obtain ⟨h3, -⟩ := log_three_bounds
  have hr : ((pBr : ℚ) * L2hi - qBr * (L2lo + L32lo) : ℝ) ≤ ((-(1 / 10 ^ 101) : ℚ) : ℝ) := by
    exact_mod_cast e₁_rat
  push_cast at hr h3
  have hp : (0 : ℝ) ≤ pBr := by positivity
  have hq : (0 : ℝ) ≤ qBr := by positivity
  nlinarith

theorem e₂_pos : 0 < (pBr' : ℝ) * Real.log 2 - (qBr' : ℝ) * Real.log 3 := by
  obtain ⟨h1, -⟩ := log_two_bounds
  obtain ⟨-, h4⟩ := log_three_bounds
  have hr : ((0 : ℚ) : ℝ) < ((pBr' : ℚ) * L2lo - qBr' * (L2hi + L32hi) : ℝ) := by
    exact_mod_cast e₂_rat
  push_cast at hr h4
  have hp : (0 : ℝ) ≤ pBr' := by positivity
  have hq : (0 : ℝ) ≤ qBr' := by positivity
  nlinarith

theorem bridge_value_thm : bridge_value := by
  have h := e₁_le
  rw [bridge_value, abs_of_neg (by linarith)]
  linarith

theorem bridge_gap_thm : bridge_gap := by
  intro k L hk hk'
  have h₁ : (pBr : ℝ) * Real.log 2 - (qBr : ℝ) * Real.log 3 < 0 := by
    have := e₁_le
    have : (0 : ℝ) < 1 / 10 ^ 101 := by positivity
    linarith
  exact gap_of_unimodular unimod_br h₁ e₂_pos k L hk hk'

/-! ## The lower bound for `Λ` up to `qBr'` -/

theorem two_pow_big {k : ℕ} (hk : 20000 < k) : (10 : ℝ) ^ 101 ≤ (2 : ℝ) ^ k - 1 := by
  have h : (10 : ℕ) ^ 101 + 1 ≤ 2 ^ 400 := by decide +kernel
  have h' : (2 : ℕ) ^ 400 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : (10 : ℝ) ^ 101 + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast h.trans h'
  linarith

theorem lam_lower_bridge_thm : lam_lower_bridge := by
  intro k l hk hk'
  have hgap := bridge_gap_thm k ((k + l : ℕ) : ℤ) (by omega) hk'
  have hval := bridge_value_thm
  have hLam : |(((k + l : ℕ) : ℤ) : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| = |Lam k l| := by
    unfold Lam; push_cast; ring_nf
  rw [hLam] at hgap
  have hb := two_pow_big hk
  have h10 : (0 : ℝ) < 10 ^ 101 := by positivity
  calc 1 / ((2 : ℝ) ^ k - 1) ≤ 1 / 10 ^ 101 := one_div_le_one_div_of_le h10 hb
    _ ≤ |Lam k l| := hval.trans hgap

end Logs23
