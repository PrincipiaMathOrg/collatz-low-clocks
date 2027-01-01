import Mathlib

/-!
# Conditional asymptotic closure of two-level (`L = 2`) Collatz cycles

`CycleData K S m` is a positive cycle of length `K` with `S` total halvings and minimum at least
`m`: `2^{e_i} x_{i+1} = 3 x_i + 1` cyclically, with `∑ e_i = S`. `IsTwoLevel` adds
`e_i = b_i + h_i - h_{i+1}` with `b_i = ⌊(i+1)S/K⌋ - ⌊iS/K⌋`, `h_i ∈ {0,1}`.

**Proved from the cycle equations alone:**
* `cycle_product_identity`, `lambda_eq_sum_log`: `2^S = 3^K ∏ (1 + 1/(3x_i))` and
  `Λ = S log 2 - K log 3 = ∑ log (1 + 1/(3x_i))`.
* `lambda_bounds`: `0 < Λ ≤ K/(3m)`; `upper_approx_of_cycle`: `0 < S/K - log₂ 3 ≤ 1/(3 m log 2)`,
  so every cycle is an *upper* rational approximation of `log₂ 3`.
* `wrap_bound_of_rpow_le` (wrap invariant): if `K^β ≤ m` and the cycle wraps `r` times around
  `(p, q)`, then `r^β q^(β-2) · q(p - q log₂ 3) ≤ 1/(3 log 2)`; `wrap_partial_quotient_bound`
  turns this into `r^β q^(β-2) < (a_{n+1} + 2)/(3 log 2)`, and `no_wrap_of_gap` gives `r = 0`
  when `q(p - q log₂ 3) > 1/(3 log 2)`.
* `one_sided_gap_iff_partial_quotient` (for `γ ≥ 2`): a uniform one-sided gap
  `δ ≤ q^γ (p/q - log₂ 3)` on upper convergents is equivalent to `a_{n+1} ≤ C q^(γ-2)`.

**Outside results enter only as explicit hypotheses** (`hLF`, `hEnt`, `hConv`, `hLower`,
`hUpper`, `hTriLo`, `hTriHi`): linear-form lower bounds for `Λ`, the entropy inequality of
n-0ae1491b6a §5, the triangle counts of n-60c8b134ba / n-e3f7b48b75, and the convergent
structure of n-6903635f03. Under them the closure theorems give `∃ K₀, ∀ K ≥ K₀, no two-level
cycle`; `K₀` is explicit in the inputs' constants, which are themselves ineffective.

Closing all large `K` needs a strict gap `γ < β`; at `γ = β` the wrap invariant bounds only
`r`. Not addressed: the inputs themselves, `L ≥ 3`, wide cycles, and `noDivergentOrbit`.
-/

namespace TwoLevelCycleClosure

/-- A positive Collatz cycle of odd length `K ≥ 1`, total divisions `S`,
    and minimum odd element `m ≥ 1`, given explicitly by its odd elements
    `x : Fin K → ℕ` and exponents `e : Fin K → ℕ`. -/
structure CycleData (K S m : ℕ) where
  x : Fin K → ℕ
  e : Fin K → ℕ
  hK : 0 < K
  hm : 0 < m
  hmin : ∀ i : Fin K, m ≤ x i
  hS : ∑ i : Fin K, e i = S
  hstep : ∀ i : Fin K,
    2 ^ e i * x ⟨(i.val + 1) % K, Nat.mod_lt _ hK⟩ = 3 * x i + 1

/-- The cycle's linear form `Λ(K, S) = S * log 2 - K * log 3`. -/
noncomputable def Lambda (K S : ℕ) : ℝ :=
  (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3

/-- A two-level cycle satisfies `e_i = b_i + h_i - h_{i+1}` with
    `b_i = ⌊(i+1)S/K⌋ - ⌊iS/K⌋` and `h_i ∈ {0, 1}`. -/
def IsTwoLevel (K S m : ℕ) : Prop :=
  ∃ (c : CycleData K S m) (h : Fin K → ℕ),
    (∀ i, h i ≤ 1) ∧
    (∀ i : Fin K,
      (c.e i : ℤ) =
        (((i.val + 1) * S) / K : ℤ) - ((i.val * S) / K : ℤ) +
        (h i : ℤ) - (h ⟨(i.val + 1) % K, Nat.mod_lt _ c.hK⟩ : ℤ))

/-- Existential predicate: there exists a two-level cycle with odd length `K`
    and minimum `m` (for some total division count `S`). -/
def HasTwoLevelCycle (K m : ℕ) : Prop :=
  ∃ S : ℕ, IsTwoLevel K S m

-- =========================================================================
-- 1. Product identity and Λ ≤ K / (3 * m) directly from the cycle equations
-- =========================================================================

/-- Telescoping permutation: `∏ i : Fin K, x ((i+1) % K) = ∏ i : Fin K, x i`. -/
private lemma prod_next_eq {K : ℕ} (hK : 0 < K) (f : Fin K → ℝ) :
    ∏ i : Fin K, f ⟨(i.val + 1) % K, Nat.mod_lt _ hK⟩ = ∏ i : Fin K, f i := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  have h : ∀ i : Fin (n + 1),
      (⟨(i.val + 1) % (n + 1), Nat.mod_lt _ hK⟩ : Fin (n + 1)) = finRotate (n + 1) i := by
    intro i
    rw [finRotate_apply]
    ext
    simp [Fin.val_add]
  simp only [h]
  exact Equiv.prod_comp (finRotate (n + 1)) f

/-- Exact product identity: `2^S = 3^K * ∏ i, (1 + 1 / (3 * x_i))`. -/
theorem cycle_product_identity {K S m : ℕ} (c : CycleData K S m) :
    (2 : ℝ) ^ S = (3 : ℝ) ^ K * ∏ i : Fin K, (1 + 1 / (3 * (c.x i : ℝ))) := by
  have hx_pos : ∀ i : Fin K, (0 : ℝ) < (c.x i : ℝ) := fun i =>
    Nat.cast_pos.mpr (lt_of_lt_of_le c.hm (c.hmin i))
  have hx_ne : ∀ i : Fin K, (c.x i : ℝ) ≠ 0 := fun i => ne_of_gt (hx_pos i)
  have hprod_ne : (∏ i : Fin K, (c.x i : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hx_ne i
  have hmul :
      (∏ i : Fin K, (2 : ℝ) ^ c.e i * (c.x ⟨(i.val + 1) % K, Nat.mod_lt _ c.hK⟩ : ℝ)) =
      (∏ i : Fin K, (3 * (c.x i : ℝ) + 1)) := by
    apply Finset.prod_congr rfl
    intro i _
    have h := congrArg (fun n : ℕ => (n : ℝ)) (c.hstep i)
    push_cast at h
    exact h
  rw [Finset.prod_mul_distrib, prod_next_eq c.hK (fun i => (c.x i : ℝ))] at hmul
  have hpow : (∏ i : Fin K, (2 : ℝ) ^ c.e i) = (2 : ℝ) ^ S := by
    rw [Finset.prod_pow_eq_pow_sum, c.hS]
  rw [hpow] at hmul
  have hrhs :
      (∏ i : Fin K, (3 * (c.x i : ℝ) + 1)) =
      ((3 : ℝ) ^ K * ∏ i : Fin K, (1 + 1 / (3 * (c.x i : ℝ)))) *
        (∏ i : Fin K, (c.x i : ℝ)) := by
    have hfactor : ∀ i : Fin K,
        3 * (c.x i : ℝ) + 1 = (3 * (1 + 1 / (3 * (c.x i : ℝ)))) * (c.x i : ℝ) := by
      intro i
      have := hx_ne i
      field_simp
    calc
      ∏ i : Fin K, (3 * (c.x i : ℝ) + 1)
          = ∏ i : Fin K, ((3 * (1 + 1 / (3 * (c.x i : ℝ)))) * (c.x i : ℝ)) :=
            Finset.prod_congr rfl fun i _ => hfactor i
      _ = (∏ i : Fin K, (3 * (1 + 1 / (3 * (c.x i : ℝ))))) *
            (∏ i : Fin K, (c.x i : ℝ)) := Finset.prod_mul_distrib
      _ = ((∏ _i : Fin K, (3 : ℝ)) *
            ∏ i : Fin K, (1 + 1 / (3 * (c.x i : ℝ)))) *
            (∏ i : Fin K, (c.x i : ℝ)) := by rw [Finset.prod_mul_distrib]
      _ = ((3 : ℝ) ^ K * ∏ i : Fin K, (1 + 1 / (3 * (c.x i : ℝ)))) *
            (∏ i : Fin K, (c.x i : ℝ)) := by simp
  rw [hrhs] at hmul
  exact mul_right_cancel₀ hprod_ne hmul

/-- Logarithmic form: `Λ = ∑ i, log (1 + 1 / (3 * x_i))`. -/
theorem lambda_eq_sum_log {K S m : ℕ} (c : CycleData K S m) :
    Lambda K S = ∑ i : Fin K, Real.log (1 + 1 / (3 * (c.x i : ℝ))) := by
  have hterm_pos : ∀ i : Fin K, (0 : ℝ) < 1 + 1 / (3 * (c.x i : ℝ)) := by
    intro i
    have hx : (0 : ℝ) < (c.x i : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le c.hm (c.hmin i))
    positivity
  have hprod_pos : (0 : ℝ) < ∏ i : Fin K, (1 + 1 / (3 * (c.x i : ℝ))) :=
    Finset.prod_pos fun i _ => hterm_pos i
  have hlog := congrArg Real.log (cycle_product_identity c)
  rw [Real.log_pow,
      Real.log_mul (by positivity) (ne_of_gt hprod_pos),
      Real.log_pow,
      Real.log_prod (fun i _ => ne_of_gt (hterm_pos i))] at hlog
  unfold Lambda
  linarith

/-- Sharp upper and positivity bounds: `0 < Λ ≤ K / (3 * m)`. -/
theorem lambda_bounds {K S m : ℕ} (c : CycleData K S m) :
    0 < Lambda K S ∧ Lambda K S ≤ (K : ℝ) / (3 * (m : ℝ)) := by
  rw [lambda_eq_sum_log c]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr c.hm
  constructor
  · have hpos : ∀ i : Fin K, 0 < Real.log (1 + 1 / (3 * (c.x i : ℝ))) := by
      intro i
      have hx : (0 : ℝ) < (c.x i : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le c.hm (c.hmin i))
      exact Real.log_pos (by linarith [div_pos (by norm_num : (0 : ℝ) < 1) (by positivity : (0 : ℝ) < 3 * (c.x i : ℝ))])
    have : Nonempty (Fin K) := ⟨⟨0, c.hK⟩⟩
    exact Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  · have hle : ∀ i : Fin K,
        Real.log (1 + 1 / (3 * (c.x i : ℝ))) ≤ 1 / (3 * (m : ℝ)) := by
      intro i
      have hx_ge : (m : ℝ) ≤ (c.x i : ℝ) := Nat.cast_le.mpr (c.hmin i)
      have hx_pos : (0 : ℝ) < (c.x i : ℝ) := lt_of_lt_of_le hm_pos hx_ge
      have h1 : Real.log (1 + 1 / (3 * (c.x i : ℝ))) ≤ 1 / (3 * (c.x i : ℝ)) := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (c.x i : ℝ)) by positivity)]
      have h2 : 1 / (3 * (c.x i : ℝ)) ≤ 1 / (3 * (m : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact h1.trans h2
    calc
      ∑ i : Fin K, Real.log (1 + 1 / (3 * (c.x i : ℝ)))
          ≤ ∑ _i : Fin K, (1 / (3 * (m : ℝ))) :=
            Finset.sum_le_sum fun i _ => hle i
      _ = (K : ℝ) / (3 * (m : ℝ)) := by
            simp [div_eq_mul_inv]

-- =========================================================================
-- 2. Upper bound on m from any homogeneous linear-form bound on Λ
-- =========================================================================

/-- From `C * K ^ (-κ) ≤ Λ ≤ K / (3 * m)` (`C > 0`), deduce
    `m ≤ (1 / (3 * C)) * K ^ (κ + 1)`. -/
theorem m_le_of_linear_form_bound {K S m : ℕ} {C κ : ℝ}
    (c : CycleData K S m) (hC : 0 < C)
    (hLF : C * (K : ℝ) ^ (-κ) ≤ Lambda K S) :
    (m : ℝ) ≤ (1 / (3 * C)) * (K : ℝ) ^ (κ + 1) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr c.hK
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr c.hm
  have hcomb : C * (K : ℝ) ^ (-κ) ≤ (K : ℝ) / (3 * (m : ℝ)) :=
    hLF.trans (lambda_bounds c).2
  have hmul : C * (K : ℝ) ^ (-κ) * (3 * (m : ℝ)) ≤ (K : ℝ) := by
    have h3m : (0 : ℝ) < 3 * (m : ℝ) := by positivity
    exact (le_div_iff₀ h3m).mp hcomb
  have hpow_pos : (0 : ℝ) < (K : ℝ) ^ κ := Real.rpow_pos_of_pos hK_pos κ
  have hinv : (K : ℝ) ^ (-κ) = ((K : ℝ) ^ κ)⁻¹ := Real.rpow_neg (le_of_lt hK_pos) κ
  rw [hinv] at hmul
  have h3Cm : 3 * C * (m : ℝ) ≤ (K : ℝ) * (K : ℝ) ^ κ := by
    have h := mul_le_mul_of_nonneg_right hmul (le_of_lt hpow_pos)
    have hcancel : C * ((K : ℝ) ^ κ)⁻¹ * (3 * (m : ℝ)) * (K : ℝ) ^ κ = 3 * C * (m : ℝ) := by
      field_simp [ne_of_gt hpow_pos]
    rw [hcancel] at h
    exact h
  have hrhs : (K : ℝ) * (K : ℝ) ^ κ = (K : ℝ) ^ (κ + 1) := by
    rw [Real.rpow_add hK_pos, Real.rpow_one]; ring
  rw [hrhs] at h3Cm
  have h3C : (0 : ℝ) < 3 * C := by positivity
  calc
    (m : ℝ) ≤ (K : ℝ) ^ (κ + 1) / (3 * C) := (le_div_iff₀' h3C).mpr h3Cm
    _ = (1 / (3 * C)) * (K : ℝ) ^ (κ + 1) := by ring

-- =========================================================================
-- 3. Lower bound on m from the n-0ae1491b6a §5 entropy inequality
-- =========================================================================

/-- Abstract form of n-0ae1491b6a §5:
    if `0 < α`, `1 ≤ β ≤ 3`, `K ≥ 1`, `2 ^ α < K ^ (1 - α * β)`,
    and `(m ≤ K ^ 3 → K ≤ (m + K) ^ α)`, then `K ^ β < m`. -/
theorem lower_exponent_of_entropy_bound {K m α β : ℝ}
    (hα : 0 < α) (hβ1 : 1 ≤ β) (hβ3 : β ≤ 3)
    (hK1 : 1 ≤ K) (hm0 : 0 ≤ m)
    (hKbig : (2 : ℝ) ^ α < K ^ (1 - α * β))
    (hent : m ≤ K ^ (3 : ℝ) → K ≤ (m + K) ^ α) :
    K ^ β < m := by
  by_contra hle
  push Not at hle
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) hK1
  have hm_le_cube : m ≤ K ^ (3 : ℝ) :=
    hle.trans (Real.rpow_le_rpow_of_exponent_le hK1 hβ3)
  have hK_le : K ≤ (m + K) ^ α := hent hm_le_cube
  have hK_le_pow : K ≤ K ^ β := by
    calc
      K = K ^ (1 : ℝ) := (Real.rpow_one K).symm
      _ ≤ K ^ β := Real.rpow_le_rpow_of_exponent_le hK1 hβ1
  have hsum_le : m + K ≤ 2 * K ^ β := by linarith
  have hpow_le : (m + K) ^ α ≤ (2 * K ^ β) ^ α :=
    Real.rpow_le_rpow (by linarith) hsum_le (le_of_lt hα)
  have hsplit : (2 * K ^ β) ^ α = (2 : ℝ) ^ α * K ^ (α * β) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (le_of_lt hK_pos) β),
        ← Real.rpow_mul (le_of_lt hK_pos), mul_comm β α]
  have hbound : K ≤ (2 : ℝ) ^ α * K ^ (α * β) := by
    rw [← hsplit]; exact hK_le.trans hpow_le
  have hK_split : K = K ^ (1 - α * β) * K ^ (α * β) := by
    rw [← Real.rpow_add hK_pos]; simp
  have hbound' : K ^ (1 - α * β) * K ^ (α * β) ≤ (2 : ℝ) ^ α * K ^ (α * β) := by
    rw [← hK_split]; exact hbound
  have hpos_tail : 0 < K ^ (α * β) := Real.rpow_pos_of_pos hK_pos (α * β)
  have hfinal : K ^ (1 - α * β) ≤ (2 : ℝ) ^ α :=
    le_of_mul_le_mul_right hbound' hpos_tail
  linarith

/-- Concrete n-0ae1491b6a §5 specialization (`α = 0.39914`, `β = 2.505`):
    exact threshold `K ≥ 2 ^ 2587` (`2587 * (1 - α*β) = 0.3991741 > 0.39914`). -/
theorem rossi_2505_lower {K m : ℝ}
    (hK : (2 : ℝ) ^ (2587 : ℝ) ≤ K) (hm0 : 0 ≤ m)
    (hent : m ≤ K ^ (3 : ℝ) → K ≤ (m + K) ^ ((39914 : ℝ) / 100000)) :
    K ^ ((2505 : ℝ) / 1000) < m := by
  have hK1 : 1 ≤ K := le_trans (Real.one_le_rpow (by norm_num) (by norm_num)) hK
  have hbig : (2 : ℝ) ^ ((39914 : ℝ) / 100000) < K ^ (1 - (39914 : ℝ) / 100000 * (2505 / 1000)) := by
    have h1 : (2 : ℝ) ^ ((39914 : ℝ) / 100000) <
        (2 : ℝ) ^ ((2587 : ℝ) * (1 - (39914 : ℝ) / 100000 * (2505 / 1000))) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ ((2587 : ℝ) * (1 - (39914 : ℝ) / 100000 * (2505 / 1000))) =
        ((2 : ℝ) ^ (2587 : ℝ)) ^ (1 - (39914 : ℝ) / 100000 * (2505 / 1000)) :=
      Real.rpow_mul (by norm_num) _ _
    have h3 : ((2 : ℝ) ^ (2587 : ℝ)) ^ (1 - (39914 : ℝ) / 100000 * (2505 / 1000)) ≤
        K ^ (1 - (39914 : ℝ) / 100000 * (2505 / 1000)) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hK (by norm_num)
    exact lt_of_lt_of_le (h2 ▸ h1) h3
  exact lower_exponent_of_entropy_bound
    (by norm_num) (by norm_num) (by norm_num) hK1 hm0 hbig hent

/-- Decay corollary matching n-0ae1491b6a §5 eq. (1):
    `K ^ 2.505 < m` and `Λ ≤ K / (3 * m)` yield `K ^ 1.505 * Λ < 1 / 3`. -/
theorem lambda_decay_of_rossi_lower {K S m : ℕ} (c : CycleData K S m)
    (hm : (K : ℝ) ^ ((2505 : ℝ) / 1000) < (m : ℝ)) :
    (K : ℝ) ^ ((1505 : ℝ) / 1000) * Lambda K S < 1 / 3 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr c.hK
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr c.hm
  have hlam : Lambda K S ≤ (K : ℝ) / (3 * (m : ℝ)) := (lambda_bounds c).2
  have h1 : (K : ℝ) ^ ((1505 : ℝ) / 1000) * Lambda K S ≤
      (K : ℝ) ^ ((1505 : ℝ) / 1000) * ((K : ℝ) / (3 * (m : ℝ))) :=
    mul_le_mul_of_nonneg_left hlam (Real.rpow_nonneg (le_of_lt hK_pos) _)
  have hpow : (K : ℝ) ^ ((1505 : ℝ) / 1000) * (K : ℝ) = (K : ℝ) ^ ((2505 : ℝ) / 1000) := by
    have heq : (2505 : ℝ) / 1000 = (1505 : ℝ) / 1000 + 1 := by norm_num
    rw [heq, Real.rpow_add hK_pos, Real.rpow_one]
  have h2 : (K : ℝ) ^ ((1505 : ℝ) / 1000) * ((K : ℝ) / (3 * (m : ℝ))) =
      (K : ℝ) ^ ((2505 : ℝ) / 1000) / (3 * (m : ℝ)) := by
    rw [← mul_div_assoc, hpow]
  have h3 : (K : ℝ) ^ ((2505 : ℝ) / 1000) / (3 * (m : ℝ)) < 1 / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact lt_of_le_of_lt (h2 ▸ h1) h3

-- =========================================================================
-- 4. Conditional asymptotic L = 2 cycle closure theorems
-- =========================================================================

/-- **Generic asymptotic `L = 2` closure theorem.**
    Any upper bound `m ≤ C₁ * K ^ E` and any lower bound `C₂ * K ^ β ≤ m`
    with `E < β` contradict each other for all
    `K ≥ max K₁ (max K₂ (⌈(C₁ / C₂) ^ (1 / (β - E))⌉₊ + 1))`. -/
theorem no_large_twoLevelCycle_of_bounds
    {C₁ C₂ E β : ℝ} {K₁ K₂ : ℕ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hEβ : E < β)
    (hUpper : ∀ K m : ℕ, K₁ ≤ K → HasTwoLevelCycle K m → (m : ℝ) ≤ C₁ * (K : ℝ) ^ E)
    (hLower : ∀ K m : ℕ, K₂ ≤ K → HasTwoLevelCycle K m → C₂ * (K : ℝ) ^ β ≤ (m : ℝ)) :
    ∃ K₀ : ℕ, ∀ K m : ℕ, K₀ ≤ K → ¬ HasTwoLevelCycle K m := by
  let K₃ : ℕ := ⌈(C₁ / C₂) ^ (1 / (β - E))⌉₊ + 1
  refine ⟨max K₁ (max K₂ K₃), ?_⟩
  intro K m hK hcyc
  have hK₁ : K₁ ≤ K := le_trans (le_max_left _ _) hK
  have hK₂ : K₂ ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hK₃ : K₃ ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK
  have hup : (m : ℝ) ≤ C₁ * (K : ℝ) ^ E := hUpper K m hK₁ hcyc
  have hlo : C₂ * (K : ℝ) ^ β ≤ (m : ℝ) := hLower K m hK₂ hcyc
  have hgap : 0 < β - E := sub_pos.mpr hEβ
  have hratio_pos : 0 < C₁ / C₂ := div_pos hC₁ hC₂
  have hlt_K : (C₁ / C₂) ^ (1 / (β - E)) < (K : ℝ) := by
    have hc : (C₁ / C₂) ^ (1 / (β - E)) ≤ (⌈(C₁ / C₂) ^ (1 / (β - E))⌉₊ : ℝ) := Nat.le_ceil _
    have hsucc : (⌈(C₁ / C₂) ^ (1 / (β - E))⌉₊ : ℝ) < (K₃ : ℝ) := by
      dsimp [K₃]; push_cast; linarith
    exact lt_of_le_of_lt hc (lt_of_lt_of_le hsucc (Nat.cast_le.mpr hK₃))
  have hpow_lt : C₁ / C₂ < (K : ℝ) ^ (β - E) := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt hratio_pos) _) hlt_K hgap
    rw [← Real.rpow_mul (le_of_lt hratio_pos), one_div_mul_cancel (ne_of_gt hgap),
        Real.rpow_one] at h
    exact h
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have hpos : 0 < K := lt_of_lt_of_le (Nat.succ_pos _) hK₃
    exact Nat.cast_pos.mpr hpos
  have hKE_pos : (0 : ℝ) < (K : ℝ) ^ E := Real.rpow_pos_of_pos hK_pos E
  have hcontra : C₁ * (K : ℝ) ^ E < C₂ * (K : ℝ) ^ β := by
    have h1 : C₁ < C₂ * (K : ℝ) ^ (β - E) := (div_lt_iff₀' hC₂).mp hpow_lt
    have h2 : C₁ * (K : ℝ) ^ E < C₂ * (K : ℝ) ^ (β - E) * (K : ℝ) ^ E :=
      mul_lt_mul_of_pos_right h1 hKE_pos
    have h3 : (K : ℝ) ^ (β - E) * (K : ℝ) ^ E = (K : ℝ) ^ β := by
      rw [← Real.rpow_add hK_pos]; simp
    calc
      C₁ * (K : ℝ) ^ E < C₂ * (K : ℝ) ^ (β - E) * (K : ℝ) ^ E := h2
      _ = C₂ * ((K : ℝ) ^ (β - E) * (K : ℝ) ^ E) := by ring
      _ = C₂ * (K : ℝ) ^ β := by rw [h3]
  linarith

/-- **Full `L = 2` closure theorem from `LinearFormBound` + `n-0ae1491b6a` §5.**
    Combines:
    - a homogeneous linear-form bound `C * K ^ (-κ) ≤ Λ(K, S)` for `K ≥ K₁`, and
    - the Subspace-Theorem entropy bound `(m ≤ K ^ 3 → K ≤ (m + K) ^ α)` for `K ≥ K₂`,
    with `κ + 1 < β`, `α * β < 1`, `1 ≤ β ≤ 3`, `0 < α`, `0 < C`. -/
theorem no_large_twoLevelCycle_of_linearForm_and_entropy
    {C κ α β : ℝ} {K₁ K₂ : ℕ}
    (hC : 0 < C) (hα : 0 < α) (hβ1 : 1 ≤ β) (hβ3 : β ≤ 3)
    (hprod : α * β < 1) (hgap : κ + 1 < β)
    (hLF : ∀ K S m : ℕ, K₁ ≤ K → IsTwoLevel K S m → C * (K : ℝ) ^ (-κ) ≤ Lambda K S)
    (hEnt : ∀ K m : ℕ, K₂ ≤ K → HasTwoLevelCycle K m →
      ((m : ℝ) ≤ (K : ℝ) ^ (3 : ℝ) → (K : ℝ) ≤ ((m : ℝ) + (K : ℝ)) ^ α)) :
    ∃ K₀ : ℕ, ∀ K m : ℕ, K₀ ≤ K → ¬ HasTwoLevelCycle K m := by
  let K₂' : ℕ := max K₂ (⌈(2 : ℝ) ^ (α / (1 - α * β))⌉₊ + 1)
  have hUpper : ∀ K m : ℕ, K₁ ≤ K → HasTwoLevelCycle K m →
      (m : ℝ) ≤ (1 / (3 * C)) * (K : ℝ) ^ (κ + 1) := by
    intro K m hK ⟨S, htwo⟩
    have hLF' : C * (K : ℝ) ^ (-κ) ≤ Lambda K S := hLF K S m hK htwo
    obtain ⟨c, _, _, _⟩ := htwo
    exact m_le_of_linear_form_bound c hC hLF'
  have hLower : ∀ K m : ℕ, K₂' ≤ K → HasTwoLevelCycle K m →
      1 * (K : ℝ) ^ β ≤ (m : ℝ) := by
    intro K m hK hcyc
    have hK₂ : K₂ ≤ K := le_trans (le_max_left _ _) hK
    have hKb : ⌈(2 : ℝ) ^ (α / (1 - α * β))⌉₊ + 1 ≤ K := le_trans (le_max_right _ _) hK
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by
      have : 1 ≤ K := le_trans (Nat.succ_pos _) hKb
      exact Nat.one_le_cast.mpr this
    have hden_pos : 0 < 1 - α * β := sub_pos.mpr hprod
    have hbase_lt : (2 : ℝ) ^ (α / (1 - α * β)) < (K : ℝ) := by
      have hc : (2 : ℝ) ^ (α / (1 - α * β)) ≤ (⌈(2 : ℝ) ^ (α / (1 - α * β))⌉₊ : ℝ) := Nat.le_ceil _
      have hs : (⌈(2 : ℝ) ^ (α / (1 - α * β))⌉₊ : ℝ) < ((⌈(2 : ℝ) ^ (α / (1 - α * β))⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact lt_of_le_of_lt hc (lt_of_lt_of_le hs (Nat.cast_le.mpr hKb))
    have hKbig : (2 : ℝ) ^ α < (K : ℝ) ^ (1 - α * β) := by
      have h := Real.rpow_lt_rpow (Real.rpow_nonneg (by norm_num) _) hbase_lt hden_pos
      rw [← Real.rpow_mul (by norm_num), div_mul_cancel₀ α (ne_of_gt hden_pos)] at h
      exact h
    have hlt := lower_exponent_of_entropy_bound hα hβ1 hβ3 hK_ge1
      (Nat.cast_nonneg m) hKbig (hEnt K m hK₂ hcyc)
    linarith
  exact no_large_twoLevelCycle_of_bounds (by positivity) (by norm_num) hgap hUpper hLower

/-- **Paper-state specialization:** exponent-two bound `κ = 1 + ε` (`0 < ε < 0.505`,
    from `n-a2d25922f4`) paired with `n-0ae1491b6a` (`α = 0.39914`, `β = 2.505`)
    excludes all sufficiently large two-level cycles (ineffective: `K₁, K₂` unknown). -/
theorem no_large_twoLevelCycle_expTwo_rossi
    {C ε : ℝ} {K₁ K₂ : ℕ}
    (hC : 0 < C) (hε_hi : ε < (505 : ℝ) / 1000)
    (hLF : ∀ K S m : ℕ, K₁ ≤ K → IsTwoLevel K S m →
      C * (K : ℝ) ^ (-(1 + ε)) ≤ Lambda K S)
    (hEnt : ∀ K m : ℕ, K₂ ≤ K → HasTwoLevelCycle K m →
      ((m : ℝ) ≤ (K : ℝ) ^ (3 : ℝ) →
        (K : ℝ) ≤ ((m : ℝ) + (K : ℝ)) ^ ((39914 : ℝ) / 100000))) :
    ∃ K₀ : ℕ, ∀ K m : ℕ, K₀ ≤ K → ¬ HasTwoLevelCycle K m :=
  no_large_twoLevelCycle_of_linearForm_and_entropy (κ := 1 + ε) (β := (2505 : ℝ) / 1000)
    hC (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) hLF hEnt

-- =========================================================================
-- 5. Effective triangle-route closure theorem (n-60c8b134ba / n-e3f7b48b75)
-- =========================================================================

/-- Abstract effective closure via the triangle count `T(K, m)`:
    if `m ≤ C₁ * K ^ E`, `C₂ * K ^ (3 - δ) ≤ T(K, m)`, and `T(K, m) ≤ C₃ * (4 * m) ^ θ`
    with `0 < θ` and `θ * E < 3 - δ`, then no two-level cycle has `K ≥ K₀`.
    (For Rhin 1987 `E = 14.3`, closing needs `θ < 3 / 14.3 ≈ 0.20979`;
     for a replayed `n-aa49d82fa1` `E = 5.053310`, closing needs `θ < 0.59367`.) -/
theorem no_large_twoLevelCycle_of_triangle_bound
    {T : ℕ → ℕ → ℝ} {C₁ C₂ C₃ E δ θ : ℝ} {K₁ K₂ : ℕ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hθ : 0 < θ)
    (hgap : θ * E < 3 - δ)
    (hUpper : ∀ K m : ℕ, K₁ ≤ K → HasTwoLevelCycle K m → (m : ℝ) ≤ C₁ * (K : ℝ) ^ E)
    (hTriLo : ∀ K m : ℕ, K₂ ≤ K → HasTwoLevelCycle K m → C₂ * (K : ℝ) ^ (3 - δ) ≤ T K m)
    (hTriHi : ∀ K m : ℕ, K₂ ≤ K → HasTwoLevelCycle K m → T K m ≤ C₃ * (4 * (m : ℝ)) ^ θ) :
    ∃ K₀ : ℕ, ∀ K m : ℕ, K₀ ≤ K → ¬ HasTwoLevelCycle K m := by
  let A : ℝ := C₃ * (4 * C₁) ^ θ
  have hA : 0 < A := mul_pos hC₃ (Real.rpow_pos_of_pos (by linarith) θ)
  let K₃ : ℕ := ⌈(A / C₂) ^ (1 / (3 - δ - θ * E))⌉₊ + 1
  refine ⟨max K₁ (max K₂ K₃), ?_⟩
  intro K m hK hcyc
  have hK₁ : K₁ ≤ K := le_trans (le_max_left _ _) hK
  have hK₂ : K₂ ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hK₃ : K₃ ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK
  have hK_pos : (0 : ℝ) < (K : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos _) hK₃)
  have hlo : C₂ * (K : ℝ) ^ (3 - δ) ≤ C₃ * (4 * (m : ℝ)) ^ θ :=
    (hTriLo K m hK₂ hcyc).trans (hTriHi K m hK₂ hcyc)
  have hup : 4 * (m : ℝ) ≤ (4 * C₁) * (K : ℝ) ^ E := by linarith [hUpper K m hK₁ hcyc]
  have hpow_up : (4 * (m : ℝ)) ^ θ ≤ ((4 * C₁) * (K : ℝ) ^ E) ^ θ :=
    Real.rpow_le_rpow (by positivity) hup (le_of_lt hθ)
  have hsplit : ((4 * C₁) * (K : ℝ) ^ E) ^ θ = (4 * C₁) ^ θ * (K : ℝ) ^ (θ * E) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (le_of_lt hK_pos) E),
        ← Real.rpow_mul (le_of_lt hK_pos), mul_comm E θ]
  have hpow_up' : (4 * (m : ℝ)) ^ θ ≤ (4 * C₁) ^ θ * (K : ℝ) ^ (θ * E) := by
    rw [hsplit] at hpow_up
    exact hpow_up
  have hcomb : C₂ * (K : ℝ) ^ (3 - δ) ≤ A * (K : ℝ) ^ (θ * E) := by
    have h := mul_le_mul_of_nonneg_left hpow_up' (le_of_lt hC₃)
    calc
      C₂ * (K : ℝ) ^ (3 - δ) ≤ C₃ * (4 * (m : ℝ)) ^ θ := hlo
      _ ≤ C₃ * ((4 * C₁) ^ θ * (K : ℝ) ^ (θ * E)) := h
      _ = A * (K : ℝ) ^ (θ * E) := by dsimp [A]; ring
  have hd_pos : 0 < 3 - δ - θ * E := sub_pos.mpr hgap
  have hlt_K : (A / C₂) ^ (1 / (3 - δ - θ * E)) < (K : ℝ) := by
    have hc : (A / C₂) ^ (1 / (3 - δ - θ * E)) ≤ (⌈(A / C₂) ^ (1 / (3 - δ - θ * E))⌉₊ : ℝ) := Nat.le_ceil _
    have hs : (⌈(A / C₂) ^ (1 / (3 - δ - θ * E))⌉₊ : ℝ) < (K₃ : ℝ) := by
      dsimp [K₃]; push_cast; linarith
    exact lt_of_le_of_lt hc (lt_of_lt_of_le hs (Nat.cast_le.mpr hK₃))
  have hpow_lt : A / C₂ < (K : ℝ) ^ (3 - δ - θ * E) := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt (div_pos hA hC₂)) _) hlt_K hd_pos
    rw [← Real.rpow_mul (le_of_lt (div_pos hA hC₂)), one_div_mul_cancel (ne_of_gt hd_pos),
        Real.rpow_one] at h
    exact h
  have hcontra : A * (K : ℝ) ^ (θ * E) < C₂ * (K : ℝ) ^ (3 - δ) := by
    have h1 : A < C₂ * (K : ℝ) ^ (3 - δ - θ * E) := (div_lt_iff₀' hC₂).mp hpow_lt
    have h2 := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hK_pos (θ * E))
    have h3 : (K : ℝ) ^ (3 - δ - θ * E) * (K : ℝ) ^ (θ * E) = (K : ℝ) ^ (3 - δ) := by
      rw [← Real.rpow_add hK_pos]; simp
    calc
      A * (K : ℝ) ^ (θ * E) < C₂ * (K : ℝ) ^ (3 - δ - θ * E) * (K : ℝ) ^ (θ * E) := h2
      _ = C₂ * ((K : ℝ) ^ (3 - δ - θ * E) * (K : ℝ) ^ (θ * E)) := by ring
      _ = C₂ * (K : ℝ) ^ (3 - δ) := by rw [h3]
  linarith

-- =========================================================================
-- 6. Upper-convergent, wrap-invariant, and partial-quotient closure
--    (n-6903635f03, paired with CycleConvergent.convergent_of_sq_le)
-- =========================================================================

/-- `log₂ 3 = log 3 / log 2`. -/
noncomputable def log2Three : ℝ := Real.log 3 / Real.log 2

/-- Express `Λ(K, S)` in terms of `log₂ 3`. -/
lemma lambda_eq_log2Three (K S : ℕ) :
    Lambda K S = ((S : ℝ) - (K : ℝ) * log2Three) * Real.log 2 := by
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  unfold Lambda log2Three
  field_simp [hlog2_ne]

/-- Every positive cycle yields an upper rational approximation `S / K > log₂ 3`
    with error bounded by `1 / (3 * log 2 * m)`. -/
theorem upper_approx_of_cycle {K S m : ℕ} (c : CycleData K S m) :
    0 < (S : ℝ) / (K : ℝ) - log2Three ∧
    (S : ℝ) / (K : ℝ) - log2Three ≤ 1 / (3 * Real.log 2 * (m : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr c.hK
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr c.hm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlam := lambda_bounds c
  rw [lambda_eq_log2Three] at hlam
  have hdiff_pos : 0 < (S : ℝ) - (K : ℝ) * log2Three := by
    by_contra h
    push Not at h
    have : ((S : ℝ) - (K : ℝ) * log2Three) * Real.log 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (le_of_lt hlog2_pos)
    linarith [hlam.1]
  have hfrac_eq : (S : ℝ) / (K : ℝ) - log2Three = ((S : ℝ) - (K : ℝ) * log2Three) / (K : ℝ) := by
    field_simp [ne_of_gt hK_pos]
  rw [hfrac_eq]
  constructor
  · exact div_pos hdiff_pos hK_pos
  · have h1 : (S : ℝ) - (K : ℝ) * log2Three ≤ (K : ℝ) / (3 * (m : ℝ)) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hlam.2
    have h2 : ((S : ℝ) - (K : ℝ) * log2Three) / (K : ℝ) ≤
        ((K : ℝ) / (3 * (m : ℝ)) / Real.log 2) / (K : ℝ) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hK_pos)
    have h3 : ((K : ℝ) / (3 * (m : ℝ)) / Real.log 2) / (K : ℝ) =
        1 / (3 * Real.log 2 * (m : ℝ)) := by
      field_simp [ne_of_gt hK_pos, ne_of_gt hm_pos, ne_of_gt hlog2_pos]
    exact h3 ▸ h2

/-- General wrap-invariant bound: if a cycle satisfies `K ^ β ≤ m` and wraps
    `r` times around `(p, q)` (`K = r * q`, `S = r * p`), then
    `r ^ β * q ^ (β - 2) * (q * (p - q * log₂ 3)) ≤ 1 / (3 * log 2)`. -/
theorem wrap_bound_of_rpow_le {K S m r p q : ℕ} {β : ℝ}
    (c : CycleData K S m) (hr : 0 < r) (hq : 0 < q)
    (hKr : K = r * q) (hSp : S = r * p)
    (hm : (K : ℝ) ^ β ≤ (m : ℝ)) :
    (r : ℝ) ^ β * (q : ℝ) ^ (β - 2) * ((q : ℝ) * ((p : ℝ) - (q : ℝ) * log2Three)) ≤
      1 / (3 * Real.log 2) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr c.hK
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr c.hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlam := (lambda_bounds c).2
  rw [lambda_eq_log2Three] at hlam
  have hdiff_le : (S : ℝ) - (K : ℝ) * log2Three ≤ (K : ℝ) / (3 * (m : ℝ) * Real.log 2) := by
    have h1 : (S : ℝ) - (K : ℝ) * log2Three ≤ (K : ℝ) / (3 * (m : ℝ)) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hlam
    have h2 : (K : ℝ) / (3 * (m : ℝ)) / Real.log 2 = (K : ℝ) / (3 * (m : ℝ) * Real.log 2) := by
      field_simp [ne_of_gt hm_pos, ne_of_gt hlog2_pos]
    exact h2 ▸ h1
  have hscaled : (K : ℝ) ^ (β - 1) * ((S : ℝ) - (K : ℝ) * log2Three) ≤
      1 / (3 * Real.log 2) := by
    have h1 : (K : ℝ) ^ (β - 1) * ((S : ℝ) - (K : ℝ) * log2Three) ≤
        (K : ℝ) ^ (β - 1) * ((K : ℝ) / (3 * (m : ℝ) * Real.log 2)) :=
      mul_le_mul_of_nonneg_left hdiff_le (Real.rpow_nonneg (le_of_lt hK_pos) _)
    have hpow : (K : ℝ) ^ (β - 1) * (K : ℝ) = (K : ℝ) ^ β := by
      conv_rhs => rw [show β = (β - 1) + 1 by ring]
      rw [Real.rpow_add hK_pos, Real.rpow_one]
    have h2 : (K : ℝ) ^ (β - 1) * ((K : ℝ) / (3 * (m : ℝ) * Real.log 2)) =
        (K : ℝ) ^ β / (3 * (m : ℝ) * Real.log 2) := by
      rw [← mul_div_assoc, hpow]
    have h3 : (K : ℝ) ^ β / (3 * (m : ℝ) * Real.log 2) ≤ 1 / (3 * Real.log 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact (h2 ▸ h1).trans h3
  have hK_eq : (K : ℝ) = (r : ℝ) * (q : ℝ) := by exact_mod_cast hKr
  have hS_eq : (S : ℝ) = (r : ℝ) * (p : ℝ) := by exact_mod_cast hSp
  have hlhs : (K : ℝ) ^ (β - 1) * ((S : ℝ) - (K : ℝ) * log2Three) =
      (r : ℝ) ^ β * (q : ℝ) ^ (β - 2) * ((q : ℝ) * ((p : ℝ) - (q : ℝ) * log2Three)) := by
    rw [hK_eq, hS_eq, Real.mul_rpow (le_of_lt hr_pos) (le_of_lt hq_pos)]
    have hr_pow : (r : ℝ) ^ (β - 1) * (r : ℝ) = (r : ℝ) ^ β := by
      conv_rhs => rw [show β = (β - 1) + 1 by ring]
      rw [Real.rpow_add hr_pos, Real.rpow_one]
    have hq_pow : (q : ℝ) ^ (β - 2) * (q : ℝ) = (q : ℝ) ^ (β - 1) := by
      conv_rhs => rw [show β - 1 = (β - 2) + 1 by ring]
      rw [Real.rpow_add hq_pos, Real.rpow_one]
    calc
      (r : ℝ) ^ (β - 1) * (q : ℝ) ^ (β - 1) *
          ((r : ℝ) * (p : ℝ) - (r : ℝ) * (q : ℝ) * log2Three)
          = ((r : ℝ) ^ (β - 1) * (r : ℝ)) * (q : ℝ) ^ (β - 1) *
              ((p : ℝ) - (q : ℝ) * log2Three) := by ring
      _ = (r : ℝ) ^ β * ((q : ℝ) ^ (β - 2) * (q : ℝ)) *
              ((p : ℝ) - (q : ℝ) * log2Three) := by rw [hr_pow, hq_pow]
      _ = (r : ℝ) ^ β * (q : ℝ) ^ (β - 2) *
              ((q : ℝ) * ((p : ℝ) - (q : ℝ) * log2Three)) := by ring
  exact hlhs ▸ hscaled

/-- At `β = 2`, the wrap invariant reads
    `r ^ 2 * q * (p - q * log₂ 3) ≤ 1 / (3 * log 2)`. -/
theorem wrap_invariant_sq {K S m r p q : ℕ}
    (c : CycleData K S m) (hr : 0 < r) (hq : 0 < q)
    (hKr : K = r * q) (hSp : S = r * p)
    (hm : (K : ℝ) ^ (2 : ℝ) ≤ (m : ℝ)) :
    (r : ℝ) ^ (2 : ℝ) * ((q : ℝ) * ((p : ℝ) - (q : ℝ) * log2Three)) ≤
      1 / (3 * Real.log 2) := by
  have h := wrap_bound_of_rpow_le c hr hq hKr hSp hm
  simpa using h

/-- If `1 / (3 * log 2) < q * (p - q * log₂ 3)`, then `r_max = 0`: no cycle
    with `m ≥ K ^ 2` can wrap any positive number of times around `(p, q)`. -/
theorem no_wrap_of_gap {p q : ℕ} (hq : 0 < q)
    (hgap : 1 / (3 * Real.log 2) < (q : ℝ) * ((p : ℝ) - (q : ℝ) * log2Three)) :
    ¬ ∃ (K S m r : ℕ) (_ : CycleData K S m),
        0 < r ∧ K = r * q ∧ S = r * p ∧ (K : ℝ) ^ (2 : ℝ) ≤ (m : ℝ) := by
  rintro ⟨K, S, m, r, c, hr, hKr, hSp, hm⟩
  have hw := wrap_invariant_sq c hr hq hKr hSp hm
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ (2 : ℝ) := Real.one_le_rpow hr1 (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hqdiff_pos : 0 < (q : ℝ) * ((p : ℝ) - (q : ℝ) * log2Three) :=
    lt_trans (by positivity) hgap
  have hle : (q : ℝ) * ((p : ℝ) - (q : ℝ) * log2Three) ≤
      (r : ℝ) ^ (2 : ℝ) * ((q : ℝ) * ((p : ℝ) - (q : ℝ) * log2Three)) := by
    nlinarith
  linarith

/-- Partial-quotient wrap bound for any exponent `β`: from the standard
    continued-fraction lower bound `1 / ((a_next + 2) * q ^ 2) < p / q - log₂ 3`,
    deduce `r ^ β * q ^ (β - 2) < (a_next + 2) / (3 * log 2)`. -/
theorem wrap_partial_quotient_bound {K S m r p q a_next : ℕ} {β : ℝ}
    (c : CycleData K S m) (hr : 0 < r) (hq : 0 < q)
    (hKr : K = r * q) (hSp : S = r * p)
    (hm : (K : ℝ) ^ β ≤ (m : ℝ))
    (hcf : 1 / (((a_next : ℝ) + 2) * (q : ℝ) ^ 2) < (p : ℝ) / (q : ℝ) - log2Three) :
    (r : ℝ) ^ β * (q : ℝ) ^ (β - 2) < ((a_next : ℝ) + 2) / (3 * Real.log 2) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have ha_pos : (0 : ℝ) < (a_next : ℝ) + 2 := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hqdiff : 1 / ((a_next : ℝ) + 2) < (q : ℝ) * ((p : ℝ) - (q : ℝ) * log2Three) := by
    have hmul := mul_lt_mul_of_pos_left hcf (by positivity : (0 : ℝ) < (q : ℝ) ^ 2)
    have hl : (q : ℝ) ^ 2 * (1 / (((a_next : ℝ) + 2) * (q : ℝ) ^ 2)) =
        1 / ((a_next : ℝ) + 2) := by field_simp [ne_of_gt hq_pos, ne_of_gt ha_pos]
    have hrr : (q : ℝ) ^ 2 * ((p : ℝ) / (q : ℝ) - log2Three) =
        (q : ℝ) * ((p : ℝ) - (q : ℝ) * log2Three) := by field_simp [ne_of_gt hq_pos]
    rw [hl, hrr] at hmul
    exact hmul
  have hw := wrap_bound_of_rpow_le c hr hq hKr hSp hm
  have hcoef_pos : 0 < (r : ℝ) ^ β * (q : ℝ) ^ (β - 2) :=
    mul_pos (Real.rpow_pos_of_pos hr_pos β) (Real.rpow_pos_of_pos hq_pos (β - 2))
  have hlt : (r : ℝ) ^ β * (q : ℝ) ^ (β - 2) * (1 / ((a_next : ℝ) + 2)) <
      1 / (3 * Real.log 2) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hqdiff hcoef_pos) hw
  have hlt' : (r : ℝ) ^ β * (q : ℝ) ^ (β - 2) / ((a_next : ℝ) + 2) <
      1 / (3 * Real.log 2) := by
    simpa [div_eq_mul_inv] using hlt
  have hfin := (div_lt_iff₀ ha_pos).mp hlt'
  have heq : 1 / (3 * Real.log 2) * ((a_next : ℝ) + 2) =
      ((a_next : ℝ) + 2) / (3 * Real.log 2) := by ring
  exact heq ▸ hfin

/-- Closed-form wrap cap at `β = 2`: `r ^ 2 < (a_next + 2) / (3 * log 2)`. -/
theorem wrap_sq_lt_partial_quotient {K S m r p q a_next : ℕ}
    (c : CycleData K S m) (hr : 0 < r) (hq : 0 < q)
    (hKr : K = r * q) (hSp : S = r * p)
    (hm : (K : ℝ) ^ (2 : ℝ) ≤ (m : ℝ))
    (hcf : 1 / (((a_next : ℝ) + 2) * (q : ℝ) ^ 2) < (p : ℝ) / (q : ℝ) - log2Three) :
    (r : ℝ) ^ (2 : ℝ) < ((a_next : ℝ) + 2) / (3 * Real.log 2) := by
  have h := wrap_partial_quotient_bound c hr hq hKr hSp hm hcf
  simpa using h

/-- Equivalence (for `γ ≥ 2`) between a uniform one-sided upper-convergent gap
    `δ ≤ q ^ γ * (p / q - log₂ 3)` and a partial-quotient growth bound
    `a_next ≤ C * q ^ (γ - 2)`, assuming the standard continued-fraction bracket
    `1 / ((a_next + 2) * q ^ 2) < p / q - log₂ 3 < 1 / (a_next * q ^ 2)`. -/
theorem one_sided_gap_iff_partial_quotient {ι : Type*}
    {p q a_next : ι → ℕ} {γ : ℝ} (hγ : 2 ≤ γ)
    (hq : ∀ i, 1 ≤ q i) (ha : ∀ i, 1 ≤ a_next i)
    (hcf_lo : ∀ i, 1 / (((a_next i : ℝ) + 2) * (q i : ℝ) ^ 2) <
      (p i : ℝ) / (q i : ℝ) - log2Three)
    (hcf_hi : ∀ i, (p i : ℝ) / (q i : ℝ) - log2Three <
      1 / ((a_next i : ℝ) * (q i : ℝ) ^ 2)) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ (q i : ℝ) ^ γ * ((p i : ℝ) / (q i : ℝ) - log2Three)) ↔
    (∃ C : ℝ, 0 < C ∧ ∀ i, (a_next i : ℝ) ≤ C * (q i : ℝ) ^ (γ - 2)) := by
  constructor
  · rintro ⟨δ, hδ, hbound⟩
    refine ⟨1 / δ, by positivity, ?_⟩
    intro i
    have hq_pos : (0 : ℝ) < (q i : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hq i))
    have ha_pos : (0 : ℝ) < (a_next i : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (ha i))
    have h1 : δ < (q i : ℝ) ^ γ * (1 / ((a_next i : ℝ) * (q i : ℝ) ^ 2)) :=
      lt_of_le_of_lt (hbound i) (mul_lt_mul_of_pos_left (hcf_hi i) (Real.rpow_pos_of_pos hq_pos γ))
    have hq_split : (q i : ℝ) ^ γ = (q i : ℝ) ^ (γ - 2) * (q i : ℝ) ^ 2 := by
      rw [← Real.rpow_two (q i : ℝ), ← Real.rpow_add hq_pos]; congr 1; ring
    have h2 : (q i : ℝ) ^ γ * (1 / ((a_next i : ℝ) * (q i : ℝ) ^ 2)) =
        (q i : ℝ) ^ (γ - 2) / (a_next i : ℝ) := by
      rw [hq_split]; field_simp [ne_of_gt hq_pos, ne_of_gt ha_pos]
    rw [h2] at h1
    have h3 : δ * (a_next i : ℝ) ≤ (q i : ℝ) ^ (γ - 2) := (le_div_iff₀ ha_pos).mp (le_of_lt h1)
    have h4 : (a_next i : ℝ) ≤ (q i : ℝ) ^ (γ - 2) / δ := (le_div_iff₀' hδ).mpr h3
    simpa [div_eq_mul_inv, mul_comm] using h4
  · rintro ⟨C, hC, hbound⟩
    refine ⟨1 / (C + 2), by positivity, ?_⟩
    intro i
    have hq1 : (1 : ℝ) ≤ (q i : ℝ) := Nat.one_le_cast.mpr (hq i)
    have hq_pos : (0 : ℝ) < (q i : ℝ) := lt_of_lt_of_le (by norm_num) hq1
    have hq_sub_ge1 : (1 : ℝ) ≤ (q i : ℝ) ^ (γ - 2) :=
      Real.one_le_rpow hq1 (by linarith)
    have ha2 : (a_next i : ℝ) + 2 ≤ (C + 2) * (q i : ℝ) ^ (γ - 2) := by
      linarith [hbound i]
    have hq_split : (q i : ℝ) ^ γ = (q i : ℝ) ^ (γ - 2) * (q i : ℝ) ^ 2 := by
      rw [← Real.rpow_two (q i : ℝ), ← Real.rpow_add hq_pos]; congr 1; ring
    have h1 : 1 / (C + 2) ≤ (q i : ℝ) ^ (γ - 2) / ((a_next i : ℝ) + 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h2 : (q i : ℝ) ^ (γ - 2) / ((a_next i : ℝ) + 2) =
        (q i : ℝ) ^ γ * (1 / (((a_next i : ℝ) + 2) * (q i : ℝ) ^ 2)) := by
      rw [hq_split]; field_simp [ne_of_gt hq_pos, (by positivity : (a_next i : ℝ) + 2 ≠ 0)]
    have h3 : (q i : ℝ) ^ γ * (1 / (((a_next i : ℝ) + 2) * (q i : ℝ) ^ 2)) <
        (q i : ℝ) ^ γ * ((p i : ℝ) / (q i : ℝ) - log2Three) :=
      mul_lt_mul_of_pos_left (hcf_lo i) (Real.rpow_pos_of_pos hq_pos γ)
    exact le_of_lt (lt_of_le_of_lt (h2 ▸ h1) h3)

/-- **Upper-convergent `L = 2` closure theorem (strict gap `γ < β`).**
    If every two-level cycle with `K ≥ K₁` wraps around an upper convergent
    `(p, q)` satisfying the one-sided gap `δ ≤ q ^ γ * (p / q - log₂ 3)`
    (`δ > 0`), and every two-level cycle with `K ≥ K₂` satisfies `K ^ β ≤ m`
    with `0 ≤ γ < β` and `2 ≤ β`, then no two-level cycle exists for any
    `K ≥ max K₁ (max K₂ (⌈(1 / (3 * δ * log 2)) ^ (1 / (β - γ))⌉₊ + 1))`.

    Note: when `γ = β`, `wrap_bound_of_rpow_le` bounds only the wrap count `r`
    (`r ^ β * δ ≤ 1 / (3 * log 2)`), not `q`. Closing all large `K` requires
    a strict gap `γ < β` (such as `γ = 2.53 < β = 2.5304`). -/
theorem no_large_twoLevelCycle_of_upper_convergent_gap
    {δ γ β : ℝ} {K₁ K₂ : ℕ}
    (hδ : 0 < δ) (hγ0 : 0 ≤ γ) (hγβ : γ < β)
    (hConv : ∀ K S m : ℕ, K₁ ≤ K → IsTwoLevel K S m →
      ∃ r p q : ℕ, 0 < r ∧ 0 < q ∧ K = r * q ∧ S = r * p ∧
        δ ≤ (q : ℝ) ^ γ * ((p : ℝ) / (q : ℝ) - log2Three))
    (hLower : ∀ K m : ℕ, K₂ ≤ K → HasTwoLevelCycle K m → (K : ℝ) ^ β ≤ (m : ℝ)) :
    ∃ K₀ : ℕ, ∀ K m : ℕ, K₀ ≤ K → ¬ HasTwoLevelCycle K m := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hgap : 0 < β - γ := sub_pos.mpr hγβ
  let B : ℝ := 1 / (3 * δ * Real.log 2)
  have hB_pos : 0 < B := by positivity
  let K₃ : ℕ := ⌈B ^ (1 / (β - γ))⌉₊ + 1
  refine ⟨max K₁ (max K₂ K₃), ?_⟩
  intro K m hK hcyc
  have hK₁ : K₁ ≤ K := le_trans (le_max_left _ _) hK
  have hK₂ : K₂ ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hK₃ : K₃ ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK
  have hm_lo : (K : ℝ) ^ β ≤ (m : ℝ) := hLower K m hK₂ hcyc
  obtain ⟨S, htwo⟩ := hcyc
  obtain ⟨r, p, q, hr, hq, hKr, hSp, hqgap⟩ := hConv K S m hK₁ htwo
  obtain ⟨c, _, _, _⟩ := htwo
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hw := wrap_bound_of_rpow_le c hr hq hKr hSp hm_lo
  have hq_step : δ * (q : ℝ) ^ (2 - γ) ≤ (q : ℝ) * ((p : ℝ) - (q : ℝ) * log2Three) := by
    have h1 := mul_le_mul_of_nonneg_right hqgap (Real.rpow_nonneg (le_of_lt hq_pos) (2 - γ))
    have hq_sum : (q : ℝ) ^ γ * ((p : ℝ) / (q : ℝ) - log2Three) * (q : ℝ) ^ (2 - γ) =
        (q : ℝ) * ((p : ℝ) - (q : ℝ) * log2Three) := by
      have hp : (q : ℝ) ^ γ * (q : ℝ) ^ (2 - γ) = (q : ℝ) ^ (2 : ℝ) := by
        rw [← Real.rpow_add hq_pos]; congr 1; ring
      calc
        (q : ℝ) ^ γ * ((p : ℝ) / (q : ℝ) - log2Three) * (q : ℝ) ^ (2 - γ)
            = ((q : ℝ) ^ γ * (q : ℝ) ^ (2 - γ)) * ((p : ℝ) / (q : ℝ) - log2Three) := by ring
        _ = (q : ℝ) ^ 2 * ((p : ℝ) / (q : ℝ) - log2Three) := by rw [hp, Real.rpow_two]
        _ = (q : ℝ) * ((p : ℝ) - (q : ℝ) * log2Three) := by field_simp [ne_of_gt hq_pos]
    exact hq_sum ▸ h1
  have hr_ge : (r : ℝ) ^ (β - γ) ≤ (r : ℝ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le hr_ge1 (by linarith)
  have hK_eq : (K : ℝ) = (r : ℝ) * (q : ℝ) := by exact_mod_cast hKr
  have hK_pow_le : δ * (K : ℝ) ^ (β - γ) ≤
      (r : ℝ) ^ β * (q : ℝ) ^ (β - 2) * ((q : ℝ) * ((p : ℝ) - (q : ℝ) * log2Three)) := by
    have hq_comb : (q : ℝ) ^ (β - 2) * (q : ℝ) ^ (2 - γ) = (q : ℝ) ^ (β - γ) := by
      rw [← Real.rpow_add hq_pos]; congr 1; ring
    have hK_split : (K : ℝ) ^ (β - γ) = (r : ℝ) ^ (β - γ) * (q : ℝ) ^ (β - γ) := by
      rw [hK_eq, Real.mul_rpow (le_of_lt hr_pos) (le_of_lt hq_pos)]
    calc
      δ * (K : ℝ) ^ (β - γ)
          = δ * ((r : ℝ) ^ (β - γ) * (q : ℝ) ^ (β - γ)) := by rw [hK_split]
      _ ≤ δ * ((r : ℝ) ^ β * (q : ℝ) ^ (β - γ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hr_ge (Real.rpow_nonneg (le_of_lt hq_pos) _))
              (le_of_lt hδ)
      _ = (r : ℝ) ^ β * (q : ℝ) ^ (β - 2) * (δ * (q : ℝ) ^ (2 - γ)) := by
            rw [← hq_comb]; ring
      _ ≤ (r : ℝ) ^ β * (q : ℝ) ^ (β - 2) * ((q : ℝ) * ((p : ℝ) - (q : ℝ) * log2Three)) :=
            mul_le_mul_of_nonneg_left hq_step
              (mul_nonneg (Real.rpow_nonneg (le_of_lt hr_pos) _) (Real.rpow_nonneg (le_of_lt hq_pos) _))
  have hK_upper : (K : ℝ) ^ (β - γ) ≤ B := by
    have hcomb : δ * (K : ℝ) ^ (β - γ) ≤ 1 / (3 * Real.log 2) := hK_pow_le.trans hw
    have h1 : (K : ℝ) ^ (β - γ) ≤ (1 / (3 * Real.log 2)) / δ := (le_div_iff₀' hδ).mpr hcomb
    have h2 : (1 / (3 * Real.log 2)) / δ = B := by
      dsimp [B]; field_simp [ne_of_gt hδ, ne_of_gt hlog2_pos]
    exact h2 ▸ h1
  have hlt_K : B ^ (1 / (β - γ)) < (K : ℝ) := by
    have hc : B ^ (1 / (β - γ)) ≤ (⌈B ^ (1 / (β - γ))⌉₊ : ℝ) := Nat.le_ceil _
    have hs : (⌈B ^ (1 / (β - γ))⌉₊ : ℝ) < (K₃ : ℝ) := by dsimp [K₃]; push_cast; linarith
    exact lt_of_le_of_lt hc (lt_of_lt_of_le hs (Nat.cast_le.mpr hK₃))
  have hB_lt : B < (K : ℝ) ^ (β - γ) := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt hB_pos) _) hlt_K hgap
    rw [← Real.rpow_mul (le_of_lt hB_pos), one_div_mul_cancel (ne_of_gt hgap),
        Real.rpow_one] at h
    exact h
  linarith

/-- **One-sided partial-quotient closure theorem.**
    Same closure directly from `a_next ≤ C * q ^ (γ - 2)` on upper convergents
    (`2 ≤ γ < β`, `C > 0`), with explicit constant `δ = 1 / (C + 2)`. -/
theorem no_large_twoLevelCycle_of_upper_partial_quotient_bound
    {C γ β : ℝ} {K₁ K₂ : ℕ}
    (hC : 0 < C) (hγ2 : 2 ≤ γ) (hγβ : γ < β)
    (hConv : ∀ K S m : ℕ, K₁ ≤ K → IsTwoLevel K S m →
      ∃ r p q a_next : ℕ, 0 < r ∧ 1 ≤ q ∧ K = r * q ∧ S = r * p ∧
        1 / (((a_next : ℝ) + 2) * (q : ℝ) ^ 2) < (p : ℝ) / (q : ℝ) - log2Three ∧
        (a_next : ℝ) ≤ C * (q : ℝ) ^ (γ - 2))
    (hLower : ∀ K m : ℕ, K₂ ≤ K → HasTwoLevelCycle K m → (K : ℝ) ^ β ≤ (m : ℝ)) :
    ∃ K₀ : ℕ, ∀ K m : ℕ, K₀ ≤ K → ¬ HasTwoLevelCycle K m := by
  have hConv' : ∀ K S m : ℕ, K₁ ≤ K → IsTwoLevel K S m →
      ∃ r p q : ℕ, 0 < r ∧ 0 < q ∧ K = r * q ∧ S = r * p ∧
        (1 / (C + 2)) ≤ (q : ℝ) ^ γ * ((p : ℝ) / (q : ℝ) - log2Three) := by
    intro K S m hK htwo
    obtain ⟨r, p, q, a_next, hr, hq1, hKr, hSp, hcf_lo, ha_ub⟩ := hConv K S m hK htwo
    have hq_pos : 0 < q := lt_of_lt_of_le Nat.zero_lt_one hq1
    have hq_r1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq1
    have hq_rpos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by norm_num) hq_r1
    have hq_sub_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (γ - 2) := Real.one_le_rpow hq_r1 (by linarith)
    have ha2 : (a_next : ℝ) + 2 ≤ (C + 2) * (q : ℝ) ^ (γ - 2) := by linarith
    have hq_split : (q : ℝ) ^ γ = (q : ℝ) ^ (γ - 2) * (q : ℝ) ^ 2 := by
      rw [← Real.rpow_two (q : ℝ), ← Real.rpow_add hq_rpos]; congr 1; ring
    have h1 : 1 / (C + 2) ≤ (q : ℝ) ^ (γ - 2) / ((a_next : ℝ) + 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h2 : (q : ℝ) ^ (γ - 2) / ((a_next : ℝ) + 2) =
        (q : ℝ) ^ γ * (1 / (((a_next : ℝ) + 2) * (q : ℝ) ^ 2)) := by
      rw [hq_split]; field_simp [ne_of_gt hq_rpos, (by positivity : (a_next : ℝ) + 2 ≠ 0)]
    have h3 : (q : ℝ) ^ γ * (1 / (((a_next : ℝ) + 2) * (q : ℝ) ^ 2)) <
        (q : ℝ) ^ γ * ((p : ℝ) / (q : ℝ) - log2Three) :=
      mul_lt_mul_of_pos_left hcf_lo (Real.rpow_pos_of_pos hq_rpos γ)
    exact ⟨r, p, q, hr, hq_pos, hKr, hSp, le_of_lt (lt_of_le_of_lt (h2 ▸ h1) h3)⟩
  exact no_large_twoLevelCycle_of_upper_convergent_gap
    (by positivity) (by linarith) hγβ hConv' hLower

/-- **Specialization to `n-c4bffea746` / `n-6903635f03` exponents:**
    `γ = 2.53 < β = 2.5304` (both `a_next ≤ C * q ^ 0.53` on upper convergents
    and the re-optimized `2.5304` lower bound enter strictly as explicit hypotheses). -/
theorem no_large_twoLevelCycle_253_vs_25304
    {C : ℝ} {K₁ K₂ : ℕ} (hC : 0 < C)
    (hConv : ∀ K S m : ℕ, K₁ ≤ K → IsTwoLevel K S m →
      ∃ r p q a_next : ℕ, 0 < r ∧ 1 ≤ q ∧ K = r * q ∧ S = r * p ∧
        1 / (((a_next : ℝ) + 2) * (q : ℝ) ^ 2) < (p : ℝ) / (q : ℝ) - log2Three ∧
        (a_next : ℝ) ≤ C * (q : ℝ) ^ ((53 : ℝ) / 100))
    (hLower : ∀ K m : ℕ, K₂ ≤ K → HasTwoLevelCycle K m →
      (K : ℝ) ^ ((25304 : ℝ) / 10000) ≤ (m : ℝ)) :
    ∃ K₀ : ℕ, ∀ K m : ℕ, K₀ ≤ K → ¬ HasTwoLevelCycle K m := by
  have hConv' : ∀ K S m : ℕ, K₁ ≤ K → IsTwoLevel K S m →
      ∃ r p q a_next : ℕ, 0 < r ∧ 1 ≤ q ∧ K = r * q ∧ S = r * p ∧
        1 / (((a_next : ℝ) + 2) * (q : ℝ) ^ 2) < (p : ℝ) / (q : ℝ) - log2Three ∧
        (a_next : ℝ) ≤ C * (q : ℝ) ^ ((253 : ℝ) / 100 - 2) := by
    have heq : (253 : ℝ) / 100 - 2 = (53 : ℝ) / 100 := by norm_num
    rw [heq]; exact hConv
  exact no_large_twoLevelCycle_of_upper_partial_quotient_bound
    hC (by norm_num) (by norm_num) hConv' hLower

end TwoLevelCycleClosure
