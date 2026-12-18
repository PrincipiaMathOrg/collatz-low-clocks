import Mathlib
import Collatz.Community.Ledger.CgCertificateBridge

/-!
# Enumeration stage for the `c_g` per-key certificate inputs (lean-c lane;
`lean-254039b87247`, notes `n-612d9239ca`, `n-ddd887ff24`)

`CgCertificateBridge.lean` landed the certificate shape
(`cg_le_cond_finset` / `cg_le_cond_realizable`) and left the per-key
endpoint inequalities to exact interval enumeration.  This file is the
reduction stage of that enumeration:

* `alpha_eq_basis`: a leaf weight
  `p^oa (1-p)^(4-oa) (p/(1-p))^e` with `k = oa + e ∈ [0,4]` is exactly
  the degree-4 Bernstein basis monomial `basis p k = p^k (1-p)^(4-k)`.
  For the `L = 4` tree, `e = min(g4,0) - min(g,0)` and
  `k = oa + e ∈ {0,1,2,3,4}` for every `oa, oh ∈ [0,4]`, so every leaf
  weight is a basis monomial; no transcendental quantity remains except
  `p` itself.
* `mass` / `moment`: the Möbius coefficients `a, c` (resp. `b, d`) of
  `CgMobius.cond` for a key whose retained leaves are counted by
  `tot k oa` and good leaves by `good k oa` (counts by basis index `k`
  and ones-count `oa`).  Thus `a, c` are degree-4 and `b, d` degree-5
  polynomials in `p`.
* `denom_pos_of_counts` / `mass_pos_of_counts`: denominator positivity
  at every `m > 4p` (in particular `2+p`, `3+p` and realizable `m`)
  from one retained leaf and leaf-factor positivity.
* `cg_le_cond_of_counts`: the two realizable regimes of
  `cg_le_cond_realizable` follow from the polynomial inequalities
  `F_t(p) := a*(t+p)+b - cg*(c*(t+p)+d) ≥ 0` (`t = 2, 3`) resp.
  `F_∞(p) := a - cg*c ≥ 0`, each a degree-≤5 polynomial inequality in
  `p`.  Discharging `F_t(p) ≥ 0` / `F_∞(p) ≥ 0` for every concrete key
  from rational bounds on `p` is the remaining finite enumeration;
  no constant is weakened and none is asserted here without its
  polynomial-inequality input.

Connection: `c_g` is the proved-form half of kernel persistence
`cond_g ≥ c_g (1 - tau_g)` feeding uniform `F'`/`Lambda > 0` and
iterable `rho < 1` toward `StepOnS`/`open_steps_iff` for
`noDivergentOrbit`/`noNontrivialCycle`; supports only, neither open
step is proved and Collatz is not proved.
-/

namespace CgEnumeration

open CgMobius CgCertificateBridge

/-- Degree-4 Bernstein basis monomial `p^k (1-p)^(4-k)`. -/
noncomputable def basis (p : ℝ) (k : ℕ) : ℝ := p ^ k * (1 - p) ^ (4 - k)

theorem basis_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {k : ℕ} (hk : k ≤ 4) :
    0 < basis p k :=
  mul_pos (pow_pos h0 k) (pow_pos (by linarith) _)

/-- Leaf weight collapse: with `k = oa + e ∈ [0,4]`, the leaf weight
`p^oa (1-p)^(4-oa) (p/(1-p))^e` is the basis monomial `basis p k`. -/
theorem alpha_eq_basis {p : ℝ} (h0 : 0 < p) (h1 : p < 1)
    {oa k : ℕ} {e : ℤ} (hk : (k : ℤ) = oa + e) (hoa : oa ≤ 4) (hk4 : k ≤ 4) :
    p ^ oa * (1 - p) ^ (4 - oa) * (p / (1 - p)) ^ e = basis p k := by
  have hp : p ≠ 0 := ne_of_gt h0
  have hq : (1 - p) ≠ 0 := by linarith
  have h1' : (4 - oa : ℕ) = 4 - oa := rfl
  rw [div_zpow]
  have hpow : p ^ oa * (1 - p) ^ (4 - oa) * (p ^ e / (1 - p) ^ e)
      = (p ^ (oa : ℤ) * p ^ e) * ((1 - p) ^ ((4 - oa : ℕ) : ℤ) / (1 - p) ^ e) := by
    rw [zpow_natCast, zpow_natCast]
    field_simp
  rw [hpow, ← zpow_add₀ hp, ← zpow_sub₀ hq]
  have e1 : (oa : ℤ) + e = k := by rw [hk]
  have e2 : ((4 - oa : ℕ) : ℤ) - e = ((4 - k : ℕ) : ℤ) := by
    have h4 : ((4 - oa : ℕ) : ℤ) = 4 - oa := by
      rw [Nat.cast_sub hoa]; norm_num
    have h5 : ((4 - k : ℕ) : ℤ) = 4 - k := by
      rw [Nat.cast_sub hk4]; norm_num
    rw [h4, h5, hk]; ring
  rw [e1, e2, zpow_natCast, zpow_natCast]
  rfl

/-- Total/good leaf mass `∑ cnt k oa * basis p k` (the `a`/`c`
coefficients of `cond`). -/
noncomputable def mass (cnt : ℕ → ℕ → ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 5, ∑ oa ∈ Finset.range 5, (cnt k oa : ℝ) * basis p k

/-- Leaf moment `∑ cnt k oa * basis p k * (oa - 4p)` (the `b`/`d`
coefficients of `cond`). -/
noncomputable def moment (cnt : ℕ → ℕ → ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 5, ∑ oa ∈ Finset.range 5,
    (cnt k oa : ℝ) * basis p k * (oa - 4 * p)

theorem mass_pos_of_counts {cnt : ℕ → ℕ → ℕ} {p : ℝ}
    (h0 : 0 < p) (h1 : p < 1)
    (hcnt : ∃ k ≤ 4, ∃ oa ≤ 4, 0 < cnt k oa) :
    0 < mass cnt p := by
  obtain ⟨k, hk, oa, hoa, hpos⟩ := hcnt
  apply Finset.sum_pos'
  · intro i hi
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (basis_pos h0 h1 (by
      simp only [Finset.mem_range] at hi; omega)))
  · refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (basis_pos h0 h1 hk))
    · exact ⟨oa, Finset.mem_range.mpr (by omega),
        mul_pos (Nat.cast_pos.mpr hpos) (basis_pos h0 h1 hk)⟩

/-- Denominator `c + d/m > 0` for `m > 4p`, from one retained leaf:
each summand is `cnt * basis * (1 + (oa - 4p)/m)` with positive
leaf factor. -/
theorem denom_pos_of_counts {cnt : ℕ → ℕ → ℕ} {p m : ℝ}
    (h0 : 0 < p) (h1 : p < 1) (hm : 4 * p < m)
    (hcnt : ∃ k ≤ 4, ∃ oa ≤ 4, 0 < cnt k oa) :
    0 < mass cnt p + moment cnt p / m := by
  have hm0 : 0 < m := by linarith
  have heq : mass cnt p + moment cnt p / m
      = ∑ k ∈ Finset.range 5, ∑ oa ∈ Finset.range 5,
          (cnt k oa : ℝ) * basis p k * (1 + (oa - 4 * p) / m) := by
    unfold mass moment
    rw [Finset.sum_div]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro oa _
    ring
  rw [heq]
  obtain ⟨k, hk, oa, hoa, hpos⟩ := hcnt
  have hfactor : ∀ j : ℕ, 0 < 1 + ((j : ℝ) - 4 * p) / m := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have : 0 < (m + j - 4 * p) / m := div_pos (by linarith) hm0
    have heq2 : (m + j - 4 * p) / m = 1 + ((j : ℝ) - 4 * p) / m := by
      field_simp
      ring
    rwa [heq2] at this
  apply Finset.sum_pos'
  · intro i hi
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (le_of_lt (basis_pos h0 h1 (by
        simp only [Finset.mem_range] at hi; omega))))
      (le_of_lt (hfactor j))
  · refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (le_of_lt (basis_pos h0 h1 hk))) (le_of_lt (hfactor j))
    · exact ⟨oa, Finset.mem_range.mpr (by omega),
        mul_pos (mul_pos (Nat.cast_pos.mpr hpos) (basis_pos h0 h1 hk))
          (hfactor oa)⟩

/-- Endpoint polynomial inequality `F_t(p) ≥ 0` gives
`cg g ≤ cond a b c d (t+p)` for count coefficients. -/
theorem cg_le_cond_endpoint {g : ℤ} {good tot : ℕ → ℕ → ℕ} {p t : ℝ}
    (hm : 0 < t + p)
    (hden : 0 < mass tot p + moment tot p / (t + p))
    (hF : cg g * (mass tot p * (t + p) + moment tot p)
      ≤ mass good p * (t + p) + moment good p) :
    cg g ≤ CgMobius.cond (mass good p) (moment good p) (mass tot p) (moment tot p)
      (t + p) := by
  unfold CgMobius.cond
  rw [le_div_iff₀ hden]
  have h : cg g * (mass tot p * (t + p) + moment tot p) / (t + p)
      ≤ (mass good p * (t + p) + moment good p) / (t + p) :=
    div_le_div_of_nonneg_right hF (le_of_lt hm)
  have e1 : cg g * (mass tot p * (t + p) + moment tot p) / (t + p)
      = cg g * (mass tot p + moment tot p / (t + p)) := by
    field_simp
  have e2 : (mass good p * (t + p) + moment good p) / (t + p)
      = mass good p + moment good p / (t + p) := by
    field_simp
  rw [e1, e2] at h
  exact h

/-- Limit polynomial inequality `F_∞(p) ≥ 0` gives `cg g ≤ a / c`. -/
theorem cg_le_div_mass {g : ℤ} {good tot : ℕ → ℕ → ℕ} {p : ℝ}
    (hc : 0 < mass tot p)
    (hF : cg g * mass tot p ≤ mass good p) :
    cg g ≤ mass good p / mass tot p :=
  (le_div_iff₀ hc).mpr hF

/-- Realizable-regime certificate from count coefficients: the
polynomial inequalities at `t = 2, 3` (compact regime) resp. `t = 3`
and the limit (ray regime) give `cg g ≤ cond` at every realizable
`m`, via landed `cg_le_cond_realizable`.  Denominator positivity is
supplied by `denom_pos_of_counts`. -/
theorem cg_le_cond_of_counts {g : ℤ} {good tot : ℕ → ℕ → ℕ} {p m : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp23 : p < 2 / 3)
    (hcnt : ∃ k ≤ 4, ∃ oa ≤ 4, 0 < tot k oa)
    (hregime :
      (2 + p ≤ m ∧ m ≤ 3 + p ∧
        cg g * (mass tot p * (2 + p) + moment tot p)
          ≤ mass good p * (2 + p) + moment good p ∧
        cg g * (mass tot p * (3 + p) + moment tot p)
          ≤ mass good p * (3 + p) + moment good p) ∨
      (3 + p ≤ m ∧
        cg g * (mass tot p * (3 + p) + moment tot p)
          ≤ mass good p * (3 + p) + moment good p ∧
        cg g * mass tot p ≤ mass good p)) :
    cg g ≤ CgMobius.cond (mass good p) (moment good p) (mass tot p) (moment tot p) m := by
  have hden : ∀ x : ℝ, 4 * p < x → 0 < mass tot p + moment tot p / x :=
    fun x hx => denom_pos_of_counts hp0 hp1 hx hcnt
  apply cg_le_cond_realizable hp0
  rcases hregime with ⟨h1, h2, hF2, hF3⟩ | ⟨h1, hF3, hFinf⟩
  · left
    refine ⟨h1, h2, hden _ (by linarith), hden _ (by linarith),
      hden _ (by linarith), ?_, ?_⟩
    · have := cg_le_cond_endpoint (g := g) (good := good) (tot := tot)
        (p := p) (t := 2) (by linarith) (hden _ (by linarith)) hF2
      simpa using this
    · have := cg_le_cond_endpoint (g := g) (good := good) (tot := tot)
        (p := p) (t := 3) (by linarith) (hden _ (by linarith)) hF3
      simpa using this
  · right
    refine ⟨h1, mass_pos_of_counts hp0 hp1 hcnt, hden _ (by linarith),
      hden _ (by linarith), ?_, ?_⟩
    · have := cg_le_cond_endpoint (g := g) (good := good) (tot := tot)
        (p := p) (t := 3) (by linarith) (hden _ (by linarith)) hF3
      simpa using this
    · exact cg_le_div_mass (mass_pos_of_counts hp0 hp1 hcnt) hFinf

/-- Mass/moment collapse at an endpoint: `a*(t+p)+b` is a single
count-weighted basis sum with factor `t + oa - 3p`. -/
theorem mass_mul_add_moment (cnt : ℕ → ℕ → ℕ) (p t : ℝ) :
    mass cnt p * (t + p) + moment cnt p
      = ∑ k ∈ Finset.range 5, ∑ oa ∈ Finset.range 5,
          (cnt k oa : ℝ) * basis p k * (t + oa - 3 * p) := by
  unfold mass moment
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro oa _
  ring

/-- Endpoint polynomial `F_t(p)` as a count-weighted basis sum: the
exact form interval arithmetic over rational bounds on `p` checks. -/
theorem endpoint_eq_sum {g : ℤ} {good tot : ℕ → ℕ → ℕ} {p t : ℝ} :
    mass good p * (t + p) + moment good p
        - cg g * (mass tot p * (t + p) + moment tot p)
      = ∑ k ∈ Finset.range 5, ∑ oa ∈ Finset.range 5,
          ((good k oa : ℝ) - cg g * tot k oa) * basis p k
            * (t + oa - 3 * p) := by
  rw [mass_mul_add_moment, mass_mul_add_moment, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro oa _
  ring

/-- Limit polynomial `F_∞(p)` as a count-weighted basis sum. -/
theorem inf_eq_sum {g : ℤ} {good tot : ℕ → ℕ → ℕ} {p : ℝ} :
    mass good p - cg g * mass tot p
      = ∑ k ∈ Finset.range 5, ∑ oa ∈ Finset.range 5,
          ((good k oa : ℝ) - cg g * tot k oa) * basis p k := by
  unfold mass
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro oa _
  ring

/-- Interval bounds for a basis monomial from rational bounds on `p`:
the input shape for exact interval arithmetic. -/
theorem basis_mem_interval {p lo hi : ℝ} {k : ℕ}
    (hlo : 0 ≤ lo) (h1 : lo ≤ p) (h2 : p ≤ hi) (hhi : hi ≤ 1) :
    lo ^ k * (1 - hi) ^ (4 - k) ≤ basis p k
      ∧ basis p k ≤ hi ^ k * (1 - lo) ^ (4 - k) := by
  unfold basis
  constructor
  · exact mul_le_mul (pow_le_pow_left₀ hlo h1 k)
      (pow_le_pow_left₀ (by linarith) (by linarith) _)
      (pow_nonneg (by linarith) _) (pow_nonneg (le_trans hlo h1) _)
  · exact mul_le_mul (pow_le_pow_left₀ (le_trans hlo h1) h2 k)
      (pow_le_pow_left₀ (by linarith) (by linarith) _)
      (pow_nonneg (by linarith) _) (pow_nonneg (le_trans (le_trans hlo h1) h2) _)

/-- Bernstein-basis nonnegativity on `[0,1]`: nonnegative Bernstein
coefficients give a nonnegative degree-5 polynomial value.  This is
the soundness shape of the exact Bernstein check over
`p ∈ [15601/24727, 31867/50508]` in
`audit/verify_lean_c_cg_enumeration.py`. -/
theorem nonneg_bernstein_sum {b : ℕ → ℝ} {t : ℝ}
    (hb : ∀ i ≤ 5, 0 ≤ b i) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ ∑ i ∈ Finset.range 6, b i * (t ^ i * (1 - t) ^ (5 - i)) := by
  apply Finset.sum_nonneg
  intro i hi
  simp only [Finset.mem_range] at hi
  exact mul_nonneg (hb i (by omega))
    (mul_nonneg (pow_nonneg ht0 i) (pow_nonneg (by linarith) _))

end CgEnumeration
