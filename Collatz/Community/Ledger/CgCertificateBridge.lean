import Mathlib
import Collatz.Community.Ledger.CgMobius

/-!
# Certificate bridge for the `c_g` kernel constants (lean-d lane;
`lean-9272a080082c`, notes `n-612d9239ca`, `n-d0f0d377aa`)

`CgMobius.lean` landed the continuous-`m` endpoint reduction for
`cond a b c d m = (a + b / m) / (c + d / m)` and explicitly left the
finite enumeration certificate for
`c_g = (0.832517, 0.680903, 0.378529, 0.221688)`
(`g = -2, -1, 0, 1`, rounded down) unformalized.  This file is the
certificate bridge stage of that follow-up: it packages exactly what
a finite enumeration must supply, and proves that supplying it gives
`c_g ≤ cond` in both realizable regimes, with no constant weakened.

* `cg` is the four constants as exact rationals.
* `cg_le_cond_of_mem` / `cg_le_cond_of_ge`: endpoint certificate
  inequalities `c_g ≤ cond m₁`, `c_g ≤ cond m₂` (compact interval) or
  `c_g ≤ cond m₁`, `c_g ≤ a / c` (ray, limit at infinity) imply
  `c_g ≤ cond m` throughout, via landed
  `CgMobius.min_le_cond_of_mem` / `CgMobius.min_le_cond_of_ge`.
  Denominator positivity at the endpoints and at `m` is an explicit
  certificate input.
* `cg_le_cond_realizable`: the two realizable regimes of
  `n-612d9239ca` — `sa = 2`, `m ∈ [2 + p, 3 + p]`, and `sa ≥ 3`,
  `m ≥ 3 + p` (closures of the realizable ranges; the endpoint
  inequalities at `2 + p` / `3 + p` are the limits the enumeration
  checks) — in one statement.
* `cg_le_cond_finset`: the finite-key certificate form: a finite key
  set where every key carries its regime certificate gives
  `c_g ≤ cond` at every key.  This is the exact shape the
  ~16k-configuration exact interval enumeration must discharge.
* `cg_le_leaf_ratio`: the leaf-family form, via landed
  `CgMobius.leaf_ratio_eq_cond`.

NOT claimed here: the per-key endpoint inequalities themselves.
`alpha` is rational in `p = log 2 / log 3`, so discharging them is
exact interval arithmetic over the key enumeration of
`audit/verify_thinking_c_cg_exact.py`; that remainder is delegated
separately and the gap is recorded, per the brief.  No constant is
weakened upward and none is asserted without its certificate input.
Connection: `c_g` is the proved-form half of kernel persistence
`cond_g ≥ c_g (1 - tau_g)` feeding uniform `F'`/`Lambda > 0` and
iterable `rho < 1` toward `StepOnS`/`open_steps_iff` for
`noDivergentOrbit`/`noNontrivialCycle`; supports only, neither open
step is proved and Collatz is not proved.
-/

namespace CgCertificateBridge

open CgMobius

/-- The four kernel constants `c_g`, `g = -2, -1, 0, 1`, as exact
rationals (rounded down in `n-612d9239ca`); `0` outside that range. -/
noncomputable def cg (g : ℤ) : ℝ :=
  if g = -2 then 832517 / 1000000
  else if g = -1 then 680903 / 1000000
  else if g = 0 then 378529 / 1000000
  else if g = 1 then 221688 / 1000000
  else 0

theorem cg_neg_two : cg (-2) = 832517 / 1000000 := by norm_num [cg]
theorem cg_neg_one : cg (-1) = 680903 / 1000000 := by norm_num [cg]
theorem cg_zero : cg 0 = 378529 / 1000000 := by norm_num [cg]
theorem cg_one : cg 1 = 221688 / 1000000 := by norm_num [cg]

/-- Each named constant lies in `(0, 1)`. -/
theorem cg_mem_Ioo {g : ℤ} (hg : g = -2 ∨ g = -1 ∨ g = 0 ∨ g = 1) :
    0 < cg g ∧ cg g < 1 := by
  rcases hg with rfl | rfl | rfl | rfl <;>
    simp only [cg_neg_two, cg_neg_one, cg_zero, cg_one] <;> norm_num

/-- Compact-interval certificate: endpoint inequalities at `m₁, m₂`
give `c_g ≤ cond m` for every `m ∈ [m₁, m₂]`. -/
theorem cg_le_cond_of_mem {g : ℤ} {a b c d m₁ m m₂ : ℝ}
    (hm₁ : 0 < m₁) (h₁ : m₁ ≤ m) (h₂ : m ≤ m₂)
    (hden₁ : 0 < c + d / m₁) (hden : 0 < c + d / m)
    (hden₂ : 0 < c + d / m₂)
    (hcert₁ : cg g ≤ cond a b c d m₁)
    (hcert₂ : cg g ≤ cond a b c d m₂) :
    cg g ≤ cond a b c d m :=
  le_trans (le_min hcert₁ hcert₂)
    (min_le_cond_of_mem hm₁ h₁ h₂ hden₁ hden hden₂)

/-- Ray certificate: the left-endpoint inequality and the limit
inequality `c_g ≤ a / c` give `c_g ≤ cond m` for every `m ≥ m₁`.
This is the `m → ∞` minimizer regime of the enumeration. -/
theorem cg_le_cond_of_ge {g : ℤ} {a b c d m₁ m : ℝ}
    (hm₁ : 0 < m₁) (hle : m₁ ≤ m) (hc : 0 < c)
    (hden₁ : 0 < c + d / m₁) (hden : 0 < c + d / m)
    (hcert₁ : cg g ≤ cond a b c d m₁)
    (hcertInf : cg g ≤ a / c) :
    cg g ≤ cond a b c d m :=
  le_trans (le_min hcert₁ hcertInf)
    (min_le_cond_of_ge hm₁ hle hc hden₁ hden)

/-- The two realizable regimes in one statement.  Left: `sa = 2`,
`m ∈ [2 + p, 3 + p]`, certificate at both endpoints.  Right:
`sa ≥ 3`, `m ≥ 3 + p`, certificate at `3 + p` and at the limit
`a / c`.  Either regime gives `c_g ≤ cond m`. -/
theorem cg_le_cond_realizable {g : ℤ} {a b c d p m : ℝ}
    (hp : 0 < p)
    (hregime :
      (2 + p ≤ m ∧ m ≤ 3 + p ∧
        0 < c + d / (2 + p) ∧ 0 < c + d / m ∧ 0 < c + d / (3 + p) ∧
        cg g ≤ cond a b c d (2 + p) ∧ cg g ≤ cond a b c d (3 + p)) ∨
      (3 + p ≤ m ∧ 0 < c ∧
        0 < c + d / (3 + p) ∧ 0 < c + d / m ∧
        cg g ≤ cond a b c d (3 + p) ∧ cg g ≤ a / c)) :
    cg g ≤ cond a b c d m := by
  rcases hregime with
    ⟨h₁, h₂, hden₁, hden, hden₂, hcert₁, hcert₂⟩ |
    ⟨hle, hc, hden₁, hden, hcert₁, hcertInf⟩
  · exact cg_le_cond_of_mem (by linarith) h₁ h₂ hden₁ hden hden₂
      hcert₁ hcert₂
  · exact cg_le_cond_of_ge (by linarith) hle hc hden₁ hden
      hcert₁ hcertInf

/-- Finite-key certificate form: if every key in a finite set
carries its realizable-regime certificate (coefficients and
parameter may depend on the key), then `c_g ≤ cond` at every key.
Discharging the per-key hypothesis is exactly the finite
enumeration remainder. -/
theorem cg_le_cond_finset {ι : Type*} (s : Finset ι) {g : ℤ}
    (a b c d m : ι → ℝ) {p : ℝ} (hp : 0 < p)
    (hcert : ∀ i ∈ s,
      (2 + p ≤ m i ∧ m i ≤ 3 + p ∧
        0 < c i + d i / (2 + p) ∧ 0 < c i + d i / m i ∧
        0 < c i + d i / (3 + p) ∧
        cg g ≤ cond (a i) (b i) (c i) (d i) (2 + p) ∧
        cg g ≤ cond (a i) (b i) (c i) (d i) (3 + p)) ∨
      (3 + p ≤ m i ∧ 0 < c i ∧
        0 < c i + d i / (3 + p) ∧ 0 < c i + d i / m i ∧
        cg g ≤ cond (a i) (b i) (c i) (d i) (3 + p) ∧
        cg g ≤ a i / c i)) :
    ∀ i ∈ s, cg g ≤ cond (a i) (b i) (c i) (d i) (m i) :=
  fun i hi => cg_le_cond_realizable hp (hcert i hi)

/-- Leaf-family form: a realizable-regime certificate for the leaf
coefficients gives `c_g` below the conditional good share
`∑_{good} alpha (1 + (oa - 4p) / m) / ∑ alpha (1 + (oa - 4p) / m)`,
via landed `CgMobius.leaf_ratio_eq_cond`. -/
theorem cg_le_leaf_ratio {ι : Type*} (s : Finset ι)
    (good : ι → Prop) [DecidablePred good]
    (alpha oa : ι → ℝ) {g : ℤ} {p m : ℝ} (hp : 0 < p)
    (hregime :
      (2 + p ≤ m ∧ m ≤ 3 + p ∧
        0 < (∑ i ∈ s, alpha i) +
          (∑ i ∈ s, alpha i * (oa i - 4 * p)) / (2 + p) ∧
        0 < (∑ i ∈ s, alpha i) +
          (∑ i ∈ s, alpha i * (oa i - 4 * p)) / m ∧
        0 < (∑ i ∈ s, alpha i) +
          (∑ i ∈ s, alpha i * (oa i - 4 * p)) / (3 + p) ∧
        cg g ≤ cond (∑ i ∈ s.filter good, alpha i)
          (∑ i ∈ s.filter good, alpha i * (oa i - 4 * p))
          (∑ i ∈ s, alpha i)
          (∑ i ∈ s, alpha i * (oa i - 4 * p)) (2 + p) ∧
        cg g ≤ cond (∑ i ∈ s.filter good, alpha i)
          (∑ i ∈ s.filter good, alpha i * (oa i - 4 * p))
          (∑ i ∈ s, alpha i)
          (∑ i ∈ s, alpha i * (oa i - 4 * p)) (3 + p)) ∨
      (3 + p ≤ m ∧ 0 < ∑ i ∈ s, alpha i ∧
        0 < (∑ i ∈ s, alpha i) +
          (∑ i ∈ s, alpha i * (oa i - 4 * p)) / (3 + p) ∧
        0 < (∑ i ∈ s, alpha i) +
          (∑ i ∈ s, alpha i * (oa i - 4 * p)) / m ∧
        cg g ≤ cond (∑ i ∈ s.filter good, alpha i)
          (∑ i ∈ s.filter good, alpha i * (oa i - 4 * p))
          (∑ i ∈ s, alpha i)
          (∑ i ∈ s, alpha i * (oa i - 4 * p)) (3 + p) ∧
        cg g ≤ (∑ i ∈ s.filter good, alpha i) /
          (∑ i ∈ s, alpha i))) :
    cg g ≤ (∑ i ∈ s.filter good, alpha i * (1 + (oa i - 4 * p) / m)) /
        (∑ i ∈ s, alpha i * (1 + (oa i - 4 * p) / m)) := by
  rw [leaf_ratio_eq_cond s good alpha oa p m]
  exact cg_le_cond_realizable hp hregime

end CgCertificateBridge
