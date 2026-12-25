import Mathlib
import Collatz.Community.Ledger.MergingCoefficientAssembly
import Collatz.Community.Ledger.OffsetExtension

/-!
# Kappa regime classification for the offset-clock merging coefficient
(delegate lean-e1d44561fd4e; note `n-7329de4b28`)

Parameters in the form of the delegate goal: deadline offset
`u : ℤ` (higher arm deadline minus lower arm deadline) and effective
height advantage `Aeff : ℝ` of the higher arm (in `n-7329de4b28`,
`Aeff = mu * log 3` at `theta = 0`, `mu = |m|`).  The exact
classification is the trichotomy

* **regime 1** `u ≤ 0` and `0 ≤ Aeff`: `kappa = 1`;
* **regime 2** `0 < u` and `u * log 2 ≤ Aeff`: `kappa = 2 ^ u`;
* **regime 3** otherwise: phase-dependent — no constant value is
  claimed; the assembly conclusion is only
  `J H - kappa H * C → 0` with `kappa H` bounded
  (`MergingCoefficientAssembly.merging_assembly`).

The regimes are mutually exclusive and exhaustive
(`regime_trichotomy`); regime 1 must be read before regime 2, since
for `u < 0 ≤ Aeff` both `u ≤ 0` and `u * log 2 ≤ Aeff` hold but the
value is `1`, not `2 ^ u` (`regime_one_not_two` records the
distinction at the level of the hypotheses).  That regime 3 is
genuinely phase-dependent in general is the paper example of
`n-7329de4b28` (`m = beta = theta = 0`, `u = 1`:
`J_H / W_H = W_{H+1} / W_H`, ratio `2` infinitely often and
`≤ 2 - c` infinitely often); that example is not formalized here and
no non-convergence is claimed in Lean.

At word level the two constant regimes are the landed
`OffsetExtension` theorems, restated here in `(u, Aeff)` form:
`Eoff_eq_Estd_of_regime_one` (deadline of the higher arm no later:
`La ≤ Lb`) and `Eoff_eq_pow_mul_Estd_of_regime_two`
(`Lb ≤ La`, `2 ^ (La - Lb) ≤ 3 ^ m`, merged prefix surviving).
The assembly corollaries `limit_of_regime_one` /
`limit_of_regime_two` then give the plain limits `C` and `2 ^ u * C`
from `merging_assembly_of_kappa_eq`, with the same explicit analytic
hypotheses as there.  Nothing about `S`, `StepOnS`, callbacks or
ChartAsk is claimed.
-/

namespace KappaRegime

open Filter Topology

/-- The three kappa regimes of `n-7329de4b28`, as predicates on the
deadline offset `u` and effective height advantage `Aeff`. -/
inductive Regime (u : ℤ) (Aeff : ℝ) : Prop
  | one : u ≤ 0 → 0 ≤ Aeff → Regime u Aeff
  | two : 0 < u → (u : ℝ) * Real.log 2 ≤ Aeff → Regime u Aeff
  | phase : ¬ (u ≤ 0 ∧ 0 ≤ Aeff) →
      ¬ (0 < u ∧ (u : ℝ) * Real.log 2 ≤ Aeff) → Regime u Aeff

/-- Every `(u, Aeff)` lies in exactly one regime, in the sense that
the three defining conditions are exhaustive and pairwise exclusive. -/
theorem regime_trichotomy (u : ℤ) (Aeff : ℝ) :
    (u ≤ 0 ∧ 0 ≤ Aeff)
      ∨ (0 < u ∧ (u : ℝ) * Real.log 2 ≤ Aeff)
      ∨ (¬ (u ≤ 0 ∧ 0 ≤ Aeff)
        ∧ ¬ (0 < u ∧ (u : ℝ) * Real.log 2 ≤ Aeff)) := by
  by_cases h1 : u ≤ 0 ∧ 0 ≤ Aeff
  · exact Or.inl h1
  by_cases h2 : 0 < u ∧ (u : ℝ) * Real.log 2 ≤ Aeff
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- Regimes 1 and 2 are disjoint (the `u ≤ 0` / `0 < u` split is what
makes the value `1`, not `2 ^ u`, when `u < 0 ≤ Aeff`). -/
theorem regime_one_not_two {u : ℤ} {Aeff : ℝ}
    (h1 : u ≤ 0 ∧ 0 ≤ Aeff)
    (h2 : 0 < u ∧ (u : ℝ) * Real.log 2 ≤ Aeff) : False := by
  have h1' := h1.1
  have h2' := h2.1
  omega

/-- Regime 1 at word level: higher-arm deadline no later than the
lower arm's (`La ≤ Lb`) gives `Eoff = Estd`, i.e. `kappa = 1`
(landed `OffsetExtension.Eoff_eq_Estd_of_le`). -/
theorem Eoff_eq_Estd_of_regime_one {La Lb t o m : ℕ} (h : La ≤ Lb) :
    CollatzConjecture.OffsetExtension.Eoff La Lb t o m
      = CollatzConjecture.OffsetExtension.Estd Lb t o :=
  CollatzConjecture.OffsetExtension.Eoff_eq_Estd_of_le h

/-- Regime 2 at word level: `Lb ≤ La`, `2 ^ (La - Lb) ≤ 3 ^ m`
(integer form of `(La - Lb) * log 2 ≤ m * log 3`) and merged-prefix
survival `2 ^ t < 3 ^ o` give `Eoff = 2 ^ (La - Lb) * Estd`, i.e.
`kappa = 2 ^ u` for `u = La - Lb`
(landed `OffsetExtension.Eoff_eq_pow_mul_Estd`). -/
theorem Eoff_eq_pow_mul_Estd_of_regime_two {La Lb t o m : ℕ}
    (h : Lb ≤ La) (hm : 2 ^ (La - Lb) ≤ 3 ^ m) (hsurv : 2 ^ t < 3 ^ o) :
    CollatzConjecture.OffsetExtension.Eoff La Lb t o m
      = 2 ^ (La - Lb) * CollatzConjecture.OffsetExtension.Estd Lb t o :=
  CollatzConjecture.OffsetExtension.Eoff_eq_pow_mul_Estd h hm hsurv

/-- Regime 1 assembly corollary: constant `kappa = 1` gives the plain
merging coefficient limit `J H → C`, under the explicit analytic
hypotheses of `merging_assembly_of_kappa_eq`. -/
theorem limit_of_regime_one {ι : Type*}
    (a eps : ℕ → ι → ℝ) (r : ℕ → ℝ) (C : ℝ)
    (g : ι → ℝ) (M : ℝ) (hM : 0 ≤ M) (J : ℕ → ℝ)
    (hJ : ∀ H, J H = (∑' i, a H i * (1 + eps H i)) + r H)
    (ha_sum : Tendsto (fun H => ∑' i, a H i) atTop (𝓝 C))
    (ha_bound : ∀ H i, |a H i| ≤ g i) (hg : Summable g)
    (heps_bound : ∀ H i, |eps H i| ≤ M)
    (heps_lim : ∀ i, Tendsto (fun H => eps H i) atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto J atTop (𝓝 C) := by
  simpa using MergingCoefficientAssembly.merging_assembly_of_kappa_eq
    a eps r C 1 g M hM J hJ ha_sum ha_bound hg heps_bound heps_lim hr

/-- Regime 2 assembly corollary: constant `kappa = 2 ^ u` gives the
plain limit `J H → 2 ^ u * C`, under the same explicit hypotheses. -/
theorem limit_of_regime_two {ι : Type*} (u : ℕ)
    (a eps : ℕ → ι → ℝ) (r : ℕ → ℝ) (C : ℝ)
    (g : ι → ℝ) (M : ℝ) (hM : 0 ≤ M) (J : ℕ → ℝ)
    (hJ : ∀ H, J H = (∑' i, a H i * ((2 : ℝ) ^ u + eps H i)) + r H)
    (ha_sum : Tendsto (fun H => ∑' i, a H i) atTop (𝓝 C))
    (ha_bound : ∀ H i, |a H i| ≤ g i) (hg : Summable g)
    (heps_bound : ∀ H i, |eps H i| ≤ M)
    (heps_lim : ∀ i, Tendsto (fun H => eps H i) atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto J atTop (𝓝 ((2 : ℝ) ^ u * C)) :=
  MergingCoefficientAssembly.merging_assembly_of_kappa_eq
    a eps r C ((2 : ℝ) ^ u) g M hM J hJ ha_sum ha_bound hg
    heps_bound heps_lim hr

end KappaRegime
