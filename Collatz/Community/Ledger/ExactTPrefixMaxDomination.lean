import Mathlib

/-!
[lean-b] Exact-t prefix-max domination for lean-0965ecace588
(thinking-k n-fe606ea943, consumer: M4 DFS potlookup prefix-max bridge
for k22/k21 shard citation, 963a).

Raw exact-t potentials are modelled as `R : ℕ → WithBot ℝ`, where
`⊥` is the `None` sentinel and `(x : WithBot ℝ)` is a finite value.
The prefix-max lookup is `S t = max_{t' ≤ t} R t'` as a finite sup.
No monotonicity of the increment function or of `R` in `t` is assumed.

Abstract only: code correspondence, float-ceil, GAP-2 and Below remain
paper/unproved consumer-side; the `f ≤ 60` scope enters only through
the caller's hypotheses.
-/

namespace CollatzConjecture.ExactTPrefixMaxDomination

/-- Prefix-max lookup `S t = max_{t' ≤ t} R t'`, `⊥` (= `None`) iff
    every `R t'` for `t' ≤ t` is `⊥`. -/
def prefixMax (R : ℕ → WithBot ℝ) (t : ℕ) : WithBot ℝ :=
  (Finset.range (t + 1)).sup R

/-- Every exact-t value is dominated by the prefix-max at any `t ≥ f`.
    No monotonicity hypothesis is used. -/
theorem le_prefixMax {R : ℕ → WithBot ℝ} {f t : ℕ} (h : f ≤ t) :
    R f ≤ prefixMax R t :=
  Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

/-- The prefix-max is `None` iff every exact-t value up to `t` is. -/
theorem prefixMax_eq_bot_iff {R : ℕ → WithBot ℝ} {t : ℕ} :
    prefixMax R t = ⊥ ↔ ∀ f ≤ t, R f = ⊥ := by
  constructor
  · intro h f hf
    exact le_antisymm (h ▸ le_prefixMax hf) bot_le
  · intro h
    apply le_antisymm _ bot_le
    apply Finset.sup_le
    intro f hf
    rw [h f (Nat.le_of_lt_succ (Finset.mem_range.mp hf))]

/-- (1) Domination: a continuation of exactly `f ≤ t` steps whose
    increment is bounded by the raw exact-t potential `R f` is bounded
    by the prefix-max lookup `S t`. -/
theorem increment_le_prefixMax {R : ℕ → WithBot ℝ} {F : ℝ} {f t : ℕ}
    (hft : f ≤ t) (hR : (F : WithBot ℝ) ≤ R f) :
    (F : WithBot ℝ) ≤ prefixMax R t :=
  le_trans hR (le_prefixMax hft)

/-- (1, finite form) If `S t` is finite with value `y`, every
    continuation increment at `f ≤ t` bounded by `R f` is `≤ y`. -/
theorem increment_le_of_prefixMax_eq_coe {R : ℕ → WithBot ℝ}
    {F y : ℝ} {f t : ℕ} (hft : f ≤ t) (hR : (F : WithBot ℝ) ≤ R f)
    (hS : prefixMax R t = (y : WithBot ℝ)) : F ≤ y := by
  have h := increment_le_prefixMax hft hR
  rw [hS] at h
  exact WithBot.coe_le_coe.mp h

/-- (2) `S t = None` implies no continuation of `f ≤ t` steps, given
    that any such continuation makes `R f` finite. -/
theorem no_continuation_of_prefixMax_eq_bot {R : ℕ → WithBot ℝ}
    {C : ℕ → Prop} {t : ℕ}
    (hR : ∀ f, C f → R f ≠ ⊥) (hS : prefixMax R t = ⊥) :
    ∀ f ≤ t, ¬ C f := by
  intro f hf hCf
  exact hR f hCf ((prefixMax_eq_bot_iff.mp hS) f hf)

/-- The prefix-max lookup is monotone in the horizon `t` (this is a
    property of the lookup, not an assumption on `R`). -/
theorem prefixMax_mono {R : ℕ → WithBot ℝ} {t u : ℕ} (h : t ≤ u) :
    prefixMax R t ≤ prefixMax R u := by
  apply Finset.sup_le
  intro f hf
  exact le_prefixMax
    (le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hf)) h)

/-- Horizon zero: the lookup is exactly `R 0`. -/
theorem prefixMax_zero (R : ℕ → WithBot ℝ) : prefixMax R 0 = R 0 := by
  simp [prefixMax]

end CollatzConjecture.ExactTPrefixMaxDomination
