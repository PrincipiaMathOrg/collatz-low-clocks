import Collatz.Community.Ledger.ConsistentFiberDP

/-!
# Consistent-fiber MDP soundness induction (subsolution form)

Extension of `Collatz/Community/Ledger/ConsistentFiberDP.lean` (part
`lean-948d3a8e0457`): the finite-horizon soundness induction stated for an
arbitrary subsolution `V`, with terminal union fallback and escape
successors. Design sources: notes `n-a6555990ca` (reduced pair states,
terminal union fallback, product term excluded) and `n-c4be19608d` §2/§4
(adversary-min over consistent tuples in fibers, shared fair coin, weak
duality; the infinite-horizon vanishing condition is not needed at finite
horizon, where soundness is the induction below).

Statement. Let `V : ℕ → A → ℝ` satisfy

* terminal domination: `V 0 (fiber s) ≤ payoff s` for every exact state
  `s`. The intended terminal value is the union fallback
  `Φ a = max 0 (uLo a + uUp a - 1)` built from conditional marginal
  subsolutions `uLo`, `uUp`; the hypothesis is exactly
  `Φ (fiber s) ≤ payoff s`. No product term `uLo a * uUp a` occurs: the
  product lower bound for `P(both)` is not valid under coupling and is
  excluded.
* step subsolution inequality at every exact state `s`:
  `V (h+1) (fiber s) ≤ (V h (fiber (step s false)) + V h (fiber (step s true))) / 2`.
  Because this is quantified over all exact states, successors that
  escape the nominal box are covered: their escape credit is precisely
  the value `V h (fiber (step s b))`, which the inequality requires the
  certificate to supply. No free escape mass is credited.

Then `V h (fiber s) ≤ exactValue step payoff h s` at every finite horizon
`h`, by induction on `h`.

Scope limits (unchanged from the base module): this is an abstract
statement over parameters `(S, A, fiber, step, payoff)`. It does not
instantiate the six-pair `(e, M)` certificate instances, does not
generate bins, does not prove successor-superset inclusions, and does
not evaluate any numeric `P(both)` bound. The landed adversary-min DP
`fiberDP` itself satisfies the step inequality
(`fiberDP_step_le_average`), recovering `fiberDP_le_exactValue` as the
subsolution instance with `V = fiberDP`.
-/

namespace CollatzConjecture.ConsistentFiberMDPSoundness

open CollatzConjecture.ConsistentFiberDP

/-- Terminal union fallback from two conditional marginal subsolutions:
`max 0 (uLo a + uUp a - 1)`. The product term is deliberately absent. -/
noncomputable def unionFallback {A : Type*} (uLo uUp : A → ℝ) (a : A) : ℝ :=
  max 0 (uLo a + uUp a - 1)

/-- The union fallback of two `[0, 1]`-valued marginals lies in `[0, 1]`. -/
theorem unionFallback_mem_Icc {A : Type*} {uLo uUp : A → ℝ}
    (hu : ∀ a, uLo a ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ a, uUp a ∈ Set.Icc (0 : ℝ) 1)
    (a : A) : unionFallback uLo uUp a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.mem_Icc]
  unfold unionFallback
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (by have h1 := (hu a).2; have h2 := (hv a).2; linarith)

/-- The union fallback is at most the lower marginal. -/
theorem unionFallback_le_left {A : Type*} {uLo uUp : A → ℝ}
    (hu0 : ∀ a, 0 ≤ uLo a) (hv1 : ∀ a, uUp a ≤ 1) (a : A) :
    unionFallback uLo uUp a ≤ uLo a := by
  unfold unionFallback
  exact max_le (hu0 a) (by have h := hv1 a; linarith)

/-- The union fallback is at most the upper marginal. -/
theorem unionFallback_le_right {A : Type*} {uLo uUp : A → ℝ}
    (hv0 : ∀ a, 0 ≤ uUp a) (hu1 : ∀ a, uLo a ≤ 1) (a : A) :
    unionFallback uLo uUp a ≤ uUp a := by
  unfold unionFallback
  exact max_le (hv0 a) (by have h := hu1 a; linarith)

/-- Subsolution soundness induction: a terminal-dominated subsolution
whose step inequality holds at every exact state (including states whose
successors escape the nominal box) lower-bounds the exact value at every
finite horizon. -/
theorem subsolution_le_exactValue {S A : Type*} (fiber : S → A) (step : S → Bool → S)
    (payoff : S → ℝ) {V : ℕ → A → ℝ}
    (hterm : ∀ s, V 0 (fiber s) ≤ payoff s)
    (hstep : ∀ h s, V (h + 1) (fiber s)
      ≤ (V h (fiber (step s false)) + V h (fiber (step s true))) / 2) :
    ∀ h s, V h (fiber s) ≤ exactValue step payoff h s := by
  intro h
  induction h with
  | zero => intro s; rw [exactValue_zero]; exact hterm s
  | succ h ih =>
      intro s
      rw [exactValue_succ]
      have h1 := ih (step s false)
      have h2 := ih (step s true)
      have hs := hstep h s
      linarith

/-- Union-terminal corollary: with terminal value the union fallback
`max 0 (uLo + uUp - 1)` (product term excluded), the same step inequality
implies the finite-horizon lower bound on the exact value. -/
theorem unionTerminal_le_exactValue {S A : Type*} (fiber : S → A) (step : S → Bool → S)
    (payoff : S → ℝ) {uLo uUp : A → ℝ} {V : ℕ → A → ℝ}
    (hterm : ∀ s, unionFallback uLo uUp (fiber s) ≤ payoff s)
    (hV0 : ∀ a, V 0 a = unionFallback uLo uUp a)
    (hstep : ∀ h s, V (h + 1) (fiber s)
      ≤ (V h (fiber (step s false)) + V h (fiber (step s true))) / 2) :
    ∀ h s, V h (fiber s) ≤ exactValue step payoff h s :=
  subsolution_le_exactValue fiber step payoff
    (fun s => by rw [hV0]; exact hterm s) hstep

/-- The landed adversary-min DP satisfies the subsolution step inequality:
its one-step value at a fiber is at most the fair-coin average of the
next values along any consistent tuple in the fiber, in particular the
tuple containing the given exact state. -/
theorem fiberDP_step_le_average {S A : Type*} (fiber : S → A) (step : S → Bool → S)
    (payoff : S → ℝ) (hfiber : ∀ a, ∃ s, fiber s = a)
    (hpay : ∀ s, payoff s ∈ Set.Icc (0 : ℝ) 1) (h : ℕ) (s : S) :
    fiberDP fiber step payoff (h + 1) (fiber s)
      ≤ (fiberDP fiber step payoff h (fiber (step s false))
        + fiberDP fiber step payoff h (fiber (step s true))) / 2 := by
  haveI : Nonempty {t // fiber t = fiber s} := ⟨⟨s, rfl⟩⟩
  have hterm : ∀ t : {t // fiber t = fiber s},
      0 ≤ (fiberDP fiber step payoff h (fiber (step t.1 false))
        + fiberDP fiber step payoff h (fiber (step t.1 true))) / 2 := by
    intro t
    have h1 := (fiberDP_mem_Icc fiber step payoff hfiber hpay h (fiber (step t.1 false))).1
    have h2 := (fiberDP_mem_Icc fiber step payoff hfiber hpay h (fiber (step t.1 true))).1
    linarith
  rw [fiberDP_succ]
  exact ciInf_le (bddBelow_range_of_nonneg
    (f := fun t : {t // fiber t = fiber s} =>
      (fiberDP fiber step payoff h (fiber (step t.1 false))
        + fiberDP fiber step payoff h (fiber (step t.1 true))) / 2)
    (fun t => hterm t)) ⟨s, rfl⟩

end CollatzConjecture.ConsistentFiberMDPSoundness
