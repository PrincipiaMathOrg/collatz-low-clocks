import Mathlib

/-!
# Consistent-fiber DP lower bound (formalization statement)

This file formalizes the *abstract* soundness statement behind the
consistent-fiber joint DP design for the Shield both-contact route
(notes n-946375d598, n-bd9971da59, n-a6555990ca, n-c4be19608d section 2):
bins are fibers of exact states, the adversary minimises over exact
states in the current fiber (consistent tuples only), and the two
successors are driven by the same shared fair coin.

Scope, honestly: this is the adversary-min DP value versus the true
exact-transition value, for arbitrary exact state type `S`, abstract
fiber type `A`, fiber map, shared-coin step function and payoff.  It
does not instantiate the six-pair `(e, M)` transitions, does not
generate the bins/fibers of n-c4be19608d section 2, does not prove a
successor-superset property for any concrete binning, and computes no
numeric DP value.  In particular it does not prove
`P(both) > 0.29408`.  Those instantiations remain the gaps named in
n-c4be19608d ("None completed").

The both-hit reading is the specialization to the indicator payoff of
a hit predicate, with a step function absorbing on hit states: then
the exact value at remaining horizon `h` is the probability, over the
fair shared coin, of hitting within `h` steps, and
`fiberDP_le_exactValue` says the consistent-fiber DP value
lower-bounds it.
-/

namespace CollatzConjecture.ConsistentFiberDP

/-- True value under exact transitions driven by one fair shared coin:
at each step the two successors `step s false` and `step s true` are
averaged; after `h` steps the payoff is collected. -/
noncomputable def exactValue {S : Type*} (step : S → Bool → S) (payoff : S → ℝ) :
    ℕ → S → ℝ
  | 0, s => payoff s
  | h + 1, s =>
      (exactValue step payoff h (step s false)
        + exactValue step payoff h (step s true)) / 2

/-- Consistent-fiber adversary-min DP value: at horizon `0` the value of
an abstract state is the infimum of the payoff over exact states in its
fiber; at each further step the adversary chooses the exact state in the
current fiber (a consistent tuple), the shared coin is then averaged,
and the successors are read through their fibers. -/
noncomputable def fiberDP {S A : Type*} (fiber : S → A) (step : S → Bool → S)
    (payoff : S → ℝ) : ℕ → A → ℝ
  | 0, a => ⨅ s : {s // fiber s = a}, payoff s.1
  | h + 1, a => ⨅ s : {s // fiber s = a},
      (fiberDP fiber step payoff h (fiber (step s.1 false))
        + fiberDP fiber step payoff h (fiber (step s.1 true))) / 2

theorem exactValue_zero {S : Type*} (step : S → Bool → S) (payoff : S → ℝ) (s : S) :
    exactValue step payoff 0 s = payoff s := by
  simp [exactValue]

theorem exactValue_succ {S : Type*} (step : S → Bool → S) (payoff : S → ℝ)
    (h : ℕ) (s : S) :
    exactValue step payoff (h + 1) s
      = (exactValue step payoff h (step s false)
          + exactValue step payoff h (step s true)) / 2 := by
  simp [exactValue]

theorem fiberDP_zero {S A : Type*} (fiber : S → A) (step : S → Bool → S)
    (payoff : S → ℝ) (a : A) :
    fiberDP fiber step payoff 0 a = ⨅ s : {s // fiber s = a}, payoff s.1 := by
  simp [fiberDP]

theorem fiberDP_succ {S A : Type*} (fiber : S → A) (step : S → Bool → S)
    (payoff : S → ℝ) (h : ℕ) (a : A) :
    fiberDP fiber step payoff (h + 1) a
      = ⨅ s : {s // fiber s = a},
          (fiberDP fiber step payoff h (fiber (step s.1 false))
            + fiberDP fiber step payoff h (fiber (step s.1 true))) / 2 := by
  simp [fiberDP]

theorem bddBelow_range_of_nonneg {ι : Type*} {f : ι → ℝ}
    (h : ∀ i, 0 ≤ f i) : BddBelow (Set.range f) :=
  ⟨0, by
    intro x hx
    obtain ⟨i, rfl⟩ := hx
    exact h i⟩

/-- Payoffs in `[0, 1]` give exact values in `[0, 1]`. -/
theorem exactValue_mem_Icc {S : Type*} (step : S → Bool → S) (payoff : S → ℝ)
    (hpay : ∀ s, payoff s ∈ Set.Icc (0 : ℝ) 1) :
    ∀ (h : ℕ) (s : S), exactValue step payoff h s ∈ Set.Icc (0 : ℝ) 1 := by
  intro h
  induction h with
  | zero =>
      intro s
      rw [exactValue_zero]
      exact hpay s
  | succ h ih =>
      intro s
      have h1 := ih (step s false)
      have h2 := ih (step s true)
      rw [Set.mem_Icc] at h1 h2
      rw [exactValue_succ, Set.mem_Icc]
      constructor <;> linarith

/-- With every fiber nonempty and payoffs in `[0, 1]`, the
consistent-fiber DP value stays in `[0, 1]`. -/
theorem fiberDP_mem_Icc {S A : Type*} (fiber : S → A) (step : S → Bool → S)
    (payoff : S → ℝ) (hfiber : ∀ a, ∃ s, fiber s = a)
    (hpay : ∀ s, payoff s ∈ Set.Icc (0 : ℝ) 1) :
    ∀ (h : ℕ) (a : A), fiberDP fiber step payoff h a ∈ Set.Icc (0 : ℝ) 1 := by
  intro h
  induction h with
  | zero =>
      intro a
      obtain ⟨s0, hs0⟩ := hfiber a
      haveI : Nonempty {s // fiber s = a} := ⟨⟨s0, hs0⟩⟩
      rw [fiberDP_zero, Set.mem_Icc]
      constructor
      · exact le_ciInf (fun s => (hpay s.1).1)
      · exact le_trans
          (ciInf_le (bddBelow_range_of_nonneg (f := fun s : {s // fiber s = a} => payoff s.1) (fun s => (hpay s.1).1)) ⟨s0, hs0⟩)
          (hpay s0).2
  | succ h ih =>
      intro a
      obtain ⟨s0, hs0⟩ := hfiber a
      haveI : Nonempty {s // fiber s = a} := ⟨⟨s0, hs0⟩⟩
      have hterm : ∀ s : {s // fiber s = a},
          (fiberDP fiber step payoff h (fiber (step s.1 false))
            + fiberDP fiber step payoff h (fiber (step s.1 true))) / 2
            ∈ Set.Icc (0 : ℝ) 1 := by
        intro s
        have h1 := ih (fiber (step s.1 false))
        have h2 := ih (fiber (step s.1 true))
        rw [Set.mem_Icc] at h1 h2 ⊢
        constructor <;> linarith
      rw [fiberDP_succ, Set.mem_Icc]
      constructor
      · exact le_ciInf (fun s => (hterm s).1)
      · exact le_trans
          (ciInf_le (bddBelow_range_of_nonneg (fun s => (hterm s).1)) ⟨s0, hs0⟩)
          (hterm ⟨s0, hs0⟩).2

/-- The main soundness statement: the consistent-fiber adversary-min DP
value at the fiber of an exact state lower-bounds the true
exact-transition value from that state, at every finite horizon. -/
theorem fiberDP_le_exactValue {S A : Type*} (fiber : S → A) (step : S → Bool → S)
    (payoff : S → ℝ) (hfiber : ∀ a, ∃ s, fiber s = a)
    (hpay : ∀ s, payoff s ∈ Set.Icc (0 : ℝ) 1) :
    ∀ (h : ℕ) (s : S),
      fiberDP fiber step payoff h (fiber s) ≤ exactValue step payoff h s := by
  intro h
  induction h with
  | zero =>
      intro s
      rw [fiberDP_zero, exactValue_zero]
      exact ciInf_le (bddBelow_range_of_nonneg (f := fun t : {t // fiber t = fiber s} => payoff t.1) (fun t => (hpay t.1).1)) ⟨s, rfl⟩
  | succ h ih =>
      intro s
      rw [fiberDP_succ, exactValue_succ]
      have hterm : ∀ t : {t // fiber t = fiber s},
          (fiberDP fiber step payoff h (fiber (step t.1 false))
            + fiberDP fiber step payoff h (fiber (step t.1 true))) / 2
            ∈ Set.Icc (0 : ℝ) 1 := by
        intro t
        have h1 := fiberDP_mem_Icc fiber step payoff hfiber hpay h
          (fiber (step t.1 false))
        have h2 := fiberDP_mem_Icc fiber step payoff hfiber hpay h
          (fiber (step t.1 true))
        rw [Set.mem_Icc] at h1 h2 ⊢
        constructor <;> linarith
      calc (⨅ t : {t // fiber t = fiber s},
              (fiberDP fiber step payoff h (fiber (step t.1 false))
                + fiberDP fiber step payoff h (fiber (step t.1 true))) / 2)
          ≤ (fiberDP fiber step payoff h (fiber (step s false))
              + fiberDP fiber step payoff h (fiber (step s true))) / 2 :=
            ciInf_le (bddBelow_range_of_nonneg (fun t => (hterm t).1)) ⟨s, rfl⟩
        _ ≤ (exactValue step payoff h (step s false)
              + exactValue step payoff h (step s true)) / 2 := by
            linarith [ih (step s false), ih (step s true)]

/-- Threshold form: any lower bound certified by the DP value is a lower
bound on the true exact-transition value. -/
theorem le_exactValue_of_le_fiberDP {S A : Type*} (fiber : S → A)
    (step : S → Bool → S) (payoff : S → ℝ) (hfiber : ∀ a, ∃ s, fiber s = a)
    (hpay : ∀ s, payoff s ∈ Set.Icc (0 : ℝ) 1) (h : ℕ) (s : S) (c : ℝ)
    (hc : c ≤ fiberDP fiber step payoff h (fiber s)) :
    c ≤ exactValue step payoff h s :=
  le_trans hc (fiberDP_le_exactValue fiber step payoff hfiber hpay h s)

/-- The indicator payoff of a hit predicate takes values in `[0, 1]`. -/
theorem hitPayoff_mem_Icc {S : Type*} (hit : S → Prop) [DecidablePred hit]
    (s : S) : (if hit s then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hs : hit s <;> simp [hs]

/-- Specialization to a hit predicate: the consistent-fiber DP value
lower-bounds the exact hit-within-horizon value (the exact value for
the indicator payoff) under exact transitions. -/
theorem fiberDP_le_bothHit {S A : Type*} (fiber : S → A) (step : S → Bool → S)
    (hit : S → Prop) [DecidablePred hit] (hfiber : ∀ a, ∃ s, fiber s = a)
    (h : ℕ) (s : S) :
    fiberDP fiber step (fun t => if hit t then (1 : ℝ) else 0) h (fiber s)
      ≤ exactValue step (fun t => if hit t then (1 : ℝ) else 0) h s :=
  fiberDP_le_exactValue fiber step _ hfiber
    (fun t => hitPayoff_mem_Icc hit t) h s

/-- On hit states, with a step function absorbing on hits, the exact
hit value is `1` (hitting has already happened).  Note the DP value at
the same fiber need not be `1`: the adversary may pick a non-hit exact
state in the fiber, which is exactly the consistent-fiber pessimism. -/
theorem exactValue_hit_eq_one_of_hit {S : Type*} (step : S → Bool → S)
    (hit : S → Prop) [DecidablePred hit]
    (hab : ∀ (s : S) (b : Bool), hit s → step s b = s) :
    ∀ (h : ℕ) (s : S), hit s →
      exactValue step (fun t => if hit t then (1 : ℝ) else 0) h s = 1 := by
  intro h
  induction h with
  | zero =>
      intro s hs
      rw [exactValue_zero]
      simp [hs]
  | succ h ih =>
      intro s hs
      rw [exactValue_succ, hab s false hs, hab s true hs, ih s hs]
      norm_num

end CollatzConjecture.ConsistentFiberDP
