import Collatz.Ledger.MixedResiduesMore
import Collatz.Reduction
/-! # The ladder lemma (notes/swarm/div-statistic.md §2)

For any map `F : ℕ → ℕ` and any start `m` whose `F`-orbit is unbounded:
* the orbit never repeats (`orbit_injective_of_unbounded`);
* above every bound `B` there is an orbit point `x > B` that never goes below itself,
  `∀ w, x ≤ F^[w] x` (`ladder`): take a point attaining the future minimum after the last
  visit below `B`.

Corollary for the official map: if every large start eventually goes below itself under the
shortcut map, in particular if every start `m` of octave `k ≥ k₀` does so within `C·k` steps
(i.e. `Π_k(C) = 0` for all large `k`), then `NoDivergentOrbit`. -/

namespace CollatzConjecture.DivergentLadder

open Finset

theorem bounded_of_repeat (F : ℕ → ℕ) {m a b : ℕ} (hab : a < b) (he : F^[a] m = F^[b] m) :
    ∃ B, ∀ j, F^[j] m ≤ B := by
  refine ⟨∑ i ∈ range b, F^[i] m, fun j => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : j < b
    · exact single_le_sum (f := fun i => F^[i] m) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)
    · have e : F^[j] m = F^[j - (b - a)] m := by
        have h1 : j = (j - b) + b := by omega
        have h2 : j - (b - a) = (j - b) + a := by omega
        rw [h1, Function.iterate_add_apply, ← he, ← Function.iterate_add_apply, ← h2]
        congr 1; omega
      rw [e]; exact ih _ (by omega)

theorem orbit_injective_of_unbounded (F : ℕ → ℕ) {m : ℕ} (h : ∀ B, ∃ j, B < F^[j] m) :
    Function.Injective (fun i => F^[i] m) := by
  intro a b hab
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨B, hB⟩ := bounded_of_repeat F hlt hab
    obtain ⟨j, hj⟩ := h B; exact absurd (hB j) (not_le.mpr hj)
  · obtain ⟨B, hB⟩ := bounded_of_repeat F hlt hab.symm
    obtain ⟨j, hj⟩ := h B; exact absurd (hB j) (not_le.mpr hj)

/-- **Ladder lemma.** An unbounded orbit has orbit points above every bound that never go
below themselves. -/
theorem ladder (F : ℕ → ℕ) {m : ℕ} (h : ∀ B, ∃ j, B < F^[j] m) (B : ℕ) :
    ∃ x, B < x ∧ (∃ u, F^[u] m = x) ∧ ∀ w, x ≤ F^[w] x := by
  classical
  have hinj := orbit_injective_of_unbounded F h
  -- only finitely many dates visit `[0, B]`
  have hfin : {u : ℕ | F^[u] m ≤ B}.Finite :=
    Set.Finite.of_finite_image (f := fun u => F^[u] m)
      ((Set.finite_Iic B).subset (by rintro _ ⟨u, hu, rfl⟩; exact hu)) hinj.injOn
  obtain ⟨t, ht⟩ := hfin.bddAbove
  have late : ∀ u, t < u → B < F^[u] m := fun u hu => by
    by_contra hc
    have := ht (show u ∈ {u : ℕ | F^[u] m ≤ B} from not_lt.mp hc)
    omega
  -- the future minimum after `t`
  have hex : ∃ v, ∃ u, t < u ∧ F^[u] m = v := ⟨_, t + 1, by omega, rfl⟩
  obtain ⟨u, hu, hv⟩ := Nat.find_spec hex
  have hmin : ∀ u', t < u' → Nat.find hex ≤ F^[u'] m :=
    fun u' hu' => Nat.find_min' hex ⟨u', hu', rfl⟩
  refine ⟨Nat.find hex, hv ▸ late u hu, ⟨u, hv⟩, fun w => ?_⟩
  rw [← hv, ← Function.iterate_add_apply]
  exact hv ▸ hmin _ (by omega)

/-! ## Shortcut vs official boundedness (as in `StepOnSGateBridge`, without its import closure) -/

theorem collatz_or_shortcut (n : ℕ) : ∀ i, ∃ k, collatzStep^[i] n = shortcutStep^[k] n ∨
    (¬ Even (shortcutStep^[k] n) ∧ collatzStep^[i] n = 3 * shortcutStep^[k] n + 1) := by
  intro i
  induction i with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ i ih =>
    obtain ⟨k, h | ⟨hodd, h⟩⟩ := ih
    · rw [Function.iterate_succ_apply', h]
      by_cases he : Even (shortcutStep^[k] n)
      · refine ⟨k + 1, Or.inl ?_⟩
        rw [Function.iterate_succ_apply']
        simp only [collatzStep, shortcutStep, if_pos he]
      · exact ⟨k, Or.inr ⟨he, by simp only [collatzStep, if_neg he]⟩⟩
    · refine ⟨k + 1, Or.inl ?_⟩
      rw [Function.iterate_succ_apply', h, Function.iterate_succ_apply']
      have h1 : Even (3 * shortcutStep^[k] n + 1) := by
        have : (shortcutStep^[k] n) % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hodd)
        rw [Nat.even_iff]; omega
      simp only [collatzStep, shortcutStep, if_pos h1, if_neg hodd]

theorem shortcut_unbounded_of_not_noDivergentOrbit (h : ¬ NoDivergentOrbit) :
    ∃ n, 0 < n ∧ ∀ B, ∃ j, B < shortcutStep^[j] n := by
  unfold NoDivergentOrbit at h
  push Not at h
  obtain ⟨n, hn, hB⟩ := h
  refine ⟨n, hn, fun B => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨m, hm⟩ := hB (3 * B + 1)
  obtain ⟨k, hk | ⟨_, hk⟩⟩ := collatz_or_shortcut n m
  · rw [hk] at hm; have := hc k; omega
  · rw [hk] at hm; have := hc k; omega

/-- If every large start eventually drops below itself under the shortcut map, no orbit diverges. -/
theorem noDivergentOrbit_of_eventual_descent
    (h : ∃ X, ∀ x, X ≤ x → ∃ s, shortcutStep^[s] x < x) : NoDivergentOrbit := by
  obtain ⟨X, hX⟩ := h
  by_contra hnd
  obtain ⟨n, -, hunb⟩ := shortcut_unbounded_of_not_noDivergentOrbit hnd
  obtain ⟨x, hx, -, hperm⟩ := ladder shortcutStep hunb X
  obtain ⟨s, hs⟩ := hX x hx.le
  exact absurd (hperm s) (not_le.mpr hs)

/-- **Corollary (`Π_k(C) = 0` eventually ⇒ `NoDivergentOrbit`).** If for some `C` and all large
`k` every start in octave `[2^k, 2^(k+1))` drops below itself within `C·k` shortcut steps, then
no orbit diverges. -/
theorem noDivergentOrbit_of_octave_descent (C : ℝ) (k₀ : ℕ)
    (h : ∀ k ≥ k₀, ∀ m, 2 ^ k ≤ m → m < 2 ^ (k + 1) →
      ∃ s : ℕ, 1 ≤ s ∧ (s : ℝ) ≤ C * k ∧ shortcutStep^[s] m < m) : NoDivergentOrbit := by
  apply noDivergentOrbit_of_eventual_descent
  refine ⟨2 ^ k₀, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := by have := Nat.one_le_two_pow (n := k₀); omega
  have hk : k₀ ≤ Nat.log 2 x := (Nat.le_log_iff_pow_le (by norm_num) hx0).mpr hx
  obtain ⟨s, -, -, hs⟩ := h (Nat.log 2 x) hk x (Nat.pow_log_le_self 2 hx0)
    (Nat.lt_pow_succ_log_self (by norm_num) x)
  exact ⟨s, hs⟩

#print axioms ladder
#print axioms noDivergentOrbit_of_eventual_descent
#print axioms noDivergentOrbit_of_octave_descent

end CollatzConjecture.DivergentLadder
