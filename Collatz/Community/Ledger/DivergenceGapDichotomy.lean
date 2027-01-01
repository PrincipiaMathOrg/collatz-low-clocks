import Collatz.Community.Ledger.UniformLandingFloor
import Collatz.Community.Ledger.OctaveHalfFloor

/-! # Divergence gap dichotomy with an explicit uniform constant

`UniformLandingFloor.uniform_cells` gives one absolute `A > 0` such that, for every odd
`a` with `3 ∤ a`, the first-odd-landing cell `{x : firstOddLanding a x = some a}` has a
natural density `w ≥ 1/(A·a)`. That cell lies inside the basin `{x : x reaches a}`.

* `reach_floor`: the starts reaching an odd `a` with `3 ∤ a` have lower density `≥ 1/(A·a)`.
* `gap_dichotomy`: for every label `P` invariant along `collatzStep`, either `P` holds at no
  positive start, or there is an odd `a`, `3 ∤ a`, with `P a`, and the positive starts with `P`
  have lower density `≥ 1/(A·a)`. One `A` serves all labels (a gap dichotomy, not a 0–1 law).
* `div_floor`: if `NoDivergentOrbit` fails, some odd orbit point `x₀` with `3 ∤ x₀` of a
  divergent orbit gives lower density `≥ 1/(A·x₀)` for the starts with unbounded orbit.
* `noDivergentOrbit_iff_frequently`: plain (not octave) form of the corollary,
  `NoDivergentOrbit ↔ liminf_N #{n ≤ N : unbounded orbit}/N = 0`.

Compare `OctaveHalfFloor.floor_of_not_noDivergentOrbit` / `noDivergentOrbit_iff_liminf` (octave
shares, constant not tied to an orbit point). The new content is the explicit uniform constant
`1/(A·x₀)` and the dichotomy for every invariant label. -/

namespace CollatzConjecture.Ceiling.DivergenceGapDichotomy

open Filter Topology
open CollatzConjecture.OctaveHalfFloor

theorem iterate_two_pow_mul (k b : ℕ) : collatzStep^[k] (2 ^ k * b) = b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ, mul_comm (2 ^ k) 2, mul_assoc,
      collatzStep_double, ih]

theorem reachesTarget_trans {a b n : ℕ} (h1 : reachesTarget a n) (h2 : reachesTarget b a) :
    reachesTarget b n := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  exact ⟨j + i, by rw [Function.iterate_add_apply, hi, hj]⟩

/-- Every positive orbit passes through an odd point prime to `3`. -/
theorem exists_odd_unit {n : ℕ} (hn : 0 < n) : ∃ a, Odd a ∧ ¬ 3 ∣ a ∧ reachesTarget a n := by
  by_cases hr : ReachesOne n
  · exact ⟨1, odd_one, by norm_num, hr⟩
  obtain ⟨u, hu, hu3, hreach, -⟩ := exists_bad_unit_of_not_reachesOne hn hr
  obtain ⟨k, b, hb, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hu.ne'
  refine ⟨b, hb, fun h => hu3 (h.mul_left _), reachesTarget_trans hreach ⟨k, ?_⟩⟩
  exact iterate_two_pow_mul k b

/-- **Uniform basin floor.** One absolute `A`: the starts reaching an odd `a`, `3 ∤ a`, have lower
density at least `1/(A·a)`. -/
theorem reach_floor :
    ∃ A : ℝ, 0 < A ∧ ∀ a : ℕ, Odd a → ¬ 3 ∣ a → ∀ c : ℝ, c < 1 / (A * a) →
      ∀ᶠ N in atTop, c ≤ positiveStartsFraction (reachesTarget a) N := by
  obtain ⟨A, w, hA, h⟩ := CollatzConjecture.Ceiling.UniformLandingFloor.uniform_cells
  refine ⟨A, hA, fun a ha h3 c hc => ?_⟩
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha.pos
  have hw : 1 ≤ A * a * w a a := (h a a).2.2 ha h3 le_rfl
  have hlt : c < w a a := by
    refine hc.trans_le ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [(h a a).1.eventually (lt_mem_nhds hlt)] with N hN
  refine hN.le.trans (positiveStartsFraction_mono (fun x hx => ?_) N)
  exact (firstOddLanding_some_spec hx).2.2

/-- **Gap dichotomy.** For every `collatzStep`-invariant label: empty on positive starts, or of
lower density at least `1/(A·a)` for an odd orbit point `a` with `3 ∤ a` carrying the label. -/
theorem gap_dichotomy :
    ∃ A : ℝ, 0 < A ∧ ∀ P : ℕ → Prop, Inv P →
      (∀ n, 0 < n → ¬ P n) ∨
      ∃ a : ℕ, Odd a ∧ ¬ 3 ∣ a ∧ P a ∧ ∀ c : ℝ, c < 1 / (A * a) →
        ∀ᶠ N in atTop, c ≤ positiveStartsFraction P N := by
  obtain ⟨A, hA, h⟩ := reach_floor
  refine ⟨A, hA, fun P hP => ?_⟩
  by_cases hE : ∀ n, 0 < n → ¬ P n
  · exact Or.inl hE
  push Not at hE
  obtain ⟨n, hn, hPn⟩ := hE
  obtain ⟨a, ha, h3, i, hi⟩ := exists_odd_unit hn
  have hPa : P a := hi ▸ (hP.iterate i n).mpr hPn
  refine Or.inr ⟨a, ha, h3, hPa, fun c hc => ?_⟩
  filter_upwards [h a ha h3 c hc] with N hN
  refine hN.trans (positiveStartsFraction_mono (fun x ⟨t, ht⟩ => ?_) N)
  exact (hP.iterate t x).mp (ht ▸ hPa)

/-- **Divergence floor with explicit constant.** If some positive orbit is unbounded, then for a
suitable odd point `x₀`, `3 ∤ x₀`, of a divergent orbit, the starts with unbounded orbit have
lower density at least `1/(A·x₀)`, with `A` absolute. -/
theorem div_floor :
    ∃ A : ℝ, 0 < A ∧ (¬ NoDivergentOrbit →
      ∃ x₀ : ℕ, Odd x₀ ∧ ¬ 3 ∣ x₀ ∧ Div x₀ ∧ ∀ c : ℝ, c < 1 / (A * x₀) →
        ∀ᶠ N in atTop, c ≤ positiveStartsFraction Div N) := by
  obtain ⟨A, hA, h⟩ := gap_dichotomy
  refine ⟨A, hA, fun hnd => ?_⟩
  rcases h Div inv_div with h0 | h1
  · exact absurd (noDivergentOrbit_iff_div.mpr h0) hnd
  · exact h1

/-- **Corollary (plain density).** `NoDivergentOrbit` iff the share of starts `≤ N` with unbounded
orbit is frequently below every positive level, i.e. its lower density is `0`. -/
theorem noDivergentOrbit_iff_frequently :
    NoDivergentOrbit ↔ ∀ c : ℝ, 0 < c → ∃ᶠ N in atTop, positiveStartsFraction Div N < c := by
  constructor
  · intro h c hc
    refine Frequently.of_forall fun N => ?_
    have : positiveStartsFraction Div N = 0 := by
      classical
      unfold positiveStartsFraction
      rw [Finset.filter_false_of_mem fun j _ => noDivergentOrbit_iff_div.mp h (j + 1) j.succ_pos]
      simp
    rw [this]; exact hc
  · intro h
    by_contra hnd
    obtain ⟨A, hA, hd⟩ := div_floor
    obtain ⟨x₀, hx, -, -, hfl⟩ := hd hnd
    have hpos : (0 : ℝ) < 1 / (A * x₀) := by
      have : (0 : ℝ) < x₀ := by exact_mod_cast hx.pos
      positivity
    have e := hfl (1 / (A * x₀) / 2) (by linarith)
    obtain ⟨N, h1, h2⟩ := ((h (1 / (A * x₀) / 2) (by linarith)).and_eventually e).exists
    linarith

#print axioms reach_floor
#print axioms gap_dichotomy
#print axioms div_floor
#print axioms noDivergentOrbit_iff_frequently

end CollatzConjecture.Ceiling.DivergenceGapDichotomy
