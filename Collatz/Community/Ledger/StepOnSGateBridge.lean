import Collatz.Community.Ledger.StepOnSGateSplit

/-! # Each open step is exactly one gate family on S

Follow-up to `StepOnSGateSplit` (part lean-a160b2da5d50). That file splits Step on S into the
gate families `Gates D` (shortcut orbits unbounded) and `Gates N` (shortcut orbits bounded and
missing `1`). Here the two shortcut-orbit statements are identified with the official open steps
of `Collatz/Reduction.lean`, which are stated for `collatzStep`:
* `noDivergentOrbit_iff_gates : NoDivergentOrbit ↔ Gates D`;
* `noNontrivialCycle_iff_gates : NoNontrivialCycle ↔ Gates N`.
Both equivalences are unconditional. Nothing about `S` is proved. -/

namespace CollatzConjecture.StepOnSGateBridge
open StepOnSGateSplit

private theorem collatz_even {y : ℕ} (h : Even y) : collatzStep y = y / 2 := if_pos h
private theorem collatz_odd {y : ℕ} (h : ¬ Even y) : collatzStep y = 3 * y + 1 := if_neg h
private theorem short_even {y : ℕ} (h : Even y) : shortcutStep y = y / 2 := if_pos h
private theorem short_odd {y : ℕ} (h : ¬ Even y) : shortcutStep y = (3 * y + 1) / 2 := if_neg h

/-- Every `collatzStep` iterate is a shortcut iterate `y`, or `3y+1` for an odd shortcut iterate. -/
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
        rw [Function.iterate_succ_apply', collatz_even he, short_even he]
      · exact ⟨k, Or.inr ⟨he, collatz_odd he⟩⟩
    · refine ⟨k + 1, Or.inl ?_⟩
      rw [Function.iterate_succ_apply', h, Function.iterate_succ_apply']
      have h1 : Even (3 * shortcutStep^[k] n + 1) := by
        have : (shortcutStep^[k] n) % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hodd)
        rw [Nat.even_iff]; omega
      rw [collatz_even h1, short_odd hodd]

theorem collatz_bounded_of_orbitBounded {n : ℕ} (h : OrbitBounded n) :
    ∃ B, ∀ m, collatzStep^[m] n ≤ B := by
  obtain ⟨M, hM⟩ := h
  refine ⟨3 * M + 1, fun m => ?_⟩
  obtain ⟨k, hk | ⟨_, hk⟩⟩ := collatz_or_shortcut n m
  · rw [hk]; have := hM k; omega
  · rw [hk]; have := hM k; omega

theorem orbitBounded_of_collatz_bounded {n : ℕ} (h : ∃ B, ∀ m, collatzStep^[m] n ≤ B) :
    OrbitBounded n := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun k => ?_⟩
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate k n
  rw [← hi]
  exact hB i

/-- Bounded `collatzStep` orbits are exactly bounded shortcut orbits. -/
theorem noDivergentOrbit_iff : NoDivergentOrbit ↔ ∀ n, 0 < n → ¬ D n := by
  constructor
  · intro h n hn hD
    exact hD (orbitBounded_of_collatz_bounded (h n hn))
  · intro h n hn
    apply collatz_bounded_of_orbitBounded
    by_contra hb
    exact h n hn hb

private theorem reachesOne_124 (x : ℕ) (h : x = 1 ∨ x = 2 ∨ x = 4) : ReachesOne x := by
  rcases h with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, collatzStep_two⟩
  · exact ⟨2, by
      show collatzStep (collatzStep 4) = 1
      rw [collatzStep_four, collatzStep_two]⟩

/-- No nontrivial cycle exactly when every positive bounded shortcut orbit reaches `1`. -/
theorem noNontrivialCycle_iff : NoNontrivialCycle ↔ ∀ n, 0 < n → ¬ N n := by
  constructor
  · intro hc n hn hN
    obtain ⟨hb, hr⟩ := hN
    obtain ⟨i, p, hp, hper⟩ := exists_periodic_of_bounded
      (collatz_bounded_of_orbitBounded hb).choose_spec
    have hx : 0 < collatzStep^[i] n := iterate_collatzStep_pos hn i
    exact hr ((reachesOne_iff_iterate i n).mp (reachesOne_124 _ (hc _ p hx hp hper)))
  · intro h x p hx hp hper
    have hpt : Function.IsPeriodicPt collatzStep p x := hper
    have hcb : ∃ B, ∀ m, collatzStep^[m] x ≤ B := by
      refine ⟨∑ k ∈ Finset.range p, collatzStep^[k] x, fun m => ?_⟩
      rw [← hpt.iterate_mod_apply]
      exact Finset.single_le_sum (f := fun k => collatzStep^[k] x) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.mod_lt _ hp))
    have hR : ReachesOne x := by
      by_contra hr
      exact h x hx ⟨orbitBounded_of_collatz_bounded hcb, hr⟩
    obtain ⟨m, hm⟩ := hR
    have hpm : collatzStep^[p * m] x = x := (hpt.mul_const m).eq
    have hle : m ≤ p * m := Nat.le_mul_of_pos_left m hp
    have : collatzStep^[p * m] x = collatzStep^[p * m - m] 1 := by
      rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
    rw [hpm] at this
    rw [this]
    exact iterate_one_mem _

/-- **noDivergentOrbit is exactly the divergence gate family on S.** -/
theorem noDivergentOrbit_iff_gates : NoDivergentOrbit ↔ Gates D :=
  noDivergentOrbit_iff.trans divergence_gate_iff.symm

/-- **noNontrivialCycle is exactly the cycle gate family on S.** -/
theorem noNontrivialCycle_iff_gates : NoNontrivialCycle ↔ Gates N :=
  noNontrivialCycle_iff.trans cycle_gate_iff.symm

#print axioms noDivergentOrbit_iff_gates
#print axioms noNontrivialCycle_iff_gates

end CollatzConjecture.StepOnSGateBridge
