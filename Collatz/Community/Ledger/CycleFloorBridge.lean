import Mathlib
import Collatz.Community.Ledger.TiltedCycleFloor
import Collatz.Community.Ledger.CycleMinBound24

/-!
# Bridge: shortcut cycle floor `2^24` ⇒ the `collatzStep` cycle floor of `TiltedCycleFloor`

* `collatz_iterate_cases`: each `collatzStep` iterate of `z` is a shortcut iterate `u` of `z`,
  or `3u+1` with `u` odd.
* `hfloor_of_shortcut`: if every point of every nontrivial shortcut cycle (`2 < x`) is `≥ M`,
  then every point of every nontrivial positive `collatzStep` cycle is `≥ M`
  (the `hfloor` hypothesis of `TiltedCycleFloor`).  Proof: the shortcut orbit of a cycle point
  `x` stays in the (finite) cycle, so it reaches a shortcut-periodic point `z` of the cycle,
  `z ∉ {0,1,2}`; the shortcut floor on `z` passes to all `collatzStep` iterates of `z`, which
  include `x`.
* `hfloor24`: `hfloor` at `N = 2^24`, from svenullrich's `CycleMinBound24.min_ge24`.
* `noNontrivialCycle_of_tilted_moment_floor24`, `collatz_of_tilted_moment_floor24`: the cycle
  theorem (and full statement) with floor `2^24`; the only hypotheses are `0 ≤ λ`,
  `α < γ_c(2^24) λ - ε` (numerically `λ > 9.7528696` as `ε → 0`; the gap is a hypothesis, not
  evaluated in Lean) and the tilted-moment bound `R_{⌊λK⌋}(K) ≤ 2^{εK}`.
-/

namespace CollatzConjecture.CycleFloorBridge

open CollatzConjecture

/-- Every `collatzStep` iterate of `z` is a shortcut iterate of `z`, or `3u+1` for an odd
shortcut iterate `u`. -/
theorem collatz_iterate_cases (z : ℕ) : ∀ j, ∃ k,
    collatzStep^[j] z = shortcutStep^[k] z ∨
      (¬Even (shortcutStep^[k] z) ∧ collatzStep^[j] z = 3 * shortcutStep^[k] z + 1) := by
  intro j
  induction j with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ j ih =>
    obtain ⟨k, hk | ⟨hodd, hk⟩⟩ := ih
    · by_cases he : Even (shortcutStep^[k] z)
      · refine ⟨k + 1, Or.inl ?_⟩
        rw [Function.iterate_succ_apply', hk, Function.iterate_succ_apply']
        simp [collatzStep, shortcutStep, he]
      · refine ⟨k, Or.inr ⟨he, ?_⟩⟩
        rw [Function.iterate_succ_apply', hk]
        simp [collatzStep, he]
    · refine ⟨k + 1, Or.inl ?_⟩
      have h2 : Even (3 * shortcutStep^[k] z + 1) := by
        obtain ⟨c, hc⟩ := Nat.not_even_iff_odd.mp hodd
        exact ⟨3 * c + 2, by omega⟩
      rw [Function.iterate_succ_apply', hk, Function.iterate_succ_apply']
      simp [collatzStep, shortcutStep, h2, hodd]

/-- A floor on the whole shortcut orbit of `z` is a floor on the whole `collatzStep` orbit. -/
theorem collatz_floor_of_shortcut_floor {M z : ℕ} (h : ∀ k, M ≤ shortcutStep^[k] z) (j : ℕ) :
    M ≤ collatzStep^[j] z := by
  obtain ⟨k, hk | ⟨-, hk⟩⟩ := collatz_iterate_cases z j
  · rw [hk]; exact h k
  · rw [hk]; have := h k; omega

/-- **Bridge.** A floor `M` for all points of nontrivial shortcut cycles (`2 < x`) gives the
cycle-point floor hypothesis of `TiltedCycleFloor` for `collatzStep` at `N = M`. -/
theorem hfloor_of_shortcut {M : ℕ}
    (hmin : ∀ p x : ℕ, 1 ≤ p → shortcutStep^[p] x = x → 2 < x → ∀ i, M ≤ shortcutStep^[i] x) :
    ∀ x q : ℕ, 0 < x → 0 < q → collatzStep^[q] x = x →
      ¬(x = 1 ∨ x = 2 ∨ x = 4) → M ≤ x := by
  intro x q hx hq hper hnt
  have hpt : Function.IsPeriodicPt collatzStep q x := hper
  -- the orbit of `x` never meets `1`
  have hno1 : ∀ j, collatzStep^[j] x ≠ 1 := by
    intro j hj
    apply hnt
    have hpm : collatzStep^[q * (j + 1)] x = x := (hpt.mul_const (j + 1)).eq
    have hle : j ≤ q * (j + 1) := by nlinarith
    have : x = collatzStep^[q * (j + 1) - j] (collatzStep^[j] x) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hpm]
    rw [hj] at this
    rw [this]
    exact iterate_one_mem _
  -- the shortcut orbit of `x` is bounded
  set B := ∑ r ∈ Finset.range q, collatzStep^[r] x with hBdef
  have hbd : ∀ k, shortcutStep^[k] x ≤ B := by
    intro k
    obtain ⟨i, -, hi⟩ := TiltedCycleFloor.exists_collatzIterate_ge k x
    rw [← hi, ← hpt.iterate_mod_apply i]
    exact Finset.single_le_sum (f := fun r => collatzStep^[r] x) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.mod_lt _ hq))
  -- hence it is eventually periodic
  let g : ℕ → Fin (B + 1) := fun m => ⟨shortcutStep^[m] x, Nat.lt_succ_of_le (hbd m)⟩
  obtain ⟨a, b, hab, hg⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hval : shortcutStep^[a] x = shortcutStep^[b] x := congrArg Fin.val hg
  obtain ⟨a0, p, hp, hz⟩ : ∃ a0 p, 1 ≤ p ∧
      shortcutStep^[p] (shortcutStep^[a0] x) = shortcutStep^[a0] x := by
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · refine ⟨a, b - a, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hval]
    · refine ⟨b, a - b, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hval]
  obtain ⟨i, -, hi⟩ := TiltedCycleFloor.exists_collatzIterate_ge a0 x
  set z := shortcutStep^[a0] x with hzdef
  have hz0 : 0 < z := hi ▸ iterate_collatzStep_pos hx i
  have hz1 : z ≠ 1 := hi ▸ hno1 i
  have hz2 : z ≠ 2 := by
    intro h2
    apply hno1 (i + 1)
    rw [Function.iterate_succ_apply', hi, h2]
    rfl
  have hzfl := hmin p z hp hz (by omega)
  have hx' : x = collatzStep^[q * i - i] z := by
    have hpm : collatzStep^[q * i] x = x := (hpt.mul_const i).eq
    have hle : i ≤ q * i := Nat.le_mul_of_pos_left i hq
    rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, hpm]
  rw [hx']
  exact collatz_floor_of_shortcut_floor hzfl _

/-- `hfloor` of `TiltedCycleFloor` at `N = 2^24`. -/
theorem hfloor24 : ∀ x q : ℕ, 0 < x → 0 < q → collatzStep^[q] x = x →
    ¬(x = 1 ∨ x = 2 ∨ x = 4) → 2 ^ 24 ≤ x :=
  hfloor_of_shortcut (fun _ _ hp hx hnt => CycleMinBound24.min_ge24 hp hx hnt)

/-- **Cycle half at floor `2^24`.** -/
theorem noNontrivialCycle_of_tilted_moment_floor24 {lam ε : ℝ} (hlam : 0 ≤ lam)
    (hgap : TiltedFloorCollatz.alpha < TiltedCycleFloor.gammaCycle (2 ^ 24) * lam - ε)
    (hR : ∃ K₀ : ℕ, ∀ K ≥ K₀, TiltedFloorCollatz.R ⌊lam * K⌋₊ K ≤ (2 : ℝ) ^ (ε * K)) :
    NoNontrivialCycle :=
  TiltedCycleFloor.noNontrivialCycle_of_tilted_moment (by norm_num) hfloor24 hlam hgap hR

/-- **Tilted moment ⇒ every positive integer reaches `1`, floor `2^24`.** -/
theorem collatz_of_tilted_moment_floor24 {lam ε : ℝ} (hlam : 0 ≤ lam)
    (hgap : TiltedFloorCollatz.alpha < TiltedCycleFloor.gammaCycle (2 ^ 24) * lam - ε)
    (hR : ∃ K₀ : ℕ, ∀ K ≥ K₀, TiltedFloorCollatz.R ⌊lam * K⌋₊ K ≤ (2 : ℝ) ^ (ε * K))
    (n : ℕ) (hn : 0 < n) : ∃ m, collatzStep^[m] n = 1 :=
  TiltedCycleFloor.collatz_of_tilted_moment_cycleFloor (by norm_num) hfloor24 hlam hgap hR n hn

#print axioms hfloor_of_shortcut
#print axioms hfloor24
#print axioms noNontrivialCycle_of_tilted_moment_floor24
#print axioms collatz_of_tilted_moment_floor24

end CollatzConjecture.CycleFloorBridge
