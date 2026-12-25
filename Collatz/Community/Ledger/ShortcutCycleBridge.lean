import Mathlib
import Collatz.Reduction
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.CoefficientStoppingTime
import Collatz.Community.Ledger.GeneralizedStepCycles
import Collatz.Community.Ledger.ParityWordBounds
import Collatz.Community.Ledger.StepOnSGateBridge

/-! # The cycle step in terms of the shortcut map

The open step `NoNontrivialCycle` of `Collatz/Reduction.lean` is stated for `collatzStep`: every
positive periodic point is `1`, `2` or `4`. Most cycle results in the ledger are stated for
`T = shortcutStep`. This file identifies the two forms.

* `ShortcutCyclesTrivial`: every positive periodic point of `T` is `1` or `2`;
* `noNontrivialCycle_iff_shortcutCyclesTrivial`: `NoNontrivialCycle ↔ ShortcutCyclesTrivial`;
* `noNontrivialCycle_of_shortcut`: it is enough that every positive periodic point of `T`
  reaches `1`.

Tools: `exists_collatzIterate_ge` (a shortcut iterate `T^k n` is an ordinary iterate with index
at least `k`), `exists_periodic_of_bounded_iterate` (pigeonhole for any map on `ℕ`),
`reachesOne_of_periodic`, `mem_trivial_of_reachesOne`.

Application (`CoefficientStoppingTime`): Terras's coefficient stopping time conjecture implies
`NoNontrivialCycle` (`noNontrivialCycle_of_coefficientStopping`), and together with
`NoDivergentOrbit` the official statement (`collatz_of_coefficientStopping`). Both hypotheses
are open; nothing here proves either.

Arithmetic form (`GeneralizedStepCycles`: `den w = 2^k - 3^e`, `num w` the numerator of the
parity word `w`): `noNontrivialCycle_iff_words` states the cycle step as "for a nonempty word
`w`, the equation `(2^k - 3^e) n = num w` has no solution `n > 2`".

Weak stopping: if every positive `n` has a later shortcut iterate `≤ n`, then every orbit is
bounded (`noDivergentOrbit_of_weak_stopping`); with `ShortcutCyclesTrivial` this gives the
official statement (`collatz_of_weak_stopping`). The hypothesis is open.

Eventual periodicity: an orbit of a map on `ℕ` is bounded iff it is eventually periodic
(`exists_periodic_of_bounded_iterate`, `bounded_of_eventually_periodic`), so
`noDivergentOrbit_iff_eventually_periodic` states the divergence step as "every positive
shortcut orbit is eventually periodic", and `collatz_of_eventually_periodic` combines it with
`ShortcutCyclesTrivial`. -/

namespace CollatzConjecture.ShortcutCycleBridge

open CollatzConjecture

/-- Every positive periodic point of the shortcut map is `1` or `2`. -/
def ShortcutCyclesTrivial : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → shortcutStep^[k] n = n → n = 1 ∨ n = 2

private theorem collatzStep_of_even {y : ℕ} (h : Even y) : collatzStep y = y / 2 := if_pos h

private theorem collatzStep_of_odd {y : ℕ} (h : ¬Even y) : collatzStep y = 3 * y + 1 := if_neg h

private theorem shortcutStep_of_even {y : ℕ} (h : Even y) : shortcutStep y = y / 2 := if_pos h

private theorem shortcutStep_of_odd {y : ℕ} (h : ¬Even y) : shortcutStep y = (3 * y + 1) / 2 :=
  if_neg h

/-- The `k`-th shortcut iterate is an ordinary iterate with index at least `k`. -/
theorem exists_collatzIterate_ge (n : ℕ) :
    ∀ k, ∃ i, k ≤ i ∧ collatzStep^[i] n = shortcutStep^[k] n := by
  intro k
  induction k with
  | zero => exact ⟨0, le_refl 0, rfl⟩
  | succ k ih =>
    obtain ⟨i, hi, h⟩ := ih
    rw [Function.iterate_succ_apply' shortcutStep k n]
    by_cases he : Even (shortcutStep^[k] n)
    · refine ⟨i + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply' collatzStep i n, h, collatzStep_of_even he,
        shortcutStep_of_even he]
    · refine ⟨i + 2, by omega, ?_⟩
      have h1 : Even (3 * shortcutStep^[k] n + 1) := by
        have h2 : shortcutStep^[k] n % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)
        rw [Nat.even_iff]
        omega
      rw [show i + 2 = (i + 1) + 1 from rfl,
        Function.iterate_succ_apply' collatzStep (i + 1) n,
        Function.iterate_succ_apply' collatzStep i n, h, collatzStep_of_odd he,
        collatzStep_of_even h1, shortcutStep_of_odd he]

/-- A bounded orbit of a map on `ℕ` returns to one of its earlier points. -/
theorem exists_periodic_of_bounded_iterate (f : ℕ → ℕ) {n B : ℕ} (hB : ∀ m, f^[m] n ≤ B) :
    ∃ i p, 0 < p ∧ f^[p] (f^[i] n) = f^[i] n := by
  let g : ℕ → Fin (B + 1) := fun m => ⟨f^[m] n, Nat.lt_succ_of_le (hB m)⟩
  obtain ⟨a, b, hab, hg⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hval : f^[a] n = f^[b] n := congrArg Fin.val hg
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · refine ⟨a, b - a, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hval]
  · refine ⟨b, a - b, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hval]

/-- If every positive periodic point of the shortcut map reaches `1`, then every positive
periodic point of `collatzStep` reaches `1`. -/
theorem reachesOne_of_periodic
    (H : ∀ n k : ℕ, 0 < n → 0 < k → shortcutStep^[k] n = n → ∃ j, shortcutStep^[j] n = 1)
    {x p : ℕ} (hx : 0 < x) (hp : 0 < p) (hper : collatzStep^[p] x = x) : ReachesOne x := by
  have hpt : Function.IsPeriodicPt collatzStep p x := hper
  have hcb : ∀ m, collatzStep^[m] x ≤ ∑ t ∈ Finset.range p, collatzStep^[t] x := by
    intro m
    rw [← hpt.iterate_mod_apply]
    exact Finset.single_le_sum (f := fun t => collatzStep^[t] x) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.mod_lt _ hp))
  have hsb : ∀ k, shortcutStep^[k] x ≤ ∑ t ∈ Finset.range p, collatzStep^[t] x := by
    intro k
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate k x
    rw [← hi]
    exact hcb i
  obtain ⟨i, q, hq, hqper⟩ := exists_periodic_of_bounded_iterate shortcutStep hsb
  obtain ⟨j, hj⟩ := H _ q (shortcutIterate_pos hx i) hq hqper
  refine (reachesOne_iff_shortcut x).2 ⟨j + i, ?_⟩
  rw [Function.iterate_add_apply shortcutStep j i x]
  exact hj

/-- A periodic point of `collatzStep` that reaches `1` is `1`, `2` or `4`. -/
theorem mem_trivial_of_reachesOne {x p : ℕ} (hp : 0 < p) (hper : collatzStep^[p] x = x)
    (hR : ReachesOne x) : x = 1 ∨ x = 2 ∨ x = 4 := by
  have hpt : Function.IsPeriodicPt collatzStep p x := hper
  obtain ⟨m, hm⟩ := hR
  have hpm : collatzStep^[p * m] x = x := (hpt.mul_const m).eq
  have hle : m ≤ p * m := Nat.le_mul_of_pos_left m hp
  have h : collatzStep^[p * m] x = collatzStep^[p * m - m] 1 := by
    rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  rw [hpm] at h
  rw [h]
  exact iterate_one_mem _

/-- `NoNontrivialCycle` follows once every positive periodic point of the shortcut map reaches
`1`. -/
theorem noNontrivialCycle_of_shortcut
    (H : ∀ n k : ℕ, 0 < n → 0 < k → shortcutStep^[k] n = n → ∃ j, shortcutStep^[j] n = 1) :
    NoNontrivialCycle := by
  intro x p hx hp hper
  exact mem_trivial_of_reachesOne hp hper (reachesOne_of_periodic H hx hp hper)

theorem noNontrivialCycle_of_shortcutCyclesTrivial (h : ShortcutCyclesTrivial) :
    NoNontrivialCycle := by
  apply noNontrivialCycle_of_shortcut
  intro n k hn hk hper
  rcases h n k hn hk hper with h1 | h2
  · subst h1
    exact ⟨0, rfl⟩
  · subst h2
    exact ⟨1, shortcutStep_two⟩

theorem step_four : shortcutStep 4 = 2 := shortcutStep_two_mul 2

theorem shortcutCyclesTrivial_of_noNontrivialCycle (hc : NoNontrivialCycle) :
    ShortcutCyclesTrivial := by
  intro n k hn hk hper
  obtain ⟨i, hik, hi⟩ := exists_collatzIterate_ge n k
  rw [hper] at hi
  rcases hc n i hn (by omega) hi with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    subst h
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply shortcutStep d 4, step_four] at hper
    rw [shortcutIterate_two d] at hper
    split_ifs at hper <;> omega

/-- **The cycle step for the shortcut map.** -/
theorem noNontrivialCycle_iff_shortcutCyclesTrivial :
    NoNontrivialCycle ↔ ShortcutCyclesTrivial :=
  ⟨shortcutCyclesTrivial_of_noNontrivialCycle, noNontrivialCycle_of_shortcutCyclesTrivial⟩

/-- The coefficient stopping time conjecture implies the cycle step. -/
theorem noNontrivialCycle_of_coefficientStopping
    (H : CoefficientStopping.CoefficientStoppingConjecture) : NoNontrivialCycle :=
  noNontrivialCycle_of_shortcut fun _ _ hn hk hc =>
    CoefficientStopping.reaches_one_of_cycle H hn hk hc

/-- The coefficient stopping time conjecture and `NoDivergentOrbit` give the official
statement. -/
theorem collatz_of_coefficientStopping (H : CoefficientStopping.CoefficientStoppingConjecture)
    (hd : NoDivergentOrbit) (n : ℕ) (hn : n > 0) : ∃ m, collatzStep^[m] n = 1 :=
  collatz_of_open_steps (noNontrivialCycle_of_coefficientStopping H) hd n hn

/-! ## The arithmetic form of the cycle step -/

open CollatzConjecture.GeneralizedStepCycles in
/-- `ShortcutCyclesTrivial` as a statement about divisibility: for every nonempty parity word
`w` with `k` letters, `e` of them odd, the equation `(2^k - 3^e) n = num w` has no solution
`n > 2`. -/
theorem shortcutCyclesTrivial_iff_words :
    ShortcutCyclesTrivial ↔ ∀ (w : List Bool) (n : ℕ), w ≠ [] → 0 < n →
      den w * (n : ℤ) = num w → n = 1 ∨ n = 2 := by
  constructor
  · intro H w n hw hn h
    have hk : 0 < w.length := by
      cases w with
      | nil => exact absurd rfl hw
      | cons b t => simp
    have h1 := iterate_of_den_mul h
    rw [iterate_stepZ_natCast w.length n] at h1
    have h2 : shortcutStep^[w.length] n = n := by exact_mod_cast h1
    exact H n w.length hn hk h2
  · intro H n k hn hk hc
    have h1 : (stepZ 1)^[k] (n : ℤ) = (n : ℤ) := by
      rw [iterate_stepZ_natCast k n, hc]
    have h2 := den_mul_of_iterate (d := 1) (by norm_num) h1
    rw [one_mul] at h2
    exact H (word 1 k (n : ℤ)) n (ParityWordBounds.word_ne_nil hk 1 (n : ℤ)) hn h2

open CollatzConjecture.GeneralizedStepCycles in
/-- The open step `NoNontrivialCycle` as a statement about the integers `2^k - 3^e` and
`num w`. -/
theorem noNontrivialCycle_iff_words :
    NoNontrivialCycle ↔ ∀ (w : List Bool) (n : ℕ), w ≠ [] → 0 < n →
      den w * (n : ℤ) = num w → n = 1 ∨ n = 2 :=
  noNontrivialCycle_iff_shortcutCyclesTrivial.trans shortcutCyclesTrivial_iff_words

/-! ## Weak stopping -/

/-- A shortcut orbit is bounded if it is bounded from some point on. -/
theorem bounded_of_iterate_bounded {n k B : ℕ}
    (h : ∀ m, shortcutStep^[m] (shortcutStep^[k] n) ≤ B) :
    ∃ B', ∀ m, shortcutStep^[m] n ≤ B' := by
  refine ⟨B + (Finset.range k).sup (fun i => shortcutStep^[i] n), fun m => ?_⟩
  rcases Nat.lt_or_ge m k with hm | hm
  · have h1 : shortcutStep^[m] n ≤ (Finset.range k).sup (fun i => shortcutStep^[i] n) :=
      Finset.le_sup (f := fun i => shortcutStep^[i] n) (Finset.mem_range.2 hm)
    exact le_trans h1 (Nat.le_add_left _ _)
  · have h1 := h (m - k)
    rw [← Function.iterate_add_apply shortcutStep (m - k) k n, Nat.sub_add_cancel hm] at h1
    exact le_trans h1 (Nat.le_add_right _ _)

/-- If every positive `n` has a later shortcut iterate `≤ n`, every shortcut orbit is
bounded: the successive returns decrease until one of them is an equality, and then the orbit is
periodic. -/
theorem shortcut_bounded_of_weak_stopping
    (H : ∀ n : ℕ, 0 < n → ∃ k, 0 < k ∧ shortcutStep^[k] n ≤ n) :
    ∀ n : ℕ, 0 < n → ∃ B, ∀ m, shortcutStep^[m] n ≤ B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨k, hk, hle⟩ := H n hn
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨B, hB⟩ := ih _ hlt (shortcutIterate_pos hn k)
      exact bounded_of_iterate_bounded hB
    · refine ⟨(Finset.range k).sup (fun i => shortcutStep^[i] n), fun m => ?_⟩
      have e : m = m % k + m / k * k := by
        have h0 := Nat.mod_add_div m k
        rw [Nat.mul_comm k (m / k)] at h0
        exact h0.symm
      have hper : shortcutStep^[m] n = shortcutStep^[m % k] n :=
        calc shortcutStep^[m] n = shortcutStep^[m % k + m / k * k] n :=
              congrArg (fun t => shortcutStep^[t] n) e
          _ = shortcutStep^[m % k] (shortcutStep^[m / k * k] n) :=
              Function.iterate_add_apply shortcutStep (m % k) (m / k * k) n
          _ = shortcutStep^[m % k] n := by
              rw [CoefficientStopping.iterate_mul_of_cycle heq (m / k)]
      rw [hper]
      exact Finset.le_sup (f := fun i => shortcutStep^[i] n)
        (Finset.mem_range.2 (Nat.mod_lt m hk))

/-- **Weak stopping excludes divergence.** If every positive `n` has a later shortcut iterate
`≤ n`, then `NoDivergentOrbit` holds. -/
theorem noDivergentOrbit_of_weak_stopping
    (H : ∀ n : ℕ, 0 < n → ∃ k, 0 < k ∧ shortcutStep^[k] n ≤ n) : NoDivergentOrbit := by
  intro n hn
  obtain ⟨B, hB⟩ := shortcut_bounded_of_weak_stopping H n hn
  exact StepOnSGateBridge.collatz_bounded_of_orbitBounded ⟨B, hB⟩

/-- Weak stopping and `ShortcutCyclesTrivial` give the official statement. -/
theorem collatz_of_weak_stopping
    (H : ∀ n : ℕ, 0 < n → ∃ k, 0 < k ∧ shortcutStep^[k] n ≤ n) (hc : ShortcutCyclesTrivial)
    (n : ℕ) (hn : n > 0) : ∃ m, collatzStep^[m] n = 1 :=
  collatz_of_open_steps (noNontrivialCycle_of_shortcutCyclesTrivial hc)
    (noDivergentOrbit_of_weak_stopping H) n hn

/-! ## Eventual periodicity -/

/-- An eventually periodic orbit of a map on `ℕ` is bounded. -/
theorem bounded_of_eventually_periodic (f : ℕ → ℕ) {n i p : ℕ} (hp : 0 < p)
    (h : f^[p] (f^[i] n) = f^[i] n) : ∃ B, ∀ m, f^[m] n ≤ B := by
  have hpt : Function.IsPeriodicPt f p (f^[i] n) := h
  refine ⟨(Finset.range (i + p)).sup (fun t => f^[t] n), fun m => ?_⟩
  have key : ∃ t, t < i + p ∧ f^[m] n = f^[t] n := by
    rcases Nat.lt_or_ge m i with hm | hm
    · exact ⟨m, by omega, rfl⟩
    · have hmod := Nat.mod_lt (m - i) hp
      refine ⟨(m - i) % p + i, by omega, ?_⟩
      have e1 : f^[m] n = f^[m - i] (f^[i] n) := by
        rw [← Function.iterate_add_apply f (m - i) i n, Nat.sub_add_cancel hm]
      rw [e1, ← hpt.iterate_mod_apply, Function.iterate_add_apply f ((m - i) % p) i n]
  obtain ⟨t, ht, he⟩ := key
  rw [he]
  exact Finset.le_sup (f := fun t => f^[t] n) (Finset.mem_range.2 ht)

/-- The divergence step says that every positive shortcut orbit is eventually periodic. -/
theorem noDivergentOrbit_iff_eventually_periodic :
    NoDivergentOrbit ↔ ∀ n : ℕ, 0 < n →
      ∃ i p, 0 < p ∧ shortcutStep^[p] (shortcutStep^[i] n) = shortcutStep^[i] n := by
  constructor
  · intro hd n hn
    obtain ⟨M, hM⟩ := StepOnSGateBridge.orbitBounded_of_collatz_bounded (hd n hn)
    exact exists_periodic_of_bounded_iterate shortcutStep hM
  · intro H n hn
    obtain ⟨i, p, hp, h⟩ := H n hn
    obtain ⟨B, hB⟩ := bounded_of_eventually_periodic shortcutStep hp h
    exact StepOnSGateBridge.collatz_bounded_of_orbitBounded ⟨B, hB⟩

/-- Eventually periodic shortcut orbits and `ShortcutCyclesTrivial` give the official
statement. -/
theorem collatz_of_eventually_periodic
    (H : ∀ n : ℕ, 0 < n →
      ∃ i p, 0 < p ∧ shortcutStep^[p] (shortcutStep^[i] n) = shortcutStep^[i] n)
    (hc : ShortcutCyclesTrivial) (n : ℕ) (hn : n > 0) : ∃ m, collatzStep^[m] n = 1 :=
  collatz_of_open_steps (noNontrivialCycle_of_shortcutCyclesTrivial hc)
    (noDivergentOrbit_iff_eventually_periodic.2 H) n hn

end CollatzConjecture.ShortcutCycleBridge
