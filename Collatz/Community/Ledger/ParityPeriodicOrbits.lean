import Mathlib
import Collatz.Community.Ledger.ParityVectorBijection
import Collatz.Community.Ledger.CycleBoundsTwoPow33

/-! # Parity sequences: injectivity, and periodic parity forces a periodic orbit

The parity sequence of `n` is `i ↦ T^i n mod 2`, `T = shortcutStep`.

* `eq_of_parity_eq`: two starts with the same parity sequence are equal. (By
  `ParityVectorBijection.pv_eq_iff` the first `k` parities determine the start modulo `2^k`;
  take `2^k` above both starts.)
* `parity_periodic_iff`: the parity sequence of `m` has period `k` iff `T^k m = m`.
* `iterate_eq_of_parity_eventually_periodic`: if the parity sequence of `n` has period `k` from
  time `j` on, then `T^(j+k) n = T^j n`.
* `bounded_iff_parity_eventually_periodic`: an orbit is bounded iff its parity sequence is
  eventually periodic. So an unbounded orbit has a parity sequence that is not eventually
  periodic (`not_parity_eventually_periodic_of_unbounded`).
* `reachesOne_of_parity_eventually_periodic`: a positive start whose parity sequence is
  eventually periodic with a period below `301994` reaches `1`
  (`CycleBoundsTwoPow33.period_ge`).
* `reachesOne_iff_parity`: a positive start reaches `1` iff its parity sequence eventually has
  period `2`. -/

namespace CollatzConjecture.ParityPeriodicOrbits

open CollatzConjecture

private theorem lt_two_pow : ∀ n : ℕ, n < 2 ^ n
  | 0 => by norm_num
  | n + 1 => by
    have h := lt_two_pow n
    rw [pow_succ]
    omega

/-- Two starts with the same parity sequence are equal. -/
theorem eq_of_parity_eq {a b : ℕ}
    (h : ∀ i, shortcutStep^[i] a % 2 = shortcutStep^[i] b % 2) : a = b := by
  have hpv : ParityVectorBijection.pv (a + b) a = ParityVectorBijection.pv (a + b) b := by
    funext i
    exact Fin.ext (h i)
  have hmod := (ParityVectorBijection.pv_eq_iff (a + b) a b).mp hpv
  have hlt := lt_two_pow (a + b)
  have ha : a < 2 ^ (a + b) := by omega
  have hb : b < 2 ^ (a + b) := by omega
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact hmod

/-- The parity sequence of `m` has period `k` iff `m` is a fixed point of `T^k`. -/
theorem parity_periodic_iff {m k : ℕ} :
    (∀ i, shortcutStep^[i + k] m % 2 = shortcutStep^[i] m % 2) ↔ shortcutStep^[k] m = m := by
  constructor
  · intro h
    refine eq_of_parity_eq fun i => ?_
    rw [← Function.iterate_add_apply]
    exact h i
  · intro h i
    rw [Function.iterate_add_apply, h]

/-- If the parity sequence of `n` has period `k` from time `j` on, the orbit has period `k`
from time `j` on. -/
theorem iterate_eq_of_parity_eventually_periodic {n j k : ℕ}
    (h : ∀ i, j ≤ i → shortcutStep^[i + k] n % 2 = shortcutStep^[i] n % 2) :
    shortcutStep^[j + k] n = shortcutStep^[j] n := by
  have hfix : shortcutStep^[k] (shortcutStep^[j] n) = shortcutStep^[j] n := by
    refine parity_periodic_iff.1 fun i => ?_
    have h1 := h (i + j) (Nat.le_add_left j i)
    have e1 : shortcutStep^[i + k] (shortcutStep^[j] n) = shortcutStep^[i + j + k] n := by
      rw [← Function.iterate_add_apply, show i + k + j = i + j + k by omega]
    have e2 : shortcutStep^[i] (shortcutStep^[j] n) = shortcutStep^[i + j] n :=
      (Function.iterate_add_apply _ _ _ _).symm
    rw [e1, e2]
    exact h1
  rw [Nat.add_comm j k, Function.iterate_add_apply]
  exact hfix

/-- An orbit that repeats takes the same value at all times congruent modulo the gap. -/
theorem iterate_add_sub_of_eq {n i i' : ℕ} (hlt : i < i')
    (he : shortcutStep^[i] n = shortcutStep^[i'] n) (t : ℕ) (ht : i ≤ t) :
    shortcutStep^[t + (i' - i)] n = shortcutStep^[t] n := by
  have e1 : t + (i' - i) = (t - i) + i' := by omega
  have e2 : t = (t - i) + i := by omega
  calc shortcutStep^[t + (i' - i)] n = shortcutStep^[(t - i) + i'] n := by rw [e1]
    _ = shortcutStep^[t - i] (shortcutStep^[i'] n) := Function.iterate_add_apply _ _ _ _
    _ = shortcutStep^[t - i] (shortcutStep^[i] n) := by rw [he]
    _ = shortcutStep^[(t - i) + i] n := (Function.iterate_add_apply _ _ _ _).symm
    _ = shortcutStep^[t] n := by rw [← e2]

/-- An orbit with `T^(j+k) n = T^j n`, `k > 0`, takes all its values before time `j + k`. -/
theorem exists_lt_of_iterate_eq {n j k : ℕ} (hk : 0 < k)
    (h : shortcutStep^[j + k] n = shortcutStep^[j] n) (i : ℕ) :
    ∃ i' < j + k, shortcutStep^[i] n = shortcutStep^[i'] n := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.lt_or_ge i (j + k) with hi | hi
    · exact ⟨i, hi, rfl⟩
    · obtain ⟨i', hi', he⟩ := ih (i - k) (by omega)
      have hstep := iterate_add_sub_of_eq (n := n) (i := j) (i' := j + k) (by omega) h.symm
        (i - k) (by omega)
      rw [show i - k + (j + k - j) = i by omega] at hstep
      exact ⟨i', hi', hstep.trans he⟩

/-- An orbit is bounded iff its parity sequence is eventually periodic. -/
theorem bounded_iff_parity_eventually_periodic (n : ℕ) :
    (∃ B, ∀ i, shortcutStep^[i] n ≤ B) ↔
      ∃ j k, 0 < k ∧ ∀ i, j ≤ i → shortcutStep^[i + k] n % 2 = shortcutStep^[i] n % 2 := by
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (B + 2) =>
        (⟨shortcutStep^[(i : ℕ)] n, Nat.lt_succ_of_le (hB i)⟩ : Fin (B + 1)))
      (by simp)
    have hv : shortcutStep^[(x : ℕ)] n = shortcutStep^[(y : ℕ)] n := by
      have h := congrArg Fin.val hf
      exact h
    have hne : (x : ℕ) ≠ (y : ℕ) := fun h => hxy (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨(x : ℕ), (y : ℕ) - (x : ℕ), by omega, fun t ht => by
        rw [iterate_add_sub_of_eq hlt hv t ht]⟩
    · exact ⟨(y : ℕ), (x : ℕ) - (y : ℕ), by omega, fun t ht => by
        rw [iterate_add_sub_of_eq hlt hv.symm t ht]⟩
  · rintro ⟨j, k, hk, h⟩
    refine ⟨∑ t ∈ Finset.range (j + k), shortcutStep^[t] n, fun i => ?_⟩
    obtain ⟨i', hi', he⟩ :=
      exists_lt_of_iterate_eq hk (iterate_eq_of_parity_eventually_periodic h) i
    rw [he]
    exact Finset.single_le_sum (f := fun t => shortcutStep^[t] n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hi')

/-- The parity sequence of an unbounded orbit is not eventually periodic. -/
theorem not_parity_eventually_periodic_of_unbounded {n : ℕ}
    (hunb : ∀ B, ∃ i, B < shortcutStep^[i] n) {j k : ℕ} (hk : 0 < k) :
    ¬∀ i, j ≤ i → shortcutStep^[i + k] n % 2 = shortcutStep^[i] n % 2 := by
  intro h
  obtain ⟨B, hB⟩ := (bounded_iff_parity_eventually_periodic n).2 ⟨j, k, hk, h⟩
  obtain ⟨i, hi⟩ := hunb B
  exact absurd (hB i) (not_le.2 hi)

/-- A positive start whose parity sequence is eventually periodic with a period below `301994`
reaches `1`. -/
theorem reachesOne_of_parity_eventually_periodic {n j k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hk' : k < 301994)
    (h : ∀ i, j ≤ i → shortcutStep^[i + k] n % 2 = shortcutStep^[i] n % 2) :
    ReachesOne n := by
  have hc : shortcutStep^[k] (shortcutStep^[j] n) = shortcutStep^[j] n := by
    rw [← Function.iterate_add_apply, Nat.add_comm k j]
    exact iterate_eq_of_parity_eventually_periodic h
  by_contra hbad
  have h1 : ∀ a < k, shortcutStep^[a] (shortcutStep^[j] n) ≠ 1 := fun a _ ha =>
    hbad ((reachesOne_iff_shortcut n).2 ⟨a + j, by rw [Function.iterate_add_apply]; exact ha⟩)
  have h2 := CycleBoundsTwoPow33.period_ge hk (shortcutIterate_pos hn j) hc h1
  omega

/-- A positive start reaches `1` iff its parity sequence eventually has period `2`. -/
theorem reachesOne_iff_parity {n : ℕ} (hn : 0 < n) :
    ReachesOne n ↔
      ∃ j, ∀ i, j ≤ i → shortcutStep^[i + 2] n % 2 = shortcutStep^[i] n % 2 := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut n).1 h
    have h12 : shortcutStep^[2] 1 = 1 := by
      show shortcutStep (shortcutStep 1) = 1
      rw [shortcutStep_one, shortcutStep_two]
    have hc : shortcutStep^[j + 2] n = shortcutStep^[j] n := by
      rw [Nat.add_comm j 2, Function.iterate_add_apply, hj]
      exact h12
    refine ⟨j, fun i hi => ?_⟩
    have hstep := iterate_add_sub_of_eq (n := n) (i := j) (i' := j + 2) (by omega) hc.symm i hi
    rw [show j + 2 - j = 2 by omega] at hstep
    rw [hstep]
  · rintro ⟨j, hj⟩
    exact reachesOne_of_parity_eventually_periodic hn (by norm_num) (by norm_num) hj

end CollatzConjecture.ParityPeriodicOrbits
