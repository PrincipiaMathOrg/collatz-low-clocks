import Collatz.Community.Ledger.MaximalOccupation
import Collatz.Community.Ledger.PassageCount

/-! # Lemma D: an escaping shortcut orbit is eventually supercritical at every date

For the shortcut map `T` (`T x = x/2` or `(3x+1)/2`) and `o_t = odds t m`, call date `t`
*subcritical* if `3^{o_t} ≤ 2^t`.

From the landed `PassageCount.fee_numerator` (`w·2^t·T^t m = 3^{o_t}·m`, `w = pathWeight m t`) and
`MaximalOccupation.simple_product` (`w ≥ c > 0`, absolute, on any non-repeating prefix):

* `subcritical_value_le`: on a non-repeating prefix, a subcritical date has `c·T^t m ≤ m`;
* `subcritical_dates_card_le`: before the first repeat at most `⌊m/c⌋₊` dates are subcritical;
* `eventually_supercritical_of_unbounded`: if the orbit of `m` is unbounded, then
  `2^t < 3^{o_t}` for every large `t` (o5-audit Lemma D, strengthened from "infinitely often").
-/

namespace CollatzConjecture.DivergentSupercritical

open Finset CollatzConjecture.Ceiling CollatzConjecture.TaoDensity
  CollatzConjecture.NeighbourSlopeWalk CollatzConjecture.Ceiling.IntegerEntryTrace

theorem T_eq_shortcut : T = shortcutStep := rfl

theorem T_pos {x : ℕ} (hx : 0 < x) : 0 < T x := by
  unfold T; split_ifs with h
  · rcases h with ⟨r, rfl⟩; omega
  · omega

theorem iter_pos {x : ℕ} (hx : 0 < x) (t : ℕ) : 0 < T^[t] x := by
  induction t with
  | zero => exact hx
  | succ t ih => rw [Function.iterate_succ_apply']; exact T_pos ih

/-- The absolute constant of `simple_product`. -/
theorem exists_const : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ m t : ℕ,
    Set.InjOn (fun i => T^[i] m) ↑(range t) →
      3 ^ odds t m ≤ 2 ^ t → c * (T^[t] m : ℝ) ≤ m := by
  obtain ⟨c, hc, hc1, h⟩ := MaximalOccupation.simple_product
  refine ⟨c, hc, hc1, fun m t hinj hsub => ?_⟩
  have hw := h m t hinj
  have hf := PassageCount.fee_numerator m t
  have hsubR : (3 : ℝ) ^ odds t m ≤ 2 ^ t := by exact_mod_cast hsub
  have h2 : (0 : ℝ) < 2 ^ t := by positivity
  have hT : (0 : ℝ) ≤ (T^[t] m : ℝ) := by positivity
  have hm : (0 : ℝ) ≤ m := by positivity
  -- c·2^t·T ≤ w·2^t·T = 3^o·m ≤ 2^t·m
  have k1 : c * (2 ^ t * (T^[t] m : ℝ)) ≤ 2 ^ t * m := by
    calc c * (2 ^ t * (T^[t] m : ℝ)) ≤ pathWeight m t * (2 ^ t * (T^[t] m : ℝ)) :=
          mul_le_mul_of_nonneg_right hw (by positivity)
      _ = 3 ^ odds t m * m := hf
      _ ≤ 2 ^ t * m := mul_le_mul_of_nonneg_right hsubR hm
  have : 2 ^ t * (c * (T^[t] m : ℝ)) ≤ 2 ^ t * m := by linarith
  exact le_of_mul_le_mul_left this h2

/-- **Before the first repeat at most `⌊m/c⌋₊` dates are subcritical.** -/
theorem subcritical_dates_card_le : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ m N : ℕ, 0 < m →
    Set.InjOn (fun i => T^[i] m) ↑(range N) →
      ((range N).filter fun t => 3 ^ odds t m ≤ 2 ^ t).card ≤ ⌊(m : ℝ) / c⌋₊ := by
  obtain ⟨c, hc, hc1, h⟩ := exists_const
  refine ⟨c, hc, hc1, fun m N hm hinj => ?_⟩
  have key := card_le_card_of_injOn (fun t => T^[t] m)
    (s := (range N).filter fun t => 3 ^ odds t m ≤ 2 ^ t) (t := Icc 1 ⌊(m : ℝ) / c⌋₊) ?_ ?_
  · simpa using key
  · intro t ht
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ht
    simp only [coe_Icc, Set.mem_Icc]
    refine ⟨iter_pos hm t, ?_⟩
    apply Nat.le_floor
    rw [le_div_iff₀ hc, mul_comm]
    apply h m t _ ht.2
    intro a ha b hb hab
    exact hinj (by simp at ha ⊢; omega) (by simp at hb ⊢; omega) hab
  · intro a ha b hb hab
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha hb
    exact hinj (by simpa using ha.1) (by simpa using hb.1) hab

/-- A repeat makes the orbit bounded. -/
theorem bounded_of_repeat {m a b : ℕ} (hab : a < b) (he : T^[a] m = T^[b] m) :
    ∃ B, ∀ j, T^[j] m ≤ B := by
  refine ⟨∑ i ∈ range b, T^[i] m, fun j => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : j < b
    · exact single_le_sum (f := fun i => T^[i] m) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)
    · have e : T^[j] m = T^[j - (b - a)] m := by
        have h1 : j = (j - b) + b := by omega
        have h2 : j - (b - a) = (j - b) + a := by omega
        rw [h1, Function.iterate_add_apply, ← he, ← Function.iterate_add_apply, ← h2]
        congr 1; omega
      rw [e]; exact ih _ (by omega)

theorem injective_of_unbounded {m : ℕ} (h : ∀ B, ∃ j, B < T^[j] m) :
    Function.Injective (fun i => T^[i] m) := by
  intro a b hab
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨B, hB⟩ := bounded_of_repeat hlt hab
    obtain ⟨j, hj⟩ := h B; exact absurd (hB j) (not_le.mpr hj)
  · obtain ⟨B, hB⟩ := bounded_of_repeat hlt hab.symm
    obtain ⟨j, hj⟩ := h B; exact absurd (hB j) (not_le.mpr hj)

/-- **Lemma D (strong form).** An unbounded shortcut orbit is supercritical at every large date. -/
theorem eventually_supercritical_of_unbounded {m : ℕ}
    (h : ∀ B, ∃ j, B < T^[j] m) : ∃ J, ∀ t ≥ J, 2 ^ t < 3 ^ odds t m := by
  obtain ⟨c, hc, -, hcon⟩ := exists_const
  have hinj := injective_of_unbounded h
  -- subcritical dates have values in `[0, m/c]`, so there are finitely many
  have hfin : {t : ℕ | 3 ^ odds t m ≤ 2 ^ t}.Finite := by
    apply Set.Finite.of_finite_image (f := fun t => T^[t] m) _ hinj.injOn
    apply (Set.finite_Iic ⌊(m : ℝ) / c⌋₊).subset
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_Iic]
    apply Nat.le_floor
    rw [le_div_iff₀ hc, mul_comm]
    exact hcon m t (hinj.injOn) ht
  obtain ⟨J, hJ⟩ := hfin.bddAbove
  refine ⟨J + 1, fun t ht => ?_⟩
  by_contra hle
  have := hJ (show t ∈ {t : ℕ | 3 ^ odds t m ≤ 2 ^ t} from not_lt.mp hle)
  omega

theorem odds_eq_sum (m t : ℕ) : odds t m = ∑ i ∈ range t, shortcutStep^[i] m % 2 := by
  induction t with
  | zero => simp [odds]
  | succ t ih => rw [odds, sum_range_succ, ih]

/-- The same, for the ledger's `shortcutStep`. -/
theorem eventually_supercritical_of_unbounded_shortcut {m : ℕ}
    (h : ∀ B, ∃ j, B < shortcutStep^[j] m) :
    ∃ J, ∀ t ≥ J, 2 ^ t < 3 ^ (∑ i ∈ range t, shortcutStep^[i] m % 2) := by
  obtain ⟨J, hJ⟩ := eventually_supercritical_of_unbounded h
  exact ⟨J, fun t ht => odds_eq_sum m t ▸ hJ t ht⟩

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

/-- **Lemma D for the official map.** If some `collatzStep` orbit diverges, then the minimum `m`
of its shortcut orbit is a positive start whose orbit stays `≥ m` and which is supercritical at
every large date. -/
theorem exists_divergent_min_eventually_supercritical (h : ¬ NoDivergentOrbit) :
    ∃ m, 0 < m ∧ (∀ i, m ≤ T^[i] m) ∧ ∃ J, ∀ t ≥ J, 2 ^ t < 3 ^ odds t m := by
  obtain ⟨n, hn, hunb⟩ := shortcut_unbounded_of_not_noDivergentOrbit h
  -- the minimum value of the orbit
  have hex : ∃ v, ∃ i, T^[i] n = v := ⟨n, 0, rfl⟩
  classical
  obtain ⟨v, hv⟩ : ∃ v, v = Nat.find hex := ⟨_, rfl⟩
  obtain ⟨i0, hi0⟩ := Nat.find_spec hex
  rw [← hv] at hi0
  have hvmin : ∀ j, v ≤ T^[j] n := fun j => hv ▸ Nat.find_min' hex ⟨j, rfl⟩
  have hunb : ∀ B, ∃ j, B < T^[j] n := hunb
  have tail : ∀ j, T^[j] v = T^[j + i0] n := by
    intro j; rw [← hi0, ← Function.iterate_add_apply]
  refine ⟨v, hi0 ▸ iter_pos hn i0, fun i => by rw [tail]; exact hvmin _, ?_⟩
  apply eventually_supercritical_of_unbounded
  intro B
  obtain ⟨j, hj⟩ := hunb (B + ∑ i ∈ range i0, T^[i] n)
  have hj0 : i0 ≤ j := by
    by_contra hlt
    have := single_le_sum (f := fun i => T^[i] n) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (not_le.mp hlt))
    omega
  exact ⟨j - i0, by rw [tail, Nat.sub_add_cancel hj0]; omega⟩

#print axioms subcritical_dates_card_le
#print axioms eventually_supercritical_of_unbounded
#print axioms exists_divergent_min_eventually_supercritical

end CollatzConjecture.DivergentSupercritical
