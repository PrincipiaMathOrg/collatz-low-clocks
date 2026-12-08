import Collatz.Ledger.RecordRiseSideMass
import Collatz.Ledger.ShortcutOddCountMoment
import Collatz.Ledger.ShortcutOrbitCompression

/-! # A shared low-minimum cutoff for the mass of full alternate arms -/

namespace CollatzConjecture

open Filter Function

/-- Values at most `M` which are least on their own ordinary orbits. -/
noncomputable def ordinaryOrbitMinimaUpTo (M : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (M+1)).filter (fun a => ∀ t, a ≤ collatzStep^[t] a)

private theorem mem_ordinaryOrbitMinimaUpTo {a M : ℕ} :
    a ∈ ordinaryOrbitMinimaUpTo M ↔ a ≤ M ∧ ∀ t, a ≤ collatzStep^[t] a := by
  classical
  simp [ordinaryOrbitMinimaUpTo]

private theorem low_minimum_reaches_target {n y M : ℕ} (hy : reachesTarget y n)
    (hhigh : ∀ t, M < collatzStep^[t] y) (hlow : ∃ b ≤ M, reachesTarget b n) :
    ∃ a ∈ ordinaryOrbitMinimaUpTo M, reachesTarget y a := by
  classical
  obtain ⟨b, hbM, hb⟩ := hlow
  have hsomeReach : ∃ a, reachesTarget a n := ⟨b, hb⟩
  let a := Nat.find hsomeReach
  have haReach : reachesTarget a n := Nat.find_spec hsomeReach
  have haM : a ≤ M := (Nat.find_min' hsomeReach hb).trans hbM
  obtain ⟨j, hj⟩ := haReach
  have haMin (t : ℕ) : a ≤ collatzStep^[t] a :=
    Nat.find_min' hsomeReach ⟨t+j, by rw [iterate_add_apply, hj]⟩
  obtain ⟨k, hk⟩ := hy
  have hjk : j < k := by
    by_contra! hkj
    have hh := hhigh (j-k)
    rw [← hk, ← iterate_add_apply, Nat.sub_add_cancel hkj, hj] at hh
    exact (not_lt_of_ge haM) hh
  exact ⟨a, mem_ordinaryOrbitMinimaUpTo.mpr ⟨haM, haMin⟩,
    k-j, by rw [← hj, ← iterate_add_apply, Nat.sub_add_cancel hjk.le, hk]⟩

private theorem ordinary_fourfold_tail_above {z M : ℕ} (h : ∀ t, M < collatzStep^[t] z) :
    ∀ t, M < collatzStep^[t] (4*z) := by
  have hz : M < z := by simpa using h 0
  have h4 : collatzStep (4*z) = 2*z := by
    rw [show 4*z = 2*(2*z) by omega, collatzStep, ite_eq_left (even_two_mul (2*z))]
    omega
  have h2 : collatzStep (2*z) = z := by
    rw [collatzStep, ite_eq_left (even_two_mul z)]
    omega
  intro t
  cases t with
  | zero => simp only [iterate_zero_apply]; omega
  | succ t =>
    cases t with
    | zero => rw [iterate_one, h4]; omega
    | succ j =>
      have he : collatzStep^[2] (4*z) = z := by
        rw [show (2 : ℕ) = 1+1 by decide, iterate_add_apply, iterate_one, h4, h2]
      change M < collatzStep^[j+2] (4*z)
      rw [iterate_add_apply, he]
      exact h j

private theorem card_fourfold_arms_le_of_minima {r M : ℕ}
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r) (S : Finset ℕ)
    (hodd : ∀ i ∈ S, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r))
    (hAvailable : ∀ i ∈ S, ∃ a ∈ ordinaryOrbitMinimaUpTo M,
      reachesTarget (4 * collatzStep^[i+2] r) a) : S.card ≤ (ordinaryOrbitMinimaUpTo M).card := by
  classical
  let label (i : ℕ) := if hi : i ∈ S then Classical.choose (hAvailable i hi) else 0
  have hlabel {i : ℕ} (hi : i ∈ S) : label i ∈ ordinaryOrbitMinimaUpTo M ∧
      reachesTarget (4 * collatzStep^[i+2] r) (label i) := by
    simpa only [label, dite_eq_left hi] using Classical.choose_spec (hAvailable i hi)
  apply Finset.card_le_card_of_injOn label
  · exact fun _ hi => (hlabel hi).1
  · intro i hi j hj he
    have hJ := (hlabel hj).2
    rw [← he] at hJ
    exact ordinary_fourfold_arm_index_eq hescape (hodd i hi) (hodd j hj) (hlabel hi).2 hJ

/-- Each selected high arm with a visitor at most `M` is assigned a distinct
least orbit state at most `M`. -/
theorem card_fourfold_arms_le_minima_of_low_visitors {r M : ℕ}
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r) (S : Finset ℕ)
    (hodd : ∀ i ∈ S, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r))
    (hhigh : ∀ i ∈ S, ∀ t, M < collatzStep^[t] (collatzStep^[i+2] r))
    (hVisits : ∀ i ∈ S, ∃ a ≤ M, reachesTarget (4 * collatzStep^[i+2] r) a) :
    S.card ≤ (ordinaryOrbitMinimaUpTo M).card := by
  apply card_fourfold_arms_le_of_minima hescape S hodd
  intro i hi
  obtain ⟨a, haM, ha⟩ := hVisits i hi
  exact low_minimum_reaches_target ha (ordinary_fourfold_tail_above (hhigh i hi))
    ⟨a, haM, 0, by simp⟩

/-- Over a positive sample, large full arms above a common cutoff consume
distinct low orbit minima or one shared failed-landing fraction. -/
theorem card_large_fourfold_arms_le_minima_add_failure {r M N : ℕ}
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r) (S : Finset ℕ)
    (hodd : ∀ i ∈ S, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r))
    (hhigh : ∀ i ∈ S, ∀ t, M < collatzStep^[t] (collatzStep^[i+2] r))
    {ε : ℝ} (hε : 0 < ε)
    (hlarge : ∀ i ∈ S, ε ≤ predecessorFraction (4 * collatzStep^[i+2] r) N) :
    (S.card : ℝ) ≤ (ordinaryOrbitMinimaUpTo M).card +
      positiveStartsFraction (fun n => firstOddLanding M n = none) N / ε := by
  classical
  let A := fun i n => reachesTarget (4 * collatzStep^[i+2] r) n
  let Q := fun i => ∃ a ∈ ordinaryOrbitMinimaUpTo M, A i a
  let L := S.filter Q
  let U := S.filter (fun i => ¬Q i)
  have hsmall : (L.card : ℝ) ≤ (ordinaryOrbitMinimaUpTo M).card := by
    exact Nat.cast_le.mpr (card_fourfold_arms_le_of_minima hescape L
      (fun i hi => hodd i (Finset.mem_filter.mp hi).1) (fun _ hi => (Finset.mem_filter.mp hi).2))
  have hfailure {n i : ℕ} (hi : i ∈ U) (hn : A i n) : firstOddLanding M n = none := by
    obtain ⟨hiS, hnot⟩ := Finset.mem_filter.mp hi
    cases he : firstOddLanding M n with
    | none => rfl
    | some b =>
      have hb := firstOddLanding_some_spec he
      exact (hnot (low_minimum_reaches_target hn (ordinary_fourfold_tail_above (hhigh i hiS))
        ⟨b, hb.1, hb.2.2⟩)).elim
  have hsum := sum_positiveStartsFractions_le_of_disjoint (N := N) U A
    (fun n => firstOddLanding M n = none) (fun _ _ hi => hfailure hi)
    (fun _ i j hi hj hnI hnJ => ordinary_fourfold_arm_index_eq hescape
      (hodd i (Finset.mem_filter.mp hi).1) (hodd j (Finset.mem_filter.mp hj).1) hnI hnJ)
  have hu : (U.card : ℝ) ≤ positiveStartsFraction (fun n => firstOddLanding M n = none) N / ε := by
    apply (le_div_iff₀ hε).2
    calc
      _ = ∑ _i ∈ U, ε := by simp
      _ ≤ ∑ i ∈ U, positiveStartsFraction (A i) N :=
        Finset.sum_le_sum (fun i hi => hlarge i (Finset.mem_filter.mp hi).1)
      _ ≤ _ := hsum
  have hpartition : (L.card : ℝ) + U.card = S.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S) Q)
  linarith only [hsmall, hu, hpartition]

/-- The exact parity tail bounds the number of low orbit minima without an
external halving estimate. The low-odd-count part lies below the affine remainder. -/
theorem card_ordinaryOrbitMinimaUpTo_le_parity_tail {M m : ℕ}
    (hm : 0 < m) (hM : M < 2^(10*m)) :
    ((ordinaryOrbitMinimaUpTo M).card : ℝ) ≤
      7 * (243/32 : ℝ)^m + 1 + (2 : ℝ)^(10*m) * (3125/3456 : ℝ)^m := by
  classical
  let S := ordinaryOrbitMinimaUpTo M
  let Q := fun a => 3*m < shortcutOddCount (5*m) a
  let B := S.filter Q
  let G := S.filter (fun a => ¬Q a)
  have hbad : (B.card : ℝ) ≤ (2 : ℝ)^(10*m) * (3125/3456 : ℝ)^m := by
    refine (Nat.cast_le.mpr (Finset.card_le_card (t := (Finset.range (2^(10*m))).filter Q) ?_)).trans
      (shortcutOddCount_high_card_le m)
    intro a ha
    obtain ⟨haS, haQ⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((mem_ordinaryOrbitMinimaUpTo.mp haS).1.trans_lt hM), haQ⟩
  let V := 7 * (243/32 : ℝ)^m
  have hgood : (G.card : ℝ) ≤ V+1 := by
    have gsubset : G ⊆ Finset.range (⌊V⌋₊+1) := by
      intro a ha
      obtain ⟨haS, haQ⟩ := Finset.mem_filter.mp ha
      have hcount : shortcutOddCount (5*m) a ≤ 3*m := Nat.le_of_not_gt haQ
      have hs : (shortcutSlope (5*m) a : ℝ) ≤ (3 : ℝ)^(3*m) := by
        rw [shortcutSlope_eq_three_pow, Nat.cast_pow, Nat.cast_ofNat]
        exact pow_le_pow_right₀ (by norm_num) hcount
      obtain ⟨k, hk⟩ := exists_collatzIterate_eq_shortcutIterate (5*m) a
      have hmin : (a : ℝ) ≤ shortcutStep^[5*m] a := by
        exact_mod_cast (hk ▸ (mem_ordinaryOrbitMinimaUpTo.mp haS).2 k)
      have hbound : (a : ℝ)+1 ≤ (27/32 : ℝ)^m * (a : ℝ) + (243/32 : ℝ)^m := by
        calc
          _ ≤ (shortcutStep^[5*m] a : ℝ)+1 := by linarith
          _ ≤ _ := (shortcutIterate_add_one_le_affine (5*m) a).trans (by
            calc
              _ ≤ (3 : ℝ)^(3*m) / (2 : ℝ)^(5*m) * (a : ℝ) + (3/2 : ℝ)^(5*m) := by gcongr
              _ = _ := by
                rw [pow_mul (3 : ℝ) 3 m, pow_mul (2 : ℝ) 5 m, ← div_pow, pow_mul (3/2 : ℝ) 5 m]
                norm_num)
      have hrho : (27/32 : ℝ)^m ≤ 27/32 := by
        simpa only [pow_one] using (pow_le_pow_of_le_one (by norm_num : 0 ≤ (27/32 : ℝ))
          (by norm_num : (27/32 : ℝ) ≤ 1) hm)
      have hmul := mul_le_mul_of_nonneg_right hrho (Nat.cast_nonneg a : (0 : ℝ) ≤ a)
      have hV : (a : ℝ) ≤ V := by
        dsimp only [V]
        have hnon : (0 : ℝ) ≤ (243/32 : ℝ)^m := by positivity
        linarith only [hbound, hmul, hnon]
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hV))
    have hcard := Finset.card_le_card gsubset
    rw [Finset.card_range] at hcard
    have hf := Nat.floor_le (show 0 ≤ V by dsimp only [V]; positivity)
    have hreal : (G.card : ℝ) ≤ (⌊V⌋₊ : ℝ)+1 := by exact_mod_cast hcard
    linarith only [hreal, hf]
  have hp : (B.card : ℝ) + G.card = S.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S) Q)
  change (S.card : ℝ) ≤ V + 1 + _
  linarith only [hp, hgood, hbad]

/-- Too many high alternate arms with small genuine visitors exclude
divergence using just the integer orbit and the exact parity count. -/
theorem noDivergentOrbit_of_many_low_fourfold_visitors
    (hArms : ∀ r : ℕ, 0 < r → (∀ B, ∃ j, B < collatzStep^[j] r) →
      ∃ (M m : ℕ) (S : Finset ℕ), 0 < m ∧ M < 2^(10*m) ∧
        (∀ i ∈ S, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r)) ∧
        (∀ i ∈ S, ∀ t, M < collatzStep^[t] (collatzStep^[i+2] r)) ∧
        (7 * (243/32 : ℝ)^m + 1 + (2 : ℝ)^(10*m) * (3125/3456 : ℝ)^m < (S.card : ℝ)) ∧
        (∀ i ∈ S, ∃ a ≤ M, reachesTarget (4 * collatzStep^[i+2] r) a)) : NoDivergentOrbit := by
  intro r hr
  by_contra! hescape
  obtain ⟨M, m, S, hm, hM, hodd, hhigh, hcard, hvisit⟩ := hArms r hr hescape
  have hcount : (S.card : ℝ) ≤ (ordinaryOrbitMinimaUpTo M).card := by
    exact_mod_cast card_fourfold_arms_le_minima_of_low_visitors hescape S hodd hhigh hvisit
  have hmin := card_ordinaryOrbitMinimaUpTo_le_parity_tail hm hM
  linarith only [hcard, hcount, hmin]

/-- A finite collection of large full arms above one cutoff precludes any
unbounded orbit if its size exceeds the parity and failed-landing budget.
The failed-landing estimate and the lower arm bounds enter as hypotheses. -/
theorem noDivergentOrbit_of_many_large_fourfold_arms
    (E : ℕ → ℝ)
    (hFailure : ∀ M, ∀ᶠ N in atTop,
      positiveStartsFraction (fun n => firstOddLanding M n = none) N ≤ E M)
    (hArms : ∀ r : ℕ, 0 < r → (∀ B, ∃ j, B < collatzStep^[j] r) →
      ∃ (M m : ℕ) (S : Finset ℕ) (ε : ℝ), 0 < m ∧ M < 2^(10*m) ∧ 0 < ε ∧
        (∀ i ∈ S, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r)) ∧
        (∀ i ∈ S, ∀ t, M < collatzStep^[t] (collatzStep^[i+2] r)) ∧
        (7 * (243/32 : ℝ)^m + 1 + (2 : ℝ)^(10*m) * (3125/3456 : ℝ)^m + E M/ε
          < (S.card : ℝ)) ∧
        (∀ᶠ N in atTop, ∀ i ∈ S, ε ≤ predecessorFraction (4 * collatzStep^[i+2] r) N)) :
    NoDivergentOrbit := by
  intro r hr
  by_contra! hescape
  obtain ⟨M, m, S, ε, hm, hM, hε, hodd, hhigh, hcard, hmass⟩ := hArms r hr hescape
  obtain ⟨N, hNFail, hNMass⟩ := ((hFailure M).and hmass).exists
  have hcount := card_large_fourfold_arms_le_minima_add_failure hescape S hodd hhigh hε hNMass
  have hmin := card_ordinaryOrbitMinimaUpTo_le_parity_tail hm hM
  have hdiv := div_le_div_of_nonneg_right hNFail hε.le
  linarith only [hcard, hcount, hmin, hdiv]

end CollatzConjecture
