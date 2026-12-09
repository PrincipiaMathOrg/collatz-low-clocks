import Collatz.Ledger.FourfoldClockWitness
import Collatz.Ledger.ShortcutCriticalFork
import Collatz.Ledger.ShortcutFirstHitProfile

/-! # Separating an inherited basin and late alternate arms by correction -/

namespace CollatzConjecture

open Function

/-- Every fixed finite set of starting values misses all sufficiently late
fourfold alternate arms on an unbounded ray. -/
theorem eventually_no_small_fourfold_visitors {r : ℕ} (hescape : HasUnboundedOrbit r) (M : ℕ) :
    ∃ J, ∀ i ≥ J, Odd (collatzStep^[i] r) → Odd (collatzStep^[i+2] r) →
      ∀ n ≤ M, ¬reachesTarget (4 * collatzStep^[i+2] r) n := by
  classical
  let P := fun n i => (Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r)) ∧
    reachesTarget (4 * collatzStep^[i+2] r) n
  let clock (n : ℕ) := if h : ∃ i, P n i then Nat.find h else 0
  let B := ∑ n ∈ Finset.range (M+1), clock n
  refine ⟨B+1, ?_⟩
  intro i hi hOdd hOdd' n hn hReach
  have hEx : ∃ t, P n t := ⟨i, ⟨hOdd, hOdd'⟩, hReach⟩
  have hchosen := Nat.find_spec hEx
  have heq : clock n = i := by
    simp only [clock, dite_eq_left hEx]
    exact ordinary_fourfold_arm_index_eq hescape hchosen.1 ⟨hOdd, hOdd'⟩ hchosen.2 hReach
  have hle : clock n ≤ B := Finset.single_le_sum (fun j _ => Nat.zero_le (clock j))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  omega

/-- Every first hit passing through a fixed earlier positive odd anchor
has at least the correction of that anchor's departure. -/
theorem not_smallShortcutCorrection_of_reaches_anchor {b z n h : ℕ} {C : ℝ}
    (hh : 0 < h) (hbz : shortcutStep^[h] b = z) (hz : HasUnboundedOrbit z)
    (hb : shortcutReachesTarget b n) (hgap : C < shortcutLogCorrection b) :
    ¬shortcutFirstHitProfile z (fun _ _ _ c => c ≤ C) n := by
  intro hFirst
  obtain ⟨j, _, hj⟩ := (shortcutFirstHitProfile_shear hbz hz
    (fun _ _ _ c => c ≤ C)).mp ⟨hFirst, hb⟩
  have hnon : 0 ≤ shortcutPrefixCorrection j n :=
    Finset.sum_nonneg (fun _ _ => shortcutLogCorrection_nonneg _)
  have hterm : shortcutLogCorrection b ≤ shortcutPrefixCorrection h b := by
    have hterm' := Finset.single_le_sum (f := fun i => shortcutLogCorrection (shortcutStep^[i] b))
      (fun i _ => shortcutLogCorrection_nonneg (shortcutStep^[i] b)) (Finset.mem_range.mpr hh)
    simpa only [shortcutPrefixCorrection, iterate_zero_apply] using hterm'
  change shortcutPrefixCorrection j n + shortcutPrefixCorrection h b ≤ C at hj
  linarith only [hj, hterm, hnon, hgap]

private theorem shortcut_step_double_for_correction (v : ℕ) : shortcutStep (2*v) = v := by
  simp only [shortcutStep, ite_eq_left (even_two_mul v)]
  omega

private theorem evenShortcuts_from_fourfold {z : ℕ} : shortcutStep^[2] (4*z) = z := by
  rw [show (2 : ℕ) = 1+1 by decide, iterate_add_apply, iterate_one,
    show 4*z = 2*(2*z) by omega, shortcut_step_double_for_correction, shortcut_step_double_for_correction]

private theorem correction_from_fourfold_eq_zero (z : ℕ) : shortcutPrefixCorrection 2 (4*z) = 0 := by
  have he : Even (4*z) := by rw [show 4*z = 2*(2*z) by omega]; exact even_two_mul _
  have hc : shortcutStep (4*z) = 2*z := by rw [show 4*z = 2*(2*z) by omega, shortcut_step_double_for_correction]
  simp [shortcutPrefixCorrection, Finset.sum_range_succ, shortcutLogCorrection, he, hc]

private theorem ordinary_no_return_of_unbounded {z : ℕ} (hz : HasUnboundedOrbit z) :
    ∀ t > 0, collatzStep^[t] z ≠ z := by
  intro t ht he
  obtain ⟨B, hB⟩ := orbit_bounded_of_repeat ht (show collatzStep^[0] z = collatzStep^[t] z by
    simpa only [iterate_zero_apply] using he.symm)
  obtain ⟨i, hi⟩ := hz B
  exact (not_lt_of_ge (hB i)) hi

/-- A sufficiently small correction gate captures the full bypass at an
exponent-one edge whose alternate arm has no visitor below the dyadic cutoff.
The inherited gate is translated by the exact correction of the one-step leg. -/
theorem positiveStartsFraction_smallCorrection_shear_eq_fourfold_gain {p z a : ℕ} {C : ℝ}
    (hp : Odd p) (hzOdd : Odd z) (hpz : 3*p+1 = 2*z) (hz : HasUnboundedOrbit z)
    (hHigh : 2^a ≤ z) (hNoLow : ∀ n < 2^a, ¬reachesTarget (4*z) n)
    (hC : 300 * (99 / 50 : ℝ)^10 * (99 / 100 : ℝ)^a ≤ C) (N : ℕ) :
    positiveStartsFraction (shortcutFirstHitProfile z (fun _ _ _ c => c ≤ C)) N -
      positiveStartsFraction (shortcutFirstHitProfile p
        (fun _ _ _ c => c + shortcutPrefixCorrection 1 p ≤ C)) N =
      predecessorFraction (4*z) N + positiveStartsFraction (fun n => n = z ∨ n = 2*z) N := by
  have hmod : z % 3 = 2 := by omega
  have hStep : shortcutStep^[1] p = z := by
    rw [iterate_one, shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hp), hpz]
    omega
  have hnon : 0 ≤ C := le_trans (by positivity) hC
  have hTwo : 0 < (2 : ℕ)^a := by positivity
  let E := fun (_ _ _ : ℕ) (c : ℝ) => c ≤ C
  have hEvent (n : ℕ) : (shortcutFirstHitProfile z E n ∧ ¬shortcutReachesTarget p n) ↔
      reachesTarget z n ∧ ¬reachesTarget p n := by
    have hpBridge := (shortcutReachesTarget_iff_reachesTarget_of_odd (n := n) hp)
    have hzBridge := (shortcutReachesTarget_iff_reachesTarget_of_odd (n := n) hzOdd)
    constructor
    · rintro ⟨⟨k, hk, _⟩, hn⟩
      exact ⟨hzBridge.mp ⟨k, hk.1⟩, fun h => hn (hpBridge.mpr h)⟩
    · intro hn
      refine ⟨?_, fun h => hn.2 (hpBridge.mp h)⟩
      rcases (ordinary_bypass_iff_fourfold_branch_or_entry hp hzOdd hpz (ordinary_no_return_of_unbounded hz)).mp hn with hArm | hEq | hEq
      · obtain ⟨l, hl⟩ := shortcutReachesTarget_iff_exists_firstHit.mp
          ((shortcutReachesTarget_fourfold_iff hmod).mpr hArm)
        have hFirst := hl.append_of_unbounded evenShortcuts_from_fourfold hz
        have hAll (j : ℕ) (hj : j < l) : 2^a ≤ shortcutStep^[j] n := by
          by_contra! hlower
          have hh : reachesTarget (4*z) (shortcutStep^[j] n) :=
            (shortcutReachesTarget_fourfold_iff hmod).mp
              ⟨l-j, by rw [← iterate_add_apply, Nat.sub_add_cancel hj.le, hl.1]⟩
          exact hNoLow _ hlower hh
        have hnpos : 0 < n := by
          by_contra! hzero
          exact hNoLow n (hzero.trans_lt hTwo) hArm
        have hUnbounded : HasUnboundedOrbit n := by
          obtain ⟨m, hm⟩ := hn.1
          intro B
          obtain ⟨j, hj⟩ := hz B
          exact ⟨j+m, by rwa [iterate_add_apply, hm]⟩
        refine ⟨l+2, hFirst, ?_⟩
        have hBound := shortcutCorrection_prefix_le_of_unbounded_of_dyadicLower hnpos hUnbounded hAll
        change shortcutPrefixCorrection (l+2) n ≤ C
        rw [shortcutPrefixCorrection_add, hl.1, correction_from_fourfold_eq_zero, add_zero]
        exact hBound.trans hC
      · subst n
        exact ⟨0, ⟨rfl, fun j hj => (Nat.not_lt_zero j hj).elim⟩,
          by simpa [E, shortcutPrefixCorrection] using hnon⟩
      · subst n
        refine ⟨1, ⟨?_, ?_⟩, ?_⟩
        · rw [iterate_one, shortcut_step_double_for_correction]
        · intro j hj
          rw [show j = 0 by omega, iterate_zero_apply]
          have hzPos : 0 < z := hTwo.trans_le hHigh
          omega
        · simpa [E, shortcutPrefixCorrection, shortcutLogCorrection, even_two_mul] using hnon
  have hparts := positiveStartsFraction_firstHitProfile_shear hStep hz E N
  have hGain := ordinary_predecessorFraction_gain_eq_fourfold_branch_add_entry hp hzOdd hpz
    (ordinary_no_return_of_unbounded hz) N
  rw [predecessorFraction_sub_eq_addedPredecessors (show reachesTarget z p from
    (shortcutReachesTarget_iff_reachesTarget_of_odd hzOdd).mp ⟨1, hStep⟩)] at hGain
  have hMass : positiveStartsFraction (fun n => shortcutFirstHitProfile z E n ∧ ¬shortcutReachesTarget p n) N =
      positiveStartsFraction (fun n => reachesTarget z n ∧ ¬reachesTarget p n) N :=
    le_antisymm (positiveStartsFraction_mono (fun n => (hEvent n).mp) N)
      (positiveStartsFraction_mono (fun n => (hEvent n).mpr) N)
  change positiveStartsFraction (shortcutFirstHitProfile z E) N -
    positiveStartsFraction (shortcutFirstHitProfile p (fun s k g c =>
      E s (k+1) (g + shortcutOddCount 1 p) (c + shortcutPrefixCorrection 1 p))) N = _
  linarith only [hparts, hGain, hMass]

/-- Disjoint selected incoming profiles contribute their entire finite mass
to the correction contrast if their actual continuations visit the alternate arm. -/
theorem sum_side_profiles_le_smallCorrection_shear {p z : ℕ} {C : ℝ}
    (hp : Odd p) (hzOdd : Odd z) (hpz : 3*p+1 = 2*z) (hz : HasUnboundedOrbit z)
    (A : Finset ℕ) (budget : ℕ → ℝ) (selected : ℕ → ℕ → Prop) (N : ℕ)
    (hSuffix : ∀ a ∈ A, ∃ j, shortcutStep^[j] a = 4*z ∧
      budget a + shortcutPrefixCorrection j a ≤ C)
    (hPrefix : ∀ a ∈ A, ∀ n, selected a n →
      shortcutFirstHitProfile a (fun _ _ _ c => c ≤ budget a) n)
    (hDisjoint : ∀ n a b, a ∈ A → b ∈ A → selected a n → selected b n → a = b) :
    (∑ a ∈ A, positiveStartsFraction (selected a) N) ≤
      positiveStartsFraction (shortcutFirstHitProfile z (fun _ _ _ c => c ≤ C)) N -
        positiveStartsFraction (shortcutFirstHitProfile p
          (fun _ _ _ c => c + shortcutPrefixCorrection 1 p ≤ C)) N := by
  have hmod : z % 3 = 2 := by omega
  have hStep : shortcutStep^[1] p = z := by
    rw [iterate_one, shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hp), hpz]
    omega
  let E := fun (_ _ _ : ℕ) (c : ℝ) => c ≤ C
  have hSubset (n a : ℕ) (ha : a ∈ A) (hn : selected a n) :
      shortcutFirstHitProfile z E n ∧ ¬shortcutReachesTarget p n := by
    obtain ⟨j, hj, hjBound⟩ := hSuffix a ha
    obtain ⟨k, hk, hkBound⟩ := hPrefix a ha n hn
    have hAlt : shortcutStep^[j+2] a = z := by
      rw [Nat.add_comm, iterate_add_apply, hj, evenShortcuts_from_fourfold]
    have hAltBound : shortcutPrefixCorrection (j+2) a = shortcutPrefixCorrection j a := by
      rw [shortcutPrefixCorrection_add, hj, correction_from_fourfold_eq_zero, add_zero]
    have hVia : shortcutReachesTarget (4*z) n :=
      ⟨j+k, by rw [iterate_add_apply, hk.1, hj]⟩
    have hBypass := (ordinary_bypass_iff_fourfold_branch_or_entry hp hzOdd hpz
      (ordinary_no_return_of_unbounded hz)).mpr
      (Or.inl ((shortcutReachesTarget_fourfold_iff hmod).mp hVia))
    refine ⟨⟨k+(j+2), hk.append_of_unbounded hAlt hz, ?_⟩,
      fun h => hBypass.2 ((shortcutReachesTarget_iff_reachesTarget_of_odd hp).mp h)⟩
    change shortcutPrefixCorrection (k+(j+2)) n ≤ C
    rw [shortcutPrefixCorrection_add, hk.1, hAltBound]
    change shortcutPrefixCorrection k n ≤ budget a at hkBound
    linarith only [hkBound, hjBound]
  have hsum := sum_positiveStartsFractions_le_of_disjoint (N := N) A selected
    (fun n => shortcutFirstHitProfile z E n ∧ ¬shortcutReachesTarget p n) hSubset hDisjoint
  have hparts := positiveStartsFraction_firstHitProfile_shear hStep hz E N
  change (∑ a ∈ A, positiveStartsFraction (selected a) N) ≤
    positiveStartsFraction (shortcutFirstHitProfile z E) N -
    positiveStartsFraction (shortcutFirstHitProfile p (fun n k g c =>
      E n (k+1) (g + shortcutOddCount 1 p) (c + shortcutPrefixCorrection 1 p))) N
  linarith only [hsum, hparts]

/-- Incoming profiles at pairwise incomparable ancestor states can be
added even when their correction gates or source scales differ. -/
theorem sum_incomparable_side_profiles_le_smallCorrection_shear {p z : ℕ} {C : ℝ}
    (hp : Odd p) (hzOdd : Odd z) (hpz : 3*p+1 = 2*z) (hz : HasUnboundedOrbit z)
    (A : Finset ℕ) (budget : ℕ → ℝ) (N : ℕ)
    (hSuffix : ∀ a ∈ A, ∃ j, shortcutStep^[j] a = 4*z ∧
      budget a + shortcutPrefixCorrection j a ≤ C)
    (hIncomparable : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬shortcutReachesTarget b a) :
    (∑ a ∈ A, positiveStartsFraction (shortcutFirstHitProfile a (fun _ _ _ c => c ≤ budget a)) N) ≤
      positiveStartsFraction (shortcutFirstHitProfile z (fun _ _ _ c => c ≤ C)) N -
        positiveStartsFraction (shortcutFirstHitProfile p
          (fun _ _ _ c => c + shortcutPrefixCorrection 1 p ≤ C)) N := by
  apply sum_side_profiles_le_smallCorrection_shear hp hzOdd hpz hz A budget _ N hSuffix
    (fun _ _ _ hn => hn)
  rintro n a b ha hb ⟨i, hi, _⟩ ⟨j, hj, _⟩
  by_contra hne
  rcases le_total i j with hij | hji
  · exact hIncomparable a ha b hb hne
      ⟨j-i, by rw [← hi.1, ← iterate_add_apply, Nat.sub_add_cancel hij, hj.1]⟩
  · exact hIncomparable b hb a ha (Ne.symm hne)
      ⟨i-j, by rw [← hj.1, ← iterate_add_apply, Nat.sub_add_cancel hji, hi.1]⟩

/-- At one common landing cutoff, distinct labels give disjoint incoming
profiles even when their full predecessor basins overlap. -/
theorem sum_side_firstLanding_profiles_le_smallCorrection_shear {p z M : ℕ} {C : ℝ}
    (hp : Odd p) (hzOdd : Odd z) (hpz : 3*p+1 = 2*z) (hz : HasUnboundedOrbit z)
    (A : Finset ℕ) (budget : ℕ → ℝ) (N : ℕ)
    (hSuffix : ∀ a ∈ A, ∃ j, shortcutStep^[j] a = 4*z ∧
      budget a + shortcutPrefixCorrection j a ≤ C) :
    (∑ a ∈ A, positiveStartsFraction (fun n => firstOddLanding M n = some a ∧
      shortcutFirstHitProfile a (fun _ _ _ c => c ≤ budget a) n) N) ≤
      positiveStartsFraction (shortcutFirstHitProfile z (fun _ _ _ c => c ≤ C)) N -
      positiveStartsFraction (shortcutFirstHitProfile p
        (fun _ _ _ c => c + shortcutPrefixCorrection 1 p ≤ C)) N := by
  exact sum_side_profiles_le_smallCorrection_shear hp hzOdd hpz hz A budget _ N hSuffix
    (fun _ _ _ h => h.2) (fun _ _ _ _ _ ha hb => Option.some.inj (ha.1.symm.trans hb.1))

end CollatzConjecture
