import Collatz.Community.Routes.HV06Restart
import Collatz.Community.Ledger.AdaptiveMarkedWindows

/-! Actual-source counting at resolved record-slope restarts.

This supports the existing HV06/Last Exit task. The suffix-record offset
estimate is imported from HV06Restart; the periodic counting helper and
finite word decompositions are imported from AdaptiveMarkedWindows.
No independence assumption about adaptively reached states is used.
-/

set_option maxHeartbeats 0

namespace CollatzConjecture.AdaptiveRestart

open Finset Function

def orbitBit (n : ℕ) : Bool := decide (¬Even n)

def trace : ℕ → ℕ → List Bool
  | 0, _ => []
  | t + 1, n => orbitBit n :: trace t (shortcutStep n)

def Record (t n : ℕ) : Prop := HV06Restart.record (trace t n)

noncomputable def scale (t j : ℕ) : ℝ := (3 : ℝ) ^ j / 2 ^ t

theorem trace_length (t n : ℕ) : (trace t n).length = t := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih => simp [trace, ih]

theorem step_affine (n : ℕ) :
    (shortcutStep n : ℚ) = HV06Restart.factor (orbitBit n) * n +
      (if orbitBit n then (1 / 2 : ℚ) else 0) := by
  by_cases he : Even n
  · have ht : 2 * shortcutStep n = n := by
      rw [shortcutStep, ite_eq_left he]
      rw [Nat.even_iff] at he
      omega
    have ht' : (2 : ℚ) * shortcutStep n = n := by exact_mod_cast ht
    simp [orbitBit, he, HV06Restart.factor]
    linarith
  · have ht : 2 * shortcutStep n = 3 * n + 1 := by
      rw [shortcutStep, ite_eq_right he]
      rw [Nat.even_iff] at he
      omega
    have ht' : (2 : ℚ) * shortcutStep n = 3 * n + 1 := by exact_mod_cast ht
    simp [orbitBit, he, HV06Restart.factor]
    linarith

theorem trace_affine (t n : ℕ) :
    (shortcutStep^[t] n : ℚ) = HV06Restart.slope (trace t n) * n +
      HV06Restart.offset (trace t n) := by
  induction t generalizing n with
  | zero => simp [trace, HV06Restart.slope, HV06Restart.offset]
  | succ t ih =>
    rw [iterate_succ_apply, ih, step_affine, trace,
      HV06Restart.slope, HV06Restart.offset]
    ring

theorem trace_slope (t n : ℕ) :
    HV06Restart.slope (trace t n) = (3 : ℚ) ^ shortcutOddCount t n / 2 ^ t := by
  induction t generalizing n with
  | zero => simp [trace, HV06Restart.slope, shortcutOddCount]
  | succ t ih =>
    rw [trace, HV06Restart.slope, ih, shortcutOddCount]
    by_cases he : Even n
    · simp [orbitBit, he, HV06Restart.factor, pow_succ]
      ring
    · simp [orbitBit, he, HV06Restart.factor, pow_succ]
      ring

theorem scale_pos (t j : ℕ) : 0 < scale t j := by unfold scale; positivity

theorem record_scale_le {t n j : ℕ} (hr : Record t n) (hj : shortcutOddCount t n = j) :
    scale t j ≤ 1 := by
  have h := HV06Restart.record_le (trace t n) hr
  rw [trace_slope, hj] at h
  have h' : (((3 : ℚ) ^ j / 2 ^ t : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.mpr h
  push_cast at h'
  unfold scale
  exact h'

theorem record_affine {t n j : ℕ} (hr : Record t n) (hj : shortcutOddCount t n = j) :
    ∃ e : ℝ, 0 ≤ e ∧ 2 * e ≤ t ∧
      (shortcutStep^[t] n : ℝ) = scale t j * n + e := by
  obtain ⟨he, het⟩ := HV06Restart.restart_offset (trace t n) hr
  rw [trace_length] at het
  have h := trace_affine t n
  rw [trace_slope, hj] at h
  refine ⟨(HV06Restart.offset (trace t n) : ℝ), by exact_mod_cast he,
    by exact_mod_cast het, ?_⟩
  unfold scale
  have h' := congrArg (fun q : ℚ => (q : ℝ)) h
  push_cast at h'
  exact h'

/-- An interval bound for an actual affine fiber, with the offsets allowed to vary. -/
theorem finite_affine_fiber {S : Finset ℕ} {a e y : ℝ}
    (ha : 0 < a) (he : 0 ≤ e)
    (hS : ∀ n ∈ S, ∃ b : ℝ, 0 ≤ b ∧ b ≤ e ∧ y = a * n + b) :
    a * S.card ≤ a + e := by
  classical
  by_cases hne : S.Nonempty
  · let lo := S.min' hne
    let hi := S.max' hne
    have hlo : lo ∈ S := min'_mem S hne
    have hhi : hi ∈ S := max'_mem S hne
    have hlhi : lo ≤ hi := min'_le S hi hhi
    have hsub : S ⊆ Icc lo hi := by
      intro n hn
      exact mem_Icc.mpr ⟨min'_le S n hn, le_max' S n hn⟩
    have hc : S.card ≤ hi - lo + 1 := by
      have h := card_le_card hsub
      rw [Nat.card_Icc] at h
      omega
    have hc' : (S.card : ℝ) ≤ (hi : ℝ) - lo + 1 := by
      have h : (S.card : ℝ) ≤ ((hi - lo : ℕ) : ℝ) + 1 := by exact_mod_cast hc
      simpa only [Nat.cast_sub hlhi] using h
    obtain ⟨bl, hbl, hble, hyl⟩ := hS lo hlo
    obtain ⟨bh, hbh, hbhe, hyh⟩ := hS hi hhi
    have hm := mul_le_mul_of_nonneg_left hc' ha.le
    nlinarith
  · have hs : S = ∅ := not_nonempty_iff_eq_empty.mp hne
    simp only [hs, card_empty, Nat.cast_zero, mul_zero]
    positivity

noncomputable def fixedBad (N t j M : ℕ) (R : Finset ℕ) : Finset ℕ := by
  classical
  exact (Icc 0 N).filter (fun n => Record t n ∧ shortcutOddCount t n = j ∧
    (M : ℝ) + t + 1 ≤ scale t j * N ∧ shortcutStep^[t] n % M ∈ R)

noncomputable def badRestarts (N T M : ℕ) (R : Finset ℕ) : Finset ℕ := by
  classical
  exact (Icc 0 N).filter (fun n => ∃ t ≤ T, Record t n ∧
    (M : ℝ) + t + 1 ≤ scale t (shortcutOddCount t n) * N ∧
    shortcutStep^[t] n % M ∈ R)

theorem periodic_count (M Y : ℕ) (R : Finset ℕ) (hM : 0 < M) :
    ((range Y).filter (fun y => y % M ∈ R)).card ≤ R.card * (Y / M + 1) := by
  classical
  have hc := MarkedDeviation.periodic_source_count (fun y => y % M ∈ R) M Y hM
    (fun y => by simp only [Nat.mod_mod])
  have hs : (range M).filter (fun y => y % M ∈ R) ⊆ R := by
    intro y hy
    obtain ⟨hyM, hR⟩ := mem_filter.mp hy
    simpa only [Nat.mod_eq_of_lt (mem_range.mp hyM)] using hR
  exact hc.trans (Nat.mul_le_mul_right _ (card_le_card hs))

/-- The count is in original integer sources, with no distributional premise. -/
theorem fixed_bad_bound (N t j M : ℕ) (R : Finset ℕ) (hM : 0 < M) :
    M * (fixedBad N t j M R).card ≤ (t + 2) * R.card * N := by
  classical
  let S := fixedBad N t j M R
  change M * S.card ≤ (t + 2) * R.card * N
  by_cases hne : S.Nonempty
  · have hdata : ∀ n ∈ S, n ≤ N ∧ Record t n ∧ shortcutOddCount t n = j ∧
        (M : ℝ) + t + 1 ≤ scale t j * N ∧ shortcutStep^[t] n % M ∈ R := by
      intro n hn
      simpa only [S, fixedBad, mem_filter, mem_Icc, zero_le, true_and] using hn
    obtain ⟨n0, hn0⟩ := hne
    have h0 := hdata n0 hn0
    let a := scale t j
    have ha : 0 < a := scale_pos t j
    have ha1 : a ≤ 1 := record_scale_le h0.2.1 h0.2.2.1
    have hres : (M : ℝ) + t + 1 ≤ a * N := h0.2.2.2.1
    let Y := ⌊a * N + (t : ℝ) / 2⌋₊ + 1
    let B := (range Y).filter (fun y => y % M ∈ R)
    have hY : (Y : ℝ) + M ≤ 2 * a * N := by
      have hf := Nat.floor_le (show 0 ≤ a * N + (t : ℝ) / 2 by positivity)
      dsimp [Y]
      push_cast
      nlinarith
    have hmap : ∀ n ∈ S, shortcutStep^[t] n ∈ B := by
      intro n hn
      have hd := hdata n hn
      obtain ⟨e, he, het, hy⟩ := record_affine hd.2.1 hd.2.2.1
      have hnR : (n : ℝ) ≤ N := by exact_mod_cast hd.1
      have hle : (shortcutStep^[t] n : ℝ) ≤ a * N + (t : ℝ) / 2 := by
        have hm := mul_le_mul_of_nonneg_left hnR ha.le
        change (shortcutStep^[t] n : ℝ) = a * n + e at hy
        linarith
      have hfloor := Nat.le_floor hle
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [Y]; omega), hd.2.2.2.2⟩
    have hB : (B.card : ℝ) ≤ (R.card : ℝ) * ((Y / M + 1 : ℕ) : ℝ) := by
      exact_mod_cast periodic_count M Y R hM
    have hquot : (M : ℝ) * ((Y / M + 1 : ℕ) : ℝ) ≤ (Y : ℝ) + M := by
      have hd := Nat.mul_div_le Y M
      have h : M * (Y / M + 1) ≤ Y + M := by
        nlinarith
      exact_mod_cast h
    have hB2 : (M : ℝ) * B.card ≤ 2 * a * N * R.card := by
      calc
        _ ≤ (M : ℝ) * ((R.card : ℝ) * ((Y / M + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
        _ = (R.card : ℝ) * ((M : ℝ) * ((Y / M + 1 : ℕ) : ℝ)) := by ring
        _ ≤ (R.card : ℝ) * ((Y : ℝ) + M) :=
          mul_le_mul_of_nonneg_left hquot (by positivity)
        _ ≤ (R.card : ℝ) * (2 * a * N) :=
          mul_le_mul_of_nonneg_left hY (by positivity)
        _ = _ := by ring
    have hfiber (y : ℕ) :
        a * ((S.filter (fun n => shortcutStep^[t] n = y)).card : ℝ) ≤ a + (t : ℝ) / 2 := by
      apply finite_affine_fiber ha (by positivity)
      intro n hn
      obtain ⟨hnS, hny⟩ := mem_filter.mp hn
      have hd := hdata n hnS
      obtain ⟨e, he, het, hy⟩ := record_affine hd.2.1 hd.2.2.1
      refine ⟨e, he, by linarith, ?_⟩
      rw [hny] at hy
      exact hy
    have hc : (S.card : ℝ) =
        ∑ y ∈ B, ((S.filter (fun n => shortcutStep^[t] n = y)).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_fiberwise hmap
    have hsum : a * S.card ≤ (B.card : ℝ) * (a + (t : ℝ) / 2) := by
      calc
        _ = ∑ y ∈ B, a * ((S.filter (fun n => shortcutStep^[t] n = y)).card : ℝ) := by
          rw [hc, mul_sum]
        _ ≤ ∑ _y ∈ B, (a + (t : ℝ) / 2) := sum_le_sum (fun y _ => hfiber y)
        _ = _ := by simp only [sum_const, nsmul_eq_mul]
    have hmul : a * ((M : ℝ) * S.card) ≤ a * ((2 * a + t) * R.card * N) := by
      calc
        _ = (M : ℝ) * (a * S.card) := by ring
        _ ≤ (M : ℝ) * ((B.card : ℝ) * (a + (t : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (a + (t : ℝ) / 2) * ((M : ℝ) * B.card) := by ring
        _ ≤ (a + (t : ℝ) / 2) * (2 * a * N * R.card) :=
          mul_le_mul_of_nonneg_left hB2 (by positivity)
        _ = _ := by ring
    have hSle : (M : ℝ) * S.card ≤ (2 * a + t) * R.card * N :=
      le_of_mul_le_mul_left hmul ha
    have hlast : (M : ℝ) * S.card ≤ ((t + 2 : ℕ) : ℝ) * R.card * N := by
      have hscale : 2 * a + t ≤ ((t + 2 : ℕ) : ℝ) := by push_cast; linarith
      have hm := mul_le_mul_of_nonneg_right hscale
        (show 0 ≤ (R.card : ℝ) * N by positivity)
      nlinarith only [hSle, hm]
    exact_mod_cast hlast
  · have hs : S = ∅ := not_nonempty_iff_eq_empty.mp hne
    simp only [hs, card_empty, mul_zero]
    positivity

theorem bad_restarts_bound (N T M : ℕ) (R : Finset ℕ) (hM : 0 < M) :
    M * (badRestarts N T M R).card ≤ 2 * (T + 1) ^ 3 * R.card * N := by
  classical
  let F := fun t => (range (T + 1)).biUnion (fun j => fixedBad N t j M R)
  have hs : badRestarts N T M R ⊆ (range (T + 1)).biUnion F := by
    intro n hn
    obtain ⟨hnN, t, ht, hr, hres, hR⟩ := mem_filter.mp hn
    refine mem_biUnion.mpr ⟨t, mem_range.mpr (by omega), ?_⟩
    refine mem_biUnion.mpr ⟨shortcutOddCount t n, mem_range.mpr ?_, ?_⟩
    · have h := shortcutOddCount_le t n
      omega
    · exact mem_filter.mpr ⟨hnN, hr, rfl, hres, hR⟩
  have hc : (badRestarts N T M R).card ≤
      ∑ t ∈ range (T + 1), ∑ j ∈ range (T + 1), (fixedBad N t j M R).card := by
    calc
      _ ≤ ((range (T + 1)).biUnion F).card := card_le_card hs
      _ ≤ ∑ t ∈ range (T + 1), (F t).card := card_biUnion_le
      _ ≤ _ := sum_le_sum (fun _ _ => card_biUnion_le)
  calc
    _ ≤ M * (∑ t ∈ range (T + 1), ∑ j ∈ range (T + 1), (fixedBad N t j M R).card) :=
      Nat.mul_le_mul_left _ hc
    _ = ∑ t ∈ range (T + 1), ∑ j ∈ range (T + 1), M * (fixedBad N t j M R).card := by
      simp only [mul_sum]
    _ ≤ ∑ t ∈ range (T + 1), ∑ _j ∈ range (T + 1), 2 * (T + 1) * R.card * N := by
      apply sum_le_sum
      intro t ht
      apply sum_le_sum
      intro j _
      have ht' : t + 2 ≤ 2 * (T + 1) := by have := mem_range.mp ht; omega
      exact (fixed_bad_bound N t j M R hM).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht'))
    _ = _ := by simp only [sum_const, card_range, smul_eq_mul]; ring

end CollatzConjecture.AdaptiveRestart
