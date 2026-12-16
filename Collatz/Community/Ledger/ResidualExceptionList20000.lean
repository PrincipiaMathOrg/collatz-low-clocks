/- Residual exception list for even h < 20000 at B = 82 + 288*h.
    The first merger of the shortcut orbits of B and 9*B-1 along the
    B-orbit is at or above B exactly for the 11 listed even h. -/
import Mathlib

namespace CollatzConjecture.ResidualExceptionList

set_option maxRecDepth 10000

/-- Shortcut step: T(2m) = m, T(2m+1) = 3m+2. -/
def step (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem step_pos {n : Nat} (hn : 0 < n) : 0 < step n := by
  unfold step
  split <;> omega

theorem iterate_pos : ∀ {t x : Nat}, 0 < x → 0 < step^[t] x := by
  intro t x
  induction t generalizing x with
  | zero =>
      intro hx
      simp only [Function.iterate_zero_apply]
      exact hx
  | succ t ih =>
      intro hx
      rw [Function.iterate_succ_apply]
      exact ih (step_pos hx)

/-- First synchronous meeting value of the orbits of a and b, searching
    clocks 0, 1, ..., fuel-1; returns 0 if none is found. -/
def firstMeet : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, a, b => if a == b then a else firstMeet fuel (step a) (step b)

theorem firstMeet_spec : ∀ {fuel a b v : Nat}, firstMeet fuel a b = v → v ≠ 0 →
    ∃ t, t < fuel ∧ step^[t] a = step^[t] b ∧ v = step^[t] a ∧
      ∀ s < t, step^[s] a ≠ step^[s] b := by
  intro fuel
  induction fuel with
  | zero =>
      intro a b v h hv
      simp only [firstMeet] at h
      exact absurd h.symm hv
  | succ fuel ih =>
      intro a b v h hv
      by_cases hab : a = b
      · refine ⟨0, by omega, ?_, ?_, ?_⟩
        · simp [hab]
        · simp [firstMeet, hab] at h
          simp only [Function.iterate_zero_apply]
          exact h.symm.trans hab.symm
        · intro s hs
          omega
      · have h2 : firstMeet fuel (step a) (step b) = v := by
          simp only [firstMeet, hab, beq_iff_eq, ↓reduceIte] at h
          exact h
        obtain ⟨t, ht, hmeet, hveq, hmin⟩ := ih h2 hv
        refine ⟨t + 1, by omega, ?_, ?_, ?_⟩
        · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hmeet]
        · rw [hveq, Function.iterate_succ_apply]
        · intro s hs
          cases s with
          | zero =>
              simp only [Function.iterate_zero_apply]
              exact hab
          | succ s =>
              rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
              exact hmin s (by omega)

theorem firstMeet_ne_zero : ∀ {fuel a b : Nat}, 0 < a →
    (∃ t, t < fuel ∧ step^[t] a = step^[t] b) → firstMeet fuel a b ≠ 0 := by
  intro fuel
  induction fuel with
  | zero =>
      intro a b _ hex
      exfalso
      obtain ⟨t, ht, _⟩ := hex
      omega
  | succ fuel ih =>
      intro a b ha hex
      obtain ⟨t, ht, hm⟩ := hex
      by_cases hab : a = b
      · have hb : 0 < b := by omega
        simp only [firstMeet, hab, beq_iff_eq, ↓reduceIte]
        exact ne_of_gt hb
      · cases t with
        | zero =>
            simp only [Function.iterate_zero_apply] at hm
            exact absurd hm hab
        | succ t =>
            have hm' : step^[t] (step a) = step^[t] (step b) := by
              rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at hm
            simp only [firstMeet, hab, beq_iff_eq, ↓reduceIte]
            exact ih (step_pos ha) ⟨t, by omega, hm'⟩

/-- Shortcut steps needed to reach 2, searching at most `fuel` steps. -/
def stepsToTwo : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, x => if x == 2 then 0 else 1 + stepsToTwo f (step x)

theorem stepsToTwo_spec : ∀ {f x : Nat}, stepsToTwo f x < f →
    step^[stepsToTwo f x] x = 2 ∧ ∀ s < stepsToTwo f x, step^[s] x ≠ 2 := by
  intro f
  induction f with
  | zero =>
      intro x h
      simp only [stepsToTwo] at h
      exact absurd h (lt_irrefl 0)
  | succ f ih =>
      intro x h
      by_cases hx : x = 2
      · have hval : stepsToTwo (f + 1) x = 0 := by
          simp [stepsToTwo, hx]
        rw [hval]
        constructor
        · simp [hx]
        · intro s hs
          omega
      · have hval : stepsToTwo (f + 1) x = 1 + stepsToTwo f (step x) := by
          simp [stepsToTwo, hx]
        have hlt : stepsToTwo f (step x) < f := by omega
        obtain ⟨h1, h2⟩ := ih hlt
        rw [hval]
        constructor
        · rw [show 1 + stepsToTwo f (step x) = stepsToTwo f (step x) + 1 by omega,
            Function.iterate_succ_apply]
          exact h1
        · intro s hs hseq
          cases s with
          | zero =>
              simp only [Function.iterate_zero_apply] at hseq
              exact hx hseq
          | succ s =>
              rw [Function.iterate_succ_apply] at hseq
              exact h2 s (by omega) hseq

theorem step_iter_two_le : ∀ k : Nat, step^[k] 2 ≤ 2 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h3 : step^[k] 2 = 0 ∨ step^[k] 2 = 1 ∨ step^[k] 2 = 2 := by omega
      rcases h3 with h | h | h <;> rw [h] <;> decide

/-- Common values of two orbits reaching 2 have a constant clock
    difference: i' + j2 = j' + i2. -/
theorem index_diff {B U i2 j2 i' j' : Nat}
    (hB2 : step^[i2] B = 2) (hBmin : ∀ s < i2, step^[s] B ≠ 2)
    (hU2 : step^[j2] U = 2) (hUmin : ∀ s < j2, step^[s] U ≠ 2)
    (hi' : i' ≤ i2) (hj' : j' ≤ j2) (hm : step^[i'] B = step^[j'] U) :
    i' + j2 = j' + i2 := by
  have hwU : step^[j'] U = step^[i'] B := hm.symm
  have hstepB : step^[i2 - i'] (step^[i'] B) = 2 := by
    calc step^[i2 - i'] (step^[i'] B) = step^[i2 - i' + i'] B :=
          (Function.iterate_add_apply step (i2 - i') i' B).symm
      _ = step^[i2] B := by rw [show i2 - i' + i' = i2 by omega]
      _ = 2 := hB2
  have hstepU : step^[j2 - j'] (step^[j'] U) = 2 := by
    calc step^[j2 - j'] (step^[j'] U) = step^[j2 - j' + j'] U :=
          (Function.iterate_add_apply step (j2 - j') j' U).symm
      _ = step^[j2] U := by rw [show j2 - j' + j' = j2 by omega]
      _ = 2 := hU2
  have hfirstB : ∀ s < i2 - i', step^[s] (step^[i'] B) ≠ 2 := by
    intro s hs heq
    apply hBmin (i' + s) (by omega)
    have e : i' + s = s + i' := by omega
    rw [e, Function.iterate_add_apply]
    exact heq
  have hfirstU : ∀ s < j2 - j', step^[s] (step^[j'] U) ≠ 2 := by
    intro s hs heq
    apply hUmin (j' + s) (by omega)
    have e : j' + s = s + j' := by omega
    rw [e, Function.iterate_add_apply]
    exact heq
  by_cases hw2 : step^[i'] B = 2
  · have hi'eq : i' = i2 := by
      by_contra hc
      have hlt : i' < i2 := by omega
      exact hBmin i' hlt hw2
    have hj'eq : j' = j2 := by
      by_contra hc
      have hlt : j' < j2 := by omega
      exact hUmin j' hlt (by rw [hwU]; exact hw2)
    omega
  · have ha : 0 < i2 - i' := by
      by_contra hc
      have heq : i' = i2 := by omega
      apply hw2
      rw [heq]
      exact hB2
    have hb : 0 < j2 - j' := by
      by_contra hc
      have heq : j' = j2 := by omega
      apply hw2
      rw [← hwU, heq]
      exact hU2
    have hab : i2 - i' = j2 - j' := by
      by_contra hc
      rcases lt_or_gt_of_ne hc with h | h
      · exact hfirstU (i2 - i') (by omega) (by rw [hwU]; exact hstepB)
      · exact hfirstB (j2 - j') (by omega) (by rw [← hwU]; exact hstepU)
    omega

/-- First common value along the B-orbit, computed by an offset
    synchronous walk: common values have constant clock difference
    `stepsToTwo B - stepsToTwo U`. -/
def firstMergerVal (B U : Nat) : Nat :=
  let i2 := stepsToTwo 340 B
  let j2 := stepsToTwo 340 U
  if j2 ≤ i2 then firstMeet 340 (step^[i2 - j2] B) U
  else firstMeet 340 B (step^[j2 - i2] U)

theorem firstMergerVal_formula (B U : Nat) : firstMergerVal B U =
    if stepsToTwo 340 U ≤ stepsToTwo 340 B then
      firstMeet 340 (step^[stepsToTwo 340 B - stepsToTwo 340 U] B) U
    else
      firstMeet 340 B (step^[stepsToTwo 340 U - stepsToTwo 340 B] U) := rfl

theorem firstMergerVal_eq_of_common {B U i2 j2 i j : Nat}
    (hB2 : step^[i2] B = 2) (hBmin : ∀ s < i2, step^[s] B ≠ 2)
    (hU2 : step^[j2] U = 2) (hUmin : ∀ s < j2, step^[s] U ≠ 2)
    (hi2 : i2 = stepsToTwo 340 B) (hj2 : j2 = stepsToTwo 340 U)
    (hBpos : 0 < B) (hj2lt : j2 < 340) (hi2lt : i2 < 340)
    (hi : i ≤ i2) (hj : j ≤ j2) (hm : step^[i] B = step^[j] U)
    (hmin : ∀ i' < i, ∀ j' ≤ j2, step^[i'] B ≠ step^[j'] U) :
    firstMergerVal B U = step^[i] B := by
  have hdiff : i + j2 = j + i2 := index_diff hB2 hBmin hU2 hUmin hi hj hm
  by_cases hcase : j2 ≤ i2
  · have hfm : firstMergerVal B U = firstMeet 340 (step^[i2 - j2] B) U := by
      rw [firstMergerVal_formula, if_pos (by omega), ← hi2, ← hj2]
    have hmeet : step^[j] (step^[i2 - j2] B) = step^[j] U := by
      rw [← Function.iterate_add_apply]
      have e : j + (i2 - j2) = i := by omega
      rw [e]
      exact hm
    have hne : firstMeet 340 (step^[i2 - j2] B) U ≠ 0 := firstMeet_ne_zero (iterate_pos hBpos) ⟨j, by omega, hmeet⟩
    obtain ⟨t, _, hmt, hveq, hmins⟩ := firstMeet_spec (a := step^[i2 - j2] B) (b := U)
      (v := firstMeet 340 (step^[i2 - j2] B) U) rfl hne
    have htj : t ≤ j := by
      by_contra hc
      push Not at hc
      exact hmins j hc hmeet
    have htj2 : t ≤ j2 := le_trans htj hj
    have heqidx : t + (i2 - j2) = i := by
      by_contra hc
      have hlt : t + (i2 - j2) < i := by omega
      have hcommon : step^[t] (step^[i2 - j2] B) = step^[t] U := hmt
      rw [← Function.iterate_add_apply] at hcommon
      exact hmin (t + (i2 - j2)) hlt t htj2 hcommon
    rw [hfm, hveq, ← Function.iterate_add_apply, heqidx]
  · have hcase' : i2 < j2 := by omega
    have hfm : firstMergerVal B U = firstMeet 340 B (step^[j2 - i2] U) := by
      rw [firstMergerVal_formula, if_neg (by omega), ← hi2, ← hj2]
    have hmeet : step^[i] B = step^[i] (step^[j2 - i2] U) := by
      rw [← Function.iterate_add_apply]
      have e : i + (j2 - i2) = j := by omega
      rw [e]
      exact hm
    have hne : firstMeet 340 B (step^[j2 - i2] U) ≠ 0 := firstMeet_ne_zero hBpos ⟨i, by omega, hmeet⟩
    obtain ⟨t, _, hmt, hveq, hmins⟩ := firstMeet_spec (a := B) (b := step^[j2 - i2] U)
      (v := firstMeet 340 B (step^[j2 - i2] U)) rfl hne
    have hti : t ≤ i := by
      by_contra hc
      push Not at hc
      exact hmins i hc hmeet
    have hlej : t + (j2 - i2) ≤ j := by omega
    have heqidx : t + (j2 - i2) = j := by
      by_contra hc
      have hlt : t + (j2 - i2) < j := by omega
      have hcommon : step^[t] B = step^[t] (step^[j2 - i2] U) := hmt
      rw [← Function.iterate_add_apply] at hcommon
      have htlt : t < i := by omega
      exact hmin t htlt (t + (j2 - i2)) (by omega) hcommon
    have hteq : t = i := by omega
    rw [hfm, hveq, hteq]

theorem common_of_firstMergerVal {B U i2 j2 : Nat}
    (hB2 : step^[i2] B = 2) (hBmin : ∀ s < i2, step^[s] B ≠ 2)
    (hU2 : step^[j2] U = 2) (hUmin : ∀ s < j2, step^[s] U ≠ 2)
    (hi2 : i2 = stepsToTwo 340 B) (hj2 : j2 = stepsToTwo 340 U)
    (hBpos : 0 < B) (hB2lt : 2 < B) (hge : B ≤ firstMergerVal B U) :
    ∃ i j, i ≤ i2 ∧ j ≤ j2 ∧ step^[i] B = step^[j] U ∧
      firstMergerVal B U = step^[i] B ∧
      ∀ i' < i, ∀ j' ≤ j2, step^[i'] B ≠ step^[j'] U := by
  by_cases hcase : j2 ≤ i2
  · have hfm : firstMergerVal B U = firstMeet 340 (step^[i2 - j2] B) U := by
      rw [firstMergerVal_formula, if_pos (by omega), ← hi2, ← hj2]
    have hge' : B ≤ firstMeet 340 (step^[i2 - j2] B) U := by rwa [hfm] at hge
    have hne : firstMeet 340 (step^[i2 - j2] B) U ≠ 0 := by omega
    obtain ⟨t, _, hmt, hveq, hmins⟩ := firstMeet_spec (a := step^[i2 - j2] B) (b := U)
      (v := firstMeet 340 (step^[i2 - j2] B) U) rfl hne
    have htj2 : t ≤ j2 := by
      by_contra hc
      push Not at hc
      have hle2 : step^[t] U ≤ 2 := by
        have e1 : step^[t] U = step^[t - j2] (step^[j2] U) := by
          rw [← Function.iterate_add_apply]
          have e2 : t - j2 + j2 = t := by omega
          rw [e2]
        rw [e1, hU2]
        exact step_iter_two_le _
      omega
    have hcommon : step^[t + (i2 - j2)] B = step^[t] U := by
      rw [Function.iterate_add_apply]
      exact hmt
    refine ⟨t + (i2 - j2), t, by omega, htj2, hcommon, ?_, ?_⟩
    · rw [hfm, hveq, ← Function.iterate_add_apply]
    · intro i' hi' j' hj' hcommon'
      have hdiff' : i' + j2 = j' + i2 :=
        index_diff hB2 hBmin hU2 hUmin (by omega) hj' hcommon'
      have ht'lt : j' < t := by omega
      have hsync : step^[j'] (step^[i2 - j2] B) = step^[j'] U := by
        rw [← Function.iterate_add_apply]
        have e : j' + (i2 - j2) = i' := by omega
        rw [e]
        exact hcommon'
      exact hmins j' ht'lt hsync
  · have hcase' : i2 < j2 := by omega
    have hfm : firstMergerVal B U = firstMeet 340 B (step^[j2 - i2] U) := by
      rw [firstMergerVal_formula, if_neg (by omega), ← hi2, ← hj2]
    have hge' : B ≤ firstMeet 340 B (step^[j2 - i2] U) := by rwa [hfm] at hge
    have hne : firstMeet 340 B (step^[j2 - i2] U) ≠ 0 := by omega
    obtain ⟨t, _, hmt, hveq, hmins⟩ := firstMeet_spec (a := B) (b := step^[j2 - i2] U)
      (v := firstMeet 340 B (step^[j2 - i2] U)) rfl hne
    have hti2 : t ≤ i2 := by
      by_contra hc
      push Not at hc
      have hle2 : step^[t] B ≤ 2 := by
        have e1 : step^[t] B = step^[t - i2] (step^[i2] B) := by
          rw [← Function.iterate_add_apply]
          have e2 : t - i2 + i2 = t := by omega
          rw [e2]
        rw [e1, hB2]
        exact step_iter_two_le _
      omega
    have hcommon : step^[t] B = step^[t + (j2 - i2)] U := by
      rw [Function.iterate_add_apply]
      exact hmt
    refine ⟨t, t + (j2 - i2), hti2, by omega, hcommon, ?_, ?_⟩
    · rw [hfm, hveq]
    · intro i' hi' j' hj' hcommon'
      have hdiff' : i' + j2 = j' + i2 :=
        index_diff hB2 hBmin hU2 hUmin (by omega) hj' hcommon'
      have ht'lt : i' < t := hi'
      have hsync : step^[i'] B = step^[i'] (step^[j2 - i2] U) := by
        rw [← Function.iterate_add_apply]
        have e : i' + (j2 - i2) = j' := by omega
        rw [e]
        exact hcommon'
      exact hmins i' ht'lt hsync

/-- The 11 even heights h < 20000 whose first merger is above B. -/
def excList : List Nat :=
  [3104, 8608, 12136, 13020, 13212, 13500, 13756, 13894, 15736, 16608, 16834]

theorem chunk0 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (0 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (0 + m)) - 1) < 340 ∧ ((82 + 576 * (0 + m)) ≤ firstMergerVal (82 + 576 * (0 + m)) (9 * (82 + 576 * (0 + m)) - 1) ↔ 2 * (0 + m) ∈ excList) := by decide
theorem chunk1 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (250 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (250 + m)) - 1) < 340 ∧ ((82 + 576 * (250 + m)) ≤ firstMergerVal (82 + 576 * (250 + m)) (9 * (82 + 576 * (250 + m)) - 1) ↔ 2 * (250 + m) ∈ excList) := by decide
theorem chunk2 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (500 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (500 + m)) - 1) < 340 ∧ ((82 + 576 * (500 + m)) ≤ firstMergerVal (82 + 576 * (500 + m)) (9 * (82 + 576 * (500 + m)) - 1) ↔ 2 * (500 + m) ∈ excList) := by decide
theorem chunk3 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (750 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (750 + m)) - 1) < 340 ∧ ((82 + 576 * (750 + m)) ≤ firstMergerVal (82 + 576 * (750 + m)) (9 * (82 + 576 * (750 + m)) - 1) ↔ 2 * (750 + m) ∈ excList) := by decide
theorem chunk4 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (1000 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (1000 + m)) - 1) < 340 ∧ ((82 + 576 * (1000 + m)) ≤ firstMergerVal (82 + 576 * (1000 + m)) (9 * (82 + 576 * (1000 + m)) - 1) ↔ 2 * (1000 + m) ∈ excList) := by decide
theorem chunk5 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (1250 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (1250 + m)) - 1) < 340 ∧ ((82 + 576 * (1250 + m)) ≤ firstMergerVal (82 + 576 * (1250 + m)) (9 * (82 + 576 * (1250 + m)) - 1) ↔ 2 * (1250 + m) ∈ excList) := by decide
theorem chunk6 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (1500 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (1500 + m)) - 1) < 340 ∧ ((82 + 576 * (1500 + m)) ≤ firstMergerVal (82 + 576 * (1500 + m)) (9 * (82 + 576 * (1500 + m)) - 1) ↔ 2 * (1500 + m) ∈ excList) := by decide
theorem chunk7 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (1750 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (1750 + m)) - 1) < 340 ∧ ((82 + 576 * (1750 + m)) ≤ firstMergerVal (82 + 576 * (1750 + m)) (9 * (82 + 576 * (1750 + m)) - 1) ↔ 2 * (1750 + m) ∈ excList) := by decide
theorem chunk8 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (2000 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (2000 + m)) - 1) < 340 ∧ ((82 + 576 * (2000 + m)) ≤ firstMergerVal (82 + 576 * (2000 + m)) (9 * (82 + 576 * (2000 + m)) - 1) ↔ 2 * (2000 + m) ∈ excList) := by decide
theorem chunk9 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (2250 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (2250 + m)) - 1) < 340 ∧ ((82 + 576 * (2250 + m)) ≤ firstMergerVal (82 + 576 * (2250 + m)) (9 * (82 + 576 * (2250 + m)) - 1) ↔ 2 * (2250 + m) ∈ excList) := by decide
theorem chunk10 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (2500 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (2500 + m)) - 1) < 340 ∧ ((82 + 576 * (2500 + m)) ≤ firstMergerVal (82 + 576 * (2500 + m)) (9 * (82 + 576 * (2500 + m)) - 1) ↔ 2 * (2500 + m) ∈ excList) := by decide
theorem chunk11 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (2750 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (2750 + m)) - 1) < 340 ∧ ((82 + 576 * (2750 + m)) ≤ firstMergerVal (82 + 576 * (2750 + m)) (9 * (82 + 576 * (2750 + m)) - 1) ↔ 2 * (2750 + m) ∈ excList) := by decide
theorem chunk12 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (3000 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (3000 + m)) - 1) < 340 ∧ ((82 + 576 * (3000 + m)) ≤ firstMergerVal (82 + 576 * (3000 + m)) (9 * (82 + 576 * (3000 + m)) - 1) ↔ 2 * (3000 + m) ∈ excList) := by decide
theorem chunk13 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (3250 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (3250 + m)) - 1) < 340 ∧ ((82 + 576 * (3250 + m)) ≤ firstMergerVal (82 + 576 * (3250 + m)) (9 * (82 + 576 * (3250 + m)) - 1) ↔ 2 * (3250 + m) ∈ excList) := by decide
theorem chunk14 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (3500 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (3500 + m)) - 1) < 340 ∧ ((82 + 576 * (3500 + m)) ≤ firstMergerVal (82 + 576 * (3500 + m)) (9 * (82 + 576 * (3500 + m)) - 1) ↔ 2 * (3500 + m) ∈ excList) := by decide
theorem chunk15 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (3750 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (3750 + m)) - 1) < 340 ∧ ((82 + 576 * (3750 + m)) ≤ firstMergerVal (82 + 576 * (3750 + m)) (9 * (82 + 576 * (3750 + m)) - 1) ↔ 2 * (3750 + m) ∈ excList) := by decide
theorem chunk16 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (4000 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (4000 + m)) - 1) < 340 ∧ ((82 + 576 * (4000 + m)) ≤ firstMergerVal (82 + 576 * (4000 + m)) (9 * (82 + 576 * (4000 + m)) - 1) ↔ 2 * (4000 + m) ∈ excList) := by decide
theorem chunk17 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (4250 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (4250 + m)) - 1) < 340 ∧ ((82 + 576 * (4250 + m)) ≤ firstMergerVal (82 + 576 * (4250 + m)) (9 * (82 + 576 * (4250 + m)) - 1) ↔ 2 * (4250 + m) ∈ excList) := by decide
theorem chunk18 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (4500 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (4500 + m)) - 1) < 340 ∧ ((82 + 576 * (4500 + m)) ≤ firstMergerVal (82 + 576 * (4500 + m)) (9 * (82 + 576 * (4500 + m)) - 1) ↔ 2 * (4500 + m) ∈ excList) := by decide
theorem chunk19 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (4750 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (4750 + m)) - 1) < 340 ∧ ((82 + 576 * (4750 + m)) ≤ firstMergerVal (82 + 576 * (4750 + m)) (9 * (82 + 576 * (4750 + m)) - 1) ↔ 2 * (4750 + m) ∈ excList) := by decide
theorem chunk20 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (5000 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (5000 + m)) - 1) < 340 ∧ ((82 + 576 * (5000 + m)) ≤ firstMergerVal (82 + 576 * (5000 + m)) (9 * (82 + 576 * (5000 + m)) - 1) ↔ 2 * (5000 + m) ∈ excList) := by decide
theorem chunk21 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (5250 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (5250 + m)) - 1) < 340 ∧ ((82 + 576 * (5250 + m)) ≤ firstMergerVal (82 + 576 * (5250 + m)) (9 * (82 + 576 * (5250 + m)) - 1) ↔ 2 * (5250 + m) ∈ excList) := by decide
theorem chunk22 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (5500 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (5500 + m)) - 1) < 340 ∧ ((82 + 576 * (5500 + m)) ≤ firstMergerVal (82 + 576 * (5500 + m)) (9 * (82 + 576 * (5500 + m)) - 1) ↔ 2 * (5500 + m) ∈ excList) := by decide
theorem chunk23 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (5750 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (5750 + m)) - 1) < 340 ∧ ((82 + 576 * (5750 + m)) ≤ firstMergerVal (82 + 576 * (5750 + m)) (9 * (82 + 576 * (5750 + m)) - 1) ↔ 2 * (5750 + m) ∈ excList) := by decide
theorem chunk24 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (6000 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (6000 + m)) - 1) < 340 ∧ ((82 + 576 * (6000 + m)) ≤ firstMergerVal (82 + 576 * (6000 + m)) (9 * (82 + 576 * (6000 + m)) - 1) ↔ 2 * (6000 + m) ∈ excList) := by decide
theorem chunk25 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (6250 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (6250 + m)) - 1) < 340 ∧ ((82 + 576 * (6250 + m)) ≤ firstMergerVal (82 + 576 * (6250 + m)) (9 * (82 + 576 * (6250 + m)) - 1) ↔ 2 * (6250 + m) ∈ excList) := by decide
theorem chunk26 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (6500 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (6500 + m)) - 1) < 340 ∧ ((82 + 576 * (6500 + m)) ≤ firstMergerVal (82 + 576 * (6500 + m)) (9 * (82 + 576 * (6500 + m)) - 1) ↔ 2 * (6500 + m) ∈ excList) := by decide
theorem chunk27 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (6750 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (6750 + m)) - 1) < 340 ∧ ((82 + 576 * (6750 + m)) ≤ firstMergerVal (82 + 576 * (6750 + m)) (9 * (82 + 576 * (6750 + m)) - 1) ↔ 2 * (6750 + m) ∈ excList) := by decide
theorem chunk28 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (7000 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (7000 + m)) - 1) < 340 ∧ ((82 + 576 * (7000 + m)) ≤ firstMergerVal (82 + 576 * (7000 + m)) (9 * (82 + 576 * (7000 + m)) - 1) ↔ 2 * (7000 + m) ∈ excList) := by decide
theorem chunk29 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (7250 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (7250 + m)) - 1) < 340 ∧ ((82 + 576 * (7250 + m)) ≤ firstMergerVal (82 + 576 * (7250 + m)) (9 * (82 + 576 * (7250 + m)) - 1) ↔ 2 * (7250 + m) ∈ excList) := by decide
theorem chunk30 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (7500 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (7500 + m)) - 1) < 340 ∧ ((82 + 576 * (7500 + m)) ≤ firstMergerVal (82 + 576 * (7500 + m)) (9 * (82 + 576 * (7500 + m)) - 1) ↔ 2 * (7500 + m) ∈ excList) := by decide
theorem chunk31 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (7750 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (7750 + m)) - 1) < 340 ∧ ((82 + 576 * (7750 + m)) ≤ firstMergerVal (82 + 576 * (7750 + m)) (9 * (82 + 576 * (7750 + m)) - 1) ↔ 2 * (7750 + m) ∈ excList) := by decide
theorem chunk32 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (8000 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (8000 + m)) - 1) < 340 ∧ ((82 + 576 * (8000 + m)) ≤ firstMergerVal (82 + 576 * (8000 + m)) (9 * (82 + 576 * (8000 + m)) - 1) ↔ 2 * (8000 + m) ∈ excList) := by decide
theorem chunk33 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (8250 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (8250 + m)) - 1) < 340 ∧ ((82 + 576 * (8250 + m)) ≤ firstMergerVal (82 + 576 * (8250 + m)) (9 * (82 + 576 * (8250 + m)) - 1) ↔ 2 * (8250 + m) ∈ excList) := by decide
theorem chunk34 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (8500 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (8500 + m)) - 1) < 340 ∧ ((82 + 576 * (8500 + m)) ≤ firstMergerVal (82 + 576 * (8500 + m)) (9 * (82 + 576 * (8500 + m)) - 1) ↔ 2 * (8500 + m) ∈ excList) := by decide
theorem chunk35 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (8750 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (8750 + m)) - 1) < 340 ∧ ((82 + 576 * (8750 + m)) ≤ firstMergerVal (82 + 576 * (8750 + m)) (9 * (82 + 576 * (8750 + m)) - 1) ↔ 2 * (8750 + m) ∈ excList) := by decide
theorem chunk36 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (9000 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (9000 + m)) - 1) < 340 ∧ ((82 + 576 * (9000 + m)) ≤ firstMergerVal (82 + 576 * (9000 + m)) (9 * (82 + 576 * (9000 + m)) - 1) ↔ 2 * (9000 + m) ∈ excList) := by decide
theorem chunk37 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (9250 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (9250 + m)) - 1) < 340 ∧ ((82 + 576 * (9250 + m)) ≤ firstMergerVal (82 + 576 * (9250 + m)) (9 * (82 + 576 * (9250 + m)) - 1) ↔ 2 * (9250 + m) ∈ excList) := by decide
theorem chunk38 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (9500 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (9500 + m)) - 1) < 340 ∧ ((82 + 576 * (9500 + m)) ≤ firstMergerVal (82 + 576 * (9500 + m)) (9 * (82 + 576 * (9500 + m)) - 1) ↔ 2 * (9500 + m) ∈ excList) := by decide
theorem chunk39 : ∀ m < 250, stepsToTwo 340 (82 + 576 * (9750 + m)) < 340 ∧ stepsToTwo 340 (9 * (82 + 576 * (9750 + m)) - 1) < 340 ∧ ((82 + 576 * (9750 + m)) ≤ firstMergerVal (82 + 576 * (9750 + m)) (9 * (82 + 576 * (9750 + m)) - 1) ↔ 2 * (9750 + m) ∈ excList) := by decide

theorem chunk_facts (k : Nat) (hk : k < 10000) :
    stepsToTwo 340 (82 + 576 * k) < 340 ∧
    stepsToTwo 340 (9 * (82 + 576 * k) - 1) < 340 ∧
    (82 + 576 * k ≤ firstMergerVal (82 + 576 * k) (9 * (82 + 576 * k) - 1) ↔
      2 * k ∈ excList) := by
  obtain ⟨i, m, rfl, hi, hm⟩ :
      ∃ i m, k = 250 * i + m ∧ i < 40 ∧ m < 250 :=
    ⟨k / 250, k % 250, by omega, by omega, by omega⟩
  interval_cases i
  · exact chunk0 m hm
  · exact chunk1 m hm
  · exact chunk2 m hm
  · exact chunk3 m hm
  · exact chunk4 m hm
  · exact chunk5 m hm
  · exact chunk6 m hm
  · exact chunk7 m hm
  · exact chunk8 m hm
  · exact chunk9 m hm
  · exact chunk10 m hm
  · exact chunk11 m hm
  · exact chunk12 m hm
  · exact chunk13 m hm
  · exact chunk14 m hm
  · exact chunk15 m hm
  · exact chunk16 m hm
  · exact chunk17 m hm
  · exact chunk18 m hm
  · exact chunk19 m hm
  · exact chunk20 m hm
  · exact chunk21 m hm
  · exact chunk22 m hm
  · exact chunk23 m hm
  · exact chunk24 m hm
  · exact chunk25 m hm
  · exact chunk26 m hm
  · exact chunk27 m hm
  · exact chunk28 m hm
  · exact chunk29 m hm
  · exact chunk30 m hm
  · exact chunk31 m hm
  · exact chunk32 m hm
  · exact chunk33 m hm
  · exact chunk34 m hm
  · exact chunk35 m hm
  · exact chunk36 m hm
  · exact chunk37 m hm
  · exact chunk38 m hm
  · exact chunk39 m hm

theorem first_merger_above_iff (k : Nat) (hk : k < 10000) :
    (∃ i j, i ≤ stepsToTwo 340 (82 + 576 * k) ∧
      j ≤ stepsToTwo 340 (9 * (82 + 576 * k) - 1) ∧
      step^[i] (82 + 576 * k) = step^[j] (9 * (82 + 576 * k) - 1) ∧
      82 + 576 * k ≤ step^[i] (82 + 576 * k) ∧
      ∀ i' < i, ∀ j' ≤ stepsToTwo 340 (9 * (82 + 576 * k) - 1),
        step^[i'] (82 + 576 * k) ≠ step^[j'] (9 * (82 + 576 * k) - 1)) ↔
    2 * k ∈ excList := by
  obtain ⟨hBlt, hUlt, habove⟩ := chunk_facts k hk
  obtain ⟨hB2, hBmin⟩ := stepsToTwo_spec hBlt
  obtain ⟨hU2, hUmin⟩ := stepsToTwo_spec hUlt
  constructor
  · rintro ⟨i, j, hi, hj, hm, hge, hmin⟩
    have hval := firstMergerVal_eq_of_common hB2 hBmin hU2 hUmin rfl rfl
      (by omega) hUlt hBlt hi hj hm hmin
    rw [← habove, hval]
    exact hge
  · intro hlist
    have hge := habove.mpr hlist
    obtain ⟨i, j, hi, hj, hm, hval, hmin⟩ :=
      common_of_firstMergerVal hB2 hBmin hU2 hUmin rfl rfl (by omega) (by omega) hge
    exact ⟨i, j, hi, hj, hm, by rw [← hval]; exact hge, hmin⟩

end CollatzConjecture.ResidualExceptionList
