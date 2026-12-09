import Collatz.Ledger.ExitAttachment

/-! # The full alternate predecessor branch at an odd record rise -/

namespace CollatzConjecture

open Function

private theorem ordinary_hit_clock_eq {z n i j : ℕ}
    (hz : ∀ k > 0, collatzStep^[k] z ≠ z)
    (hi : collatzStep^[i] n = z) (hj : collatzStep^[j] n = z) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hz (j-i) (by omega)
      (by rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel hij.le, hj]; exact hi.symm)
  · exact hz (i-j) (by omega)
      (by rw [← hj, ← iterate_add_apply, Nat.sub_add_cancel hji.le, hi]; exact hj.symm)

private theorem ordinary_double_step (z : ℕ) : collatzStep (2*z) = z := by
  simp only [collatzStep, ite_eq_left (even_two_mul z)]
  omega

private theorem ordinary_two_steps_of_odd_rise {p z : ℕ} (hp : Odd p)
    (hpz : 3*p+1 = 2*z) : collatzStep^[2] p = z := by
  rw [show (2 : ℕ) = 1+1 by decide, iterate_add_apply, iterate_one,
    show collatzStep p = 2*z by simpa only [collatzStep, ite_eq_right (Nat.not_even_iff_odd.mpr hp)] using hpz,
    ordinary_double_step]

private theorem ordinary_two_steps_of_fourfold (z : ℕ) : collatzStep^[2] (4*z) = z := by
  rw [show (2 : ℕ) = 1+1 by decide, iterate_add_apply, iterate_one,
    show 4*z = 2*(2*z) by omega, ordinary_double_step, ordinary_double_step]

private theorem ordinary_both_arms_impossible {p z n : ℕ} (hp : Odd p) (hpz : 3*p+1 = 2*z)
    (hz : ∀ k > 0, collatzStep^[k] z ≠ z)
    (ha : reachesTarget p n) (hb : reachesTarget (4*z) n) : False := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  have hi' : collatzStep^[2+i] n = z := by
    rw [iterate_add_apply, hi, ordinary_two_steps_of_odd_rise hp hpz]
  have hj' : collatzStep^[2+j] n = z := by
    rw [iterate_add_apply, hj, ordinary_two_steps_of_fourfold]
  have heq : i = j := by have h := ordinary_hit_clock_eq hz hi' hj'; omega
  rw [heq, hj] at hi
  have hodd := Nat.odd_iff.mp hp
  omega

private theorem ordinary_no_arm_from_entry {z x n : ℕ}
    (hz : ∀ k > 0, collatzStep^[k] z ≠ z) (hx : collatzStep^[2] x = z)
    (hn : n = z ∨ n = 2*z) : ¬reachesTarget x n := by
  rintro ⟨j, hj⟩
  have hj' : collatzStep^[2+j] n = z := by rw [iterate_add_apply, hj, hx]
  rcases hn with rfl | rfl
  · exact hz (2+j) (by omega) hj'
  · have h := ordinary_hit_clock_eq hz hj' (show collatzStep^[1] (2*z) = z by
      rw [iterate_one, ordinary_double_step])
    omega

/-- Every predecessor that reaches the high side of a nonperiodic exponent-one
odd edge while missing its low side comes from the full alternate arm or is one
of the two starts at the entry itself. -/
theorem ordinary_bypass_iff_fourfold_branch_or_entry {p z n : ℕ} (hp : Odd p) (hzOdd : Odd z)
    (hpz : 3*p+1 = 2*z) (hz : ∀ k > 0, collatzStep^[k] z ≠ z) :
    (reachesTarget z n ∧ ¬reachesTarget p n) ↔ reachesTarget (4*z) n ∨ n = z ∨ n = 2*z := by
  have hpre {u : ℕ} (h : collatzStep u = z) : u = 2*z := by
    by_cases he : Even u
    · rw [collatzStep, ite_eq_left he] at h
      have hu := Nat.even_iff.mp he
      omega
    · rw [collatzStep, ite_eq_right he] at h
      have hu := Nat.not_even_iff_odd.mp he
      have hodd := Nat.odd_iff.mp hu
      have hoddz := Nat.odd_iff.mp hzOdd
      omega
  have hpre₂ {u : ℕ} (h : collatzStep u = 2*z) : u = p ∨ u = 4*z := by
    by_cases he : Even u
    · rw [collatzStep, ite_eq_left he] at h
      have hu := Nat.even_iff.mp he
      right
      omega
    · rw [collatzStep, ite_eq_right he] at h
      left
      omega
  constructor
  · rintro ⟨⟨i, hi⟩, hpMiss⟩
    cases i with
    | zero => exact Or.inr (Or.inl (by simpa using hi))
    | succ i =>
      have hi' := hpre (by simpa only [iterate_succ_apply'] using hi)
      cases i with
      | zero => exact Or.inr (Or.inr (by simpa using hi'))
      | succ j =>
        rcases hpre₂ (by simpa only [iterate_succ_apply'] using hi') with h | h
        · exact (hpMiss ⟨j, h⟩).elim
        · exact Or.inl ⟨j, h⟩
  · rintro (⟨j, hj⟩ | hn)
    · exact ⟨⟨2+j, by rw [iterate_add_apply, hj, ordinary_two_steps_of_fourfold]⟩,
        fun ha => ordinary_both_arms_impossible hp hpz hz ha ⟨j, hj⟩⟩
    · exact ⟨hn.elim (fun h => ⟨0, by simpa using h⟩)
        (fun h => ⟨1, by rw [h, iterate_one, ordinary_double_step]⟩),
        ordinary_no_arm_from_entry hz (ordinary_two_steps_of_odd_rise hp hpz) hn⟩

/-- The exact finite-sample gain is the full alternate branch's predecessor
fraction plus the two entry-start contributions. -/
theorem ordinary_predecessorFraction_gain_eq_fourfold_branch_add_entry {p z : ℕ}
    (hp : Odd p) (hzOdd : Odd z) (hpz : 3*p+1 = 2*z)
    (hz : ∀ k > 0, collatzStep^[k] z ≠ z) (N : ℕ) :
    predecessorFraction z N - predecessorFraction p N = predecessorFraction (4*z) N +
      positiveStartsFraction (fun n => n = z ∨ n = 2*z) N := by
  rw [predecessorFraction_sub_eq_addedPredecessors ⟨2, ordinary_two_steps_of_odd_rise hp hpz⟩ N]
  let E := fun n => n = z ∨ n = 2*z
  let P := reachesTarget (4*z)
  have heq : (fun n => reachesTarget z n ∧ ¬reachesTarget p n) = (fun n => P n ∨ E n) :=
    funext (fun _ => propext (ordinary_bypass_iff_fourfold_branch_or_entry hp hzOdd hpz hz))
  have hE (n : ℕ) (hn : E n) : ¬P n :=
    ordinary_no_arm_from_entry hz (ordinary_two_steps_of_fourfold z) hn
  have hf : (fun n => (P n ∨ E n) ∧ P n) = P := by
    funext n
    exact propext ⟨And.right, fun h => ⟨Or.inl h, h⟩⟩
  have hg : (fun n => (P n ∨ E n) ∧ ¬P n) = E := by
    funext n
    exact propext ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, hE n h⟩⟩
  rw [heq, positiveStartsFraction_inter_add_inter_not (fun n => P n ∨ E n) P N, hf, hg]
  rfl

private theorem ordinary_iterate_even_after_odd {r i : ℕ} (ho : Odd (collatzStep^[i] r)) :
    Even (collatzStep^[i+1] r) := by
  have hm := Nat.odd_iff.mp ho
  rw [iterate_succ_apply', collatzStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho), Nat.even_iff]
  omega

private theorem reaches_later_ordinary_iterate {r n i j : ℕ} (hij : i ≤ j)
    (hn : reachesTarget (collatzStep^[i] r) n) : reachesTarget (collatzStep^[j] r) n := by
  obtain ⟨k, hk⟩ := hn
  exact ⟨j-i+k, by rw [iterate_add_apply, hk, ← iterate_add_apply, Nat.sub_add_cancel hij]⟩

private theorem ordinary_fourfold_arm_reaches_and_bypasses {r n i : ℕ}
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r)
    (hp : Odd (collatzStep^[i] r)) (hz : Odd (collatzStep^[i+2] r))
    (h : reachesTarget (4 * collatzStep^[i+2] r) n) :
    reachesTarget (collatzStep^[i+2] r) n ∧ ¬reachesTarget (collatzStep^[i] r) n := by
  have hnext : collatzStep^[i+1] r = 3 * collatzStep^[i] r+1 := by
    rw [iterate_succ_apply', collatzStep, ite_eq_right (Nat.not_even_iff_odd.mpr hp)]
  have heven := ordinary_iterate_even_after_odd hp
  have hnext₂ : collatzStep^[i+2] r = collatzStep^[i+1] r / 2 := by
    rw [show i+2 = (i+1)+1 by omega, iterate_succ_apply', collatzStep, ite_eq_left heven]
  have hmod := Nat.even_iff.mp heven
  have heq : 3 * collatzStep^[i] r+1 = 2 * collatzStep^[i+2] r := by omega
  have hnon (k : ℕ) (hk : k > 0) : collatzStep^[k] (collatzStep^[i+2] r) ≠ collatzStep^[i+2] r := by
    intro hret
    rw [← iterate_add_apply] at hret
    obtain ⟨B, hB⟩ := orbit_bounded_of_repeat (show i+2 < k+(i+2) by omega) hret.symm
    obtain ⟨j, hj⟩ := hescape B
    exact (not_lt_of_ge (hB j)) hj
  exact (ordinary_bypass_iff_fourfold_branch_or_entry hp hz heq hnon).2 (Or.inl h)

/-- A source reaching two full alternate arms on the same unbounded ray
assigns them the same exponent-one clock. -/
theorem ordinary_fourfold_arm_index_eq {r n i j : ℕ} (hescape : ∀ B, ∃ k, B < collatzStep^[k] r)
    (hi : Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r))
    (hj : Odd (collatzStep^[j] r) ∧ Odd (collatzStep^[j+2] r))
    (hnI : reachesTarget (4 * collatzStep^[i+2] r) n)
    (hnJ : reachesTarget (4 * collatzStep^[j+2] r) n) : i = j := by
  have hsep {u v : ℕ} (hu : Odd (collatzStep^[u] r)) (hv : Odd (collatzStep^[v] r))
      (huv : u < v) : u+2 ≤ v := by
    by_contra! hlt
    have heq : v = u+1 := by omega
    exact (Nat.not_even_iff_odd.mpr hv) (by rw [heq]; exact ordinary_iterate_even_after_odd hu)
  have hI := ordinary_fourfold_arm_reaches_and_bypasses hescape hi.1 hi.2 hnI
  have hJ := ordinary_fourfold_arm_reaches_and_bypasses hescape hj.1 hj.2 hnJ
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hJ.2 (reaches_later_ordinary_iterate (hsep hi.1 hj.1 hij) hI.1)
  · exact hI.2 (reaches_later_ordinary_iterate (hsep hj.1 hi.1 hji) hJ.1)

/-- The full alternate branches at distinct exponent-one odd edges on an
unbounded ray are disjoint from one another and from the inherited basin. -/
theorem sum_ordinary_fourfold_sideFractions_le_inherited_complement {r : ℕ}
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r) (S : Finset ℕ)
    (hodd : ∀ i ∈ S, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r)) (N : ℕ) :
    (∑ i ∈ S, predecessorFraction (4 * collatzStep^[i+2] r) N) ≤
      positiveStartsFraction (fun n => ¬reachesTarget r n) N := by
  apply sum_positiveStartsFractions_le_of_disjoint S (fun i n => reachesTarget (4*collatzStep^[i+2] r) n)
  · intro n i hi hArm hr
    have hroot : reachesTarget (collatzStep^[0] r) n := by simpa using hr
    exact (ordinary_fourfold_arm_reaches_and_bypasses hescape (hodd i hi).1 (hodd i hi).2 hArm).2
      (reaches_later_ordinary_iterate (Nat.zero_le i) hroot)
  · intro n i j hi hj hArmI hArmJ
    exact ordinary_fourfold_arm_index_eq hescape (hodd i hi) (hodd j hj) hArmI hArmJ

end CollatzConjecture
