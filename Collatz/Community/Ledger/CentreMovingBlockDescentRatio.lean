import Collatz.Ledger.ShortcutDualFlux
import Mathlib.Tactic

namespace CollatzConjecture.CentreMovingBlockDescentRatio

theorem step_def (n : ℕ) :
    shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

/-- The centre-moving block form `F_j(t) = 3785 + 9 * 2^(j-1) * (2t+1)`. -/
def F (j t : ℕ) : ℕ := 3785 + 9 * 2 ^ (j - 1) * (2 * t + 1)

theorem step_even (n : ℕ) : shortcutStep (2 * n) = n := by
  have e : Even (2 * n) := ⟨n, by ring⟩
  rw [step_def, if_pos e]; omega

theorem step_odd (n : ℕ) : shortcutStep (2 * n + 1) = 3 * n + 2 := by
  have o : ¬ Even (2 * n + 1) := by
    rw [Nat.not_even_iff_odd]; exact ⟨n, rfl⟩
  rw [step_def, if_neg o]; omega

/-- One shortcut step on an affine form `A + B * u` with `B` even and `u`
odd: the parity is that of `A`, and the slope is halved, resp. tripled
and halved. -/
theorem step_affine {A B u : ℕ} (hB : Even B) (hu : u % 2 = 1) :
    shortcutStep (A + B * u) =
      shortcutStep A + (if Even A then B / 2 else 3 * B / 2) * u := by
  obtain ⟨b, rfl⟩ := hB
  by_cases hA : Even A
  · obtain ⟨a, rfl⟩ := hA
    have e1 : a + a + (b + b) * u = 2 * (a + b * u) := by ring
    have e2 : a + a = 2 * a := by ring
    have e3 : b + b = 2 * b := by ring
    have hif : (if Even (a + a) then (b + b) / 2 else 3 * (b + b) / 2) =
        (b + b) / 2 := if_pos ⟨a, rfl⟩
    rw [hif, e1, step_even, e2, step_even, e3,
      Nat.mul_div_cancel_left _ (show (0 : ℕ) < 2 by norm_num)]
  · have hodd : Odd A := Nat.not_even_iff_odd.mp hA
    obtain ⟨a, rfl⟩ := hodd
    have e1 : (2 * a + 1) + (b + b) * u = 2 * (a + b * u) + 1 := by ring
    have e3 : 3 * (b + b) / 2 = 3 * b := by omega
    rw [e1, step_odd, step_odd, if_neg hA, e3]
    ring

/-- Number of odd values among the first `k` shortcut iterates of 3785. -/
def oddsUpTo : ℕ → ℕ
  | 0 => 0
  | k + 1 => oddsUpTo k + (if shortcutStep^[k] 3785 % 2 = 1 then 1 else 0)

/-- Uniform parity affine form: for odd `u`, the first `k` shortcut
steps of `3785 + 9 * 2^(j-1) * u` follow the parity pattern of the
orbit of 3785 itself, with slope `3^(odds) * 9 * 2^(j-1-k)`. -/
theorem affine_form (j u : ℕ) (hu : u % 2 = 1) :
    ∀ k ≤ j - 5,
      shortcutStep^[k] (3785 + 9 * 2 ^ (j - 1) * u) =
        shortcutStep^[k] 3785 +
          (3 ^ oddsUpTo k * (9 * 2 ^ (j - 1 - k))) * u := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Function.iterate_zero, id_eq, oddsUpTo, pow_zero, one_mul,
      Nat.sub_zero]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hβ : Even (3 ^ oddsUpTo k * (9 * 2 ^ (j - 1 - k))) := by
      have hexp : j - 1 - k = (j - 1 - k - 1) + 1 := by omega
      rw [hexp, pow_succ]
      exact ⟨3 ^ oddsUpTo k * (9 * 2 ^ (j - 1 - k - 1)), by ring⟩
    have hcoeff : (if Even (shortcutStep^[k] 3785) then
          (3 ^ oddsUpTo k * (9 * 2 ^ (j - 1 - k))) / 2
        else 3 * (3 ^ oddsUpTo k * (9 * 2 ^ (j - 1 - k))) / 2) =
        3 ^ oddsUpTo (k + 1) * (9 * 2 ^ (j - 1 - (k + 1))) := by
      have hexp : j - 1 - k = (j - 1 - (k + 1)) + 1 := by omega
      have h2 : (2 : ℕ) ^ (j - 1 - k) = 2 * 2 ^ (j - 1 - (k + 1)) := by
        rw [hexp, pow_succ]; ring
      by_cases hA : Even (shortcutStep^[k] 3785)
      · rw [if_pos hA]
        have hmod : shortcutStep^[k] 3785 % 2 = 0 := Nat.even_iff.mp hA
        have hodd : oddsUpTo (k + 1) = oddsUpTo k := by simp [oddsUpTo, hmod]
        rw [hodd, h2]
        have e : 3 ^ oddsUpTo k * (9 * (2 * 2 ^ (j - 1 - (k + 1)))) =
            2 * (3 ^ oddsUpTo k * (9 * 2 ^ (j - 1 - (k + 1)))) := by ring
        rw [e, Nat.mul_div_cancel_left _ (show (0 : ℕ) < 2 by norm_num)]
      · rw [if_neg hA]
        have hmod : shortcutStep^[k] 3785 % 2 = 1 :=
          Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hA)
        have hodd : oddsUpTo (k + 1) = oddsUpTo k + 1 := by
          simp [oddsUpTo, hmod]
        rw [hodd, h2]
        have e3 : (3 : ℕ) ^ (oddsUpTo k + 1) = 3 * 3 ^ oddsUpTo k := by
          rw [pow_succ]; ring
        rw [e3]
        have e : 3 * (3 ^ oddsUpTo k * (9 * (2 * 2 ^ (j - 1 - (k + 1))))) =
            2 * ((3 * 3 ^ oddsUpTo k) * (9 * 2 ^ (j - 1 - (k + 1)))) := by ring
        rw [e, Nat.mul_div_cancel_left _ (show (0 : ℕ) < 2 by norm_num)]
    rw [Function.iterate_succ_apply', ih', step_affine hβ hu,
      Function.iterate_succ_apply', hcoeff]

/-- The block affine form at `k = j - 5`: slope `144 * 3^(odds)`. -/
theorem affine_form_block {j : ℕ} (hj : 5 ≤ j) (u : ℕ) (hu : u % 2 = 1) :
    shortcutStep^[j - 5] (3785 + 9 * 2 ^ (j - 1) * u) =
      shortcutStep^[j - 5] 3785 +
        (3 ^ oddsUpTo (j - 5) * (9 * 2 ^ 4)) * u := by
  have h := affine_form j u hu (j - 5) (le_refl _)
  rw [show j - 1 - (j - 5) = 4 from by omega] at h
  exact h

theorem ratio_j14 (t : ℕ) :
    100 * shortcutStep^[14 - 5] (F 14 t) ≤ 27 * F 14 t := by
  have h := affine_form 14 (2 * t + 1) (by omega) 9 (le_refl 9)
  have hα : shortcutStep^[9] 3785 = 599 := by decide +kernel
  have ho : oddsUpTo 9 = 4 := by decide +kernel
  rw [hα, ho] at h
  unfold F
  rw [show (14 : ℕ) - 5 = 9 from rfl, h]
  have e1 : (9 : ℕ) * 2 ^ (14 - 1) = 73728 := by norm_num
  have e2 : (3 : ℕ) ^ 4 * (9 * 2 ^ (14 - 1 - 9)) = 11664 := by norm_num
  rw [e2, e1]
  omega

theorem ratio_j18 (t : ℕ) :
    100 * shortcutStep^[18 - 5] (F 18 t) ≤ 27 * F 18 t := by
  have h := affine_form 18 (2 * t + 1) (by omega) 13 (le_refl 13)
  have hα : shortcutStep^[13] 3785 = 1012 := by decide +kernel
  have ho : oddsUpTo 13 = 7 := by decide +kernel
  rw [hα, ho] at h
  unfold F
  rw [show (18 : ℕ) - 5 = 13 from rfl, h]
  have e1 : (9 : ℕ) * 2 ^ (18 - 1) = 1179648 := by norm_num
  have e2 : (3 : ℕ) ^ 7 * (9 * 2 ^ (18 - 1 - 13)) = 314928 := by norm_num
  rw [e2, e1]
  omega

theorem ratio_j22 (t : ℕ) :
    100 * shortcutStep^[22 - 5] (F 22 t) ≤ 27 * F 22 t := by
  have h := affine_form 22 (2 * t + 1) (by omega) 17 (le_refl 17)
  have hα : shortcutStep^[17] 3785 = 190 := by decide +kernel
  have ho : oddsUpTo 17 = 8 := by decide +kernel
  rw [hα, ho] at h
  unfold F
  rw [show (22 : ℕ) - 5 = 17 from rfl, h]
  have e1 : (9 : ℕ) * 2 ^ (22 - 1) = 18874368 := by norm_num
  have e2 : (3 : ℕ) ^ 8 * (9 * 2 ^ (22 - 1 - 17)) = 944784 := by norm_num
  rw [e2, e1]
  omega

theorem ratio_j26 (t : ℕ) :
    100 * shortcutStep^[26 - 5] (F 26 t) ≤ 27 * F 26 t := by
  have h := affine_form 26 (2 * t + 1) (by omega) 21 (le_refl 21)
  have hα : shortcutStep^[21] 3785 = 323 := by decide +kernel
  have ho : oddsUpTo 21 = 11 := by decide +kernel
  rw [hα, ho] at h
  unfold F
  rw [show (26 : ℕ) - 5 = 21 from rfl, h]
  have e1 : (9 : ℕ) * 2 ^ (26 - 1) = 301989888 := by norm_num
  have e2 : (3 : ℕ) ^ 11 * (9 * 2 ^ (26 - 1 - 21)) = 25509168 := by norm_num
  rw [e2, e1]
  omega

theorem ratio_j30 (t : ℕ) :
    100 * shortcutStep^[30 - 5] (F 30 t) ≤ 27 * F 30 t := by
  have h := affine_form 30 (2 * t + 1) (by omega) 25 (le_refl 25)
  have hα : shortcutStep^[25] 3785 = 182 := by decide +kernel
  have ho : oddsUpTo 25 = 13 := by decide +kernel
  rw [hα, ho] at h
  unfold F
  rw [show (30 : ℕ) - 5 = 25 from rfl, h]
  have e1 : (9 : ℕ) * 2 ^ (30 - 1) = 4831838208 := by norm_num
  have e2 : (3 : ℕ) ^ 13 * (9 * 2 ^ (30 - 1 - 25)) = 229582512 := by norm_num
  rw [e2, e1]
  omega

/-- The ratio bound over the scanned list `14, 18, 22, 26, 30`. -/
theorem ratio_bound_scanned {j : ℕ}
    (hj : j = 14 ∨ j = 18 ∨ j = 22 ∨ j = 26 ∨ j = 30) (t : ℕ) :
    100 * shortcutStep^[j - 5] (F j t) ≤ 27 * F j t := by
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · exact ratio_j14 t
  · exact ratio_j18 t
  · exact ratio_j22 t
  · exact ratio_j26 t
  · exact ratio_j30 t

/-- The universal bound for all `j ≥ 14` is false: at `j = 16`, `t = 0`
the ratio is `106325 / 298697 > 27 / 100`. -/
theorem universal_ratio_false :
    ¬ ∀ j t : ℕ, 14 ≤ j →
      100 * shortcutStep^[j - 5] (F j t) ≤ 27 * F j t := by
  intro h
  have h16 := h 16 0 (by norm_num)
  have hF : F 16 0 = 3785 + 9 * 2 ^ (16 - 1) * (2 * 0 + 1) := rfl
  have haf := affine_form 16 (2 * 0 + 1) (by omega) 11 (le_refl 11)
  have hα : shortcutStep^[11] 3785 = 1349 := by decide +kernel
  have ho : oddsUpTo 11 = 6 := by decide +kernel
  rw [hα, ho] at haf
  rw [show (16 : ℕ) - 5 = 11 from rfl, hF, haf] at h16
  norm_num at h16

end CollatzConjecture.CentreMovingBlockDescentRatio
