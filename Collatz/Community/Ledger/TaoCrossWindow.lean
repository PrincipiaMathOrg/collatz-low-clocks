import Mathlib
import Collatz.Community.Ledger.TaoOvershoot
import Collatz.Community.Ledger.TaoWalkDev

/-! # The crossing time lies in a window (input to Tao, Lemma 7.10)

For a walk started at `y ≤ L`, the first crossing of `L` happens at some step `t + 2` with
`a ≤ t ≤ a + W` unless the walk already crossed by step `a + 1` or has not crossed by step
`a + W + 2` (`no_cross_window`); both are moderate deviations of the mean-4 walk
(`cross_window`). With `L - y ≈ 4s` and `a, a + W = s/4 ∓ M√s` the failure probability is
`e^{-cM²}`. -/

namespace CollatzConjecture.TaoWalk
open Real Classical

lemma pS_zero (h : List ℕ) : pS 0 h = 0 := by simp [pS]

/-- The law of the first `t` steps on any horizon `K ≥ t`. -/
lemma PE_marg {t K : ℕ} (hK : t ≤ K) (g : ℕ → ℝ) :
    PE K (fun h => g (pS t h)) [] = PE t (fun h => g h.sum) [] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
  rw [PE_add]
  refine PE_congr_len (fun l hl => ?_)
  simp only [List.append_nil]
  refine PE_old (fun l' hl' => ?_)
  rw [pS_app l' l (by omega), ← hl, pS_len]

/-- The first crossing of `L`. -/
lemma exists_cross (L y : ℤ) (hy : y ≤ L) (h : List ℕ) (n : ℕ) (hn : L < y + pS n h) :
    ∃ t, 1 ≤ t ∧ t ≤ n ∧ Cross L y t h := by
  have hex : ∃ t, L < y + pS t h := ⟨n, hn⟩
  set t0 := Nat.find hex
  have h1 : L < y + pS t0 h := Nat.find_spec hex
  have h2 : t0 ≤ n := Nat.find_min' hex hn
  have h3 : t0 ≠ 0 := fun h0 => by rw [h0, pS_zero] at h1; simp at h1; omega
  refine ⟨t0, by omega, h2, ?_, h1⟩
  have := Nat.find_min hex (show t0 - 1 < t0 by omega)
  omega

/-- No crossing in the window forces an early or a late crossing. -/
lemma no_cross_window (L y : ℤ) (hy : y ≤ L) (a W : ℕ) (h : List ℕ)
    (hno : ¬ ∃ t, a ≤ t ∧ t ≤ a + W ∧ Cross L y (t + 2) h) :
    L < y + pS (a + 1) h ∨ y + pS (a + W + 2) h ≤ L := by
  by_contra hc
  push_neg at hc
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨t, ht1, ht2, hC⟩ := exists_cross L y hy h _ hc2
  refine hno ⟨t - 2, ?_, by omega, ?_⟩
  · by_contra hlt
    have := pS_mono h (show t ≤ a + 1 by omega)
    have : (pS t h : ℤ) ≤ pS (a + 1) h := by exact_mod_cast this
    exact absurd hC.2 (by omega)
  · have : t ≥ a + 2 := by
      by_contra hlt
      have := pS_mono h (show t ≤ a + 1 by omega)
      have : (pS t h : ℤ) ≤ pS (a + 1) h := by exact_mod_cast this
      exact absurd hC.2 (by omega)
    rwa [show t - 2 + 2 = t by omega]

theorem cross_window (L y : ℤ) (hy : y ≤ L) (a W K : ℕ) (hK : a + W + 2 ≤ K)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    PE K (fun h => if ∃ t, a ≤ t ∧ t ≤ a + W ∧ Cross L y (t + 2) h then 0 else 1) [] ≤
      (1 + d) ^ (-(L - y + 1 - ((4 * (a + 1) : ℕ) : ℤ))) * ((1 - d ^ 2) ^ 2)⁻¹ ^ (a + 1) +
      (1 - d) ^ (((4 * (a + W + 2) : ℕ) : ℤ) - (L - y)) * ((1 - d ^ 2) ^ 2)⁻¹ ^ (a + W + 2) := by
  set E1 : ℕ → ℝ := fun s => if L < y + s then 1 else 0
  set E2 : ℕ → ℝ := fun s => if y + s ≤ L then 1 else 0
  have hb1 : ∀ s, |E1 s| ≤ 1 := fun s => by simp only [E1]; split_ifs <;> simp
  have hb2 : ∀ s, |E2 s| ≤ 1 := fun s => by simp only [E2]; split_ifs <;> simp
  calc PE K (fun h => if ∃ t, a ≤ t ∧ t ≤ a + W ∧ Cross L y (t + 2) h then 0 else 1) []
      ≤ PE K (fun h => E1 (pS (a + 1) h) + E2 (pS (a + W + 2) h)) [] := by
        refine PE_mono (C := 2) (fun h => by split_ifs <;> simp) (fun h => ?_) (fun h => ?_) []
        · have := hb1 (pS (a + 1) h); have := hb2 (pS (a + W + 2) h)
          exact (abs_add_le _ _).trans (by linarith)
        · split_ifs with hw
          · simp only [E1, E2]; split_ifs <;> norm_num
          · rcases no_cross_window L y hy a W h hw with h1 | h1
            · simp only [E1, E2]; rw [if_pos h1]; split_ifs <;> norm_num
            · simp only [E1, E2]; rw [if_pos h1]; split_ifs <;> norm_num
    _ = PE K (fun h => E1 (pS (a + 1) h)) [] + PE K (fun h => E2 (pS (a + W + 2) h)) [] :=
        PE_add_fun (fun h => hb1 _) (fun h => hb2 _) []
    _ = PE (a + 1) (fun h => E1 h.sum) [] + PE (a + W + 2) (fun h => E2 h.sum) [] := by
        rw [PE_marg (by omega), PE_marg (by omega)]
    _ ≤ _ := by
        gcongr
        · have := dev_up hd0 hd1 (L - y + 1 - ((4 * (a + 1) : ℕ) : ℤ)) (a + 1)
          refine le_trans (le_of_eq ?_) this
          congr 1; funext h; simp only [E1]
          refine if_congr ?_ rfl rfl
          constructor <;> intro <;> omega
        · have := dev_down hd0 hd1 (((4 * (a + W + 2) : ℕ) : ℤ) - (L - y)) (a + W + 2)
          refine le_trans (le_of_eq ?_) this
          congr 1; funext h; simp only [E2]
          refine if_congr ?_ rfl rfl
          constructor <;> intro <;> omega

end CollatzConjecture.TaoWalk
