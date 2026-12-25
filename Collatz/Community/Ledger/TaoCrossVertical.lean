import Mathlib
import Collatz.Community.Ledger.TaoCrossWindow

/-! # Height shortly after the crossing (input to Tao, Lemma 7.10)

A strong-Markov factorization in path space (`PE_split`): an event of the first `t` steps and
the gain over the next `p` steps are independent. Since the crossing time is unique
(`cross_unique`), the height `p` steps after the first crossing of `L` exceeds `L + d + H` with
probability at most `P(overshoot > d) + P(S_p > H)` (`cross_vertical`), with no loss from
the length of the time window. -/

namespace CollatzConjecture.TaoWalk
open Real Classical

lemma pS_ge (h : List ℕ) {t : ℕ} (ht : h.length ≤ t) : pS t h = h.sum := by
  simp [pS, Nat.sub_eq_zero_of_le ht]

/-- A function of the first `t` steps has the same mean on every horizon `K ≥ t`. -/
lemma PE_lift {t K : ℕ} (hK : t ≤ K) {F : List ℕ → ℝ}
    (hF : ∀ l h : List ℕ, h.length = t → F (l ++ h) = F h) : PE K F [] = PE t F [] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
  rw [PE_add]
  refine PE_congr_len (fun l hl => ?_)
  simp only [List.append_nil]
  exact PE_old (fun l' _ => hF l' l hl)

/-- Strong-Markov factorization at a fixed time. -/
lemma PE_split {t p K : ℕ} (hK : t + p ≤ K) {F : List ℕ → ℝ}
    (hF : ∀ l h : List ℕ, h.length = t → F (l ++ h) = F h) (G : ℕ → ℝ) :
    PE K (fun h => F h * G (pS (t + p) h - pS t h)) [] =
      PE t F [] * PE p (fun h => G h.sum) [] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
  rw [add_assoc, PE_add]
  rw [PE_congr_len (G := fun l => F l * PE p (fun h => G h.sum) []) (fun l hl => ?_)]
  · simp_rw [mul_comm (F _)]
    rw [PE_smul]; ring
  simp only [List.append_nil]
  rw [PE_add, PE_congr_len (G := fun h' => F l * G (h'.sum - l.sum)) (fun l' hl' => ?_)]
  · rw [PE_shift, ← PE_smul]
    congr 1; funext h'; simp [List.sum_append]
  refine PE_old (fun l'' _ => ?_)
  have e1 : pS (t + p) ((l'' ++ l') ++ l) = (l' ++ l).sum := by
    rw [List.append_assoc, pS_app l'' (l' ++ l) (by simp; omega),
      show t + p = (l' ++ l).length by simp; omega, pS_len]
  have e2 : pS t ((l'' ++ l') ++ l) = l.sum := by
    rw [pS_app _ l (by omega), ← hl, pS_len]
  rw [show l'' ++ (l' ++ l) = (l'' ++ l') ++ l by simp, hF _ _ hl, e1, e2]

lemma cross_unique {L y : ℤ} {h : List ℕ} {s s' : ℕ} (h1 : Cross L y s h) (h2 : Cross L y s' h) :
    s = s' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have := pS_mono h (show s ≤ s' - 1 by omega)
    have : (pS s h : ℤ) ≤ pS (s' - 1) h := by exact_mod_cast this
    have := h1.2; have := h2.1; omega
  · have := pS_mono h (show s' ≤ s - 1 by omega)
    have : (pS s' h : ℤ) ≤ pS (s - 1) h := by exact_mod_cast this
    have := h2.2; have := h1.1; omega

lemma cross_le_len {L y : ℤ} {h : List ℕ} {s : ℕ} (hc : Cross L y s h) : s ≤ h.length := by
  by_contra hl
  unfold Cross at hc
  rw [pS_ge h (show h.length ≤ s - 1 by omega), pS_ge h (show h.length ≤ s by omega)] at hc
  exact absurd hc.2 (by have := hc.1; omega)

theorem cross_vertical (L y : ℤ) (hy : y ≤ L) (d H p a W K : ℕ) (hK : a + W + 2 + p ≤ K)
    {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z < 2) :
    PE K (fun h => if ∃ t, a ≤ t ∧ t ≤ a + W ∧ Cross L y (t + 2) h ∧
        L + d + H < y + pS (t + 2 + p) h then 1 else 0) [] ≤
      (2 * d + 4) * (1 / 2) ^ d + z ^ (-(((H + 1 : ℕ) : ℤ))) * (z ^ 2 / (2 - z) ^ 2) ^ p := by
  set Ov : List ℕ → ℝ := fun h => if Over L y d h then 1 else 0
  set Cr : ℕ → List ℕ → ℝ := fun i h => if Cross L y (a + i + 2) h then 1 else 0
  set G : ℕ → ℝ := fun s => if H < s then 1 else 0
  set T : ℕ → List ℕ → ℝ := fun i h => Cr i h * G (pS (a + i + 2 + p) h - pS (a + i + 2) h)
  have hOv : ∀ h, |Ov h| ≤ 1 := fun h => by simp only [Ov]; split_ifs <;> simp
  have hCr : ∀ i h, |Cr i h| ≤ 1 := fun i h => by simp only [Cr]; split_ifs <;> simp
  have hT : ∀ i h, |T i h| ≤ 1 := fun i h => by simp only [T, Cr, G]; split_ifs <;> simp
  have hT0 : ∀ i h, 0 ≤ T i h := fun i h => by simp only [T, Cr, G]; split_ifs <;> norm_num
  have hCs : ∀ h, ∑ i ∈ Finset.range (W + 1), Cr i h ≤ 1 := fun h => by
    by_cases hex : ∃ i ∈ Finset.range (W + 1), Cross L y (a + i + 2) h
    · obtain ⟨i0, hi0, hc0⟩ := hex
      rw [Finset.sum_eq_single i0]
      · simp only [Cr]; rw [if_pos hc0]
      · intro j _ hj; simp only [Cr]
        rw [if_neg (fun hc => hj (by have := cross_unique hc hc0; omega))]
      · intro h; exact absurd hi0 h
    · push_neg at hex
      rw [Finset.sum_eq_zero (fun i hi => by simp only [Cr]; rw [if_neg (hex i hi)])]
      norm_num
  have hCsb : ∀ h, |∑ i ∈ Finset.range (W + 1), T i h| ≤ W + 1 := fun h => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => hT i h)).trans ?_
    simp
  have hB : (0:ℝ) ≤ W + 1 := by positivity
  calc PE K (fun h => if ∃ t, a ≤ t ∧ t ≤ a + W ∧ Cross L y (t + 2) h ∧
        L + d + H < y + pS (t + 2 + p) h then 1 else 0) []
      ≤ PE K (fun h => Ov h + ∑ i ∈ Finset.range (W + 1), T i h) [] := by
        refine PE_mono (C := 1 + (W + 1)) (fun h => by split_ifs <;> simp <;> linarith)
          (fun h => (abs_add_le _ _).trans (by linarith [hOv h, hCsb h])) (fun h => ?_) []
        have hs0 : 0 ≤ ∑ i ∈ Finset.range (W + 1), T i h :=
          Finset.sum_nonneg (fun i _ => hT0 i h)
        have ho0 : 0 ≤ Ov h := by simp only [Ov]; split_ifs <;> norm_num
        split_ifs with hev
        · obtain ⟨t, ht1, ht2, hc, hv⟩ := hev
          by_cases ho : Over L y d h
          · simp only [Ov]; rw [if_pos ho]; linarith
          · have hle : y + pS (t + 2) h ≤ L + d := by
              by_contra hgt
              exact ho ⟨t + 2, by omega, cross_le_len hc,
                by rw [show t + 2 - 1 = t + 1 by omega]; exact hc.1, by omega⟩
            have hm := pS_mono h (show t + 2 ≤ t + 2 + p by omega)
            have hti : T (t - a) h = 1 := by
              simp only [T, Cr, G]
              rw [show a + (t - a) + 2 = t + 2 by omega, if_pos hc, if_pos (by omega)]; norm_num
            have := Finset.single_le_sum (fun i _ => hT0 i h)
              (Finset.mem_range.mpr (show t - a < W + 1 by omega))
            linarith
        · linarith
    _ = PE K Ov [] + ∑ i ∈ Finset.range (W + 1), PE K (T i) [] := by
        rw [PE_add_fun (C := W + 1 + 1) (fun h => (hOv h).trans (by linarith))
          (fun h => (hCsb h).trans (by linarith)), PE_sum _ hT]
    _ = PE K Ov [] + ∑ i ∈ Finset.range (W + 1), PE K (Cr i) [] *
          PE p (fun h => G h.sum) [] := by
        congr 1; refine Finset.sum_congr rfl (fun i hi => ?_)
        have hi := Finset.mem_range.mp hi
        have hcr : ∀ l h : List ℕ, h.length = a + i + 2 → Cr i (l ++ h) = Cr i h := by
          intro l h hl; simp only [Cr]
          refine if_congr ?_ rfl rfl
          unfold Cross
          rw [pS_app l h (by omega), pS_app l h (by omega)]
        rw [PE_split (show a + i + 2 + p ≤ K by omega) hcr G, PE_lift (t := a + i + 2) (K := K) (by omega) hcr]
    _ ≤ (2 * d + 4) * (1 / 2) ^ d + z ^ (-(((H + 1 : ℕ) : ℤ))) * (z ^ 2 / (2 - z) ^ 2) ^ p := by
        rw [← Finset.sum_mul, ← PE_sum _ hCr]
        have h1 := over_prob L y hy d K
        have hq0 : 0 ≤ PE p (fun h => G h.sum) [] :=
          PE_nonneg (fun h => by simp only [G]; split_ifs <;> norm_num) _
        have hq : PE p (fun h => G h.sum) [] ≤ z ^ (-(((H + 1 : ℕ) : ℤ))) * (z ^ 2 / (2 - z) ^ 2) ^ p := by
          refine le_trans (le_of_eq ?_) (tail_up hz1 hz2 _ p)
          congr 1; funext h; simp only [G]
          refine if_congr ?_ rfl rfl
          rw [Nat.cast_le]; omega
        have hs : PE K (fun h => ∑ i ∈ Finset.range (W + 1), Cr i h) [] ≤ 1 :=
          (PE_mono (C := W + 1) (fun h => (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum (fun i _ => hCr i h)).trans (by simp)))
            (fun h => by simp) hCs []).trans (le_of_eq (PE_const _ _ _))
        have hs0 : 0 ≤ PE K (fun h => ∑ i ∈ Finset.range (W + 1), Cr i h) [] :=
          PE_nonneg (fun h => Finset.sum_nonneg (fun i _ => by
            simp only [Cr]; split_ifs <;> norm_num)) _
        have : PE K (fun h => ∑ i ∈ Finset.range (W + 1), Cr i h) [] *
            PE p (fun h => G h.sum) [] ≤ z ^ (-(((H + 1 : ℕ) : ℤ))) * (z ^ 2 / (2 - z) ^ 2) ^ p :=
          (mul_le_of_le_one_left hq0 hs).trans hq
        linarith

end CollatzConjecture.TaoWalk
