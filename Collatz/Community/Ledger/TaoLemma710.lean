import Mathlib
import Collatz.Community.Ledger.TaoBigBlocks
import Collatz.Community.Ledger.TaoCrossVertical

/-! # Tao, Lemma 7.10 (probabilistic core)

A walk started at height `y₀ ≤ l_Δ` below a block `Δ` crosses `l_Δ` at a time `t + 2` in the
window `[a+2, a+W+2]`, and `p` steps later it is not inside any big block (one with
`u ≤ 2^{-S}`), except with probability at most
* window failure (`cross_window`, moderate deviations),
* overshoot / height gain (`cross_vertical`),
* the big blocks met (`big_block_rare`: they are `q`-separated in the column, and the crossing
  time has local density `O(1/√a)`). -/

namespace CollatzConjecture.TaoWalk
open Real Classical CollatzConjecture.TaoGeom

theorem lemma_7_10_core {Bad : ℤ → ℤ → Prop} {R : ℕ} {jD lD : ℤ} {uD : ℝ}
    (BD : Blk Bad R jD lD uD) (hR : 1 ≤ R) {d H' S q : ℕ} (hq : d + H' + 4 * q ≤ S)
    (x0 y0 : ℤ) (hy : y0 ≤ lD) (p a W K : ℕ) (hK : a + W + 2 + p ≤ K)
    (hc1 : jD + (d + H' : ℕ) ≤ x0 + a + 2 + p)
    (hc2 : (9 : ℝ) ^ (x0 + (a + W + 2 + p) - jD).toNat * uD ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z < 2) :
    PE K (fun h => if ∃ t : ℕ, a ≤ t ∧ t ≤ a + W ∧ Cross lD y0 (t + 2) h ∧
        ¬ ∃ j1 l1 u1, Blk Bad R j1 l1 u1 ∧ u1 ≤ (1 / 2) ^ S ∧
          Tri j1 l1 u1 (x0 + (t + 2 + p : ℕ)) (y0 + pS (t + 2 + p) h) then 0 else 1) [] ≤
      ((1 + δ) ^ (-(lD - y0 + 1 - ((4 * (a + 1) : ℕ) : ℤ))) * ((1 - δ ^ 2) ^ 2)⁻¹ ^ (a + 1) +
        (1 - δ) ^ (((4 * (a + W + 2) : ℕ) : ℤ) - (lD - y0)) * ((1 - δ ^ 2) ^ 2)⁻¹ ^ (a + W + 2)) +
      ((2 * d + 4) * (1 / 2) ^ d + z ^ (-(((H' + 1 : ℕ) : ℤ))) * (z ^ 2 / (2 - z) ^ 2) ^ p) +
      ((d + H') * ((W + (d + H')) / (q + 1) + 1) : ℕ) * (8 / sqrt (2 * a + 2)) := by
  set Big : List ℕ → ℕ → Prop := fun h t => ∃ j1 l1 u1, Blk Bad R j1 l1 u1 ∧ u1 ≤ (1 / 2) ^ S ∧
    Tri j1 l1 u1 (x0 + (t + 2 + p : ℕ)) (y0 + pS (t + 2 + p) h)
  set E1 : List ℕ → ℝ := fun h =>
    if ∃ t, a ≤ t ∧ t ≤ a + W ∧ Cross lD y0 (t + 2) h then 0 else 1
  set E2 : List ℕ → ℝ := fun h => if ∃ t, a ≤ t ∧ t ≤ a + W ∧ Cross lD y0 (t + 2) h ∧
    lD + d + H' < y0 + pS (t + 2 + p) h then 1 else 0
  set E3 : List ℕ → ℝ := fun h => if ∃ t : ℕ, a ≤ t ∧ t ≤ a + W ∧ Cross lD y0 (t + 2) h ∧
    y0 + pS (t + 2 + p) h ≤ lD + ((d + H' : ℕ) : ℤ) ∧ Big h t then 1 else 0
  have b1 : ∀ h, |E1 h| ≤ 1 := fun h => by simp only [E1]; split_ifs <;> simp
  have b2 : ∀ h, |E2 h| ≤ 1 := fun h => by simp only [E2]; split_ifs <;> simp
  have b3 : ∀ h, |E3 h| ≤ 1 := fun h => by simp only [E3]; split_ifs <;> simp
  have n1 : ∀ h, 0 ≤ E1 h := fun h => by simp only [E1]; split_ifs <;> norm_num
  have n2 : ∀ h, 0 ≤ E2 h := fun h => by simp only [E2]; split_ifs <;> norm_num
  have n3 : ∀ h, 0 ≤ E3 h := fun h => by simp only [E3]; split_ifs <;> norm_num
  calc _ ≤ PE K (fun h => (E1 h + E2 h) + E3 h) [] := by
        refine PE_mono (C := 3) (fun h => by split_ifs <;> simp) (fun h => ?_) (fun h => ?_) []
        · rw [abs_of_nonneg (by linarith [n1 h, n2 h, n3 h])]
          linarith [(abs_le.mp (b1 h)).2, (abs_le.mp (b2 h)).2, (abs_le.mp (b3 h)).2]
        · split_ifs with hg
          · linarith [n1 h, n2 h, n3 h]
          · by_cases hw : ∃ t, a ≤ t ∧ t ≤ a + W ∧ Cross lD y0 (t + 2) h
            · obtain ⟨t, ht1, ht2, hc⟩ := hw
              have hb : Big h t := by
                by_contra hnb; exact hg ⟨t, ht1, ht2, hc, hnb⟩
              by_cases hv : lD + d + H' < y0 + pS (t + 2 + p) h
              · have : E2 h = 1 := by simp only [E2]; rw [if_pos ⟨t, ht1, ht2, hc, hv⟩]
                linarith [n1 h, n3 h]
              · have : E3 h = 1 := by
                  simp only [E3]; rw [if_pos ⟨t, ht1, ht2, hc, by push_cast; omega, hb⟩]
                linarith [n1 h, n2 h]
            · have : E1 h = 1 := by simp only [E1]; rw [if_neg hw]
              linarith [n2 h, n3 h]
    _ = (PE K E1 [] + PE K E2 []) + PE K E3 [] := by
        rw [PE_add_fun (C := 2) (fun h => (abs_add_le _ _).trans (by linarith [b1 h, b2 h]))
          (fun h => (b3 h).trans (by norm_num)), PE_add_fun (C := 1) b1 b2]
    _ ≤ _ := by
        gcongr
        · exact cross_window lD y0 hy a W K (by omega) hδ0 hδ1
        · exact cross_vertical lD y0 hy d H' p a W K hK hz1 hz2
        · exact big_block_rare BD hR hq x0 y0 p a W K hK hc1 hc2

end CollatzConjecture.TaoWalk
