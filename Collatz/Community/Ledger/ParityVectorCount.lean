import Mathlib
import Collatz.Community.Ledger.ParityVectorBijection

/-! # Counting residues by odd-step count

By Terras's bijection, exactly `k.choose e` residues `n < 2^k` take `e` odd steps among their
first `k` shortcut steps, i.e. have `shortcutSlope k n = 3^e`. -/

namespace CollatzConjecture.ParityVectorCount


open CollatzConjecture ParityVectorResidue ParityVectorBijection Finset

/-- The odd positions among the first `k` shortcut steps of `n`. -/
def oddSet (k n : ℕ) : Finset (Fin k) := univ.filter (fun i => shortcutStep^[i] n % 2 = 1)

theorem sum_eq_card (k n : ℕ) :
    ∑ i ∈ range k, shortcutStep^[i] n % 2 = (oddSet k n).card := by
  rw [oddSet, card_filter, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · exact h
  · omega

theorem mod_eq_of_oddSet {k n m : ℕ} (h : oddSet k n = oddSet k m) : n % 2 ^ k = m % 2 ^ k := by
  rw [← parity_iff_mod_eq]
  intro i hi
  have := Finset.ext_iff.mp h ⟨i, hi⟩
  simp only [oddSet, mem_filter, mem_univ, true_and] at this
  by_cases hn : shortcutStep^[i] n % 2 = 1
  · rw [hn, this.mp hn]
  · have hm : ¬ shortcutStep^[i] m % 2 = 1 := fun h' => hn (this.mpr h')
    omega

/-- **Binomial count.** Exactly `k.choose e` residues below `2^k` make `e` odd steps among their
first `k` shortcut steps. -/
theorem card_odd_count (k e : ℕ) :
    ((range (2 ^ k)).filter (fun n => ∑ i ∈ range k, shortcutStep^[i] n % 2 = e)).card =
      k.choose e := by
  have hc : ((univ : Finset (Fin k)).powersetCard e).card = k.choose e := by simp
  rw [← hc]
  apply card_bij (fun n _ => oddSet k n)
  · intro n hn
    simp only [mem_filter, mem_range] at hn
    rw [mem_powersetCard]
    exact ⟨subset_univ _, by rw [← sum_eq_card]; exact hn.2⟩
  · intro a ha b hb h
    simp only [mem_filter, mem_range] at ha hb
    have := mod_eq_of_oddSet h
    rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this
  · intro S hS
    rw [mem_powersetCard] at hS
    obtain ⟨n, ⟨hn, hp⟩, -⟩ := exists_unique_of_word k (fun i => if i ∈ S then 1 else 0)
    have hS' : oddSet k n = S := by
      ext i
      simp only [oddSet, mem_filter, mem_univ, true_and]
      have := hp i
      split_ifs at this with h <;> simp [this, h]
    refine ⟨n, ?_, hS'⟩
    simp only [mem_filter, mem_range]
    exact ⟨hn, by rw [sum_eq_card, hS', hS.2]⟩

/-- Equivalently, by slope: `k.choose e` residues below `2^k` have `shortcutSlope k n = 3^e`. -/
theorem card_slope (k e : ℕ) :
    ((range (2 ^ k)).filter (fun n => shortcutSlope k n = 3 ^ e)).card = k.choose e := by
  rw [← card_odd_count k e]
  congr 1
  apply filter_congr
  intro n _
  rw [slope_eq_three_pow_sum]
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) |>.eq_iff

end CollatzConjecture.ParityVectorCount
