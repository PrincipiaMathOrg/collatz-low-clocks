import Collatz.Ledger.ATGFirstExitTrim

/-!
# Even corrections on the unmodified first-exit copies

On each date the coefficient is the exit bit minus an auxiliary bit.
These bits can vary with every row and projected group. This includes
the prescribed delayed values. No optimization or rescaling of the
matrix is used in the conclusion.
-/

namespace CollatzConjecture.ATGFixedCopy
noncomputable section

open Finset ATGCopiedParity ATGFirstExitTrim
open scoped Classical

variable {k N L : ℕ} {B C : Type} [Fintype C]
    (g : Groups k N B C)

def incident (L : ℕ) (i : Fin (2^k)) (j : Fin N) : Finset C :=
  univ.filter (fun c => g.member c j ∧ (g.layout L).marked i c)

theorem incident_card (L : ℕ) (i : Fin (2^k)) (j : Fin N) :
    (incident g L i j).card ≤ k+1 := by
  rw [← card_range (k+1)]
  apply card_le_card_of_injOn g.date
  · intro c _
    exact mem_range.mpr (by have := g.bound c; omega)
  · intro c hc d hd he
    exact g.unique c d j (mem_filter.mp hc).2.1 (mem_filter.mp hd).2.1 he

def Z (L : ℕ) (e : ℤ) (b : Fin (2^k) → B → ℤ) (v : Fin (2^k) → C → ℤ) :=
  (g.layout L).copied (g.layout L).marked b (fun i c => e - v i c)

theorem cell_abs (L : ℕ) (e H : ℤ) (b : Fin (2^k) → B → ℤ)
    (v : Fin (2^k) → C → ℤ) (he : Bit e) (hH : Bit H)
    (hb : ∀ i u, Bit (b i u)) (hv : ∀ i c, Bit (v i c))
    (i : Fin (2^k)) (j : Fin N) :
    |H - Z g L e b v i j| ≤ (k:ℤ)+2 := by
  have habs (x y : ℤ) (hx : Bit x) (hy : Bit y) : |x-y| ≤ 1 := by
    exact abs_le.mpr (bit_difference hx hy).1
  have sum_le : |∑ c ∈ incident g L i j, (e - v i c)| ≤ (k:ℤ)+1 := by
    calc
      _ ≤ ∑ c ∈ incident g L i j, |e - v i c| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ incident g L i j, (1:ℤ) := sum_le_sum (fun c _ => habs _ _ he (hv i c))
      _ = ((incident g L i j).card : ℤ) := by simp
      _ ≤ _ := by exact_mod_cast incident_card g L i j
  have h : Z g L e b v i j = b i (g.base j) + ∑ c ∈ incident g L i j, (e - v i c) := by
    rw [incident, sum_filter]
    rfl
  rw [h, ← sub_sub]
  exact (abs_sub _ _).trans (by linarith [habs H _ hH (hb i (g.base j))])

theorem unit_off_loss (e : ℤ) (H : Fin (2^k) → Fin N → ℤ)
    (b : Fin (2^k) → B → ℤ) (v : Fin (2^k) → C → ℤ)
    (hH : ∀ i j, Bit (H i j)) (hb : ∀ i u, Bit (b i u)) (hv : ∀ i c, Bit (v i c))
    (exit : ∀ i c j, g.member c j → (g.layout L).hit i c j → H i j = e)
    {i : Fin (2^k)} {j : Fin N} (h : ¬ (g.layout L).lost i j) :
    -1 ≤ H i j - Z g L e b v i j ∧ H i j - Z g L e b v i j ≤ 1 := by
  rw [Z, (g.layout L).same_except_loss _ _ h]
  by_cases hc : (g.layout L).covered i j
  · obtain ⟨c, hc⟩ := hc
    rw [(g.layout L).value_on _ _ hc, exit i c j hc.1 (hc.2.2 j hc.1)]
    have := (bit_difference (hv i c) (hb i (g.base j))).1
    change -1 ≤ e - (b i (g.base j) + (e - v i c)) ∧
        e - (b i (g.base j) + (e - v i c)) ≤ 1
    omega
  · rw [(g.layout L).value_off _ _ hc]
    exact (bit_difference (hH i j) (hb i (g.base j))).1

theorem no_saving {x G E : ℤ} (hu : -1 ≤ x ∧ x ≤ 1)
    (hG : 2 ∣ G) (h : x = G+E) : x^2 ≤ E^2 := by
  by_cases hE : E = 0
  · have : x = 0 := by omega
    simp [this, hE]
  · have hx : x^2 ≤ 1 := by nlinarith [hu.1, hu.2]
    apply hx.trans
    rw [one_le_sq_iff_one_le_abs]
    have hp := le_abs_self E
    have hn := neg_le_abs E
    omega

/-- All overlaps are charged in the original matrix. On a cell that loses
a group we use the absolute bound from the number of distinct dates. -/
theorem energy_bound (e : ℤ) (H G E : Fin (2^k) → Fin N → ℤ)
    (b : Fin (2^k) → B → ℤ) (v : Fin (2^k) → C → ℤ)
    (he : Bit e) (hH : ∀ i j, Bit (H i j))
    (hb : ∀ i u, Bit (b i u)) (hv : ∀ i c, Bit (v i c))
    (exit : ∀ i c j, g.member c j → (g.layout L).hit i c j → H i j = e)
    (hG : ∀ i j, 2 ∣ G i j)
    (fit : ∀ i j, H i j = Z g L e b v i j + G i j + E i j) :
    Layout.energy (H - Z g L e b v) ≤ Layout.energy E + ((k:ℤ)+2)^2*(g.layout L).losses := by
  unfold Layout.energy Layout.losses
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  simp only [Pi.sub_apply]
  by_cases h : (g.layout L).lost i j
  · rw [ite_eq_left h, mul_one]
    have le := cell_abs g L e _ b v he (hH i j) hb hv i j
    have sq := pow_le_pow_left₀ (abs_nonneg _) le 2
    rw [sq_abs] at sq
    exact sq.trans (le_add_of_nonneg_left (sq_nonneg _))
  · rw [ite_eq_right h, mul_zero, add_zero]
    apply no_saving (unit_off_loss g e H b v hH hb hv exit h) (hG i j)
    linarith [fit i j]

/-- Any even correction on the unchanged projected sum saves at most
an exponentially small fraction of the squared-error budget. -/
theorem unchanged [Fintype B] (hk : 14 ≤ k) (hn : 32*N ≤ 2^k) (hl : 3*2^k ≤ L)
    (f : ℕ → ℤ) (e : ℤ) (he : Bit e) (hf : ∀ x, Bit (f x))
    (exit : ∀ x t, t ≤ k-13 → First L t x → f x = e)
    (b : Fin (2^k) → B → ℤ) (v : Fin (2^k) → C → ℤ)
    (hb : ∀ i u, Bit (b i u)) (hv : ∀ i c, Bit (v i c))
    (G E : Fin (2^k) → Fin N → ℤ)
    (hG : ∀ i j, 2 ∣ G i j)
    (fit : ∀ i j, f (addr i j) = Z g L e b v i j + G i j + E i j) :
    let H : Fin (2^k) → Fin N → ℤ := fun i j => f (addr i j)
    (rational (Z g L e b v)).rank ≤ Fintype.card B + Fintype.card C ∧
    (Layout.energy (H - Z g L e b v) : ℝ) ≤ (Layout.energy E : ℝ) +
      1280*((k:ℝ)+2)^2*(2^k:ℝ)*N*(29/30:ℝ)^k := by
  let H : Fin (2^k) → Fin N → ℤ := fun i j => f (addr i j)
  refine ⟨(g.layout L).rank_copied _ _ _, ?_⟩
  have hcast : (Layout.energy (H - Z g L e b v) : ℝ) ≤
      (Layout.energy E : ℝ) + ((k:ℝ)+2)^2*((g.layout L).losses : ℝ) := by
    exact_mod_cast energy_bound g e H G E b v he (fun _ _ => hf _) hb hv
      (fun _ c _ _ h => exit _ _ (g.bound c) h) hG fit
  apply hcast.trans
  apply add_le_add_right
  apply (mul_le_mul_of_nonneg_left (g.loss_bound hk hn hl) (sq_nonneg ((k:ℝ)+2))).trans
  rw [show (29/15:ℝ) = 2*(29/30) by norm_num, mul_pow]
  exact le_of_eq (by ring)

end
end CollatzConjecture.ATGFixedCopy

#print axioms CollatzConjecture.ATGFixedCopy.incident_card
#print axioms CollatzConjecture.ATGFixedCopy.cell_abs
#print axioms CollatzConjecture.ATGFixedCopy.unit_off_loss
#print axioms CollatzConjecture.ATGFixedCopy.no_saving
#print axioms CollatzConjecture.ATGFixedCopy.energy_bound
#print axioms CollatzConjecture.ATGFixedCopy.unchanged
