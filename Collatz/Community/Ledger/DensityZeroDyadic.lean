import Mathlib

/-!
# Density-zero exceptional sets at dyadic scales (n-6388f08af4)

If `E ⊆ ℕ` has natural density `0`, then `#{m < 2^j : m ∈ E} = o(2^j)`. Removing `E`
from populations `P_j ⊆ [0, 2^j)` with `|P_j| ≥ δ 2^j` (`δ > 0`) leaves
at least `(δ/2) 2^j` elements for all large `j`.
-/

namespace DensityZeroDyadic

open Finset Filter Topology

/-- `#{m < N : E m}`. -/
def cnt (E : ℕ → Prop) [DecidablePred E] (N : ℕ) : ℕ := ((range N).filter E).card

theorem dyadic_o (E : ℕ → Prop) [DecidablePred E]
    (h : Tendsto (fun N : ℕ => (cnt E N : ℝ) / N) atTop (𝓝 0)) :
    Tendsto (fun j : ℕ => (cnt E (2 ^ j) : ℝ) / 2 ^ j) atTop (𝓝 0) := by
  have h2 : Tendsto (fun j : ℕ => 2 ^ j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_of_lt (by
      first
        | exact Nat.lt_two_pow_self
        | exact Nat.lt_two_pow_self j
        | exact Nat.lt_two_pow j)) tendsto_id
  have := h.comp h2
  simpa [Function.comp_def, Nat.cast_pow] using this

theorem retain_half (E : ℕ → Prop) [DecidablePred E]
    (h : Tendsto (fun N : ℕ => (cnt E N : ℝ) / N) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) (P : ℕ → Finset ℕ) (hP : ∀ j, P j ⊆ range (2 ^ j))
    (hcard : ∀ j, δ * 2 ^ j ≤ ((P j).card : ℝ)) :
    ∀ᶠ j in atTop, δ / 2 * 2 ^ j ≤ (((P j).filter fun m => ¬ E m).card : ℝ) := by
  have hev : ∀ᶠ j in atTop, (cnt E (2 ^ j) : ℝ) / 2 ^ j < δ / 2 :=
    (tendsto_order.1 (dyadic_o E h)).2 (δ / 2) (half_pos hδ)
  filter_upwards [hev] with j hj
  have hpos : (0 : ℝ) < 2 ^ j := by positivity
  have hlt : (cnt E (2 ^ j) : ℝ) < δ / 2 * 2 ^ j := (div_lt_iff₀ hpos).mp hj
  have hsplit : ((P j).filter E).card + ((P j).filter fun m => ¬ E m).card = (P j).card := by
    first
      | exact Finset.filter_card_add_filter_neg_card_eq_card _
      | exact Finset.card_filter_add_card_filter_not _
  have hE : ((P j).filter E).card ≤ cnt E (2 ^ j) :=
    Finset.card_le_card (Finset.filter_subset_filter E (hP j))
  have hsplit' : (((P j).filter E).card : ℝ) + (((P j).filter fun m => ¬ E m).card : ℝ)
      = ((P j).card : ℝ) := by exact_mod_cast hsplit
  have hE' : (((P j).filter E).card : ℝ) ≤ (cnt E (2 ^ j) : ℝ) := by exact_mod_cast hE
  have := hcard j
  linarith

end DensityZeroDyadic
