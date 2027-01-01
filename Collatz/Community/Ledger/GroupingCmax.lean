import Mathlib

/-! GroupingCmax for lean-abec0cdf9a9b (lean-g). Chosen-transition grouping
equivalence + c-collapse for SplitMu510, consumer lean-647421c29819.
Coverage, per-return existence, persistence, Gamma NOT established.
Existential chosen transitions only; no all-words strengthening. -/

namespace GroupingCmax

open Finset

variable {ι : Type*}

/-- Cmax over chosen transitions with given (u, v) = (Phi m, Phi land). -/
def cmax (T : Finset ι) (c u v : ι → ℚ) (a b : ℚ)
    (h : ∃ t ∈ T, u t = a ∧ v t = b) : ℚ :=
  ((T.filter fun t => u t = a ∧ v t = b).image c).max' (by
    obtain ⟨t, ht, hu, hv⟩ := h
    exact ⟨c t, Finset.mem_image.mpr
      ⟨t, Finset.mem_filter.mpr ⟨ht, hu, hv⟩, rfl⟩⟩)

theorem grouping_iff (T : Finset ι) (c u v : ι → ℚ) :
    (∀ t ∈ T, c t + v t - u t ≤ 0)
      ↔ ∀ a b (h : ∃ t ∈ T, u t = a ∧ v t = b),
          cmax T c u v a b h + b - a ≤ 0 := by
  constructor
  · intro hall a b h
    have hmem : cmax T c u v a b h
        ∈ (T.filter fun t => u t = a ∧ v t = b).image c :=
      Finset.max'_mem _ _
    obtain ⟨t, ht, hct⟩ := Finset.mem_image.mp hmem
    obtain ⟨htT, hu, hv⟩ := Finset.mem_filter.mp ht
    have := hall t htT
    rw [← hct, ← hu, ← hv]
    linarith
  · intro hmax t ht
    have hle : c t ≤ cmax T c u v (u t) (v t) ⟨t, ht, rfl, rfl⟩ := by
      apply Finset.le_max'
      exact Finset.mem_image.mpr
        ⟨t, Finset.mem_filter.mpr ⟨ht, rfl, rfl⟩, rfl⟩
    have := hmax (u t) (v t) ⟨t, ht, rfl, rfl⟩
    linarith

/-- The 315 (S, A) pairs, S in 8..25, A <= S. -/
def pairs : Finset (ℕ × ℕ) :=
  ((Finset.Icc 8 25) ×ˢ (Finset.Icc 0 25)).filter (fun p => p.2 ≤ p.1)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem pairs_card : pairs.card = 315 := by decide

/-- c-collapse identity: c = score + (51/100) S, score = 25A - 6S. -/
theorem c_collapse (S A : ℕ) :
    10000 * ((25 * A - 6 * S : ℚ) + 51 / 100 * S)
      = 250000 * A - 54900 * S := by
  push_cast
  ring

theorem c_image_card_le :
    (pairs.image (fun p : ℕ × ℕ =>
      (250000 * p.2 - 54900 * p.1 : ℤ))).card ≤ 315 :=
  le_trans Finset.card_image_le (le_of_eq pairs_card)

theorem c10000_mem_image {S A : ℕ} (hS : S ∈ Finset.Icc 8 25) (hA : A ≤ S) :
    (250000 * A - 54900 * S : ℤ)
      ∈ pairs.image (fun p : ℕ × ℕ => (250000 * p.2 - 54900 * p.1 : ℤ)) := by
  refine Finset.mem_image.mpr ⟨(S, A), ?_, rfl⟩
  refine Finset.mem_filter.mpr ⟨?_, hA⟩
  refine Finset.mem_product.mpr ⟨hS, ?_⟩
  exact Finset.mem_Icc.mpr ⟨Nat.zero_le A,
    le_trans hA (Finset.mem_Icc.mp hS).2⟩

end GroupingCmax
