import Mathlib
import Collatz.Community.Ledger.DirichletGridDiscrepancy
import Collatz.Community.Ledger.WidePaidFloorBins

/-! Bound the number of parent indices in specified half-open dyadic bins. -/
namespace CollatzConjecture.WidePaidRotation
open Finset

theorem count_bins {θ α : ℝ} {p : ℤ} {q Q J N : ℕ} (hJ : 0 < J)
    (hq : 1 ≤ q) (hQ : q ≤ Q) (cop : IsCoprime p (q:ℤ))
    (approximation : |α - (p:ℝ)/q| ≤ 1/((q:ℝ)*Q))
    (E V : Finset ℕ) (size : E.card ≤ J)
    (cover : ∀ t ∈ V, t < N ∧ ∃ r ∈ E,
      Int.fract (θ + (t:ℝ)*α) ∈ Set.Ico ((r:ℝ)/J) (((r:ℝ)+1)/J)) :
    (V.card:ℝ) ≤ N * ((E.card:ℝ)/J + 2*(J:ℝ)/Q + 2*(J:ℝ)/q) + q := by
  classical
  let e : Fin E.card ≃o E := E.orderIsoOfFin rfl
  let I : Fin E.card → ℝ × ℝ := fun i => let r : ℕ := (e i).val; ((r:ℝ)/J,((r:ℝ)+1)/J)
  have jr : (0:ℝ) < J := by exact_mod_cast hJ
  have width (i : Fin E.card) : (I i).2 - (I i).1 = 1/(J:ℝ) := by dsimp [I]; ring
  have ordered (i : Fin E.card) : (I i).1 ≤ (I i).2 := sub_nonneg.mp ((width i).symm ▸ (by positivity : (0:ℝ) ≤ 1/J))
  have disc := DirichletGridDiscrepancy.discrepancy (θ := θ) hq hQ cop approximation I ordered N
  have included : V ⊆ (range N).filter (fun t => ∃ i, (I i).1 ≤ Int.fract (θ+(t:ℝ)*α) ∧ Int.fract (θ+(t:ℝ)*α) < (I i).2) := by
    intro t ht
    obtain ⟨small,r,hr,hit⟩ := cover t ht
    refine mem_filter.mpr ⟨mem_range.mpr small, e.symm ⟨r,hr⟩, ?_⟩
    simpa only [I, e.apply_symm_apply, Set.mem_Ico] using hit
  have mass : (∑ i, ((I i).2 - (I i).1)) = (E.card:ℝ)/J := by simp [width, div_eq_mul_inv]
  rw [mass] at disc
  have sr : (E.card:ℝ) ≤ J := by exact_mod_cast size
  have a := (show (V.card:ℝ) ≤ _ by exact_mod_cast Finset.card_le_card included).trans disc
  exact a.trans (by gcongr)

/-- Count an arbitrary subset of the consecutive parent indices by their exact floor residues. -/
theorem count_floor_bins {x step : ℝ} {d p : ℤ} {q Q J N : ℕ}
    (hJ : 0 < J) (hq : 1 ≤ q) (hQ : q ≤ Q) (cop : IsCoprime p (q:ℤ))
    (approximation : |step/J - (p:ℝ)/q| ≤ 1/((q:ℝ)*Q))
    (E V : Finset ℕ) (size : E.card ≤ J)
    (cover : ∀ t ∈ V, t < N ∧ ∃ r ∈ E, (⌊x+(t:ℝ)*step⌋-d) % (J:ℤ) = (r:ℤ)) :
    (V.card:ℝ) ≤ N * ((E.card:ℝ)/J + 2*(J:ℝ)/Q + 2*(J:ℝ)/q) + q := by
  apply count_bins (θ := (x-d)/J) hJ hq hQ cop approximation E V size
  intro t ht
  obtain ⟨small,r,hr,hit⟩ := cover t ht
  refine ⟨small,r,hr,?_⟩
  simpa only [Int.cast_natCast] using (WidePaidFloorBins.rotation_bin_iff x step t d J hJ (r:ℤ)).mp hit

#print axioms count_bins
#print axioms count_floor_bins

end CollatzConjecture.WidePaidRotation
