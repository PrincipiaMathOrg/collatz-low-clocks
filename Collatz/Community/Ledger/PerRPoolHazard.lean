import Mathlib.Tactic

/-
Per-R endpoint pools: hazard arithmetic.

Context (note n-7e065d00d2, part lean-415e5238004b): for even-t
ray-40 buyers R0/R2/R4/R6, the known RJ0/RJ2 centre pools have
cap-14 residuals `12677/16384` and `15333/16384`, coalescence hazard
`0.975–0.991` against the needed `q < 0.5`; transported residuals
`10785` and `14147` (of `16384`).  Merely partitioning the centre
pool by buyer cannot fix the hazard: each sub-pool is a subset of
the centre helpers, so its residual is at least the centre residual
for that buyer.  Endpoint-targeted generation per buyer is required.

This file proves the arithmetic and the abstract subset
monotonicity.  Exact per-R pool generation remains open.
-/

namespace PerRPoolHazard

/-- RJ0 cap-14 residual exceeds one half, cleared form. -/
theorem rj0_residual_gt_half : 16384 < 2 * 12677 := by norm_num

/-- RJ2 cap-14 residual exceeds one half, cleared form. -/
theorem rj2_residual_gt_half : 16384 < 2 * 15333 := by norm_num

/-- Transported residuals also exceed one half. -/
theorem transported_gt_half :
    16384 < 2 * 10785 ∧ 16384 < 2 * 14147 :=
  ⟨by norm_num, by norm_num⟩

/-- Hazard lower bound in cleared form: residual fraction above
`0.93` for RJ2 (`15333/16384 > 93/100`) and above `0.77` for RJ0,
both far from the needed `q < 1/2`. -/
theorem hazard_bounds :
    93 * 16384 < 100 * 15333 ∧ 77 * 16384 < 100 * 12677 :=
  ⟨by norm_num, by norm_num⟩

/-- Subset monotonicity of subset monotonicity for residuals: helpers
covered by the sub-pool are covered by the centre pool, so anything
uncovered by the centre pool is uncovered by the sub-pool. -/
theorem uncovered_mono {α : Type*} (centre sub : Set α)
    (hsub : sub ⊆ centre) :
    centreᶜ ⊆ subᶜ := by
  exact Set.compl_subset_compl.mpr hsub

/-- Finite version: card of uncovered-by-sub is at least card of
uncovered-by-centre, for finite helper universes. -/
theorem uncovered_card_mono {α : Type*} [Fintype α] [DecidableEq α]
    (centre sub : Finset α) (hsub : sub ⊆ centre) :
    (Finset.univ \ centre).card ≤ (Finset.univ \ sub).card := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
  exact fun h => hx (hsub h)

/-- Consequently a partition of a centre pool with residual above
half leaves every buyer's residual above half unless helpers are
generated per buyer endpoint: if centre residual count `r` satisfies
`16384 < 2 * r` and sub-pool residual count `r' ≥ r`, then
`16384 < 2 * r'`. -/
theorem partition_cannot_fix {r r' : ℕ} (hr : 16384 < 2 * r)
    (hle : r ≤ r') : 16384 < 2 * r' := by omega

end PerRPoolHazard
