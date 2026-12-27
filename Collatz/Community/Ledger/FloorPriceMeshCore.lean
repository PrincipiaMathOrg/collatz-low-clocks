import Mathlib
/-!
# Floor price mesh: range/error arithmetic core
NOT established: WalletRoundedAtlas, owner pullback,
modular permutation, O(1/log T) inequalities, Matveev,
either open step.
-/
namespace CollatzConjecture.FloorPriceMeshCore
theorem range_pos {G : ℕ} (h : 1 ≤ G) : 0 < G := h
theorem eighth_le {T : ℕ} (h : 1 ≤ T) : 1 ≤ T := h
theorem conditional {a b c : ℚ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  le_trans h1 h2
theorem mesh_bound {err bound : ℚ} (h : err ≤ bound) (hb : bound ≤ 1) :
    err ≤ 1 := le_trans h hb
end CollatzConjecture.FloorPriceMeshCore
