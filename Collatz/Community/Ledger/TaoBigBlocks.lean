import Mathlib
import Collatz.Community.Ledger.TaoCrossSparse
import Collatz.Community.Ledger.TaoOvershoot
import Collatz.Community.Ledger.TaoTriangleGeom

/-! # Large blocks are rarely met shortly after crossing a block (Tao, Lemma 7.10, block form)

The walk starts at `(x₀, y₀)` and crosses the top row `l_Δ` of a block `Δ` at the step `τ = t+2`.
`p` steps later it sits at column `x₀ + τ + p`. If it is then inside a *big* block
(`u ≤ 2^{-S}`), at most `H` rows above `Δ`, and the column is in the range where `Δ`'s top row
is still black, then by `big_corner` the column lies within `H` of the corner of a big block
that meets the region just above `Δ`; by `big_sep` those corners are `q`-separated
(`H + 4q ≤ S`). So `τ` falls in a sparse deterministic set, and `cross_sparse` bounds the
probability by `H((W+H)/(q+1)+1) · 8/√(2a+2)` for crossings at times in `[a+2, a+W+2]`
(`big_block_rare`). -/

namespace CollatzConjecture.TaoWalk
open Real Classical CollatzConjecture.TaoGeom

/-- Big blocks meeting the strip just above `Δ`: their corner columns. -/
def bigCorners (Bad : ℤ → ℤ → Prop) (R : ℕ) (jD lD : ℤ) (uD : ℝ) (H S : ℕ) : Set ℤ :=
  {j1 | ∃ l1 u1, Blk Bad R j1 l1 u1 ∧ u1 ≤ (1 / 2) ^ S ∧
    ∃ x y, Tri j1 l1 u1 x y ∧ Near jD lD uD H x y}

theorem big_block_rare {Bad : ℤ → ℤ → Prop} {R : ℕ} {jD lD : ℤ} {uD : ℝ}
    (BD : Blk Bad R jD lD uD) (hR : 1 ≤ R) {H S q : ℕ} (hq : H + 4 * q ≤ S)
    (x0 y0 : ℤ) (p a W K : ℕ) (hK : a + W + 2 + p ≤ K)
    (hc1 : jD + H ≤ x0 + a + 2 + p) (hc2 : (9 : ℝ) ^ (x0 + (a + W + 2 + p) - jD).toNat * uD ≤ 1) :
    PE K (fun h => if ∃ t : ℕ, a ≤ t ∧ t ≤ a + W ∧ Cross lD y0 (t + 2) h ∧
        y0 + pS (t + 2 + p) h ≤ lD + H ∧
        ∃ j1 l1 u1, Blk Bad R j1 l1 u1 ∧ u1 ≤ (1 / 2) ^ S ∧
          Tri j1 l1 u1 (x0 + (t + 2 + p : ℕ)) (y0 + pS (t + 2 + p) h) then 1 else 0) [] ≤
      (H * ((W + H) / (q + 1) + 1) : ℕ) * (8 / sqrt (2 * a + 2)) := by
  set J := bigCorners Bad R jD lD uD H S
  have hsep : ∀ j1 ∈ J, ∀ j2 ∈ J, j1 < j2 → j1 + q < j2 := by
    rintro j1 ⟨l1, u1, B1, hb1, x1, y1, hz1, hn1⟩ j2 ⟨l2, u2, B2, hb2, x2, y2, hz2, hn2⟩ h12
    exact big_sep BD hR hq B1 B2 hb1 hb2 hz1 hz2 hn1 hn2 h12
  refine le_trans ?_ (cross_sparse lD y0 J hsep (x0 + 2 + p) H a W K (by omega))
  refine PE_mono (C := 1) (fun h => by split_ifs <;> simp) (fun h => by split_ifs <;> simp)
    (fun h => ?_) []
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    obtain ⟨t, ha, hW, hcr, hy, j1, l1, u1, B1, hb1, hz⟩ := h1
    refine ⟨t, ha, hW, ?_, hcr⟩
    have hmono := pS_mono h (show t + 2 ≤ t + 2 + p by omega)
    have hpos : (0:ℝ) ≤ uD := BD.pos.le
    have hn : Near jD lD uD H (x0 + (t + 2 + p : ℕ)) (y0 + pS (t + 2 + p) h) := by
      refine ⟨?_, hy, ?_, ?_⟩
      · have := hcr.2; push_cast at this ⊢; omega
      · push_cast; omega
      · refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) hpos) hc2
        push_cast; omega
    obtain ⟨-, hx2, -⟩ := big_corner BD hR B1 hb1 hz hn
    have hx1 := (tri_iff.mp hz).1
    refine ⟨j1, ⟨l1, u1, B1, hb1, _, _, hz, hn⟩, ?_, ?_⟩
    · push_cast at hx1 ⊢; omega
    · push_cast at hx2 ⊢; omega
  all_goals first | exact le_rfl | norm_num

end CollatzConjecture.TaoWalk
