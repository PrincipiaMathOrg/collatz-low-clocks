import Mathlib
import Collatz.Community.Ledger.TurnAffine

/-!
# No periodic orbit is made of five-odd eight-step tiles alone

The all-zero-gap case of the sign-change cycle test (general chat msg de6fd161): if every
eight-step block of a periodic `T`-orbit has exactly five odd steps, then at the minimum `x`
of the block-boundary states, `256 x ≤ 256 T^8 x = 243 x + c ≤ 243 x + 1688`, so `x ≤ 129`; and
`small_tiles` (a kernel computation) shows that no `x ≤ 129` has five odd steps in each of its
first twelve eight-step blocks.
-/

namespace CollatzConjecture.TileCycle


open CollatzConjecture.SignedPrefixGate CollatzConjecture.TurnCensus CollatzConjecture.TurnAffine

theorem small_tiles : ∀ x < 130, ∃ j < 12, oddCount 8 (shortcutStep^[8 * j] x) ≠ 5 := by
  decide +kernel

theorem no_tile_cycle (m : ℕ) (hm : 0 < m) (X : ℕ → ℕ)
    (hX : ∀ k, X (k + 1) = shortcutStep^[8] (X k)) (hp : ∀ k, X (k + m) = X k)
    (h5 : ∀ k, oddCount 8 (X k) = 5) : False := by
  have perX : ∀ k, X k = X (k % m) := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div k m]
    generalize k / m = q
    induction q with
    | zero => simp
    | succ q ih => rw [show k % m + m * (q + 1) = (k % m + m * q) + m by ring, hp, ih]
  obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image (Finset.range m) X ⟨0, Finset.mem_range.mpr hm⟩
  have hmin : ∀ k, X b ≤ X k := fun k => by
    rw [perX k]; exact hbmin _ (Finset.mem_range.mpr (Nat.mod_lt _ hm))
  have ha := affine (h5 b)
  have hc := cw_le _ (word_mem (h5 b))
  have h1 := hmin (b + 1)
  rw [hX] at h1
  have hsmall : X b < 130 := by omega
  have iter : ∀ j, X (b + j) = shortcutStep^[8 * j] (X b) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, hX, ih, ← Function.iterate_add_apply,
        show 8 * (j + 1) = 8 + 8 * j by ring]
  obtain ⟨j, -, hj⟩ := small_tiles _ hsmall
  rw [← iter] at hj
  exact hj (h5 _)

end CollatzConjecture.TileCycle
