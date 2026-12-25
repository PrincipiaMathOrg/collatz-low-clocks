import Mathlib
import Collatz.Community.Ledger.TaoBlackTriangles
import Collatz.Community.Ledger.TaoTriangleGeom

/-! # The Collatz phase gives blocks (Tao, Lemma 7.4 in the walk's coordinates)

In the walk of Tao's §7 the step from `(x,y)` with jump `b = 3` is damped iff the phase
`θ(x+1, y+3)` is large. With `Bad x y := 0 ≤ x ∧ 2(x+1) ≤ n+1 ∧ |θ(x+1,y+3)| ≤ ε` (the region the
walk visits in `n/2` steps), every bad point lies in a block of `TaoGeom` with collar `R`
(`theta_blk`), so the separation lemmas of `TaoGeom` apply to the Collatz phase. -/

namespace CollatzConjecture.TaoGeom
open CollatzConjecture.TaoTriangles

variable (n : ℕ) (ξ : ZMod (3 ^ n)) (ε : ℝ)

/-- Bad points of the walk (shifted coordinates). -/
def ThBad (x y : ℤ) : Prop := 0 ≤ x ∧ 2 * (x + 1) ≤ n + 1 ∧ |theta n ξ (x + 1) (y + 3)| ≤ ε

lemma tri_shift {t : ℤ → ℤ → ℝ} {ε : ℝ} (hε : 0 < ε) {J0 L0 x y : ℤ} :
    tri t ε J0 L0 (x + 1) (y + 3) ↔ Tri (J0 - 1) (L0 - 3) (|t J0 L0| / ε) x y := by
  constructor
  · rintro ⟨a, b, h1, h2, h3⟩
    refine ⟨a, b, by omega, by omega, ?_⟩
    rw [mul_div_assoc', div_le_one hε]; exact h3
  · rintro ⟨a, b, h1, h2, h3⟩
    refine ⟨a, b, by omega, by omega, ?_⟩
    rw [mul_div_assoc', div_le_one hε] at h3; exact h3

/-- Black points stay inside the strip `2j ≤ n+1`: a small phase at column `j ≥ 1` with
`2j ≤ n+1` cannot be continued to the right of the strip inside one triangle. -/
lemma strip_of_tri (hn : 1 ≤ n) (hξ : IsUnit ξ) (hε : ε ≤ 1 / 100) {J0 L0 X Y : ℤ}
    (hJ0 : 1 ≤ J0) (hJ0n : 2 * J0 ≤ n + 1) (hblack : ∀ x y, tri (theta n ξ) ε J0 L0 x y →
      |theta n ξ x y| ≤ ε) (h : tri (theta n ξ) ε J0 L0 X Y) : 2 * X ≤ n + 1 := by
  by_contra hc; push_neg at hc
  set jc : ℤ := (n + 1) / 2
  have hjc1 : J0 ≤ jc := by omega
  obtain ⟨a, b, rfl, rfl, hab⟩ := h
  have hin : tri (theta n ξ) ε J0 L0 jc (L0 - b) := by
    refine ⟨(jc - J0).toNat, b, by omega, rfl, le_trans ?_ hab⟩
    gcongr
    · norm_num
    · omega
  have hb := hblack _ _ hin
  have hl := theta_lower n hn ξ hξ (L0 - b) (by omega : 1 ≤ jc) (by omega)
  have he : (n + 1 - 2 * jc).toNat ≤ 1 := by omega
  have h3 : (3 : ℝ) ^ (n + 1 - 2 * jc).toNat ≤ 3 := by
    calc (3 : ℝ) ^ (n + 1 - 2 * jc).toNat ≤ 3 ^ 1 := pow_le_pow_right₀ (by norm_num) he
      _ = 3 := by norm_num
  have : (3 : ℝ) ^ (n + 1 - 2 * jc).toNat * |theta n ξ jc (L0 - b)| ≤ 3 * ε :=
    mul_le_mul h3 hb (abs_nonneg _) (by norm_num)
  linarith

/-- **Every bad point of the walk lies in a block with collar `R`.** -/
theorem theta_blk (hn : 1 ≤ n) (hξ : IsUnit ξ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 100) (R : ℕ)
    (hR : 18 ^ R * ε ≤ 1 / 100) {x y : ℤ} (hb : ThBad n ξ ε x y) :
    ∃ j0 l0 : ℤ, ∃ u : ℝ, 0 ≤ j0 ∧ Blk (ThBad n ξ ε) R j0 l0 u ∧ Tri j0 l0 u x y := by
  obtain ⟨hx0, hxn, hbx⟩ := hb
  obtain ⟨J0, L0, hJ0, htri, hblack, hcol⟩ :=
    theta_black_triangle n hn ξ hξ hε R hR (by omega : (1 : ℤ) ≤ x + 1) hxn hbx
  have hJ0n : 2 * J0 ≤ n + 1 := by obtain ⟨a, b, h1, -, -⟩ := htri; omega
  have hpos : 0 < |theta n ξ J0 L0| := by
    have := theta_lower n hn ξ hξ L0 hJ0 hJ0n
    by_contra h; push_neg at h
    have h0 : |theta n ξ J0 L0| = 0 := le_antisymm h (abs_nonneg _)
    rw [h0, mul_zero] at this; linarith
  refine ⟨J0 - 1, L0 - 3, |theta n ξ J0 L0| / ε, by omega, ⟨div_pos hpos hε0, ?_, ?_⟩,
    (tri_shift hε0).mp htri⟩
  · intro x' y' h'
    have h'' : tri (theta n ξ) ε J0 L0 (x' + 1) (y' + 3) := (tri_shift hε0).mpr h'
    have hs := strip_of_tri n ξ ε hn hξ hε hJ0 hJ0n hblack h''
    have hx1 : J0 ≤ x' + 1 := by obtain ⟨a, b, h1, -, -⟩ := h''; omega
    exact ⟨by omega, hs, hblack _ _ h''⟩
  · intro x' y' x0 y0 h0 hx hy hb'
    obtain ⟨hx0', -, hbx'⟩ := hb'
    have := hcol (x' + 1) (y' + 3) (x0 + 1) (y0 + 3) (by omega) ((tri_shift hε0).mpr h0)
      (by rw [show x' + 1 - (x0 + 1) = x' - x0 by ring]; exact hx)
      (by rw [show y' + 3 - (y0 + 3) = y' - y0 by ring]; exact hy) hbx'
    exact (tri_shift hε0).mp this

end CollatzConjecture.TaoGeom
