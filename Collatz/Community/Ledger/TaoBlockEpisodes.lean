import Mathlib
import Collatz.Community.Ledger.TaoTriangleGeom

/-! # Blocks as episodes (Tao, Lemma 7.4 feeding Lemma 7.9)

Given a set `Bad` in which every bad point of the columns `≤ X₁` lies in a block with collar
`R ≥ 1` (`TaoGeom.Blk`; for the Collatz phase this is `theta_blk`), the predicates
* `good a c := ¬ Bad a c`,
* `BB a c a' c'` : `(a,c)` and `(a',c')` lie in a common block,
* `BL a c` : the top row of the block of `(a,c)`,
satisfy the hypotheses of the episode bound (`episodes_good`, `Qrec_episode_bound`):
`bb_in`, `bb_cons`, `bb_top`, `bb_exit` (the white collar: a step out of a block that does not
overshoot its top row by more than `R` lands on a good point). Moreover a bad point outside the
blocks of size `u ≤ 2^{-S}` has depth `BL a c - c < S` (`bb_depth`). -/

namespace CollatzConjecture.TaoGeom
open Classical

variable (Bad : ℤ → ℤ → Prop) (R : ℕ)

/-- Two points in a common block. -/
def BB (a c a' c' : ℤ) : Prop := ∃ j l : ℤ, ∃ u : ℝ, Blk Bad R j l u ∧ Tri j l u a c ∧ Tri j l u a' c'

/-- Top row of the block of a point. -/
noncomputable def BL (a c : ℤ) : ℤ :=
  if h : ∃ j l : ℤ, ∃ u : ℝ, Blk Bad R j l u ∧ Tri j l u a c then h.choose_spec.choose else 0

variable {Bad R}

lemma BL_eq (hR : 1 ≤ R) {j l a c : ℤ} {u : ℝ} (B : Blk Bad R j l u) (h : Tri j l u a c) :
    BL Bad R a c = l := by
  have hex : ∃ j l : ℤ, ∃ u : ℝ, Blk Bad R j l u ∧ Tri j l u a c := ⟨j, l, u, B, h⟩
  unfold BL; rw [dif_pos hex]
  obtain ⟨u', B', h'⟩ := hex.choose_spec.choose_spec
  exact (blk_corner B B' hR h h').2.symm

lemma BB_iff (hR : 1 ≤ R) {j l a c : ℤ} {u : ℝ} (B : Blk Bad R j l u) (h : Tri j l u a c)
    (a' c' : ℤ) : BB Bad R a c a' c' ↔ Tri j l u a' c' := by
  constructor
  · rintro ⟨j', l', u', B', h1, h2⟩
    exact blk_sub B B' hR h h1 _ _ h2
  · intro h'; exact ⟨j, l, u, B, h, h'⟩

variable {X1 : ℤ}
  (hall : ∀ a c, a ≤ X1 → Bad a c → ∃ j l : ℤ, ∃ u : ℝ, Blk Bad R j l u ∧ Tri j l u a c)
include hall

lemma bb_in : ∀ a c, a ≤ X1 → ¬ ¬ Bad a c → BB Bad R a c a c := by
  intro a c ha hb
  obtain ⟨j, l, u, B, h⟩ := hall a c ha (not_not.mp hb)
  exact ⟨j, l, u, B, h, h⟩

lemma bb_cons (hR : 1 ≤ R) : ∀ a c a' c', a ≤ X1 → ¬ ¬ Bad a c → BB Bad R a c a' c' →
    ¬ ¬ Bad a' c' ∧ BB Bad R a' c' = BB Bad R a c ∧ BL Bad R a' c' = BL Bad R a c := by
  rintro a c a' c' - - ⟨j, l, u, B, h, h'⟩
  refine ⟨not_not.mpr (B.sub _ _ h'), ?_, by rw [BL_eq hR B h, BL_eq hR B h']⟩
  funext a'' c''
  exact propext ((BB_iff hR B h' a'' c'').trans (BB_iff hR B h a'' c'').symm)

lemma bb_top (hR : 1 ≤ R) : ∀ a c a' c', a ≤ X1 → ¬ ¬ Bad a c → BB Bad R a c a' c' →
    c' ≤ BL Bad R a c := by
  rintro a c a' c' - - ⟨j, l, u, B, h, h'⟩
  rw [BL_eq hR B h]; exact (tri_iff.mp h').2.1

lemma bb_exit (hR : 1 ≤ R) : ∀ a c (b : ℕ), a < X1 → ¬ ¬ Bad a c →
    ¬ BB Bad R a c (a + 1) (c + b) → c + b ≤ BL Bad R a c + R → ¬ Bad (a + 1) (c + b) := by
  intro a c b ha hb hnot htop hbad
  obtain ⟨j, l, u, B, h⟩ := hall a c ha.le (not_not.mp hb)
  rw [BL_eq hR B h] at htop
  have hi := tri_iff.mp h
  have hy : Tri j l u a (min (c + b) l) :=
    tri_mono B.pos.le h hi.1 le_rfl (by omega) (min_le_right _ _)
  have hin := B.collar (a + 1) (c + b) a (min (c + b) l) hy
    (by rw [show a + 1 - a = 1 by ring]; simpa using hR)
    (by rw [abs_le]; constructor <;> omega) hbad
  exact hnot ⟨j, l, u, B, h, hin⟩

lemma bb_depth {S : ℕ} : ∀ a c, a ≤ X1 → Bad a c →
    ¬ (∃ j l : ℤ, ∃ u : ℝ, Blk Bad R j l u ∧ u ≤ (1 / 2) ^ S ∧ Tri j l u a c) →
    (hR : 1 ≤ R) → BL Bad R a c - c < S := by
  intro a c ha hb hsmall hR
  obtain ⟨j, l, u, B, h⟩ := hall a c ha hb
  rw [BL_eq hR B h]
  have hu : (1 / 2 : ℝ) ^ S < u := by
    by_contra hle; push_neg at hle; exact hsmall ⟨j, l, u, B, hle, h⟩
  obtain ⟨α, β, hx, hy, hle⟩ := h
  have h9 : (1 : ℝ) ≤ 9 ^ α := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ β * u ≤ 1 := by
    calc (2 : ℝ) ^ β * u ≤ 9 ^ α * 2 ^ β * u := by
          have h0 : 0 ≤ (2 : ℝ) ^ β * u := mul_nonneg (by positivity) B.pos.le
          have := mul_le_mul_of_nonneg_right h9 h0
          linarith [show (9:ℝ) ^ α * 2 ^ β * u = 9 ^ α * (2 ^ β * u) by ring]
      _ ≤ 1 := hle
  have hlt : β < S := by
    by_contra hge; push_neg at hge
    have : (2 : ℝ) ^ S * (1 / 2) ^ S < 2 ^ β * u := by
      calc (2 : ℝ) ^ S * (1 / 2) ^ S < 2 ^ S * u := by gcongr
        _ ≤ 2 ^ β * u := by have := B.pos.le; gcongr; norm_num
    rw [← mul_pow] at this; norm_num at this; linarith
  omega

end CollatzConjecture.TaoGeom
