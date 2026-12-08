import Collatz.Ledger.TriplingClockTwoEvenPhase

namespace CollatzConjecture

open Function

private theorem clockTwoThreeLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n x y : ℕ} (h : shortcutStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clockTwoThreeAffine (n a u x v stride k : ℕ)
    (hstride : 2 ^ n * u = stride) (ha : shortcutStep^[n] a = x)
    (hs : shortcutSlope n a * u = v) :
    shortcutStep^[n] (a + stride * k) = x + v * k := by
  rw [← hstride, mul_assoc, shortcutIterate_add_pow, ha, ← mul_assoc, hs]

/-- The clock-two phase-three short exit has an additive gap of two after
eight ordinary shortcuts on both arms on this cofactor phase. -/
theorem triplingClockTwoThree_iff_addTwo {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (k : ℕ) :
    (P (31 + 256 * k) ↔ P (278 + 2304 * k)) ↔ (P (89 + 729 * k) ↔ P (91 + 729 * k)) := by
  have hl := clockTwoThreeAffine 8 31 1 91 729 256 k (by decide) (by decide) (by decide)
  have hr := clockTwoThreeAffine 8 278 9 89 729 2304 k (by decide) (by decide) (by decide)
  exact (iff_congr (clockTwoThreeLabel hp hl) (clockTwoThreeLabel hp hr)).trans iff_comm

/-- The additive gap-two arm at residue five gives two starts with a common
odd-run length. Their size ratio is nine and their offset is eight. -/
theorem triplingAddTwo_iff_nineAddEight {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (k : ℕ) :
    (P (5 + 8 * k) ↔ P (7 + 8 * k)) ↔ (P (2 + 3 * k) ↔ P (9 * (2 + 3 * k) + 8)) := by
  have hl := clockTwoThreeAffine 3 5 1 2 3 8 k (by decide) (by decide) (by decide)
  have hr := clockTwoThreeAffine 3 7 1 26 27 8 k (by decide) (by decide) (by decide)
  rw [show 26 + 27 * k = 9 * (2 + 3 * k) + 8 by ring] at hr
  exact iff_congr (clockTwoThreeLabel hp hl) (clockTwoThreeLabel hp hr)

/-- Run the shared odd prefix and two ordinary shortcuts to expose the
usual multiplicative gap-two comparison. -/
theorem triplingNineAddEight_iff_gapTwo {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {w h u : ℕ}
    (hshape : w + 1 = 2 ^ h * u) (hu : Odd u) :
    let z := shortcutStep ((3 ^ h * u - 1) / 2)
    (P w ↔ P (9 * w + 8)) ↔ (P z ↔ P (9 * z + 2)) := by
  let x := (3 ^ h * u - 1) / 2
  have h3 : Odd ((3 : ℕ) ^ h) := (by decide : Odd (3 : ℕ)).pow
  have hprod : Odd (3 ^ h * u) := h3.mul hu
  have hx : 2 * x + 1 = 3 ^ h * u := by
    have hm := Nat.odd_iff.mp hprod
    dsimp only [x]
    omega
  have hL : shortcutStep^[h] w = 3 ^ h * u - 1 := by
    rw [show w = 2 ^ h * u - 1 by omega]
    exact adaptive_odd_shift h u hu.pos
  have hR : shortcutStep^[h] (9 * w + 8) = 3 ^ h * (9 * u) - 1 := by
    rw [show 9 * w + 8 = 9 * (2 ^ h * u) - 1 by omega,
      show 9 * (2 ^ h * u) = 2 ^ h * (9 * u) by ring]
    exact adaptive_odd_shift h (9 * u) (Nat.mul_pos (by decide) hu.pos)
  have hL' : 3 ^ h * u - 1 = 2 ^ 1 * x := by norm_num; omega
  have hR' : 3 ^ h * (9 * u) - 1 = 2 ^ 1 * (9 * x + 4) := by
    rw [show 3 ^ h * (9 * u) = 9 * (3 ^ h * u) by ring]
    norm_num
    omega
  rw [hL'] at hL
  rw [hR'] at hR
  have left := (clockTwoThreeLabel hp hL).trans
    ((clockTwoThreeLabel hp (shortcutFork_halvings 1 x)).trans (hp x))
  have right := (clockTwoThreeLabel hp hR).trans
    ((clockTwoThreeLabel hp (shortcutFork_halvings 1 (9 * x + 4))).trans (hp (9 * x + 4)))
  rw [shortcutStep_nine_add_four] at right
  exact iff_congr left right

/-- The odd subprogression of the phase-six intermediate comparison has
the same short-gap reduction at every subsequent odd-run length. -/
theorem triplingClockTwoThree_iff_borrowedGap {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (k : ℕ) {h u : ℕ}
    (hshape : 16436 + 19683 * k + 1 = 2 ^ h * u) (hu : Odd u) :
    let c := 15391 + 18432 * k
    let z := shortcutStep ((3 ^ h * u - 1) / 2)
    (P c ↔ P (9 * c - 1)) ↔ (P z ↔ P (9 * z + 2)) := by
  have hleft := triplingClockTwoThree_iff_addTwo hp (60 + 72 * k)
  have hmid := triplingAddTwo_iff_nineAddEight hp (5478 + 6561 * k)
  have hmid' :
      (P (89 + 729 * (60 + 72 * k)) ↔ P (91 + 729 * (60 + 72 * k))) ↔
        (P (16436 + 19683 * k) ↔ P (9 * (16436 + 19683 * k) + 8)) := by
    rw [show 89 + 729 * (60 + 72 * k) = 5 + 8 * (5478 + 6561 * k) by ring,
      show 91 + 729 * (60 + 72 * k) = 7 + 8 * (5478 + 6561 * k) by ring,
      show 16436 + 19683 * k = 2 + 3 * (5478 + 6561 * k) by ring]
    exact hmid
  have hright := triplingNineAddEight_iff_gapTwo hp hshape hu
  have result := hleft.trans (hmid'.trans hright)
  dsimp only at result ⊢
  rw [show 31 + 256 * (60 + 72 * k) = 15391 + 18432 * k by ring,
    show 278 + 2304 * (60 + 72 * k) = 9 * (15391 + 18432 * k) - 1 by omega] at result
  exact result

#print axioms triplingClockTwoThree_iff_addTwo
#print axioms triplingAddTwo_iff_nineAddEight
#print axioms triplingNineAddEight_iff_gapTwo
#print axioms triplingClockTwoThree_iff_borrowedGap

end CollatzConjecture
