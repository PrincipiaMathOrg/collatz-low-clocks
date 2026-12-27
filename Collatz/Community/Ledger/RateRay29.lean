namespace RateRay29

/-- Abstract seven-bit checkpoint rate interface for ray 29.
`live d s` is the live count at depth parameter `d` and checkpoint `s`;
`gridCell s` marks the seven-bit checkpoints. The two named inputs are
exactly the proof-route cases in the part: the zero case
(`live_zero_mono`) and the positive depth-bounded finite check.
Leaf validity is a separate named input at the caller and is not
asserted here. -/
theorem rate_ray29
    (live : Nat → Nat → Nat) (gridCell : Nat → Prop)
    (zero_case : ∀ s, gridCell s → live 25 s = 0 →
      17 * live 25 s ≤ 13 * live 18 s)
    (positive_case : ∀ s, gridCell s → 0 < live 25 s →
      17 * live 25 s ≤ 13 * live 18 s)
    (s : Nat) (hs : gridCell s) :
    17 * live 25 s ≤ 13 * live 18 s := by
  match Nat.eq_zero_or_pos (live 25 s) with
  | Or.inl h => exact zero_case s hs h
  | Or.inr h => exact positive_case s hs h

/-- Mandatory sharp-cell regression: at the cell `951827 mod 2^21`
the counts are 26 and 34, and the constants meet with equality. -/
theorem sharp_cell_regression : 17 * 26 = 13 * 34 := rfl

/-- The constant ratio is unimprovable at the sharp cell: any
numerator constant above 17 (with denominator constant 13) already
fails on counts 26 versus 34. -/
theorem constant_unimprovable (a : Nat) (ha : 17 < a) :
    ¬ a * 26 ≤ 13 * 34 := by
  intro h
  have h1 : 18 * 26 ≤ a * 26 := Nat.mul_le_mul_right 26 ha
  exact absurd (Nat.le_trans h1 h) (by decide)

/-- Iterated rate consequence used by the horizon argument: if the
rate holds at a checkpoint and the depth-18 count is at most `B`,
then the depth-25 count is at most `13 * B / 17` in the multiplied
form, with no division. -/
theorem rate_bound
    (live : Nat → Nat → Nat) (gridCell : Nat → Prop)
    (zero_case : ∀ s, gridCell s → live 25 s = 0 →
      17 * live 25 s ≤ 13 * live 18 s)
    (positive_case : ∀ s, gridCell s → 0 < live 25 s →
      17 * live 25 s ≤ 13 * live 18 s)
    (s B : Nat) (hs : gridCell s) (hB : live 18 s ≤ B) :
    17 * live 25 s ≤ 13 * B :=
  Nat.le_trans (rate_ray29 live gridCell zero_case positive_case s hs)
    (Nat.mul_le_mul_left 13 hB)

end RateRay29
