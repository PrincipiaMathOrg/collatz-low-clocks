import Collatz.Community.Ledger.ShortcutBasics

namespace CollatzConjecture.DirectPreimageShrinkSlope
open Function

/-- A direct inverse with sufficient expansion in its odd count is a
strict physical shrink, without any headroom condition. -/
theorem sufficient {H d C B : ℕ}
    (hit : shortcutStep^[H] C = B) (pos : 0 < B)
    (slope : 2^(H+d) < 3^shortcutOddCount H C) :
    2^d*C < B := by
  have h := shortcutSlope_mul_le_shortcutIterate H C
  rw [hit,shortcutSlope_eq_three_pow] at h
  have bound : 3^shortcutOddCount H C*(2^d*C) ≤ 2^(H+d)*B := by
    rw [pow_add]
    calc
      _ = 2^d*(3^shortcutOddCount H C*C) := by ring
      _ ≤ 2^d*(2^H*B) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  have strict := bound.trans_lt (Nat.mul_lt_mul_of_pos_right slope pos)
  by_contra! bad
  exact (not_lt_of_ge (Nat.mul_le_mul_left _ bad)) strict

/-- With headroom for the affine carries, strict shrink forces a strictly
expanding parity word, not just a positive additive correction. -/
theorem necessary {H d C B : ℕ}
    (hit : shortcutStep^[H] C = B) (depth : 0 < d)
    (headroom : 2^d*3^H ≤ B) (shrink : 2^d*C < B) :
    2^(H+d) < 3^shortcutOddCount H C := by
  let s := (3:ℕ)^shortcutOddCount H C
  let a := (2:ℕ)^H
  let D := (2:ℕ)^d
  let M := (3:ℕ)^H
  have s_pos : 0<s := by dsimp [s];positivity
  have a_pos : 0<a := by dsimp [a];positivity
  have D_pos : 0<D := by dsimp [D];positivity
  have carry := (shortcutIterate_add_one_bounds H C).2
  rw [hit,shortcutSlope_eq_three_pow] at carry
  change a*(B+1) ≤ s*C+M at carry
  change D*M ≤ B at headroom
  change D*C < B at shrink
  rw [pow_add]
  change a*D<s
  by_contra! bad
  have ne : s ≠ a*D := by
    have ho : Odd s := by dsimp [s];exact (by decide : Odd (3:ℕ)).pow
    have he : Even (a*D) := by
      obtain ⟨j,hj⟩ : ∃ j,d=j+1 := ⟨d-1,by omega⟩
      refine ⟨a*2^j,?_⟩
      dsimp [D]
      rw [hj,pow_succ]
      ring
    intro eq
    have nh : ¬Even s := Nat.not_even_iff.mpr (Nat.odd_iff.mp ho)
    exact nh (eq.symm ▸ he)
  have gap : s+1 ≤ a*D := by omega
  have lhs := Nat.mul_le_mul_right B gap
  have rhs := Nat.mul_lt_mul_of_pos_left shrink s_pos
  have cost := Nat.mul_le_mul_left D carry
  have nonneg : 0 ≤ a*D := Nat.zero_le _
  nlinarith only [lhs,rhs,cost,headroom,nonneg]

theorem shrink_iff {H d C B : ℕ}
    (hit : shortcutStep^[H] C=B) (hd : 0<d)
    (headroom : 2^d*3^H≤B) :
    2^d*C<B ↔ 2^(H+d)<3^shortcutOddCount H C := by
  have pos : 0<B := (show 0 < (2:ℕ)^d*3^H by positivity).trans_le headroom
  exact ⟨necessary hit hd headroom, sufficient hit pos⟩

#print axioms sufficient
#print axioms necessary
#print axioms shrink_iff
end CollatzConjecture.DirectPreimageShrinkSlope
