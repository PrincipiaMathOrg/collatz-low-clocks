import Collatz.Community.Ledger.ThreeStretchDenominator

namespace CollatzConjecture.ThreeStretchPhysical
open TwoBlockWords Function

/-- One repetition of the valuations 1,2 multiplies the shifted height by 9/8. -/
theorem alternating_affine_shift {d y z : ℕ}
    (hw : AffineWord (blockPow [1,2] d) y z) :
    8^d * (z+5) = 9^d * (y+5) := by
  induction d generalizing y with
  | zero =>
    change AffineWord [] y z at hw
    cases hw
    simp
  | succ d ih =>
    change AffineWord (1 :: 2 :: blockPow [1,2] d) y z at hw
    cases hw with
    | @cons _ _ _ y₁ _ e₁ rest =>
      cases rest with
      | @cons _ _ _ y₂ _ e₂ tail =>
        have pair : 8*(y₂+5) = 9*(y+5) := by
          norm_num at e₁ e₂
          omega
        calc
          _ = 8 * (8^d * (z+5)) := by ring
          _ = 8 * (9^d * (y₂+5)) := by rw [ih tail]
          _ = 9^d * (8*(y₂+5)) := by ring
          _ = _ := by rw [pair]; ring

/-- An odd physical source whose first 2d valuations are d consecutive pairs
(1,2) is −5 modulo 2^(3d+1). The extra bit comes from the odd endpoint. -/
theorem alternating_odd_prefix_dvd {y d : ℕ} (hy : Odd y)
    (hprefix : oddWord y (2*d) = blockPow [1,2] d) :
    2^(3*d+1) ∣ y+5 := by
  let z := oddStep^[2*d] y
  have path : AffineWord (blockPow [1,2] d) y z := hprefix ▸ oddWord_affine y (2*d)
  have shift := alternating_affine_shift path
  have hz : Odd z := oddStep_iterate_odd y (2*d) hy
  obtain ⟨b,hb⟩ := hz
  have he : z+5 = 2*(b+3) := by omega
  have hp : (2:ℕ)^(3*d+1) = 8^d * 2 := by
    rw [pow_succ,pow_mul]; rfl
  have hdvd : 2^(3*d+1) ∣ 9^d*(y+5) := by
    refine ⟨b+3, ?_⟩
    rw [←shift, hp, he, Nat.mul_assoc]
  have hc : Nat.Coprime (2^(3*d+1)) (9^d) :=
    ((by decide : Nat.Coprime 2 9).pow_left _).pow_right _
  exact hc.dvd_of_dvd_mul_left hdvd

end CollatzConjecture.ThreeStretchPhysical

#print axioms CollatzConjecture.ThreeStretchPhysical.alternating_affine_shift
#print axioms CollatzConjecture.ThreeStretchPhysical.alternating_odd_prefix_dvd
