import Collatz.Community.Ledger.ThreeRowDenseMergers

namespace CollatzConjecture.Row314DenseUpperTransfer

open Function
open private ordered_merger unit_iterate from Collatz.Community.Ledger.ThreeRowDenseMergers

private theorem upper_unit {b : ℕ} (h : 0 < b) : ¬3 ∣ (9*b-1) := by omega

private theorem upper_affine (b A d n : ℕ) (hb : 0 < b) :
    shortcutStep^[d] (9*(b+2^d*A*n)-1) =
      3^(shortcutOddCount d (9*b-1)) * (9*A) * n + shortcutStep^[d] (9*b-1) := by
  have eq : 9*(b+2^d*A*n)-1 = (9*b-1) + 2^d*(9*A*n) := by
    rw [show 9*(b+2^d*A*n) = 9*b+2^d*(9*A*n) by ring]
    omega
  rw [eq, shortcutIterate_add_pow, shortcutSlope_eq_three_pow]
  ring

/-- Inside a given buyer progression, an arbitrary fixed lower-arm clock admits
a deeper dyadic progression on which the upper arms meet with that same clock gap. -/
theorem dense_upper (m d A b : ℕ) (odd : Odd A) (unit : ¬3 ∣ b) :
    ∃ e r j : ℕ, ∀ v : ℕ,
      let B := b + 2^d*A*(r+2^e*v)
      shortcutStep^[m+j] (9*B-1) = shortcutStep^[j] (9*shortcutStep^[m] B-1) := by
  let C := shortcutStep^[m] b
  let i := shortcutOddCount (m+d) (9*b-1)
  let l := shortcutOddCount d (9*C-1)
  let o := shortcutOddCount m b
  let X := shortcutStep^[m+d] (9*b-1)
  let Y := shortcutStep^[d] (9*C-1)
  have bp : 0 < b := by by_contra! h; exact unit (by simp [show b=0 by omega])
  have cu : ¬3 ∣ C := unit_iterate unit m
  have cp : 0 < C := by by_contra! h; exact cu (by simp [show C=0 by omega])
  have xu : ¬3 ∣ X := unit_iterate (upper_unit bp) (m+d)
  have yu : ¬3 ∣ Y := unit_iterate (upper_unit cp) d
  have slopeOdd : Odd (9*A) := (by decide : Odd (9:ℕ)).mul odd
  have hits : ∃ e r t : ℕ, ∀ v,
      let z := 2^e*v+r
      shortcutStep^[t] (3^i*(9*A)*z+X) = shortcutStep^[t] (3^(l+o)*(9*A)*z+Y) := by
    by_cases le : i ≤ l+o
    · exact ordered_merger (9*A) X Y i (l+o) slopeOdd le yu
    · obtain ⟨e,r,t,h⟩ := ordered_merger (9*A) Y X (l+o) i slopeOdd (by omega) xu
      exact ⟨e,r,t,fun v => (h v).symm⟩
  obtain ⟨e,r,t,h⟩ := hits
  refine ⟨m+e,2^m*r,t+d,fun v => ?_⟩
  let z := 2^e*v+r
  let B := b+2^(m+d)*A*z
  have input : b+2^d*A*(2^m*r+2^(m+e)*v) = B := by dsimp [B,z]; simp only [pow_add]; ring
  have lower : shortcutStep^[m] B = C+2^d*(3^o*A)*z := by
    have eq : B = b+2^m*(2^d*A*z) := by dsimp [B]; rw [pow_add]; ring
    rw [eq,shortcutIterate_add_pow,shortcutSlope_eq_three_pow]
    dsimp [C,o]; ring
  have left : shortcutStep^[m+d] (9*B-1) = 3^i*(9*A)*z+X :=
    upper_affine b A (m+d) z bp
  have right : shortcutStep^[d] (9*shortcutStep^[m] B-1) = 3^(l+o)*(9*A)*z+Y := by
    rw [lower,upper_affine C (3^o*A) d z cp,pow_add]
    dsimp [l,Y]; ring
  dsimp only
  rw [input,show m+(t+d) = t+(m+d) by omega,
      iterate_add_apply shortcutStep t (m+d),iterate_add_apply shortcutStep t d,left,right]
  exact h v

#print axioms dense_upper
end CollatzConjecture.Row314DenseUpperTransfer
