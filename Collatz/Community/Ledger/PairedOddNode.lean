import Collatz.Community.Ledger.PairedHalvingOne

/-!
# Odd t = 25 mod 256: the opposite pair t, 9t+2 is merged or paid

Write `t = 25+256j` and `1+9j = 2^k w` with `w` odd, and put `Y = 3^k·9w` (odd).

* After 8 steps the arms are `27(1+9j)-1` and `9(1+9j)-1` (`eight`). After `k` more steps the
  odd runs give `3Y-1` and `Y-1` (`run`).
* If `Y = 3 mod 4` both arms reach `3a+2` two steps later, `Y = 4a+3`: `Merged t`.
* If `Y = 1 mod 4` the arm `t` reaches `9a+2` and the arm `9t+2` reaches `a`, `Y = 4a+1`, at
  the same time `k+10`. So `a` is a receiver in the swapped orientation and `Paid t`. Here
  `a > 2` because `t > 25`.

The clock `k+10` grows with `k = v2(1+9j)`, so this is a uniform family around the 2-adic
point `t = -31/9`, not a fixed-clock class.

**Prior results.** From the second step on this is the node 87/97 dichotomy of
`Node8797Dichotomy` (@mali, n-d1cff09db8, Lemma A), applied at `y = T t = 38+384j`, where
`T(9t+2) = 9y-1`. Its merge half is Theorem 6 of Novgorodtsev, *Affine slopes and two clocks*
(doi 10.5281/zenodo.25342344). The steps are re-proved here on `ShortcutBasics` because the
closure of that module does not build in the local check.

**Predicates.** `Paid` and `Merged` are those of `PairedHalvingOne`. `Paid t` supplies the two
`Ahead` hypotheses of `PowerPairedClock.Least.either`, and `Merged t` contradicts `Live`
through `Meet.same`.
-/

namespace CollatzConjecture.PairedOddNode

open Function CollatzConjecture.PairedHalvingOne

/-- The forced prefix of 8 steps on both arms. -/
theorem eight (j : ℕ) :
    shortcutStep^[8] (25+256*j) = 27*(1+9*j) - 1 ∧
      shortcutStep^[8] (9*(25+256*j)+2) = 9*(1+9*j) - 1 := by
  constructor
  · show shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep
      (shortcutStep (shortcutStep (25+256*j)))))))) = _
    rw [show 25+256*j = 2*(12+128*j)+1 by ring, shortcutStep_two_mul_add_one,
      show 3*(12+128*j)+2 = 2*(19+192*j) by ring, shortcutStep_two_mul,
      show 19+192*j = 2*(9+96*j)+1 by ring, shortcutStep_two_mul_add_one,
      show 3*(9+96*j)+2 = 2*(14+144*j)+1 by ring, shortcutStep_two_mul_add_one,
      show 3*(14+144*j)+2 = 2*(2*(11+108*j)) by ring, shortcutStep_two_mul,
      shortcutStep_two_mul,
      show 11+108*j = 2*(5+54*j)+1 by ring, shortcutStep_two_mul_add_one,
      show 3*(5+54*j)+2 = 2*(8+81*j)+1 by ring, shortcutStep_two_mul_add_one]
    omega
  · show shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep
      (shortcutStep (shortcutStep (9*(25+256*j)+2)))))))) = _
    rw [show 9*(25+256*j)+2 = 2*(113+1152*j)+1 by ring, shortcutStep_two_mul_add_one,
      show 3*(113+1152*j)+2 = 2*(170+1728*j)+1 by ring, shortcutStep_two_mul_add_one,
      show 3*(170+1728*j)+2 = 2*(2*(2*(2*(2*(2*(8+81*j)))))) by ring,
      shortcutStep_two_mul, shortcutStep_two_mul, shortcutStep_two_mul,
      shortcutStep_two_mul, shortcutStep_two_mul, shortcutStep_two_mul]
    omega

/-- The two odd runs: at time `k+8` the arms are `3Y-1` and `Y-1`, `Y = 3^k·9w`. -/
theorem run (j k w : ℕ) (h : 1+9*j = 2^k*w) :
    shortcutStep^[k+8] (25+256*j) = 3*(3^k*(9*w)) - 1 ∧
      shortcutStep^[k+8] (9*(25+256*j)+2) = 3^k*(9*w) - 1 := by
  obtain ⟨e1, e2⟩ := eight j
  constructor
  · rw [iterate_add_apply, e1, h, show 27*(2^k*w) = 2^k*(27*w) by ring,
      shortcutIterate_two_pow_mul_sub_one]
    congr 1
    ring
  · rw [iterate_add_apply, e2, h, show 9*(2^k*w) = 2^k*(9*w) by ring,
      shortcutIterate_two_pow_mul_sub_one]

/-- **The class t = 25 mod 256.** Every such `t > 25` is merged or paid. -/
theorem node (t : ℕ) (ht : t % 256 = 25) (big : 25 < t) : Merged t ∨ Paid t := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 25+256*j := ⟨t/256, by omega⟩
  obtain ⟨k, w, hodd, hkw⟩ := Nat.exists_eq_two_pow_mul_odd (n := 1+9*j) (by omega)
  obtain ⟨r1, r2⟩ := run j k w hkw
  have Yodd : (3^k*(9*w)) % 2 = 1 :=
    Nat.odd_iff.mp ((Odd.pow (by decide : Odd 3)).mul ((by decide : Odd 9).mul hodd))
  have w0 : 0 < w := hodd.pos
  rcases (show (3^k*(9*w)) % 4 = 3 ∨ (3^k*(9*w)) % 4 = 1 by omega) with m4 | m4
  · -- merge: Y = 4a+3, both arms reach 3a+2
    obtain ⟨a, ha⟩ : ∃ a, 3^k*(9*w) = 4*a+3 := ⟨(3^k*(9*w))/4, by omega⟩
    left
    refine ⟨2+(k+8), 2+(k+8), ?_⟩
    rw [iterate_add_apply shortcutStep 2 (k+8), iterate_add_apply shortcutStep 2 (k+8), r1, r2, ha,
      show 3*(4*a+3)-1 = 2*(2*(3*a+2)) by omega, show 4*a+3-1 = 2*(2*a+1) by omega]
    show shortcutStep (shortcutStep _) = shortcutStep (shortcutStep _)
    rw [shortcutStep_two_mul, shortcutStep_two_mul, shortcutStep_two_mul,
      shortcutStep_two_mul_add_one]
  · -- split: Y = 4a+1, the arm t reaches 9a+2 and the arm 9t+2 reaches a
    obtain ⟨a, ha⟩ : ∃ a, 3^k*(9*w) = 4*a+1 := ⟨(3^k*(9*w))/4, by omega⟩
    have xt : shortcutStep^[2+(k+8)] (25+256*j) = 9*a+2 := by
      rw [iterate_add_apply shortcutStep 2 (k+8), r1, ha, show 3*(4*a+1)-1 = 2*(2*(3*a)+1) by omega]
      show shortcutStep (shortcutStep _) = _
      rw [shortcutStep_two_mul, shortcutStep_two_mul_add_one]
      ring
    have xn : shortcutStep^[2+(k+8)] (9*(25+256*j)+2) = a := by
      rw [iterate_add_apply shortcutStep 2 (k+8), r2, ha, show 4*a+1-1 = 2*(2*a) by omega]
      show shortcutStep (shortcutStep _) = _
      rw [shortcutStep_two_mul, shortcutStep_two_mul]
    have a2 : 2 < a := by
      by_contra! hle
      have small : 3^k*w ≤ 1 := by
        have : 3^k*(9*w) = 9*(3^k*w) := by ring
        omega
      have one : 3^k*w = 1 := le_antisymm small (Nat.one_le_iff_ne_zero.mpr (by positivity))
      have w1 : w = 1 := Nat.eq_one_of_mul_eq_one_left one
      have p1 : 3^k = 1 := Nat.eq_one_of_mul_eq_one_right one
      have k0 : k = 0 := by
        rcases (Nat.pow_eq_one.mp p1) with h3 | h0
        · omega
        · exact h0
      subst k0 w1
      omega
    right
    refine ⟨a, by omega, .inr ⟨⟨2+(k+8), 0, by omega, ?_, ?_⟩, ⟨2+(k+8), 0, by omega, ?_, ?_⟩⟩⟩
    · rw [xt]; rfl
    · rw [xt]; omega
    · rw [xn]; rfl
    · rw [xn]; exact a2

end CollatzConjecture.PairedOddNode

#print axioms CollatzConjecture.PairedOddNode.eight
#print axioms CollatzConjecture.PairedOddNode.run
#print axioms CollatzConjecture.PairedOddNode.node
