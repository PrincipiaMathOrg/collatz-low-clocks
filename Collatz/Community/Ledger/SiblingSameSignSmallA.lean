import Mathlib

/-!
# Sibling same-sign exception cases: small `a`

Abstract integer form of the sibling-clock same-sign exception lemma
(part `lean-732d6514930c`, consumer `lean-d8a3cec359cd`).

Near case `p = P ≥ 8`, `u = 2^(P-q) ≤ min (2^P) (2^t)`,
`a = h + 2 + d` so `d ≤ a - 2`, tuple bound
`B + 2^P ≤ 3^d * (2^(P-d) - 1)`, and same-sign product
`|w| * |2^t - 3^a| = B + u` (written signed below).
Exception cases only:

* positive `a = 3` (`t = 5`, `E = 5`; `t ≥ 6`, `E ≥ 37`) and
  `a = 5` (`t = 8`, `E = 13` bottleneck; `t ≥ 9`, `E ≥ 269`)
  give `w ≤ wplus = (19 * 2^(P-3) + 229) / 13`;
* negative `a = 2` (`-w ≤ 7`), `a = 3` (`t = 4`, `D = 11`;
  `t ≤ 3`, `D ≥ 19`) and `a = 4` (`t = 6`, `D = 17` bottleneck;
  `t ≤ 5`, `D ≥ 49`) give `-w ≤ wminus = (5 * 2^(P-2) + 55) / 17`.

No Step/S claim; the tuple-to-product derivation and the assembly
remain with the consumer.
-/

namespace SiblingSameSignSmallA

theorem pow_rel (P : ℕ) (hP : 8 ≤ P) :
    (2 : ℤ) ^ P = 8 * (2 : ℤ) ^ (P - 3) ∧
    (2 : ℤ) ^ (P - 1) = 4 * (2 : ℤ) ^ (P - 3) ∧
    (2 : ℤ) ^ (P - 2) = 2 * (2 : ℤ) ^ (P - 3) ∧
    32 ≤ (2 : ℤ) ^ (P - 3) := by
  obtain ⟨n, rfl⟩ : ∃ n, P = n + 8 := ⟨P - 8, by omega⟩
  rw [show n + 8 - 3 = n + 5 by omega, show n + 8 - 1 = n + 7 by omega,
    show n + 8 - 2 = n + 6 by omega]
  have h1 : (1 : ℤ) ≤ 2 ^ n := by
    exact_mod_cast Nat.one_le_two_pow (n := n)
  rw [pow_add, pow_add, pow_add, pow_add]
  refine ⟨by ring, by ring, by ring, ?_⟩
  nlinarith

theorem le_wplus (P : ℕ) (w : ℤ)
    (h : 13 * w ≤ 19 * (2 : ℤ) ^ (P - 3) + 229) :
    w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  by_contra hlt
  push Not at hlt
  have hfloor : 19 * 2 ^ (P - 3) + 229 <
      13 * ((19 * 2 ^ (P - 3) + 229) / 13 + 1) := by omega
  have hcast : (19 * (2 : ℤ) ^ (P - 3) + 229) <
      13 * ((((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) + 1) := by
    exact_mod_cast hfloor
  linarith

theorem le_wminus (P : ℕ) (v : ℤ)
    (h : 17 * v ≤ 5 * (2 : ℤ) ^ (P - 2) + 55) :
    v ≤ (((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) := by
  by_contra hlt
  push Not at hlt
  have hfloor : 5 * 2 ^ (P - 2) + 55 <
      17 * ((5 * 2 ^ (P - 2) + 55) / 17 + 1) := by omega
  have hcast : (5 * (2 : ℤ) ^ (P - 2) + 55) <
      17 * ((((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) + 1) := by
    exact_mod_cast hfloor
  linarith

theorem wminus_ge (P : ℕ) (hP : 8 ≤ P) :
    22 ≤ (5 * 2 ^ (P - 2) + 55) / 17 := by
  have hpow : 64 ≤ 2 ^ (P - 2) := by
    calc (64 : ℕ) = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ (P - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Tuple `B`-bound at `d ≤ 0`: `B ≤ -1`. -/
theorem b_le_zero (P d : ℕ) (B : ℤ) (hP : 8 ≤ P) (hd : d ≤ 0)
    (hB : B + 2 ^ P ≤ 3 ^ d * (2 ^ (P - d) - 1)) : B ≤ -1 := by
  interval_cases d
  simp at hB
  linarith

/-- Tuple `B`-bound at `d ≤ 1`: `B ≤ 2^(P-1) - 3`. -/
theorem b_le_one (P d : ℕ) (B : ℤ) (hP : 8 ≤ P) (hd : d ≤ 1)
    (hB : B + 2 ^ P ≤ 3 ^ d * (2 ^ (P - d) - 1)) :
    B ≤ 2 ^ (P - 1) - 3 := by
  obtain ⟨hP8, hP1, -, hX⟩ := pow_rel P hP
  interval_cases d
  · simp at hB
    linarith
  · rw [show P - 1 = P - 1 from rfl] at hB
    norm_num at hB
    linarith

/-- Tuple `B`-bound at `d ≤ 2`: `B ≤ 5 * 2^(P-2) - 9`. -/
theorem b_le_two (P d : ℕ) (B : ℤ) (hP : 8 ≤ P) (hd : d ≤ 2)
    (hB : B + 2 ^ P ≤ 3 ^ d * (2 ^ (P - d) - 1)) :
    B ≤ 5 * 2 ^ (P - 2) - 9 := by
  obtain ⟨hP8, hP1, hP2, hX⟩ := pow_rel P hP
  interval_cases d
  · simp at hB
    linarith
  · norm_num at hB
    linarith
  · norm_num at hB
    linarith

/-- Tuple `B`-bound at `d ≤ 3`: `B ≤ 19 * 2^(P-3) - 27`. -/
theorem b_le_three (P d : ℕ) (B : ℤ) (hP : 8 ≤ P) (hd : d ≤ 3)
    (hB : B + 2 ^ P ≤ 3 ^ d * (2 ^ (P - d) - 1)) :
    B ≤ 19 * 2 ^ (P - 3) - 27 := by
  obtain ⟨hP8, hP1, hP2, hX⟩ := pow_rel P hP
  interval_cases d
  · simp at hB
    linarith
  · norm_num at hB
    linarith
  · norm_num at hB
    linarith
  · norm_num at hB
    linarith

theorem pow_two_ge (t k : ℕ) (h : k ≤ t) :
    (2 : ℤ) ^ k ≤ 2 ^ t := by
  have hnat : 2 ^ k ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) h
  have hcast : ((2 ^ k : ℕ) : ℤ) ≤ ((2 ^ t : ℕ) : ℤ) := by
    exact_mod_cast hnat
  push_cast at hcast
  exact hcast

/-- Positive exception `a = 3`: `w ≤ wplus`. -/
theorem pos_a3 (P d t : ℕ) (B u w : ℤ) (hP : 8 ≤ P) (hd : d ≤ 1)
    (hB : B + 2 ^ P ≤ 3 ^ d * (2 ^ (P - d) - 1))
    (huP : u ≤ 2 ^ P) (hut : u ≤ 2 ^ t)
    (hprod : w * ((2 : ℤ) ^ t - 27) = B + u)
    (hE : 0 < (2 : ℤ) ^ t - 27) :
    w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  obtain ⟨hP8, hP1, -, hX⟩ := pow_rel P hP
  have hBle := b_le_one P d B hP hd hB
  apply le_wplus
  by_cases ht : t = 5
  · subst ht
    norm_num at hprod hut
    linarith
  · have ht6 : 6 ≤ t := by
      by_contra hle
      push Not at hle
      by_cases ht4 : t ≤ 4
      · have h16 : (2 : ℤ) ^ t ≤ 16 := by
          have hnat : 2 ^ t ≤ 2 ^ 4 :=
            Nat.pow_le_pow_right (by norm_num) ht4
          have hcast : ((2 ^ t : ℕ) : ℤ) ≤ ((2 ^ 4 : ℕ) : ℤ) := by
            exact_mod_cast hnat
          push_cast at hcast
          norm_num at hcast
          exact hcast
        linarith
      · exact ht (by omega)
    have hE37 : (37 : ℤ) ≤ 2 ^ t - 27 := by
      have h64 := pow_two_ge t 6 ht6
      norm_num at h64
      linarith
    by_cases hw : w ≤ 0
    · linarith
    · push Not at hw
      have h37 : w * 37 ≤ w * ((2 : ℤ) ^ t - 27) :=
        mul_le_mul_of_nonneg_left hE37 (le_of_lt hw)
      linarith

/-- Positive exception `a = 5`: `w ≤ wplus` (bottleneck `t = 8`). -/
theorem pos_a5 (P d t : ℕ) (B u w : ℤ) (hP : 8 ≤ P) (hd : d ≤ 3)
    (hB : B + 2 ^ P ≤ 3 ^ d * (2 ^ (P - d) - 1))
    (huP : u ≤ 2 ^ P) (hut : u ≤ 2 ^ t)
    (hprod : w * ((2 : ℤ) ^ t - 243) = B + u)
    (hE : 0 < (2 : ℤ) ^ t - 243) :
    w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  obtain ⟨hP8, -, -, hX⟩ := pow_rel P hP
  have hBle := b_le_three P d B hP hd hB
  apply le_wplus
  by_cases ht : t = 8
  · subst ht
    norm_num at hprod hut
    linarith
  · have ht9 : 9 ≤ t := by
      by_contra hle
      push Not at hle
      by_cases ht7 : t ≤ 7
      · have h128 : (2 : ℤ) ^ t ≤ 128 := by
          have hnat : 2 ^ t ≤ 2 ^ 7 :=
            Nat.pow_le_pow_right (by norm_num) ht7
          have hcast : ((2 ^ t : ℕ) : ℤ) ≤ ((2 ^ 7 : ℕ) : ℤ) := by
            exact_mod_cast hnat
          push_cast at hcast
          norm_num at hcast
          exact hcast
        linarith
      · exact ht (by omega)
    have hE269 : (269 : ℤ) ≤ 2 ^ t - 243 := by
      have h512 := pow_two_ge t 9 ht9
      norm_num at h512
      linarith
    by_cases hw : w ≤ 0
    · linarith
    · push Not at hw
      have h269 : w * 269 ≤ w * ((2 : ℤ) ^ t - 243) :=
        mul_le_mul_of_nonneg_left hE269 (le_of_lt hw)
      linarith

/-- Negative exception `a = 2`: `-w ≤ 7 ≤ wminus`. -/
theorem neg_a2 (P d t : ℕ) (B u w : ℤ) (hP : 8 ≤ P) (hd : d ≤ 0)
    (hB : B + 2 ^ P ≤ 3 ^ d * (2 ^ (P - d) - 1))
    (hut : u ≤ 2 ^ t)
    (hprod : (-w) * (9 - (2 : ℤ) ^ t) = B + u)
    (hD : 0 < 9 - (2 : ℤ) ^ t) :
    -w ≤ (((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) := by
  have hBle := b_le_zero P d B hP hd hB
  have h7 : -w ≤ 7 := by
    have ht3 : t ≤ 3 := by
      by_contra hle
      push Not at hle
      have h16 := pow_two_ge t 4 hle
      norm_num at h16
      linarith
    interval_cases t <;> norm_num at hprod hut <;> linarith
  have hwm := wminus_ge P hP
  have hcast : (22 : ℤ) ≤ (((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) := by
    exact_mod_cast hwm
  linarith

/-- Negative exception `a = 3`: `-w ≤ wminus`. -/
theorem neg_a3 (P d t : ℕ) (B u w : ℤ) (hP : 8 ≤ P) (hd : d ≤ 1)
    (hB : B + 2 ^ P ≤ 3 ^ d * (2 ^ (P - d) - 1))
    (hut : u ≤ 2 ^ t)
    (hprod : (-w) * (27 - (2 : ℤ) ^ t) = B + u)
    (hD : 0 < 27 - (2 : ℤ) ^ t) :
    -w ≤ (((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) := by
  obtain ⟨hP8, hP1, hP2, hX⟩ := pow_rel P hP
  have hBle := b_le_one P d B hP hd hB
  apply le_wminus
  by_cases ht : t = 4
  · subst ht
    norm_num at hprod hut
    linarith
  · have ht3 : t ≤ 3 := by
      by_contra hle
      push Not at hle
      have h32 := pow_two_ge t 5 (by omega)
      norm_num at h32
      linarith
    have hD19 : (19 : ℤ) ≤ 27 - 2 ^ t := by
      have h8 : (2 : ℤ) ^ t ≤ 8 := by
        have hnat : 2 ^ t ≤ 2 ^ 3 :=
          Nat.pow_le_pow_right (by norm_num) ht3
        have hcast : ((2 ^ t : ℕ) : ℤ) ≤ ((2 ^ 3 : ℕ) : ℤ) := by
          exact_mod_cast hnat
        push_cast at hcast
        norm_num at hcast
        exact hcast
      linarith
    have hu8 : u ≤ 8 := by
      have h8 : (2 : ℤ) ^ t ≤ 8 := by linarith
      linarith
    by_cases hv : -w ≤ 0
    · linarith
    · push Not at hv
      have h19 : (-w) * 19 ≤ (-w) * (27 - (2 : ℤ) ^ t) :=
        mul_le_mul_of_nonneg_left hD19 (le_of_lt hv)
      linarith

/-- Negative exception `a = 4`: `-w ≤ wminus` (bottleneck `t = 6`). -/
theorem neg_a4 (P d t : ℕ) (B u w : ℤ) (hP : 8 ≤ P) (hd : d ≤ 2)
    (hB : B + 2 ^ P ≤ 3 ^ d * (2 ^ (P - d) - 1))
    (hut : u ≤ 2 ^ t)
    (hprod : (-w) * (81 - (2 : ℤ) ^ t) = B + u)
    (hD : 0 < 81 - (2 : ℤ) ^ t) :
    -w ≤ (((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) := by
  obtain ⟨hP8, hP1, hP2, hX⟩ := pow_rel P hP
  have hBle := b_le_two P d B hP hd hB
  apply le_wminus
  by_cases ht : t = 6
  · subst ht
    norm_num at hprod hut
    linarith
  · have ht5 : t ≤ 5 := by
      by_contra hle
      push Not at hle
      have h128 := pow_two_ge t 7 (by omega)
      norm_num at h128
      linarith
    have hD49 : (49 : ℤ) ≤ 81 - 2 ^ t := by
      have h32 : (2 : ℤ) ^ t ≤ 32 := by
        have hnat : 2 ^ t ≤ 2 ^ 5 :=
          Nat.pow_le_pow_right (by norm_num) ht5
        have hcast : ((2 ^ t : ℕ) : ℤ) ≤ ((2 ^ 5 : ℕ) : ℤ) := by
          exact_mod_cast hnat
        push_cast at hcast
        norm_num at hcast
        exact hcast
      linarith
    have hu32 : u ≤ 32 := by
      have h32 : (2 : ℤ) ^ t ≤ 32 := by linarith
      linarith
    by_cases hv : -w ≤ 0
    · linarith
    · push Not at hv
      have h49 : (-w) * 49 ≤ (-w) * (81 - (2 : ℤ) ^ t) :=
        mul_le_mul_of_nonneg_left hD49 (le_of_lt hv)
      linarith

end SiblingSameSignSmallA

#print axioms SiblingSameSignSmallA.pos_a3
#print axioms SiblingSameSignSmallA.pos_a5
#print axioms SiblingSameSignSmallA.neg_a2
#print axioms SiblingSameSignSmallA.neg_a3
#print axioms SiblingSameSignSmallA.neg_a4
