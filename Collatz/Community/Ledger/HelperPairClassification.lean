import Mathlib

/-! Helper pair classification, l = 6 uniqueness (delegate
lean-7822c8b7db42, source thinking-h n-9bb5181f6b; restated after
lean-9ce32fa0509c was shown false as stated, correction note
n-0c42c11266 -- do NOT formalize that goal).

(i) Two-point contact equations (the nonconstant affine family
hypothesis made explicit: the equations hold at two distinct
points x1 != x2) force a = a' + 2, l = l', bQ = bP + 3 ^ a'.

(ii) At length 6, encode the odd-position set S by its bit mask
m in Fin 64 (bit i set iff position i is odd), with intercept
b_m = sum over set bits i of 3 ^ (|S| - 1 - rank_S i) * 2 ^ i
(rank_S i = number of set bits below i, so this is
sum_j 3 ^ (a - 1 - j) * 2 ^ (p_j) for the increasing enumeration
p_j of S).  The relations |P| = |Q| + 2 and b_Q = b_P + 3 ^ |Q|
force mask P = 13 (bits {0, 2, 3}), mask Q = 32 (bit {5}), hence
a = 3, a' = 1, b_P = 29, b_Q = 32.  Finite check by decide over
Fin 64 masks; the p_0 = 0 hypothesis is not even needed.

Consumer: helper word-pair exclusion at tariff contact depth
l = 6 for the S-cover Below purchase (n-9bb5181f6b,
n-e72ec97def).  S-cover itself is NOT asserted here. -/

namespace HelperPairClassification

/-- (i) Slope/constant classification from two contact points. -/
theorem slope_classification {a a' l l' : ℕ} {bP bQ x1 x2 Z1 Z2 : ℤ}
    (hx : x1 ≠ x2)
    (hP1 : (3 : ℤ) ^ a * x1 + bP = (2 : ℤ) ^ l * Z1)
    (hP2 : (3 : ℤ) ^ a * x2 + bP = (2 : ℤ) ^ l * Z2)
    (hQ1 : (3 : ℤ) ^ a' * (9 * x1 - 1) + bQ = (2 : ℤ) ^ l' * Z1)
    (hQ2 : (3 : ℤ) ^ a' * (9 * x2 - 1) + bQ = (2 : ℤ) ^ l' * Z2) :
    a = a' + 2 ∧ l = l' ∧ bQ = bP + (3 : ℤ) ^ a' := by
  have hdx : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have hP : (3 : ℤ) ^ a * (x1 - x2) = (2 : ℤ) ^ l * (Z1 - Z2) := by
    linear_combination hP1 - hP2
  have hQ : (9 : ℤ) * (3 : ℤ) ^ a' * (x1 - x2)
      = (2 : ℤ) ^ l' * (Z1 - Z2) := by
    linear_combination hQ1 - hQ2
  have hcross : (2 : ℤ) ^ l' * (3 : ℤ) ^ a * (x1 - x2)
      = (2 : ℤ) ^ l * ((9 : ℤ) * (3 : ℤ) ^ a') * (x1 - x2) := by
    calc (2 : ℤ) ^ l' * (3 : ℤ) ^ a * (x1 - x2)
        = (2 : ℤ) ^ l' * ((2 : ℤ) ^ l * (Z1 - Z2)) := by
          rw [mul_assoc, hP]
      _ = (2 : ℤ) ^ l * ((2 : ℤ) ^ l' * (Z1 - Z2)) := by ring
      _ = (2 : ℤ) ^ l * ((9 : ℤ) * (3 : ℤ) ^ a') * (x1 - x2) := by
          rw [← hQ]; ring
  have hcoeff : (2 : ℤ) ^ l' * (3 : ℤ) ^ a
      = (2 : ℤ) ^ l * ((9 : ℤ) * (3 : ℤ) ^ a') :=
    mul_right_cancel₀ hdx hcross
  have hnat : 2 ^ l' * 3 ^ a = 2 ^ l * 3 ^ (a' + 2) := by
    have hnatZ : ((2 ^ l' * 3 ^ a : ℕ) : ℤ)
        = ((2 ^ l * 3 ^ (a' + 2) : ℕ) : ℤ) := by
      calc ((2 ^ l' * 3 ^ a : ℕ) : ℤ) = (2 : ℤ) ^ l' * (3 : ℤ) ^ a := by
            push_cast; ring
        _ = (2 : ℤ) ^ l * ((9 : ℤ) * (3 : ℤ) ^ a') := hcoeff
        _ = ((2 ^ l * 3 ^ (a' + 2) : ℕ) : ℤ) := by
            push_cast; rw [pow_add]; ring
    exact_mod_cast hnatZ
  have hfact : (2 ^ l' * 3 ^ a).factorization
      = (2 ^ l * 3 ^ (a' + 2)).factorization := by rw [hnat]
  have h2 : l' = l := by
    have h := congrFun (congrArg DFunLike.coe hfact) 2
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_pow, Nat.factorization_pow,
      Nat.factorization_pow, Nat.factorization_pow,
      Nat.Prime.factorization (by norm_num : Nat.Prime 2),
      Nat.Prime.factorization (by norm_num : Nat.Prime 3)] at h
    simp [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply] at h
    exact h
  have h3 : a = a' + 2 := by
    have h := congrFun (congrArg DFunLike.coe hfact) 3
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_pow, Nat.factorization_pow,
      Nat.factorization_pow, Nat.factorization_pow,
      Nat.Prime.factorization (by norm_num : Nat.Prime 2),
      Nat.Prime.factorization (by norm_num : Nat.Prime 3)] at h
    simp [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply] at h
    exact h
  refine ⟨h3, h2.symm, ?_⟩
  have hZ : (2 : ℤ) ^ l * Z1 = (2 : ℤ) ^ l' * Z1 := by rw [h2]
  have h9 : (3 : ℤ) ^ a = 9 * (3 : ℤ) ^ a' := by
    rw [h3, pow_add]; norm_num; ring
  linear_combination -(hP1 - hQ1) + x1 * h9 - hZ

/-- Bit `i` of a length-6 word mask. -/
def bit6 (m : Fin 64) (i : Fin 6) : ℕ := (m.val / 2 ^ i.val) % 2

/-- Number of odd positions (popcount of the low 6 bits). -/
def card6 (m : Fin 64) : ℕ := ∑ i : Fin 6, bit6 m i

/-- Rank of position `i`: number of set bits below `i`. -/
def rank6 (m : Fin 64) (i : Fin 6) : ℕ :=
  ∑ j : Fin 6, if j < i then bit6 m j else 0

/-- Intercept of a length-6 word from its odd-position mask:
`sum_j 3 ^ (a - 1 - j) * 2 ^ (p_j)` in rank form. -/
def intercept6 (m : Fin 64) : ℕ :=
  ∑ i : Fin 6, bit6 m i * 3 ^ (card6 m - 1 - rank6 m i) * 2 ^ i.val

/-- (ii) Finite uniqueness at length 6: mask 13 = bits {0,2,3},
mask 32 = bit {5}. -/
theorem l6_unique (P Q : Fin 64)
    (hcard : card6 P = card6 Q + 2)
    (hb : intercept6 Q = intercept6 P + 3 ^ card6 Q) :
    P = 13 ∧ Q = 32 := by
  revert P Q
  decide

/-- Sanity values for the unique pair. -/
theorem l6_values :
    card6 13 = 3 ∧ card6 32 = 1 ∧ intercept6 13 = 29
      ∧ intercept6 32 = 32 := by decide

/-- Combined form: contact equations at two distinct points,
length l = 6, odd-position masks P Q with intercepts as above,
force a = 3, a' = 1, l' = 6, P = 13 (bits {0,2,3}),
Q = 32 (bit {5}). -/
theorem helper_pair_l6 {l l' : ℕ} {x1 x2 Z1 Z2 : ℤ}
    {P Q : Fin 64} (hx : x1 ≠ x2) (hl : l = 6)
    (hP1 : (3 : ℤ) ^ card6 P * x1 + intercept6 P = (2 : ℤ) ^ l * Z1)
    (hP2 : (3 : ℤ) ^ card6 P * x2 + intercept6 P = (2 : ℤ) ^ l * Z2)
    (hQ1 : (3 : ℤ) ^ card6 Q * (9 * x1 - 1) + intercept6 Q
      = (2 : ℤ) ^ l' * Z1)
    (hQ2 : (3 : ℤ) ^ card6 Q * (9 * x2 - 1) + intercept6 Q
      = (2 : ℤ) ^ l' * Z2) :
    card6 P = 3 ∧ card6 Q = 1 ∧ l' = 6 ∧ P = 13 ∧ Q = 32 := by
  obtain ⟨hcard, hll, hbZ⟩ := slope_classification hx hP1 hP2 hQ1 hQ2
  have hb : intercept6 Q = intercept6 P + 3 ^ card6 Q := by
    have h : ((intercept6 Q : ℕ) : ℤ)
        = ((intercept6 P + 3 ^ card6 Q : ℕ) : ℤ) := by
      push_cast
      exact hbZ
    exact_mod_cast h
  obtain ⟨hP, hQ⟩ := l6_unique P Q hcard hb
  refine ⟨by rw [hP]; decide, by rw [hQ]; decide, by omega, hP, hQ⟩

end HelperPairClassification

#print axioms HelperPairClassification.slope_classification
#print axioms HelperPairClassification.l6_unique
#print axioms HelperPairClassification.helper_pair_l6
