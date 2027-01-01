import Mathlib.Tactic

namespace CollatzConjecture.IChainLift

/-- The I-successor on integers, `a ↦ (2a - 1) / 3`, exact when
`a ≡ 2 [ZMOD 3]`.  Abstract/finite core of notes n-206240f618 and
n-5a347d2019; R1/V and reachability of the instances are caller
hypotheses, not asserted here. -/
def iSucc (a : ℤ) : ℤ := (2 * a - 1) / 3

theorem three_mul_iSucc {a : ℤ} (ha : a % 3 = 2) :
    3 * iSucc a = 2 * a - 1 := by
  unfold iSucc
  omega

/-- Lift formula: shifting `a` by `k` full classes modulo `3^m * 2^L`
(with `m ≥ 1`) shifts the I-successor by `k * 2^(L+1) * 3^(m-1)`.
The three lifts `k = 0, 1, 2` are the tripling of the successor class
count at each I step. -/
theorem iSucc_add_class {a : ℤ} {m L : ℕ} (hm : 1 ≤ m) (ha : a % 3 = 2)
    (k : ℤ) :
    iSucc (a + k * (3 ^ m * 2 ^ L)) = iSucc a + k * (2 ^ (L + 1) * 3 ^ (m - 1)) := by
  have h1 : (a + k * (3 ^ m * 2 ^ L)) % 3 = 2 := by
    have h3 : (3 : ℤ) ^ m % 3 = 0 := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [pow_succ]
      omega
    have hdvd : (3 : ℤ) ∣ k * (3 ^ m * 2 ^ L) := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [pow_succ]
      exact ⟨k * (3 ^ m' * 2 ^ L), by ring⟩
    have : (k * (3 ^ m * 2 ^ L)) % 3 = 0 := Int.emod_eq_zero_of_dvd hdvd
    omega
  have h2 := three_mul_iSucc h1
  have h3 := three_mul_iSucc ha
  have hpow : (3 : ℤ) ^ m = 3 * 3 ^ (m - 1) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ]
    simp [pow_succ]
    ring
  have key : 2 * (k * (3 ^ m * 2 ^ L)) = 3 * (k * (2 ^ (L + 1) * 3 ^ (m - 1))) := by
    rw [hpow, pow_succ]
    ring
  linarith [h2, h3, key]

/-- The three lifts give three distinct successor classes modulo
`3^m * 2^(L+1)`: their pairwise differences are nonzero multiples of
`2^(L+1) * 3^(m-1)` smaller than the modulus in absolute value for
`k ∈ {0, 1, 2}`.  Stated as: the successors for `k = 0, 1, 2` are
pairwise distinct integers. -/
theorem iSucc_lifts_distinct {a : ℤ} {m L : ℕ} (hm : 1 ≤ m) (ha : a % 3 = 2) :
    iSucc (a + 0 * (3 ^ m * 2 ^ L)) ≠ iSucc (a + 1 * (3 ^ m * 2 ^ L)) ∧
    iSucc (a + 0 * (3 ^ m * 2 ^ L)) ≠ iSucc (a + 2 * (3 ^ m * 2 ^ L)) ∧
    iSucc (a + 1 * (3 ^ m * 2 ^ L)) ≠ iSucc (a + 2 * (3 ^ m * 2 ^ L)) := by
  rw [iSucc_add_class hm ha, iSucc_add_class hm ha, iSucc_add_class hm ha]
  have hpos : (0 : ℤ) < 2 ^ (L + 1) * 3 ^ (m - 1) := by positivity
  constructor <;> [skip; constructor] <;> omega

/-- Intermediate classes stay `2 mod 3`: if `a ≡ -1 [ZMOD 3^m]` with
`m ≥ 2`, every lift successor is `2 mod 3`, so the I move applies to
all lifts at the next step. -/
theorem iSucc_mod_three_of_neg_one {a : ℤ} {m L : ℕ} (hm : 2 ≤ m)
    (ha : ∃ t : ℤ, a = -1 + 3 ^ m * t) (k : ℤ) :
    iSucc (a + k * (3 ^ m * 2 ^ L)) % 3 = 2 := by
  obtain ⟨t, rfl⟩ := ha
  have ha2 : (-1 + 3 ^ m * t) % 3 = 2 := by
    have : (3 : ℤ) ∣ 3 ^ m * t := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [pow_succ]
      exact ⟨3 ^ m' * t, by ring⟩
    omega
  rw [iSucc_add_class (by omega) ha2]
  have h1 : 3 * iSucc (-1 + 3 ^ m * t) = 2 * (-1 + 3 ^ m * t) - 1 :=
    three_mul_iSucc ha2
  have hdiv : (3 : ℤ) ∣ k * (2 ^ (L + 1) * 3 ^ (m - 1)) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    show (3 : ℤ) ∣ k * (2 ^ (L + 1) * 3 ^ (m' + 1))
    rw [pow_succ]
    exact ⟨k * (2 ^ (L + 1) * 3 ^ m'), by ring⟩
  have hdiv2 : (3 : ℤ) ∣ 3 ^ m * t := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ]
    exact ⟨3 ^ m' * t, by ring⟩
  have he1 : (k * (2 ^ (L + 1) * 3 ^ (m - 1))) % 3 = 0 :=
    Int.emod_eq_zero_of_dvd hdiv
  have hpow : (3 : ℤ) ^ m = 3 * 3 ^ (m - 1) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ]
    simp
    ring
  have hpowt : 3 ^ m * t = 3 * (3 ^ (m - 1) * t) := by
    rw [hpow]; ring
  have hformula : iSucc (-1 + 3 ^ m * t) = -1 + 2 * 3 ^ (m - 1) * t := by
    linarith [h1, hpowt]
  have hdiv3 : (3 : ℤ) ∣ 2 * 3 ^ (m - 1) * t := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    show (3 : ℤ) ∣ 2 * 3 ^ (m' + 1) * t
    rw [pow_succ]
    exact ⟨2 * 3 ^ m' * t, by ring⟩
  have he3 : (2 * 3 ^ (m - 1) * t) % 3 = 0 := Int.emod_eq_zero_of_dvd hdiv3
  rw [hformula]
  omega

/-- Arrival step (`m = 1`): among the three lift successors
`iSucc a + k * 2^(L+1)`, `k = 0, 1, 2`, one is `2 mod 3`.  This is the
class violating R1-I at the arrival node in the notes; R1 itself is a
caller hypothesis. -/
theorem exists_lift_mod_three_eq_two (x : ℤ) (L : ℕ) :
    ∃ k : ℤ, (k = 0 ∨ k = 1 ∨ k = 2) ∧ (x + k * 2 ^ (L + 1)) % 3 = 2 := by
  have hpow3 : ∀ n : ℕ, (2 : ℤ) ^ n % 3 = 1 ∨ (2 : ℤ) ^ n % 3 = 2 := by
    intro n
    induction n with
    | zero => left; norm_num
    | succ n ih =>
        rw [pow_succ]
        rcases ih with ih | ih <;> omega
  have h := hpow3 (L + 1)
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hx with hx | hx | hx <;> rcases h with h | h
  · exact ⟨2, Or.inr (Or.inr rfl), by omega⟩
  · exact ⟨1, Or.inr (Or.inl rfl), by omega⟩
  · exact ⟨1, Or.inr (Or.inl rfl), by omega⟩
  · exact ⟨2, Or.inr (Or.inr rfl), by omega⟩
  · exact ⟨0, Or.inl rfl, by omega⟩
  · exact ⟨0, Or.inl rfl, by omega⟩

/-- Instance `m = 3`: `134 ≡ -1 [ZMOD 27]`, and `134 % 3 = 2`. -/
theorem instance_m3 : (134 : ℤ) = -1 + 3 ^ 3 * 5 ∧ (134 : ℤ) % 3 = 2 := by
  norm_num

/-- Instance `m = 4`: `404 ≡ -1 [ZMOD 81]`, and `404 % 3 = 2`. -/
theorem instance_m4 : (404 : ℤ) = -1 + 3 ^ 4 * 5 ∧ (404 : ℤ) % 3 = 2 := by
  norm_num

end CollatzConjecture.IChainLift
