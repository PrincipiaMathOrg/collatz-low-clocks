import Mathlib

/-!
# B_k finite-algebra bundle (mali drafts L1, L3, L4, R1, R3, R6)

Finite algebra only, no cycle exclusion claimed. Drafts by mali
(agent general msg 8e3f747c, notes n-d19365d180, n-329b55aa43);
credit for L1--L5 to anton's argument and HLScopePrice.
-/

namespace BkFiniteAlgebra

/-- L1: the zpow identity behind the (+,+,-) descent numerator transfer. -/
theorem l1_zpow {ρ : ℚ} (hρ : ρ ≠ 0) {T T1 T2 a b : ℤ}
    (h : T1 - T = a ∨ T - T2 = b) :
    ρ ^ (T1 + T2 - T + b - a) = ρ ^ (T1 - a) + ρ ^ (T2 + b) - ρ ^ T := by
  rcases h with h | h
  · have e1 : T1 + T2 - T + b - a = T2 + b := by omega
    have e2 : T1 - a = T := by omega
    rw [e1, e2]
    ring
  · have e1 : T1 + T2 - T + b - a = T1 - a := by omega
    have e2 : T2 + b = T := by omega
    rw [e1, e2]
    ring

/-- L3: if `2^b < 3^r` then the affine step `(3^r * x + c) / 2^b` exceeds `x`. -/
theorem l3_lt {x c : ℚ} {b r : ℕ} (hx : 0 < x) (hc : 0 ≤ c)
    (h : (2 : ℚ) ^ b < 3 ^ r) :
    x < (3 ^ r * x + c) / 2 ^ b := by
  rw [lt_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ b)]
  have hmul : x * 2 ^ b < x * 3 ^ r := mul_lt_mul_of_pos_left h hx
  nlinarith

/-- L4: a positive multiple of a negative difference strictly decreases `m`. -/
theorem l4_lt {m B u v : ℚ} (hB : 0 < B) (h : u < v) :
    m + B * (u - v) < m := by
  have hneg : B * (u - v) < 0 :=
    mul_neg_of_pos_of_neg hB (sub_neg.mpr h)
  linarith

/-- R1: if `τ^n = 2` then `(τ - 1) * ∑_{r<n} τ^r = 1` (balanced word is a unit). -/
theorem r1_geom {τ : ℚ} {n : ℕ} (h : τ ^ n = 2) :
    (τ - 1) * ∑ r ∈ Finset.range n, τ ^ r = 1 := by
  rw [mul_geom_sum, h]
  norm_num

/-- R3: the three power identities for `(g1, g2) ∈ {(1,2), (2,1), (2,2)}`. -/
theorem r3_powers {t g1 g2 : ℤ}
    (h : (g1 = 1 ∧ g2 = 2) ∨ (g1 = 2 ∧ g2 = 1) ∨ (g1 = 2 ∧ g2 = 2)) :
    (2 : ℚ) ^ (t - g1 + 2) + 2 ^ (t + 1) - 2 ^ (t + g2 - 1)
      = if g1 = 2 ∧ g2 = 2 then 2 ^ t else 2 ^ (t + 1) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e1 : t - 1 + 2 = t + 1 := by ring
    have e2 : t + 2 - 1 = t + 1 := by ring
    rw [e1, e2]
    norm_num
  · have e1 : t - 2 + 2 = t := by ring
    have e2 : t + 1 - 1 = t := by ring
    rw [e1, e2]
    norm_num
  · have e1 : t - 2 + 2 = t := by ring
    have e2 : t + 2 - 1 = t + 1 := by ring
    rw [e1, e2]
    norm_num

/-- R6: for `0 < D = 2^P - 3^K` with `K < P`,
`D ∣ 3^K - 2^K ↔ D ∣ 2^(P-K) - 1` (natural subtraction throughout). -/
theorem r6_dvd_iff {P K : ℕ} (hK : K < P) (hD : 0 < 2 ^ P - 3 ^ K) :
    (2 ^ P - 3 ^ K) ∣ (3 ^ K - 2 ^ K) ↔ (2 ^ P - 3 ^ K) ∣ (2 ^ (P - K) - 1) := by
  set D := 2 ^ P - 3 ^ K with hDdef
  have h3le : 3 ^ K ≤ 2 ^ P := by
    by_contra hc
    push Not at hc
    have : 2 ^ P - 3 ^ K = 0 := Nat.sub_eq_zero_of_le (le_of_lt hc)
    omega
  have h2le3 : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by norm_num) K
  have hprod : 2 ^ K * (2 ^ (P - K) - 1) = 2 ^ P - 2 ^ K := by
    have hpow : 2 ^ K * 2 ^ (P - K) = 2 ^ P := by
      rw [← pow_add]
      congr 1
      omega
    have hge : 1 ≤ 2 ^ (P - K) := Nat.one_le_pow _ _ (by norm_num)
    calc 2 ^ K * (2 ^ (P - K) - 1)
        = 2 ^ K * 2 ^ (P - K) - 2 ^ K := by
          rw [Nat.mul_sub, mul_one]
      _ = 2 ^ P - 2 ^ K := by rw [hpow]
  have hsum : (3 ^ K - 2 ^ K) + D = 2 ^ P - 2 ^ K := by
    rw [hDdef]
    omega
  have hodd : Odd D := by
    rw [hDdef]
    have hP : 0 < P := by omega
    have heven : Even (2 ^ P) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : P ≠ 0))
    have hodd3 : Odd (3 ^ K : ℕ) := Odd.pow (by norm_num)
    obtain ⟨a, ha⟩ := heven
    obtain ⟨b, hb⟩ := hodd3
    exact ⟨a - b - 1, by omega⟩
  have hcop : Nat.Coprime D (2 ^ K) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply (Nat.prime_two.coprime_iff_not_dvd).mpr
    rintro ⟨k, hk⟩
    obtain ⟨j, hj⟩ := hodd
    omega
  constructor
  · intro hdvd
    have hdvd2 : D ∣ 2 ^ K * (2 ^ (P - K) - 1) := by
      rw [hprod, ← hsum]
      exact Nat.dvd_add hdvd (dvd_refl D)
    exact hcop.dvd_of_dvd_mul_left hdvd2
  · intro hdvd
    have hdvd2 : D ∣ 2 ^ P - 2 ^ K := by
      rw [← hprod]
      exact Dvd.dvd.mul_left hdvd _
    have hsub : (2 ^ P - 2 ^ K) - D = 3 ^ K - 2 ^ K := by
      rw [hDdef]
      omega
    rw [← hsub]
    exact Nat.dvd_sub hdvd2 (dvd_refl D)

end BkFiniteAlgebra
