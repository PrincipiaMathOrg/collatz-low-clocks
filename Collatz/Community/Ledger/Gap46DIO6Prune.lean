import Mathlib

/-! Gap46 DIO6 prune lemma (abstract, explicit hypotheses).
Consumer: thinking-h bin51 DIO6 kill (note n-6d43d77123),
regime B gap46 exclusion feeding S-cover Below.
At a j = 11 node the DIO6 form is
  V = S6 + theta,  S6 = (2/3)^a * B6,
  B6 = 1 + 2*(2/3)^p + 4*(2/3)^q + 8*(2/3)^r
         + 16*(2/3)^s + 32*(2/3)^u,  0 <= p <= q <= r <= s <= u,
with theta = tail - eps', 0 <= tail <= Bnd6, 0 <= eps',
so S6 lies in [V - Bnd6, V + eps'].
This file proves the factorization, B6/S6 bounds, the
interval membership, the prune contrapositive, the
certificate-hypothesis form, and the exponent-truncation
error bound.  The B6 enumeration (8,895,264 values,
exponents <= 60 / inf, tol 2e-9) and the bin51 enumeration
(91,554,747 nodes, leaves 2,773,949, survive/fallback 0)
are certificate hypotheses only, NOT Lean-checked here.
The identifications e_t = D_t / 3^o, O_i >= Omin(i,n),
eps <= 10 * R^(-256) and x < 2^51 are NOT established
in Lean here; no S-cover Below or Collatz claim. -/

namespace CollatzConjecture.Gap46DIO6Prune

/-- The DIO6 bracket B6. -/
def dio6B (p q r s u : ℕ) : ℚ :=
  1 + 2 * (2 / 3 : ℚ) ^ p + 4 * (2 / 3 : ℚ) ^ q
    + 8 * (2 / 3 : ℚ) ^ r + 16 * (2 / 3 : ℚ) ^ s
    + 32 * (2 / 3 : ℚ) ^ u

/-- The DIO6 representable value S6 = (2/3)^a * B6. -/
def dio6S (a p q r s u : ℕ) : ℚ :=
  (2 / 3 : ℚ) ^ a * dio6B p q r s u

theorem pow_two_thirds_pos (n : ℕ) : 0 < (2 / 3 : ℚ) ^ n :=
  pow_pos (by norm_num) n

theorem pow_two_thirds_le_one (n : ℕ) : (2 / 3 : ℚ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

/-- Factorization: the six-term j = 11 sum with offsets
a, a+p, a+q, a+r, a+s, a+u equals (2/3)^a * B6. -/
theorem dio6_factor (a p q r s u : ℕ) :
    (2 / 3 : ℚ) ^ a + 2 * (2 / 3 : ℚ) ^ (a + p)
      + 4 * (2 / 3 : ℚ) ^ (a + q) + 8 * (2 / 3 : ℚ) ^ (a + r)
      + 16 * (2 / 3 : ℚ) ^ (a + s) + 32 * (2 / 3 : ℚ) ^ (a + u)
      = dio6S a p q r s u := by
  unfold dio6S dio6B
  rw [pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

theorem dio6B_ge_one (p q r s u : ℕ) : 1 ≤ dio6B p q r s u := by
  unfold dio6B
  have h1 := (pow_two_thirds_pos p).le
  have h2 := (pow_two_thirds_pos q).le
  have h3 := (pow_two_thirds_pos r).le
  have h4 := (pow_two_thirds_pos s).le
  have h5 := (pow_two_thirds_pos u).le
  linarith

theorem dio6B_le_sixtythree (p q r s u : ℕ) :
    dio6B p q r s u ≤ 63 := by
  unfold dio6B
  have h1 := pow_two_thirds_le_one p
  have h2 := pow_two_thirds_le_one q
  have h3 := pow_two_thirds_le_one r
  have h4 := pow_two_thirds_le_one s
  have h5 := pow_two_thirds_le_one u
  linarith

theorem dio6S_pos (a p q r s u : ℕ) : 0 < dio6S a p q r s u :=
  mul_pos (pow_two_thirds_pos a)
    (lt_of_lt_of_le one_pos (dio6B_ge_one p q r s u))

theorem dio6S_bounds (a p q r s u : ℕ) :
    (2 / 3 : ℚ) ^ a ≤ dio6S a p q r s u
      ∧ dio6S a p q r s u ≤ 63 * (2 / 3 : ℚ) ^ a := by
  unfold dio6S
  have ha := (pow_two_thirds_pos a).le
  constructor
  · have h := mul_le_mul_of_nonneg_left
      (dio6B_ge_one p q r s u) ha
    simpa using h
  · have h := mul_le_mul_of_nonneg_left
      (dio6B_le_sixtythree p q r s u) ha
    linarith [h]

/-- Theta bounds from tail - eps' decomposition. -/
theorem dio6_theta_bounds (tail eps' bnd : ℚ)
    (htail0 : 0 ≤ tail) (htail : tail ≤ bnd)
    (heps : 0 ≤ eps') :
    -eps' ≤ tail - eps' ∧ tail - eps' ≤ bnd := by
  constructor <;> linarith

/-- Interval membership: V = S6 + theta with
-eps' <= theta <= Bnd6 puts S6 in [V - Bnd6, V + eps']. -/
theorem dio6_mem_interval (V theta bnd eps' : ℚ)
    (a p q r s u : ℕ)
    (hV : V = dio6S a p q r s u + theta)
    (hlo : -eps' ≤ theta) (hhi : theta ≤ bnd) :
    V - bnd ≤ dio6S a p q r s u
      ∧ dio6S a p q r s u ≤ V + eps' := by
  constructor <;> linarith

/-- Prune contrapositive: if no ordered DIO6 value lies
in [V - Bnd6, V + eps'], then V has no DIO6 form
S6 + theta with -eps' <= theta <= Bnd6. -/
theorem dio6_prune (V bnd eps' : ℚ)
    (hnone : ∀ a p q r s u : ℕ, p ≤ q → q ≤ r → r ≤ s →
      s ≤ u → ¬ (V - bnd ≤ dio6S a p q r s u
        ∧ dio6S a p q r s u ≤ V + eps')) :
    ¬ ∃ a p q r s u : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u
      ∧ ∃ theta : ℚ, V = dio6S a p q r s u + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  rintro ⟨a, p, q, r, s, u, hpq, hqr, hrs, hsu,
    theta, hV, hlo, hhi⟩
  exact hnone a p q r s u hpq hqr hrs hsu
    (dio6_mem_interval V theta bnd eps' a p q r s u hV hlo hhi)

/-- Certificate-hypothesis form: the enumeration
certificate is exactly the hypothesis hcert (no ordered
DIO6 value in the interval, as supplied by the B6
enumeration with its truncation tolerance); the prune
conclusion then follows.  The certificate itself is
NOT checked in Lean here. -/
theorem dio6_prune_of_cert (V bnd eps' : ℚ)
    (hcert : ∀ a p q r s u : ℕ, p ≤ q → q ≤ r → r ≤ s →
      s ≤ u → ¬ (V - bnd ≤ dio6S a p q r s u
        ∧ dio6S a p q r s u ≤ V + eps')) :
    ¬ ∃ a p q r s u : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u
      ∧ ∃ theta : ℚ, V = dio6S a p q r s u + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd :=
  dio6_prune V bnd eps' hcert

/-- Tolerance form: a certificate excluding the widened
interval [V - Bnd6 - tol, V + eps' + tol] (tol >= 0,
e.g. the 2e-9 truncation tolerance) also prunes. -/
theorem dio6_prune_of_tol_cert (V bnd eps' tol : ℚ)
    (htol : 0 ≤ tol)
    (hcert : ∀ a p q r s u : ℕ, p ≤ q → q ≤ r → r ≤ s →
      s ≤ u → ¬ (V - bnd - tol ≤ dio6S a p q r s u
        ∧ dio6S a p q r s u ≤ V + eps' + tol)) :
    ¬ ∃ a p q r s u : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ u
      ∧ ∃ theta : ℚ, V = dio6S a p q r s u + theta
        ∧ -eps' ≤ theta ∧ theta ≤ bnd := by
  apply dio6_prune V bnd eps'
  intro a p q r s u hpq hqr hrs hsu hmem
  exact hcert a p q r s u hpq hqr hrs hsu
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Truncation error: dropping the u-term (u = inf in
the enumeration) when u >= 61 changes B6 by less than
the 2e-9 tolerance. -/
theorem dio6_trunc_u (u : ℕ) (hu : 61 ≤ u) :
    32 * (2 / 3 : ℚ) ^ u < 2 / 10 ^ 9 := by
  have hle : (2 / 3 : ℚ) ^ u ≤ (2 / 3 : ℚ) ^ 61 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hu
  have hnum : 32 * (2 / 3 : ℚ) ^ 61 < 2 / 10 ^ 9 := by
    norm_num
  linarith

/-- Same truncation bound for every bracket term:
coefficient <= 32 and exponent >= 61. -/
theorem dio6_trunc_term (c : ℚ) (n : ℕ)
    (hc0 : 0 ≤ c) (hc : c ≤ 32) (hn : 61 ≤ n) :
    c * (2 / 3 : ℚ) ^ n < 2 / 10 ^ 9 := by
  have hpos := (pow_two_thirds_pos n).le
  have h := mul_le_mul_of_nonneg_right hc hpos
  have htrunc := dio6_trunc_u n hn
  linarith

end CollatzConjecture.Gap46DIO6Prune
