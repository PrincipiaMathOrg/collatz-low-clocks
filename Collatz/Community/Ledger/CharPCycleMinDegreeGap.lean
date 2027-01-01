import Mathlib
import Collatz.Community.Ledger.CharPCycleMinDegree

/-!
# The characteristic-`p` cycle law: general gap `j` and arbitrary leading coefficient

Extends `CharPCycleMinDegree` (which treats monic `M` with `nextCoeff M ≠ 0`, i.e. `j = 1`).

Write `M = ℓ · t^d + R` with `ℓ = leadingCoeff M`, `R = eraseLead M ≠ 0`, and let
`j = d − deg R ≥ 1` be the gap between the top two exponents of `M`.
On a nonzero cycle of length `L` with `J` odd steps put `D = t^{rL} − M^J`.

* `no_cycle_of_leadingCoeff_pow_ne_one` (any field): if `ℓ^J ≠ 1` there is no nonzero cycle
  (the coefficient of `t^{rL}` in `D` is `1 − ℓ^J`, so `deg D = rL` and the core law would need
  a negative degree).
* `pow_char_pow_eq_one_iff`: in characteristic `p`, `y^{p^e} = 1 ↔ y = 1`; hence
  `leadingCoeff_pow_J_eq_one_iff`: `ℓ^J = 1 ↔ ℓ^s` = 1 when `J = p^e · s`.
* `natDegree_X_pow_sub_pow_gap` (any field): if `ℓ^s = 1`, `(s : K) ≠ 0`, then
  `E = t^{ds} − M^s ≠ 0` and `deg E + j = d s` (its top coefficient is `−s ℓ^{s−1} lc R`).
* `gap_D_natDegree` (char `p`): if `J = p^e s`, `p ∤ s`, `ℓ^s = 1`, then
  `D = E^{p^e} ≠ 0` and `deg D + j · p^e = r L`.
* **`charP_min_degree_law_gap`** (char `p`, any nonzero `M` that is not a monomial, any `ℓ`):
  every nonzero cycle with `J = p^e s`, `p ∤ s` has a step adding a nonzero constant that is
  followed by an element of degree `< j · p^e`.
* `charP_exists_small_element_gap`: the cycle has an element of degree `< j · p^e`.
-/

open Polynomial

namespace CharPCycleMinDegreeGap

open CharPCycleMinDegree CharPCycleMinDegree.Branches

noncomputable section

variable {K : Type*} [Field K]

/-- Second-order binomial expansion with a degree bound on the remainder. -/
lemma add_pow_second_order (A R : K[X]) {d : ℕ} (hA : A.natDegree ≤ d) (hR : R.natDegree ≤ d)
    (n : ℕ) : ∃ V : K[X], (A + R) ^ (n + 2) =
      A ^ (n + 2) + ((n + 2 : ℕ) : K[X]) * A ^ (n + 1) * R + R ^ 2 * V ∧
        V.natDegree ≤ d * n := by
  induction n with
  | zero => exact ⟨1, by push_cast; ring, by simp⟩
  | succ n ih =>
    obtain ⟨V, hV, hVd⟩ := ih
    refine ⟨((n + 2 : ℕ) : K[X]) * A ^ (n + 1) + (A + R) * V, ?_, ?_⟩
    · rw [pow_succ, hV]; push_cast; ring
    · have h1 : (((n + 2 : ℕ) : K[X]) * A ^ (n + 1)).natDegree ≤ d * (n + 1) := by
        calc (((n + 2 : ℕ) : K[X]) * A ^ (n + 1)).natDegree
            ≤ (((n + 2 : ℕ) : K[X])).natDegree + (A ^ (n + 1)).natDegree := natDegree_mul_le
          _ ≤ 0 + (n + 1) * A.natDegree := by
              rw [natDegree_natCast]; exact Nat.add_le_add_left natDegree_pow_le _
          _ ≤ d * (n + 1) := by rw [zero_add, mul_comm]; exact Nat.mul_le_mul_right _ hA
      have h2 : ((A + R) * V).natDegree ≤ d * (n + 1) := by
        calc ((A + R) * V).natDegree ≤ (A + R).natDegree + V.natDegree := natDegree_mul_le
          _ ≤ d + d * n := Nat.add_le_add (natDegree_add_le_of_degree_le hA hR) hVd
          _ = d * (n + 1) := by ring
      exact natDegree_add_le_of_degree_le h1 h2

/-- **Key computation.** If `M = C ℓ * X^d + R` with `R ≠ 0`, `deg R + j = d`, `j ≥ 1`,
`ℓ^s = 1` and `(s : K) ≠ 0`, then `E = X^{ds} − M^s` is nonzero with `deg E + j = d s`. -/
theorem natDegree_X_pow_sub_pow_gap {M R : K[X]} {ℓ : K} {d j s : ℕ}
    (hM : M = C ℓ * X ^ d + R) (hR0 : R ≠ 0) (hRd : R.natDegree + j = d) (hj : 1 ≤ j)
    (hs : (s : K) ≠ 0) (hℓ : ℓ ^ s = 1) :
    (X ^ (d * s) - M ^ s : K[X]) ≠ 0 ∧ (X ^ (d * s) - M ^ s : K[X]).natDegree + j = d * s := by
  have hs0 : s ≠ 0 := by rintro rfl; exact hs (by simp)
  obtain ⟨n, rfl⟩ | ⟨n, rfl⟩ : s = 1 ∨ ∃ n, s = n + 2 := by
    rcases s with _ | _ | n
    · exact absurd rfl hs0
    · exact Or.inl rfl
    · exact Or.inr ⟨n, rfl⟩
  · -- `s = 1`: `ℓ = 1` and `E = −R`.
    rw [pow_one] at hℓ
    have hE : (X ^ (d * 1) - M ^ 1 : K[X]) = -R := by
      rw [hM, hℓ, C_1]; ring
    rw [hE, neg_ne_zero, natDegree_neg]
    exact ⟨hR0, by omega⟩
  · have hℓ0 : ℓ ≠ 0 := by
      rintro rfl; rw [zero_pow (by omega)] at hℓ; exact zero_ne_one hℓ
    have hAd : (C ℓ * X ^ d : K[X]).natDegree ≤ d := by
      rw [natDegree_C_mul_X_pow _ _ hℓ0]
    obtain ⟨V, hV, hVd⟩ := add_pow_second_order (C ℓ * X ^ d) R hAd (by omega) n
    have hA1 : (C ℓ * X ^ d : K[X]) ^ (n + 2) = X ^ (d * (n + 2)) := by
      rw [mul_pow, ← C_pow, hℓ, C_1, one_mul, ← pow_mul]
    have hA2 : (C ℓ * X ^ d : K[X]) ^ (n + 1) = C (ℓ ^ (n + 1)) * X ^ (d * (n + 1)) := by
      rw [mul_pow, ← C_pow, ← pow_mul]
    set a : K := ((n + 2 : ℕ) : K) * ℓ ^ (n + 1) with ha
    have ha0 : a ≠ 0 := mul_ne_zero hs (pow_ne_zero _ hℓ0)
    have hE : (X ^ (d * (n + 2)) - M ^ (n + 2) : K[X]) =
        -(C a * X ^ (d * (n + 1)) * R + R ^ 2 * V) := by
      rw [hM, hV, hA1, hA2, ha, C_mul, map_natCast]; ring
    have hT1 : (C a * X ^ (d * (n + 1)) * R).natDegree = d * (n + 1) + R.natDegree := by
      rw [natDegree_mul (by simpa using ha0) hR0, natDegree_C_mul_X_pow _ _ ha0]
    have hT1ne : C a * X ^ (d * (n + 1)) * R ≠ 0 :=
      mul_ne_zero (by simpa using ha0) hR0
    have hT2 : (R ^ 2 * V).natDegree < (C a * X ^ (d * (n + 1)) * R).natDegree := by
      rw [hT1]
      calc (R ^ 2 * V).natDegree ≤ (R ^ 2).natDegree + V.natDegree := natDegree_mul_le
        _ ≤ 2 * R.natDegree + d * n := Nat.add_le_add natDegree_pow_le hVd
        _ < d * (n + 1) + R.natDegree := by rw [mul_add, mul_one]; omega
    have hsum := natDegree_add_eq_left_of_natDegree_lt hT2
    have hsumne : C a * X ^ (d * (n + 1)) * R + R ^ 2 * V ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hsum
      rw [← hsum] at hT2; exact Nat.not_lt_zero _ hT2
    rw [hE, neg_ne_zero, natDegree_neg, hsum, hT1]
    refine ⟨hsumne, ?_⟩
    rw [show d * (n + 2) = d * (n + 1) + d by ring]
    omega

/-- In characteristic `p`, `y^{p^e} = 1 ↔ y = 1` (Frobenius is injective). -/
theorem pow_char_pow_eq_one_iff {p : ℕ} [Fact p.Prime] [CharP K p] (y : K) (e : ℕ) :
    y ^ p ^ e = 1 ↔ y = 1 := by
  constructor
  · intro h
    have : (y - 1) ^ p ^ e = 0 := by rw [sub_pow_char_pow, h, one_pow, sub_self]
    exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp this)
  · rintro rfl; exact one_pow _

/-- `ℓ^{p^e s} = 1 ↔ ℓ^s = 1` in characteristic `p`. -/
theorem leadingCoeff_pow_J_eq_one_iff {p : ℕ} [Fact p.Prime] [CharP K p] (ℓ : K) (e s : ℕ) :
    ℓ ^ (p ^ e * s) = 1 ↔ ℓ ^ s = 1 := by
  rw [mul_comm, pow_mul]; exact pow_char_pow_eq_one_iff _ e

variable (B : Branches K)

/-- **Non-monic obstruction (any field).** If `lc(M)^J ≠ 1`, then there is no nonzero cycle:
`D = X^{rL} − M^J` has coefficient `1 − lc(M)^J ≠ 0` at `X^{rL}`, so `deg D ≥ rL`, contradicting
the core law. -/
theorem no_cycle_of_leadingCoeff_pow_ne_one {x : K[X]} {L : ℕ} (hL : 1 ≤ L) (hx : x ≠ 0)
    (hper : B.T^[L] x = x) (hℓ : B.M.leadingCoeff ^ B.oddCount x L ≠ 1) : False := by
  have hbal := B.balance hL hx hper
  have hdegMJ : (B.M ^ B.oddCount x L).natDegree = B.r * L := by
    rw [natDegree_pow, hbal, mul_comm]
  have hcoeff : (X ^ (B.r * L) - B.M ^ B.oddCount x L : K[X]).coeff (B.r * L) ≠ 0 := by
    rw [coeff_sub, coeff_X_pow_self, ← hdegMJ, coeff_natDegree, leadingCoeff_pow]
    exact fun h => hℓ (sub_eq_zero.mp h).symm
  have hDne : (X ^ (B.r * L) - B.M ^ B.oddCount x L : K[X]) ≠ 0 := fun h => by
    rw [h, coeff_zero] at hcoeff; exact hcoeff rfl
  have hDdeg := le_natDegree_of_ne_zero hcoeff
  obtain ⟨n, -, -, hdeg⟩ := B.min_degree_core hL hx hper hDne
  omega

/-- `R = eraseLead M ≠ 0` forces the gap `j = deg M − deg R` to be `≥ 1`. -/
lemma one_le_gap {M : K[X]} (hR0 : M.eraseLead ≠ 0) {j : ℕ}
    (hj : M.eraseLead.natDegree + j = M.natDegree) : 1 ≤ j := by
  rcases M.eraseLead_natDegree_lt_or_eraseLead_eq_zero with h | h
  · omega
  · exact absurd h hR0

/-- **Degree of `D` for general gap `j`.** In characteristic `p`, with `R = eraseLead M ≠ 0`,
`deg R + j = deg M`, `J = p^e s`, `p ∤ s` and `lc(M)^s = 1`:
`D = X^{rL} − M^J ≠ 0` and `deg D + j · p^e = r L`. -/
theorem gap_D_natDegree {p : ℕ} [Fact p.Prime] [CharP K p] {j : ℕ}
    (hR0 : B.M.eraseLead ≠ 0) (hj : B.M.eraseLead.natDegree + j = B.M.natDegree)
    {x : K[X]} {L e s : ℕ} (hL : 1 ≤ L) (hx : x ≠ 0) (hper : B.T^[L] x = x)
    (hJ : B.oddCount x L = p ^ e * s) (hs : ¬ p ∣ s) (hℓ : B.M.leadingCoeff ^ s = 1) :
    (X ^ (B.r * L) - B.M ^ B.oddCount x L : K[X]) ≠ 0 ∧
      (X ^ (B.r * L) - B.M ^ B.oddCount x L : K[X]).natDegree + j * p ^ e = B.r * L := by
  have hsK : (s : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]; exact hs
  have hMeq : B.M = C B.M.leadingCoeff * X ^ B.M.natDegree + B.M.eraseLead := by
    rw [add_comm, eraseLead_add_C_mul_X_pow]
  obtain ⟨hEne, hEdeg⟩ :=
    natDegree_X_pow_sub_pow_gap hMeq hR0 hj (one_le_gap hR0 hj) hsK hℓ
  have hbal := B.balance hL hx hper
  rw [hJ] at hbal
  have hbal' : B.r * L = B.M.natDegree * s * p ^ e := by rw [hbal]; ring
  have hDeq : (X ^ (B.r * L) - B.M ^ B.oddCount x L : K[X]) =
      (X ^ (B.M.natDegree * s) - B.M ^ s) ^ p ^ e := by
    rw [sub_pow_char_pow, hJ, hbal', ← pow_mul, ← pow_mul, mul_comm (p ^ e) s]
  refine ⟨by rw [hDeq]; exact pow_ne_zero _ hEne, ?_⟩
  rw [hDeq, natDegree_pow, hbal']
  generalize (X ^ (B.M.natDegree * s) - B.M ^ s : K[X]).natDegree = m at hEdeg ⊢
  rw [← hEdeg]
  ring

/-- **The characteristic-`p` cycle law, general gap and leading coefficient.** `char K = p`,
`M` not a monomial (`R = eraseLead M ≠ 0`), `j = deg M − deg R`. If `x ≠ 0` lies on a cycle of
length `L ≥ 1` with `J = p^e s` odd steps, `p ∤ s`, then some step with a nonzero added constant
is followed by an element of degree `< j · p^e`. (If `lc(M)^s ≠ 1` there is no such cycle.) -/
theorem charP_min_degree_law_gap {p : ℕ} [Fact p.Prime] [CharP K p] {j : ℕ}
    (hR0 : B.M.eraseLead ≠ 0) (hj : B.M.eraseLead.natDegree + j = B.M.natDegree)
    {x : K[X]} {L e s : ℕ} (hL : 1 ≤ L) (hx : x ≠ 0) (hper : B.T^[L] x = x)
    (hJ : B.oddCount x L = p ^ e * s) (hs : ¬ p ∣ s) :
    ∃ n < L, B.c (B.T^[n] x) ≠ 0 ∧ (B.T^[n + 1] x).natDegree < j * p ^ e := by
  by_cases hℓ : B.M.leadingCoeff ^ s = 1
  · obtain ⟨hDne, hDdeg⟩ := gap_D_natDegree B hR0 hj hL hx hper hJ hs hℓ
    obtain ⟨n, hn, hc, hdeg⟩ := B.min_degree_core hL hx hper hDne
    refine ⟨n, hn, hc, ?_⟩
    generalize (X ^ (B.r * L) - B.M ^ B.oddCount x L : K[X]).natDegree = D at hDdeg hdeg
    generalize j * p ^ e = Q at hDdeg ⊢
    omega
  · exfalso
    refine no_cycle_of_leadingCoeff_pow_ne_one B hL hx hper ?_
    rw [hJ, Ne, leadingCoeff_pow_J_eq_one_iff]; exact hℓ

/-- The cycle has an element of degree `< j · p^e`. -/
theorem charP_exists_small_element_gap {p : ℕ} [Fact p.Prime] [CharP K p] {j : ℕ}
    (hR0 : B.M.eraseLead ≠ 0) (hj : B.M.eraseLead.natDegree + j = B.M.natDegree)
    {x : K[X]} {L e s : ℕ} (hL : 1 ≤ L) (hx : x ≠ 0) (hper : B.T^[L] x = x)
    (hJ : B.oddCount x L = p ^ e * s) (hs : ¬ p ∣ s) :
    ∃ n < L, (B.T^[n] x).natDegree < j * p ^ e := by
  obtain ⟨n, hn, -, hdeg⟩ := charP_min_degree_law_gap B hR0 hj hL hx hper hJ hs
  by_cases h : n + 1 = L
  · exact ⟨0, by omega, by rw [Function.iterate_zero_apply]; rw [h, hper] at hdeg; exact hdeg⟩
  · exact ⟨n + 1, by omega, hdeg⟩

/-- Non-monic cycles need `lc(M)^s = 1` (characteristic `p`, `J = p^e s`). -/
theorem leadingCoeff_pow_eq_one_of_cycle {p : ℕ} [Fact p.Prime] [CharP K p]
    {x : K[X]} {L e s : ℕ} (hL : 1 ≤ L) (hx : x ≠ 0) (hper : B.T^[L] x = x)
    (hJ : B.oddCount x L = p ^ e * s) : B.M.leadingCoeff ^ s = 1 := by
  by_contra hℓ
  refine no_cycle_of_leadingCoeff_pow_ne_one B hL hx hper ?_
  rw [hJ, Ne, leadingCoeff_pow_J_eq_one_iff]; exact hℓ

end

end CharPCycleMinDegreeGap
