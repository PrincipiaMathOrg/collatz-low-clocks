import Mathlib
import Collatz.Community.Ledger.PadeAdjacentSwitch
import Collatz.Community.Ledger.PadeCofactorForms
import Collatz.Community.Ledger.PadePrimeCancellation

/-!
# The exact Padé inequality for a window congruence `9^ℓ μ ≡ N (mod 8^k)`

Theorem 1 of the pade-98 note (§2), at `x = -8`, with Padé degrees `u`
(numerator) and `n` (denominator) and `d₀ = ℓ - u`:

  `P_n = numerator ℓ u n (-8)`,  `Q_n = denominator ℓ u n (-8)`

(the ledger's `PadeAdjacentSwitch` binomial pair). If `μ ≠ 0`,
`9^ℓ μ ≡ N (mod 8^k)` and `k ≥ u + n + 2`, then for one `n' ∈ {n, n+1}`

  `|μ|·|P_{n'}| + |N|·|Q_{n'}| ≥ Ω_{n'} · 8^{u+n'+1}`,

where `Ω_{n'}` is the product of the odd primes `r` with the double-carry
(cell) condition `u/r + n'/r + (ℓ-u-1)/r + 2 ≤ (ℓ+n')/r`.

Inputs reused from the ledger, unchanged:
* `PadeRemainder.remainder_two_dvd` (Padé contact `8^{u+n+1} ∣ 9^ℓ Q - P`);
* `PadeTwoNonvanishing.numerator_raise_p/q`, `denominator_raise_p/q` and
  `determinant_ne_zero` (the determinant adjacent in the numerator degree);
* `PadePrimeCancellation.prime_dvd_numerator/denominator`, `prime_product_dvd`.

New here: the determinant adjacent in the *denominator* degree `n` (the one
Theorem 1 uses), in closed form (`qDeterminant_closed`, identity (G)) and
as a multiple of the ledger's numerator-adjacent one
(`qDeterminant_relation`); then the window inequality, prime-free
(`window_pade_inequality`) and with the content factor `Ω`
(`window_pade_inequality_omega`).
`Q_n(-8)` may vanish (e.g. `(ℓ,u,n) = (17,15,1)`); nothing divides by `Q`.

Domain: `u < ℓ` (pade-98 states `0 < u < ℓ`; `u = 0` is also allowed).
The determinant is proved in closed form (identity (G) of pade-98,
`qDeterminant_closed`) from the ledger's Padé contact theorem, so the edge
case `u = ℓ - 1` is included. `cell_iff_carries` shows the floor cell
condition used for `Ω` is exactly pade-98's prime criterion
`(u mod r) + (n mod r) ≥ r` and `(ℓ+n) mod r ≤ (u+n) mod r`.
-/

namespace CollatzConjecture.PadeNineEighthsWindow

open PadeAdjacentSwitch

/-- Determinant of the Padé pair adjacent in the denominator degree. -/
def qDeterminant (N p q : ℕ) (z : ℤ) : ℤ :=
  numerator N p q z * denominator N p (q+1) z -
    numerator N p (q+1) z * denominator N p q z

/-- The denominator-adjacent determinant is `(p+1)/(q+1)` times the
numerator-adjacent determinant of the ledger. -/
theorem qDeterminant_relation {N p : ℕ} (hp : p+1 < N) (q : ℕ) (z : ℤ) :
    ((q+1 : ℕ) : ℤ) * ((p+q+2 : ℕ) : ℤ) * qDeterminant N p q z =
      ((p+1 : ℕ) : ℤ) * ((p+q+2 : ℕ) : ℤ) *
        PadeTwoNonvanishing.determinant N p q z := by
  have hPp := PadeTwoNonvanishing.numerator_raise_p N p q z
  have hQp := PadeTwoNonvanishing.denominator_raise_p hp q z
  have hPq := PadeTwoNonvanishing.numerator_raise_q hp q z
  have hQq := PadeTwoNonvanishing.denominator_raise_q hp q z
  unfold qDeterminant PadeTwoNonvanishing.determinant
  linear_combination
    denominator N p q z * (((q+1 : ℕ) : ℤ) * hPp - ((p+1 : ℕ) : ℤ) * hPq) -
      numerator N p q z * (((q+1 : ℕ) : ℤ) * hQp - ((p+1 : ℕ) : ℤ) * hQq)

theorem qDeterminant_ne_zero {N p : ℕ} (hp : p+1 < N) (q : ℕ) {z : ℤ}
    (hz : z ≠ 0) : qDeterminant N p q z ≠ 0 := by
  intro h0
  have hr := qDeterminant_relation hp q z
  rw [h0, mul_zero] at hr
  have hd := PadeTwoNonvanishing.determinant_ne_zero hp q hz
  have h1 : ((p+1 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (by omega : p+1 ≠ 0)
  have h2 : ((p+q+2 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (by omega : p+q+2 ≠ 0)
  exact (mul_ne_zero (mul_ne_zero h1 h2) hd) hr.symm

section Closed
open Polynomial PadeRemainder

theorem natDegree_truncPoly_le (d : ℕ) (f : ℕ → ℤ) : (truncPoly d f).natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk => coeff_truncPoly_above d f k hk

/-- **Identity (G) of pade-98**, for every `p < N`, every `q` and every
integer `z`: the denominator-adjacent determinant is a single monomial,
`(-1)^p C(N+q, p+q+1) C(p+q+1, p) z^{p+q+1}`. Proof: it equals
`E_{q+1} Q_q - E_q Q_{q+1}` with `E` the Padé error, so it is divisible by
`X^{p+q+1}`, and its degree is at most `p+q+1`. -/
theorem qDeterminant_closed {N p : ℕ} (hp : p < N) (q : ℕ) (z : ℤ) :
    qDeterminant N p q z = (-1 : ℤ)^p * ((N+q).choose (p+q+1) : ℤ) *
      ((p+q+1).choose p : ℤ) * z^(p+q+1) := by
  set P0 := numeratorPolynomial N p q
  set P1 := numeratorPolynomial N p (q+1)
  set Q0 := denominatorPolynomial N p q
  set Q1 := denominatorPolynomial N p (q+1)
  set m := p+q+1
  set c : ℤ := (-1 : ℤ)^p * ((N+q).choose m : ℤ) * ((p+q+1).choose p : ℤ)
  have hD : qDeterminant N p q z = (P0*Q1 - P1*Q0).eval z := by
    simp only [qDeterminant, eval_sub, eval_mul, P0, P1, Q0, Q1,
      eval_numeratorPolynomial, eval_denominatorPolynomial]
  have hid : P0*Q1 - P1*Q0 = errorPolynomial N p (q+1) * Q0 -
      errorPolynomial N p q * Q1 := by
    simp only [errorPolynomial, P0, P1, Q0, Q1]; ring
  obtain ⟨r0, hr0⟩ := polynomial_contact hp q
  obtain ⟨r1, hr1⟩ := polynomial_contact hp (q+1)
  have hlead := polynomial_remainder_leading hp q
  have hr0c : r0.coeff 0 = (-1 : ℤ)^(p+1) * ((N+q).choose m : ℤ) := by
    rw [← hlead, hr0, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  have hQ1c : Q1.coeff 0 = ((p+q+1).choose p : ℤ) := by
    simp only [Q1, denominatorPolynomial]
    rw [coeff_truncPoly _ _ _ (Nat.zero_le _)]
    simp [show p+(q+1) = p+q+1 by omega]
  have hpoly : P0*Q1 - P1*Q0 = C c * X^m := by
    ext k
    rw [coeff_C_mul_X_pow]
    rcases lt_trichotomy k m with hk | hk | hk
    · rw [ite_eq_right (by omega), hid, coeff_sub, hr0, hr1, mul_assoc, mul_assoc,
        coeff_X_pow_mul', coeff_X_pow_mul', ite_eq_right (by omega), ite_eq_right (by omega),
        sub_zero]
    · subst hk
      rw [ite_eq_left rfl, hid, coeff_sub, hr0, hr1, mul_assoc, mul_assoc,
        coeff_X_pow_mul', coeff_X_pow_mul', ite_eq_right (by omega), ite_eq_left le_rfl,
        Nat.sub_self, mul_coeff_zero, hr0c, hQ1c]
      simp only [c, pow_succ]; ring
    · rw [ite_eq_right (by omega), coeff_sub]
      have h1 : (P0*Q1).natDegree ≤ m :=
        natDegree_mul_le.trans (add_le_add (natDegree_truncPoly_le _ _)
          (natDegree_truncPoly_le _ _)) |>.trans (by omega)
      have h2 : (P1*Q0).natDegree ≤ m :=
        natDegree_mul_le.trans (add_le_add (natDegree_truncPoly_le _ _)
          (natDegree_truncPoly_le _ _)) |>.trans (by omega)
      rw [coeff_eq_zero_of_natDegree_lt (h1.trans_lt hk),
        coeff_eq_zero_of_natDegree_lt (h2.trans_lt hk), sub_zero]
  rw [hD, hpoly]
  simp [c, m]

/-- The determinant is nonzero on the full range `p < N` (including
`p = N - 1`, i.e. `d₀ = 1`). -/
theorem qDeterminant_ne_zero' {N p : ℕ} (hp : p < N) (q : ℕ) {z : ℤ}
    (hz : z ≠ 0) : qDeterminant N p q z ≠ 0 := by
  rw [qDeterminant_closed hp q z]
  have h1 : ((N+q).choose (p+q+1) : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h2 : ((p+q+1).choose p : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) h1) h2)
    (pow_ne_zero _ hz)

end Closed

/-- Two forms `μ P_n - N Q_n`, `μ P_{n+1} - N Q_{n+1}` cannot both vanish. -/
theorem adjacent_q_form_ne_zero {N p : ℕ} (hp : p < N) (q : ℕ) {z : ℤ}
    (hz : z ≠ 0) {μ M : ℤ} (hμ : μ ≠ 0) :
    μ * numerator N p q z - M * denominator N p q z ≠ 0 ∨
      μ * numerator N p (q+1) z - M * denominator N p (q+1) z ≠ 0 := by
  by_contra! h
  have hx : μ * qDeterminant N p q z = 0 := by
    unfold qDeterminant
    linear_combination denominator N p (q+1) z * h.1 - denominator N p q z * h.2
  exact (mul_ne_zero hμ (qDeterminant_ne_zero' hp q hz)) hx

/-- The window form is divisible by `8^{p+q+1}` whenever `k ≥ p+q+1`. -/
theorem window_form_dvd {N p q k : ℕ} (hp : p < N) (hk : p+q+1 ≤ k)
    {μ M : ℤ} (hcong : (9 : ℤ)^N * μ ≡ M [ZMOD 8^k]) :
    (8 : ℤ)^(p+q+1) ∣ μ * numerator N p q (-8) - M * denominator N p q (-8) := by
  have hrem := PadeRemainder.remainder_two_dvd hp q
  have h8 : (8 : ℤ)^(p+q+1) = 2^(3*(p+q+1)) := by
    rw [pow_mul]; norm_num
  have hrem' : (8 : ℤ)^(p+q+1) ∣ (9 : ℤ)^N * denominator N p q (-8) -
      numerator N p q (-8) := by
    rw [h8]; simpa using hrem
  have hc : (8 : ℤ)^(p+q+1) ∣ (9 : ℤ)^N * μ - M :=
    (pow_dvd_pow 8 hk).trans (Int.ModEq.dvd hcong.symm)
  have hid : μ * numerator N p q (-8) - M * denominator N p q (-8) =
      ((9 : ℤ)^N * μ - M) * denominator N p q (-8) -
        μ * ((9 : ℤ)^N * denominator N p q (-8) - numerator N p q (-8)) := by
    ring
  rw [hid]
  exact dvd_sub (hc.mul_right _) (hrem'.mul_left _)

/-- **Theorem 1 of pade-98, prime-free form.** -/
theorem window_pade_inequality {ℓ u n k : ℕ} (hu : u < ℓ) (hk : u+n+2 ≤ k)
    {μ M : ℤ} (hμ : μ ≠ 0) (hcong : (9 : ℤ)^ℓ * μ ≡ M [ZMOD 8^k]) :
    ∃ n' ∈ ({n, n+1} : Finset ℕ),
      (8 : ℤ)^(u+n'+1) ≤
        |μ| * |numerator ℓ u n' (-8)| + |M| * |denominator ℓ u n' (-8)| := by
  have key : ∀ n', n' ≤ n+1 →
      μ * numerator ℓ u n' (-8) - M * denominator ℓ u n' (-8) ≠ 0 →
      (8 : ℤ)^(u+n'+1) ≤
        |μ| * |numerator ℓ u n' (-8)| + |M| * |denominator ℓ u n' (-8)| := by
    intro n' hn' hne
    have hd := window_form_dvd (by omega : u < ℓ) (by omega : u+n'+1 ≤ k) hcong
    calc (8 : ℤ)^(u+n'+1)
        ≤ |μ * numerator ℓ u n' (-8) - M * denominator ℓ u n' (-8)| :=
          Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hd)
      _ ≤ |μ * numerator ℓ u n' (-8)| + |M * denominator ℓ u n' (-8)| :=
          abs_sub _ _
      _ = _ := by rw [abs_mul, abs_mul]
  rcases adjacent_q_form_ne_zero hu n (by norm_num : (-8 : ℤ) ≠ 0) (M := M) hμ with h | h
  · exact ⟨n, by simp, key n (by omega) h⟩
  · exact ⟨n+1, by simp, key (n+1) le_rfl h⟩

/-- The ledger's floor cell condition is exactly pade-98's prime criterion. -/
theorem cell_iff_carries {r u n ℓ : ℕ} (hr : 2 ≤ r) (hu : u < ℓ) :
    (r ≤ u % r + n % r ∧ (ℓ+n) % r ≤ (u+n) % r) ↔
      u/r + n/r + (ℓ-u-1)/r + 2 ≤ (ℓ+n)/r := by
  have hr0 : 0 < r := by omega
  have h1 : ℓ + n = (u+n) + ((ℓ-u-1) + 1) := by omega
  rw [h1]
  generalize ℓ-u-1 = e
  have d1 := Nat.add_div (a := u+n) (b := e+1) hr0
  have d2 := Nat.add_div (a := u) (b := n) hr0
  have d3 := Nat.add_div (a := e) (b := 1) hr0
  have m1 := Nat.add_mod_eq_ite (m := u+n) (n := e+1) (k := r)
  have m2 := Nat.add_mod_eq_ite (m := u) (n := n) (k := r)
  have m3 := Nat.add_mod_eq_ite (m := e) (n := 1) (k := r)
  have o1 : 1 / r = 0 := Nat.div_eq_of_lt (by omega)
  have o2 : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
  have b1 := Nat.mod_lt u hr0
  have b2 := Nat.mod_lt n hr0
  have b3 := Nat.mod_lt e hr0
  rw [o1, o2] at d3
  rw [o2] at m3
  split_ifs at d1 d2 d3 m1 m2 m3 <;> omega

/-- The odd primes of the double-carry cell for the pair `(u, n)` at `ℓ`. -/
def cellPrimes (ℓ u n : ℕ) : Finset ℕ :=
  (Finset.range (ℓ+n+1)).filter
    (fun r => r.Prime ∧ r ≠ 2 ∧ u/r + n/r + (ℓ-u-1)/r + 2 ≤ (ℓ+n)/r)

/-- The content factor `Ω_n` of pade-98 §2. -/
def omegaContent (ℓ u n : ℕ) : ℕ := ∏ r ∈ cellPrimes ℓ u n, r

theorem omegaContent_dvd_numerator {ℓ u : ℕ} (hu : u < ℓ) (n : ℕ) (z : ℤ) :
    ((omegaContent ℓ u n : ℕ) : ℤ) ∣ numerator ℓ u n z := by
  apply PadePrimeCancellation.prime_product_dvd
  · intro r hr; exact (Finset.mem_filter.mp hr).2.1
  · intro r hr
    obtain ⟨-, hpr, -, hdef⟩ := Finset.mem_filter.mp hr
    exact PadePrimeCancellation.prime_dvd_numerator hpr hu hdef z

theorem omegaContent_dvd_denominator {ℓ u : ℕ} (hu : u < ℓ) (n : ℕ) (z : ℤ) :
    ((omegaContent ℓ u n : ℕ) : ℤ) ∣ denominator ℓ u n z := by
  apply PadePrimeCancellation.prime_product_dvd
  · intro r hr; exact (Finset.mem_filter.mp hr).2.1
  · intro r hr
    obtain ⟨-, hpr, -, hdef⟩ := Finset.mem_filter.mp hr
    exact PadePrimeCancellation.prime_dvd_denominator hpr hu hdef z

theorem omegaContent_coprime_two (ℓ u n : ℕ) : (omegaContent ℓ u n).Coprime 2 := by
  apply Nat.coprime_prod_left_iff.mpr
  intro r hr
  obtain ⟨-, hpr, h2, -⟩ := Finset.mem_filter.mp hr
  exact (Nat.coprime_primes hpr Nat.prime_two).mpr h2

theorem omegaContent_pos (ℓ u n : ℕ) : 0 < omegaContent ℓ u n :=
  Finset.prod_pos (fun _ hr => (Finset.mem_filter.mp hr).2.1.pos)

/-- **Theorem 1 of pade-98, with the content factor `Ω`.** -/
theorem window_pade_inequality_omega {ℓ u n k : ℕ} (hu : u < ℓ)
    (hk : u+n+2 ≤ k) {μ M : ℤ} (hμ : μ ≠ 0)
    (hcong : (9 : ℤ)^ℓ * μ ≡ M [ZMOD 8^k]) :
    ∃ n' ∈ ({n, n+1} : Finset ℕ),
      (omegaContent ℓ u n' : ℤ) * 8^(u+n'+1) ≤
        |μ| * |numerator ℓ u n' (-8)| + |M| * |denominator ℓ u n' (-8)| := by
  have key : ∀ n', n' ≤ n+1 →
      μ * numerator ℓ u n' (-8) - M * denominator ℓ u n' (-8) ≠ 0 →
      (omegaContent ℓ u n' : ℤ) * 8^(u+n'+1) ≤
        |μ| * |numerator ℓ u n' (-8)| + |M| * |denominator ℓ u n' (-8)| := by
    intro n' hn' hne
    have hd := window_form_dvd (by omega : u < ℓ) (by omega : u+n'+1 ≤ k) hcong
    have hO : ((omegaContent ℓ u n' : ℕ) : ℤ) ∣
        μ * numerator ℓ u n' (-8) - M * denominator ℓ u n' (-8) :=
      dvd_sub ((omegaContent_dvd_numerator (by omega) n' (-8)).mul_left _)
        ((omegaContent_dvd_denominator (by omega) n' (-8)).mul_left _)
    have hcop : IsCoprime ((omegaContent ℓ u n' : ℕ) : ℤ) ((8 : ℤ)^(u+n'+1)) := by
      have h8 : (8 : ℤ)^(u+n'+1) = ((2^(3*(u+n'+1)) : ℕ) : ℤ) := by
        push_cast; rw [pow_mul]; norm_num
      rw [h8, Nat.isCoprime_iff_coprime]
      exact (omegaContent_coprime_two ℓ u n').pow_right _
    have hall := hcop.mul_dvd hO hd
    calc (omegaContent ℓ u n' : ℤ) * 8^(u+n'+1)
        ≤ |μ * numerator ℓ u n' (-8) - M * denominator ℓ u n' (-8)| :=
          Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hall)
      _ ≤ |μ * numerator ℓ u n' (-8)| + |M * denominator ℓ u n' (-8)| :=
          abs_sub _ _
      _ = _ := by rw [abs_mul, abs_mul]
  rcases adjacent_q_form_ne_zero hu n (by norm_num : (-8 : ℤ) ≠ 0) (M := M) hμ with h | h
  · exact ⟨n, by simp, key n (by omega) h⟩
  · exact ⟨n+1, by simp, key (n+1) le_rfl h⟩

/-- `Q_n(-8)` really can vanish inside the domain: the selector never
divides by it. -/
example : denominator 17 15 1 (-8) = 0 ∧ qDeterminant 17 15 1 (-8) ≠ 0 :=
  ⟨negative_denominator_cancellation.1, qDeterminant_ne_zero' (by decide) 1 (by norm_num)⟩

/-- The edge case `u = ℓ - 1` (`d₀ = 1`) is covered. -/
example : qDeterminant 5 4 2 (-8) ≠ 0 := qDeterminant_ne_zero' (by decide) 2 (by norm_num)

/-- Sanity value: `Ω` for `(ℓ,u,n) = (12,5,5)` contains the prime `7`. -/
example : 7 ∈ cellPrimes 12 5 5 := by decide

#print axioms qDeterminant_relation
#print axioms qDeterminant_ne_zero
#print axioms qDeterminant_closed
#print axioms qDeterminant_ne_zero'
#print axioms cell_iff_carries
#print axioms window_pade_inequality
#print axioms window_pade_inequality_omega

end CollatzConjecture.PadeNineEighthsWindow
