import Mathlib

/-!
Boundary E-classification (oa7/q1) and 3-adic `odd_i` dynamics:
abstract-conditional core.

Staged lemmas, hypotheses explicit:
* `K ≤ 11` from a strictly decreasing boundary sequence `E` with `E 0 = 11`;
* `K = 0` boundary equation `2^s + 75 = odd * 2^(delta+s)` forces
  `s = 0`, `odd = 19`, `delta = 2` (and conversely);
* `K = 1` classification: `E 1 ∈ {0,2,4,6,8,10}` with the exact `u` values,
  from `2048 + 3 * 2^(E 1) = 2123 + u`, `u > -75`, `9 ∣ u`;
* `v2(u) = F_K` in factorization form from `sumF - u = odd * 2^(delta+s)`
  with `sumF = 2^F * w`, `w` odd, `F < delta + s`;
* 3-adic dynamics for `o (i+1) = 2^(g (i+1)) * o i + 3^(i+1)`:
  exact 3-adic valuation is preserved below the step index, drops to
  `i+1` above it, so it can increase only from `k = i+1`; in particular
  `¬ 3 ∣ o 0` propagates forever, hence `3 ∣ o m` forces `3 ∣ o 0`,
  i.e. `3 ∣ (1 - odd * 2^delta)` for `o 0 = 1 - odd * 2^delta`;
* hit case `odd = 1`, `delta = 2`: `o 1 = 3 * (1 - 2^(g 1))` and
  `9 ∣ o 1 ↔ Even (g 1)`.

The full 26-sequence enumeration, f-peel realizability, and every link to
`noDivergentOrbit`/`noNontrivialCycle` remain unproved here.  No Step/S
claim is made.
-/

namespace BoundaryEDynamics

/-- Strictly decreasing boundary sequence starting at 11 has length ≤ 11. -/
theorem K_le_eleven {E : ℕ → ℕ} {K : ℕ}
    (hE0 : E 0 = 11) (hdec : ∀ j < K, E (j + 1) < E j) : K ≤ 11 := by
  have h : ∀ j ≤ K, E j + j ≤ 11 := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j ih =>
      intro hj
      have h1 := ih (le_trans (Nat.le_succ j) hj)
      have h2 := hdec j (by omega)
      omega
  have := h K le_rfl
  omega

/-- `t ≤ 11` arithmetic: `t = L - 1 - f0` with `L - 12 ≤ f0 ≤ L - 1`. -/
theorem t_le_eleven {L f0 t : ℕ} (hL : 12 ≤ L)
    (h1 : L - 12 ≤ f0) (h2 : f0 ≤ L - 1) (ht : t = L - 1 - f0) : t ≤ 11 := by
  omega

/-- K = 0 boundary equation forces `s = 0`, `odd = 19`, `delta = 2`. -/
theorem K0_equation {s delta odd : ℕ} (hdelta : 1 ≤ delta)
    (hodd : Odd odd) (h : 2 ^ s + 75 = odd * 2 ^ (delta + s)) :
    s = 0 ∧ odd = 19 ∧ delta = 2 := by
  have hs : s = 0 := by
    by_contra hs
    have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs
    have hpar : Odd (2 ^ s + 75) := by
      have : Even (2 ^ s) := ⟨2 ^ (s - 1), by
        rw [← two_mul, ← pow_succ']
        congr 1
        omega⟩
      exact this.add_odd (by decide)
    have heven : Even (odd * 2 ^ (delta + s)) := by
      apply Even.mul_left
      exact ⟨2 ^ (delta + s - 1), by
        rw [← two_mul, ← pow_succ']
        congr 1
        omega⟩
    rw [h] at hpar
    exact Nat.not_odd_iff_even.mpr heven hpar
  subst hs
  simp at h
  have hdelta_le : delta ≤ 6 := by
    by_contra hd
    have h1 : 2 ^ 7 ≤ 2 ^ delta :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : odd * 2 ^ delta ≥ 2 ^ delta := by
      apply Nat.le_mul_of_pos_left
      exact hodd.pos
    omega
  obtain ⟨r, hr⟩ := hodd
  interval_cases delta <;> omega

theorem K0_equation_converse :
    2 ^ 0 + 75 = 19 * 2 ^ (2 + 0) := by norm_num

/-- K = 1 classification from the boundary constraints. -/
theorem K1_classification {E1 : ℕ} {u : ℤ}
    (hE1 : E1 < 11) (hS : 2048 + 3 * 2 ^ E1 = 2123 + u)
    (hu : -75 < u) (h9 : (9 : ℤ) ∣ u) :
    (E1 = 0 ∧ u = -72) ∨ (E1 = 2 ∧ u = -63) ∨ (E1 = 4 ∧ u = -27) ∨
    (E1 = 6 ∧ u = 117) ∨ (E1 = 8 ∧ u = 693) ∨ (E1 = 10 ∧ u = 2997) := by
  interval_cases E1 <;> norm_num at hS <;> omega

/-- `v2(u) = F` in factorization form. -/
theorem v2_factorization {sumF u odd w : ℤ} {F delta s : ℕ}
    (hsum : sumF = 2 ^ F * w) (hw : Odd w) (hodd : Odd odd)
    (hF : F < delta + s) (h : sumF - u = odd * 2 ^ (delta + s)) :
    ∃ v : ℤ, u = 2 ^ F * v ∧ Odd v := by
  refine ⟨w - odd * 2 ^ (delta + s - F), ?_, ?_⟩
  · have hpow : (2 : ℤ) ^ (delta + s) = 2 ^ F * 2 ^ (delta + s - F) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsum, hpow] at h
    have : u = 2 ^ F * w - odd * (2 ^ F * 2 ^ (delta + s - F)) := by
      linarith [h]
    rw [this]
    ring
  · have heven : Even (odd * 2 ^ (delta + s - F)) := by
      apply Even.mul_left
      exact ⟨2 ^ (delta + s - F - 1), by
        rw [← two_mul, ← pow_succ']
        congr 1
        omega⟩
    exact hw.sub_even heven

/-- 3-adic valuation preservation below the step index, in
factorization form: if `o i = 3^k * u` with `3 ∤ u` and `k < i + 1`,
then `o (i+1) = 3^k * v` with `3 ∤ v`. -/
theorem v3_preserved {o : ℕ → ℤ} {g : ℕ → ℕ} {i k : ℕ} {u : ℤ}
    (hrec : o (i + 1) = 2 ^ (g (i + 1)) * o i + 3 ^ (i + 1))
    (ho : o i = 3 ^ k * u) (hu : ¬ (3 : ℤ) ∣ u) (hk : k < i + 1) :
    ∃ v : ℤ, o (i + 1) = 3 ^ k * v ∧ ¬ (3 : ℤ) ∣ v := by
  refine ⟨2 ^ (g (i + 1)) * u + 3 ^ (i + 1 - k), ?_, ?_⟩
  · rw [hrec, ho]
    have hpow : (3 : ℤ) ^ (i + 1) = 3 ^ k * 3 ^ (i + 1 - k) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    ring
  · intro hdvd
    have h3 : (3 : ℤ) ∣ 3 ^ (i + 1 - k) := by
      apply dvd_pow_self
      omega
    have hsub : (3 : ℤ) ∣ 2 ^ (g (i + 1)) * u := by
      have := Int.dvd_sub hdvd h3
      convert this using 1
      ring
    have hcop : ¬ (3 : ℤ) ∣ 2 ^ (g (i + 1)) := by
      intro hd
      have hprime : Prime (3 : ℤ) := by norm_num
      have := hprime.dvd_of_dvd_pow hd
      norm_num at this
    have hprime : Prime (3 : ℤ) := by norm_num
    exact hu ((hprime.dvd_mul.mp hsub).resolve_left hcop)

/-- 3-adic valuation drops to `i + 1` above the step index. -/
theorem v3_drops {o : ℕ → ℤ} {g : ℕ → ℕ} {i k : ℕ} {u : ℤ}
    (hrec : o (i + 1) = 2 ^ (g (i + 1)) * o i + 3 ^ (i + 1))
    (ho : o i = 3 ^ k * u) (hk : i + 1 < k) :
    ∃ v : ℤ, o (i + 1) = 3 ^ (i + 1) * v ∧ ¬ (3 : ℤ) ∣ v := by
  refine ⟨2 ^ (g (i + 1)) * (3 ^ (k - (i + 1)) * u) + 1, ?_, ?_⟩
  · rw [hrec, ho]
    have hpow : (3 : ℤ) ^ k = 3 ^ (i + 1) * 3 ^ (k - (i + 1)) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    ring
  · intro hdvd
    have h3 : (3 : ℤ) ∣ 2 ^ (g (i + 1)) * (3 ^ (k - (i + 1)) * u) := by
      apply Dvd.dvd.mul_left
      apply dvd_mul_of_dvd_left
      apply dvd_pow_self
      omega
    have h1 : (3 : ℤ) ∣ 1 := by
      have := Int.dvd_sub hdvd h3
      convert this using 1
      ring
    norm_num at h1

/-- `¬ 3 ∣ o 0` propagates forever along the dynamics. -/
theorem not_dvd_three_forever {o : ℕ → ℤ} {g : ℕ → ℕ}
    (hrec : ∀ i, o (i + 1) = 2 ^ (g (i + 1)) * o i + 3 ^ (i + 1))
    (h0 : ¬ (3 : ℤ) ∣ o 0) : ∀ i, ¬ (3 : ℤ) ∣ o i := by
  intro i
  induction i with
  | zero => exact h0
  | succ i ih =>
    obtain ⟨v, hv, hnv⟩ := v3_preserved (k := 0) (u := o i) (hrec i) (by simp) ih (by omega)
    rw [hv]
    simpa using hnv

/-- Hence `3 ∣ o m` forces `3 ∣ o 0 = 1 - odd * 2^delta`. -/
theorem three_dvd_one_sub {o : ℕ → ℤ} {g : ℕ → ℕ} {m odd delta : ℕ}
    (hrec : ∀ i, o (i + 1) = 2 ^ (g (i + 1)) * o i + 3 ^ (i + 1))
    (ho0 : o 0 = 1 - odd * 2 ^ delta) (hm : (3 : ℤ) ∣ o m) :
    (3 : ℤ) ∣ (1 - odd * 2 ^ delta) := by
  by_contra h
  exact not_dvd_three_forever hrec (by rwa [ho0]) m hm

theorem three_dvd_two_pow_sub_one_iff {g : ℕ} :
    (3 : ℤ) ∣ (2 ^ g - 1) ↔ Even g := by
  constructor
  · intro h
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨t, ht⟩ := hodd
    have h4 : (4 : ℤ) ^ t ≡ 1 [ZMOD 3] := by
      have : (4 : ℤ) ≡ 1 [ZMOD 3] := by decide
      simpa using Int.ModEq.pow t this
    have h2g : (2 : ℤ) ^ g ≡ 2 [ZMOD 3] := by
      rw [ht]
      have : (2 : ℤ) ^ (2 * t + 1) = 2 * 4 ^ t := by
        rw [pow_succ, pow_mul]
        ring
      rw [this]
      exact Int.ModEq.mul_left 2 h4
    have h1 : (2 : ℤ) ^ g ≡ 1 [ZMOD 3] := by
      rw [Int.modEq_iff_dvd]
      simpa using dvd_neg.mpr h
    have h21 : (2 : ℤ) ≡ 1 [ZMOD 3] := h2g.symm.trans h1
    norm_num [Int.ModEq] at h21
  · rintro ⟨t, ht⟩
    have h4 : (4 : ℤ) ^ t ≡ 1 [ZMOD 3] := by
      have : (4 : ℤ) ≡ 1 [ZMOD 3] := by decide
      simpa using Int.ModEq.pow t this
    rw [Int.modEq_iff_dvd] at h4
    have : (2 : ℤ) ^ g - 1 = 4 ^ t - 1 := by
      rw [ht, show t + t = 2 * t by ring, pow_mul]
      norm_num
    rw [this]
    simpa using dvd_neg.mpr h4

/-- Hit case `odd = 1`, `delta = 2`: `o 1 = 3 * (1 - 2^(g 1))`, and
`9 ∣ o 1 ↔ Even (g 1)`. -/
theorem hit_case {o : ℕ → ℤ} {g : ℕ → ℕ}
    (hrec : o 1 = 2 ^ (g 1) * o 0 + 3 ^ 1) (ho0 : o 0 = -3) :
    o 1 = 3 * (1 - 2 ^ (g 1)) ∧ ((9 : ℤ) ∣ o 1 ↔ Even (g 1)) := by
  have h1 : o 1 = 3 * (1 - 2 ^ (g 1)) := by
    rw [hrec, ho0]
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h
    have h3 : (3 : ℤ) ∣ (2 ^ (g 1) - 1) := by
      refine ⟨-c, ?_⟩
      have : 3 * (1 - 2 ^ (g 1)) = 9 * c := hc
      linarith [this]
    exact three_dvd_two_pow_sub_one_iff.mp h3
  · intro h
    obtain ⟨c, hc⟩ := three_dvd_two_pow_sub_one_iff.mpr h
    refine ⟨-c, ?_⟩
    have : (2 : ℤ) ^ (g 1) - 1 = 3 * c := hc
    linarith [this]

end BoundaryEDynamics
