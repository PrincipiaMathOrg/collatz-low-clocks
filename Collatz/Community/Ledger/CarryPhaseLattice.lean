import Mathlib

/-!
# Carry phase lattice: exact phase recursion (ternary-runs §1, Lemmas R1, R2, Q)

For an integer `δ` and levels `L m : ℕ` the phase is
`β′(L, m) = (δ·3^{−m} mod 2^L) / 2^L ∈ [0, 1)`.
Here `3^{−m}` is the inverse of `3^m` modulo `2^L`, realised by the Bezout coefficient
`Int.gcdA (3^m) (2^L)`.

* `phase_eq_of_modEq` (R1, characterisation): any `A` with `3^m A ≡ δ (mod 2^L)` gives
  `β′(L, m) = {A / 2^L}`.
* `phase_eq_split` (carry-bit Lemma 6): if `3^m A = δ + 2^L c` then
  `β′(L, m) = {c / 3^m + δ / (3^m 2^L)}`.
* `phase_step` (R2, exact edge recursion): if `3^m A = δ + 2^L c` and
  `3^{m+s} ∣ δ + 2^L (c + 3^m d)` (so `c + 3^m d` is `−δ 2^{−L}` mod `3^{m+s}`, `d` the `s`
  fresh trits), then `β′(L−2, m+s) = {4 (A/2^L + d) / 3^s}`.
* `phase_step_canonical`: the same with the least residue `A = A₀(L, m)`, so that
  `β′_child = {4 (β′ + d) / 3^s}`; `exists_digit`: such a `d` exists (any solution works, cf. `step_digit_shift`).
* `quarter_point` (Lemma Q, arithmetic core): if the child is within `ε` of an integer `q`,
  the parent is within `3^s ε / 4` of the quarter point `3^s q / 4 − d`.

Nothing depends on a root `n`: the lattice `(L, m) ↦ β′(L, m)` is a function of `δ` only.
-/

namespace CollatzConjecture.CarryPhaseLattice

/-- `3` and `2` powers are coprime in `ℤ`. -/
theorem isCoprime_pow (m L : ℕ) : IsCoprime ((3 : ℤ) ^ m) ((2 : ℤ) ^ L) :=
  IsCoprime.pow (⟨1, -1, by norm_num⟩ : IsCoprime (3 : ℤ) 2)

/-- An inverse of `3^m` modulo `2^L`. -/
def inv3 (m L : ℕ) : ℤ := Int.gcdA ((3 : ℤ) ^ m) ((2 : ℤ) ^ L)

theorem inv3_spec (m L : ℕ) : (3 : ℤ) ^ m * inv3 m L ≡ 1 [ZMOD (2 : ℤ) ^ L] := by
  have h1 : Int.gcd ((3 : ℤ) ^ m) ((2 : ℤ) ^ L) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp (isCoprime_pow m L)
  have h := Int.gcd_eq_gcd_ab ((3 : ℤ) ^ m) ((2 : ℤ) ^ L)
  rw [h1] at h
  rw [Int.modEq_iff_dvd]
  exact ⟨Int.gcdB ((3 : ℤ) ^ m) ((2 : ℤ) ^ L), by unfold inv3; push_cast at h; linarith⟩

/-- Least residue `A₀(L, m) = δ·3^{−m} mod 2^L`. -/
def resid (δ : ℤ) (L m : ℕ) : ℤ := (δ * inv3 m L) % (2 : ℤ) ^ L

/-- The phase `β′(L, m) = A₀(L, m) / 2^L`. -/
def phase (δ : ℤ) (L m : ℕ) : ℚ := (resid δ L m : ℚ) / 2 ^ L

theorem resid_nonneg (δ : ℤ) (L m : ℕ) : 0 ≤ resid δ L m :=
  Int.emod_nonneg _ (by positivity)

theorem resid_lt (δ : ℤ) (L m : ℕ) : resid δ L m < 2 ^ L :=
  Int.emod_lt_of_pos _ (by positivity)

theorem phase_nonneg (δ : ℤ) (L m : ℕ) : 0 ≤ phase δ L m := by
  unfold phase
  have := resid_nonneg δ L m
  positivity

theorem phase_lt_one (δ : ℤ) (L m : ℕ) : phase δ L m < 1 := by
  unfold phase
  rw [div_lt_one (by positivity)]
  exact_mod_cast resid_lt δ L m

theorem resid_spec (δ : ℤ) (L m : ℕ) :
    (3 : ℤ) ^ m * resid δ L m ≡ δ [ZMOD (2 : ℤ) ^ L] := by
  have h1 : resid δ L m ≡ δ * inv3 m L [ZMOD (2 : ℤ) ^ L] := Int.mod_modEq _ _
  calc (3 : ℤ) ^ m * resid δ L m ≡ (3 : ℤ) ^ m * (δ * inv3 m L) [ZMOD (2 : ℤ) ^ L] :=
        h1.mul_left _
    _ = δ * ((3 : ℤ) ^ m * inv3 m L) := by ring
    _ ≡ δ * 1 [ZMOD (2 : ℤ) ^ L] := (inv3_spec m L).mul_left _
    _ = δ := mul_one δ

/-- `{a/2^L} = {b/2^L}` when `a ≡ b (mod 2^L)`. -/
theorem fract_div_eq_of_modEq {a b : ℤ} {L : ℕ} (h : a ≡ b [ZMOD (2 : ℤ) ^ L]) :
    Int.fract ((a : ℚ) / 2 ^ L) = Int.fract ((b : ℚ) / 2 ^ L) := by
  rw [Int.fract_eq_fract]
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.mp h)
  refine ⟨-k, ?_⟩
  have h2 : ((2 : ℚ) ^ L) ≠ 0 := by positivity
  have hk' : ((b : ℚ) - a) = 2 ^ L * k := by exact_mod_cast hk
  field_simp
  push_cast
  linarith

/-- R1: the phase is `{A/2^L}` for any `A` with `3^m A ≡ δ (mod 2^L)`. -/
theorem phase_eq_of_modEq {δ A : ℤ} {L m : ℕ} (hA : (3 : ℤ) ^ m * A ≡ δ [ZMOD (2 : ℤ) ^ L]) :
    phase δ L m = Int.fract ((A : ℚ) / 2 ^ L) := by
  have hfr : phase δ L m = Int.fract ((resid δ L m : ℚ) / 2 ^ L) := by
    have := Int.fract_eq_self.mpr ⟨phase_nonneg δ L m, phase_lt_one δ L m⟩
    unfold phase at this ⊢
    exact this.symm
  rw [hfr]
  apply fract_div_eq_of_modEq
  -- A ≡ resid: multiply both by u = inv3
  have hu := inv3_spec m L
  have e1 : A ≡ inv3 m L * δ [ZMOD (2 : ℤ) ^ L] := by
    calc A = 1 * A := (one_mul A).symm
      _ ≡ ((3 : ℤ) ^ m * inv3 m L) * A [ZMOD (2 : ℤ) ^ L] := (hu.symm).mul_right _
      _ = inv3 m L * ((3 : ℤ) ^ m * A) := by ring
      _ ≡ inv3 m L * δ [ZMOD (2 : ℤ) ^ L] := hA.mul_left _
  have e2 : resid δ L m ≡ inv3 m L * δ [ZMOD (2 : ℤ) ^ L] := by
    calc resid δ L m = 1 * resid δ L m := (one_mul _).symm
      _ ≡ ((3 : ℤ) ^ m * inv3 m L) * resid δ L m [ZMOD (2 : ℤ) ^ L] := (hu.symm).mul_right _
      _ = inv3 m L * ((3 : ℤ) ^ m * resid δ L m) := by ring
      _ ≡ inv3 m L * δ [ZMOD (2 : ℤ) ^ L] := (resid_spec δ L m).mul_left _
  exact e2.trans e1.symm

/-- carry-bit Lemma 6: `β′ = {c/3^m + δ/(3^m 2^L)}` when `3^m A = δ + 2^L c`. -/
theorem phase_eq_split {δ A c : ℤ} {L m : ℕ} (hc : (3 : ℤ) ^ m * A = δ + 2 ^ L * c) :
    phase δ L m = Int.fract ((c : ℚ) / 3 ^ m + (δ : ℚ) / (3 ^ m * 2 ^ L)) := by
  have hA : (3 : ℤ) ^ m * A ≡ δ [ZMOD (2 : ℤ) ^ L] := by
    rw [hc]; exact (Int.modEq_iff_dvd.mpr ⟨-c, by ring⟩)
  rw [phase_eq_of_modEq hA]
  congr 1
  have hc' : (3 : ℚ) ^ m * A = δ + 2 ^ L * c := by exact_mod_cast hc
  have h3 : ((3 : ℚ) ^ m) ≠ 0 := by positivity
  have h2 : ((2 : ℚ) ^ L) ≠ 0 := by positivity
  field_simp
  linear_combination hc'

/-- R2: exact edge recursion `(L, m) → (L − 2, m + s)`. -/
theorem phase_step {δ A c d : ℤ} {L m s : ℕ} (hL : 2 ≤ L)
    (hc : (3 : ℤ) ^ m * A = δ + 2 ^ L * c)
    (hd : (3 : ℤ) ^ (m + s) ∣ δ + 2 ^ L * (c + 3 ^ m * d)) :
    phase δ (L - 2) (m + s) = Int.fract (4 * ((A : ℚ) / 2 ^ L + d) / 3 ^ s) := by
  have hN : δ + 2 ^ L * (c + 3 ^ m * d) = 3 ^ m * (A + 2 ^ L * d) := by
    linear_combination -hc
  rw [hN, pow_add] at hd
  have h3m : ((3 : ℤ) ^ m) ≠ 0 := by positivity
  obtain ⟨A', hA'⟩ := (mul_dvd_mul_iff_left h3m).mp hd
  -- 3^s A' = A + 2^L d
  have hmod : (3 : ℤ) ^ (m + s) * A' ≡ δ [ZMOD (2 : ℤ) ^ (L - 2)] := by
    have e : (3 : ℤ) ^ (m + s) * A' = δ + 2 ^ L * (c + 3 ^ m * d) := by
      rw [hN, pow_add, mul_assoc, ← hA']
    rw [e]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(2 ^ 2 * (c + 3 ^ m * d)), ?_⟩
    have : (2 : ℤ) ^ L = 2 ^ (L - 2) * 2 ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hL]
    rw [this]; ring
  rw [phase_eq_of_modEq hmod]
  congr 1
  have hA'q : ((A : ℚ) + 2 ^ L * d) = 3 ^ s * A' := by exact_mod_cast hA'
  have h2 : ((2 : ℚ) ^ L) = 2 ^ (L - 2) * 4 := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hL]
  have h3 : ((3 : ℚ) ^ s) ≠ 0 := by positivity
  have h2' : ((2 : ℚ) ^ (L - 2)) ≠ 0 := by positivity
  rw [h2]
  field_simp
  rw [h2] at hA'q
  linear_combination -hA'q

/-- Least-residue form of R2: `β′_child = {4 (β′ + d) / 3^s}`. -/
theorem phase_step_canonical {δ d : ℤ} {L m s : ℕ} (hL : 2 ≤ L)
    (hd : (3 : ℤ) ^ (m + s) ∣
      δ + 2 ^ L * (((3 : ℤ) ^ m * resid δ L m - δ) / 2 ^ L + 3 ^ m * d)) :
    phase δ (L - 2) (m + s) = Int.fract (4 * (phase δ L m + d) / 3 ^ s) := by
  have hdvd : (2 : ℤ) ^ L ∣ (3 : ℤ) ^ m * resid δ L m - δ :=
    Int.ModEq.dvd (resid_spec δ L m).symm
  have hc : (3 : ℤ) ^ m * resid δ L m =
      δ + 2 ^ L * (((3 : ℤ) ^ m * resid δ L m - δ) / 2 ^ L) := by
    rw [Int.mul_ediv_cancel' hdvd]; ring
  exact phase_step hL hc hd

/-- The fresh digit `d` of R2 exists. -/
theorem exists_digit (δ c : ℤ) (L m s : ℕ) (hc : (3 : ℤ) ^ m ∣ δ + 2 ^ L * c) :
    ∃ d : ℤ, (3 : ℤ) ^ (m + s) ∣ δ + 2 ^ L * (c + 3 ^ m * d) := by
  obtain ⟨k, hk⟩ := hc
  obtain ⟨u, v, huv⟩ := (isCoprime_pow s L)
  -- want 3^s ∣ k + 2^L d; take d = -k v with u 3^s + v 2^L = 1
  refine ⟨-k * v, ?_⟩
  refine ⟨k * u, ?_⟩
  have : δ + 2 ^ L * (c + 3 ^ m * (-k * v)) = 3 ^ m * (k * (1 - v * 2 ^ L)) := by
    linear_combination hk
  rw [this, pow_add, ← huv]; ring

/-- Changing the fresh digit `d` by `3^s` does not move the child phase. -/
theorem step_digit_shift (x : ℚ) (d : ℤ) (s : ℕ) :
    Int.fract (4 * (x + (d + 3 ^ s : ℤ)) / 3 ^ s) = Int.fract (4 * (x + d) / 3 ^ s) := by
  rw [Int.fract_eq_fract]
  refine ⟨4, ?_⟩
  have h3 : ((3 : ℚ) ^ s) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- Lemma Q (arithmetic core): a child near an integer `q` forces the parent near the
quarter point `3^s q / 4 − d`. -/
theorem quarter_point (x ε : ℚ) (d q : ℤ) (s : ℕ)
    (h : |4 * (x + d) / 3 ^ s - q| < ε) :
    |x - ((3 : ℚ) ^ s * q / 4 - d)| < 3 ^ s * ε / 4 := by
  have h3 : (0 : ℚ) < 3 ^ s := by positivity
  have e : x - ((3 : ℚ) ^ s * q / 4 - d) = (3 ^ s / 4) * (4 * (x + d) / 3 ^ s - q) := by
    field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc 3 ^ s / 4 * |4 * (x + d) / 3 ^ s - q| < 3 ^ s / 4 * ε :=
        mul_lt_mul_of_pos_left h (by positivity)
    _ = 3 ^ s * ε / 4 := by ring

end CollatzConjecture.CarryPhaseLattice

#print axioms CollatzConjecture.CarryPhaseLattice.phase_step
#print axioms CollatzConjecture.CarryPhaseLattice.phase_step_canonical
#print axioms CollatzConjecture.CarryPhaseLattice.exists_digit
#print axioms CollatzConjecture.CarryPhaseLattice.quarter_point
