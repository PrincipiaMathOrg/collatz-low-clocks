import Mathlib

/-! Ternary split children arithmetic for the dyadic lift.

Formalizes lean-26f8d92c6a94 (source notes n-e4fbb6b130, n-8bbb4e67b7):
for `d_j(t) = 7570 + 9*2^j*(2t+1)` and the ternary split `t = 3u+r`
with `r = 0,1,2`,

* the exact children `d_j(3u+r) = 7570 + (9+18r)*2^j + 54*2^j*u`,
  i.e. intercept `7570 + (9+18r)*2^j` and slope `54*2^j` in `u`,
  independent of `r`;
* `v2(d_j(3u+r) - 7570) = j` for every child, stated as the exact
  factorisation `d_j(3u+r) - 7570 = 9*2^j*(6u+2r+1)` with odd
  cofactor, `2^j ∣ d_j(3u+r) - 7570`, `¬2^(j+1) ∣ d_j(3u+r) - 7570`,
  and quotient `9*(6u+2r+1)` — so ternary splitting alone does not
  drop the dyadic level at the same centre 7570;
* exactly one `r` has `3 ∣ e_j(3u+r)` for
  `e_j(t) = 841 + 2^j*(2t+1)`: `r = 2` when `j` is even and
  `r = 0` when `j` is odd;
* the descent criterion (lemma L3 of n-e4fbb6b130 in general
  intercept form): `P ≤ 54*2^j ∧ Q < c` iff
  `P*u + Q < c + 54*2^j*u` for all `u ≥ 0`.

The remaining dyadic-lift gap is non-arithmetic and is not claimed
here: the gate child maps `Phi_r` dropping the level (L1), the
per-child side conditions (L2), and descent coefficients at actual
leaves. -/
namespace CollatzConjecture.TernarySplitChildren

/-- The dyadic-lift family at level `j`: `7570 + 9*2^j*(2t+1)`. -/
def dj (j t : ℕ) : ℕ := 7570 + 9 * 2 ^ j * (2 * t + 1)

/-- The ternary-depth quantity `841 + 2^j*(2t+1)`. -/
def ej (j t : ℕ) : ℕ := 841 + 2 ^ j * (2 * t + 1)

/-- Exact children under `t = 3u+r`: intercept
`7570 + (9+18r)*2^j`, slope `54*2^j` in `u`. -/
theorem children_formula {j u r : ℕ} :
    dj j (3 * u + r) = 7570 + (9 + 18 * r) * 2 ^ j + 54 * 2 ^ j * u := by
  unfold dj
  ring

/-- The child difference from the centre is `9*2^j*(6u+2r+1)`. -/
theorem diff_eq {j u r : ℕ} :
    dj j (3 * u + r) - 7570 = 9 * 2 ^ j * (6 * u + 2 * r + 1) := by
  have h : dj j (3 * u + r) = 7570 + 9 * 2 ^ j * (6 * u + 2 * r + 1) := by
    unfold dj
    ring
  omega

/-- `v2(d_j(3u+r) - 7570) = j`: the difference is `2^j` times the odd
number `9*(6u+2r+1)`, so it is divisible by `2^j`, not by `2^(j+1)`,
and dividing by `2^j` returns the odd cofactor. -/
theorem v2_eq_j {j u r : ℕ} :
    2 ^ j ∣ dj j (3 * u + r) - 7570 ∧
    ¬ 2 ^ (j + 1) ∣ dj j (3 * u + r) - 7570 ∧
    (dj j (3 * u + r) - 7570) / 2 ^ j = 9 * (6 * u + 2 * r + 1) ∧
    Odd (9 * (6 * u + 2 * r + 1)) := by
  have hodd : Odd (9 * (6 * u + 2 * r + 1)) := ⟨27 * u + 9 * r + 4, by ring⟩
  have hpos : 0 < 2 ^ j := pow_pos (by norm_num) j
  rw [diff_eq]
  refine ⟨⟨9 * (6 * u + 2 * r + 1), by ring⟩, ?_, ?_, hodd⟩
  · intro hdvd
    obtain ⟨c, hc⟩ := hdvd
    rw [pow_succ] at hc
    have hcancel : 9 * (6 * u + 2 * r + 1) = 2 * c := by
      apply Nat.mul_left_cancel hpos
      calc 2 ^ j * (9 * (6 * u + 2 * r + 1)) = 9 * 2 ^ j * (6 * u + 2 * r + 1) := by
            ring
        _ = 2 ^ j * (2 * c) := by rw [hc]; ring
    obtain ⟨k, hk⟩ := hodd
    omega
  · have hfactor : 9 * 2 ^ j * (6 * u + 2 * r + 1)
        = 2 ^ j * (9 * (6 * u + 2 * r + 1)) := by ring
    rw [hfactor, Nat.mul_div_cancel_left _ hpos]

/-- `2^k mod 3` is always `1` or `2`. -/
theorem pow_two_mod_three_cases (k : ℕ) : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

/-- `2^j ≡ 1 [MOD 3]` when `j` is even. -/
theorem pow_two_mod_three_eq_one_of_even {j : ℕ} (hj : Even j) :
    2 ^ j % 3 = 1 := by
  obtain ⟨k, rfl⟩ := hj
  have hsq : 2 ^ k * 2 ^ k = (2 ^ k) ^ 2 := by ring
  rw [pow_add, hsq, Nat.pow_mod]
  rcases pow_two_mod_three_cases k with h | h <;> rw [h]

/-- `2^j ≡ 2 [MOD 3]` when `j` is odd. -/
theorem pow_two_mod_three_eq_two_of_odd {j : ℕ} (hj : Odd j) :
    2 ^ j % 3 = 2 := by
  obtain ⟨k, rfl⟩ := hj
  have hsq : (2 ^ k) ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases pow_two_mod_three_cases k with h | h <;> rw [h] <;> rfl
  have hfactor : 2 ^ (2 * k + 1) = 2 * (2 ^ k) ^ 2 := by
    rw [pow_succ, show 2 * k = k * 2 from by ring, pow_mul]
    ring
  rw [hfactor, Nat.mul_mod, hsq]

theorem even_iff_pow_two_mod_three_eq_one {j : ℕ} :
    Even j ↔ 2 ^ j % 3 = 1 := by
  rcases Nat.even_or_odd j with h | h
  · exact ⟨fun _ => pow_two_mod_three_eq_one_of_even h, fun _ => h⟩
  · have h2 := pow_two_mod_three_eq_two_of_odd h
    constructor
    · intro he
      exact absurd h (Nat.not_odd_iff_even.mpr he)
    · intro h1
      exact absurd h1 (by omega)

theorem odd_iff_pow_two_mod_three_eq_two {j : ℕ} :
    Odd j ↔ 2 ^ j % 3 = 2 := by
  rcases Nat.even_or_odd j with h | h
  · have h1 := pow_two_mod_three_eq_one_of_even h
    constructor
    · intro ho
      exact absurd ho (Nat.not_odd_iff_even.mpr h)
    · intro h2
      exact absurd h2 (by omega)
  · exact ⟨fun _ => pow_two_mod_three_eq_two_of_odd h, fun _ => h⟩

/-- Mod-3 form of `e_j` at a ternary child: only the residue class
`r` and the parity power `2^j mod 3` survive. -/
theorem ej_mod_three {j u r : ℕ} :
    ej j (3 * u + r) % 3 = (1 + (2 ^ j % 3) * ((2 * r + 1) % 3)) % 3 := by
  have hM : (2 * (3 * u + r) + 1) % 3 = (2 * r + 1) % 3 := by omega
  unfold ej
  rw [Nat.add_mod, Nat.mul_mod, hM]
  omega

/-- Intermediate divisibility criterion in terms of `2^j % 3`. -/
theorem three_dvd_ej_iff_mod {j u r : ℕ} (hr : r < 3) :
    3 ∣ ej j (3 * u + r) ↔
    (2 ^ j % 3 = 1 ∧ r = 2) ∨ (2 ^ j % 3 = 2 ∧ r = 0) := by
  rw [Nat.dvd_iff_mod_eq_zero, ej_mod_three]
  rcases Nat.even_or_odd j with hj | hj
  · rw [pow_two_mod_three_eq_one_of_even hj]
    interval_cases r <;> decide
  · rw [pow_two_mod_three_eq_two_of_odd hj]
    interval_cases r <;> decide

/-- Exactly which ternary child is divisible by 3 in `e_j`: `r = 2`
if `j` is even, `r = 0` if `j` is odd. -/
theorem three_dvd_ej_iff {j u r : ℕ} (hr : r < 3) :
    3 ∣ ej j (3 * u + r) ↔ (Even j ∧ r = 2) ∨ (Odd j ∧ r = 0) := by
  rw [three_dvd_ej_iff_mod hr]
  simp only [← even_iff_pow_two_mod_three_eq_one,
    ← odd_iff_pow_two_mod_three_eq_two]

/-- Exactly one residue `r < 3` has `3 ∣ e_j(3u+r)`. -/
theorem exists_unique_r_dvd_ej {j u : ℕ} :
    ∃! r, r < 3 ∧ 3 ∣ ej j (3 * u + r) := by
  rcases Nat.even_or_odd j with hj | hj
  · refine ⟨2, ⟨by norm_num, ?_⟩, ?_⟩
    · exact (three_dvd_ej_iff (by norm_num)).mpr (Or.inl ⟨hj, rfl⟩)
    · intro y hy
      have hy3 := (three_dvd_ej_iff hy.1).mp hy.2
      rcases hy3 with ⟨_, h2⟩ | ⟨hodd, _⟩
      · exact h2
      · exact absurd hodd (Nat.not_odd_iff_even.mpr hj)
  · refine ⟨0, ⟨by norm_num, ?_⟩, ?_⟩
    · exact (three_dvd_ej_iff (by norm_num)).mpr (Or.inr ⟨hj, rfl⟩)
    · intro y hy
      have hy3 := (three_dvd_ej_iff hy.1).mp hy.2
      rcases hy3 with ⟨heven, _⟩ | ⟨_, h0⟩
      · exact absurd heven (Nat.not_even_iff_odd.mpr hj)
      · exact h0

/-- Descent criterion L3 in general intercept form: a leaf
`P*u + Q` lies strictly below `c + 54*2^j*u` for every `u ≥ 0`
iff `P ≤ 54*2^j` and `Q < c`. Both conditions are necessary
(`u = 0` and large `u`, here `u = c+1`). -/
theorem descent_iff {j P Q c : ℕ} :
    (P ≤ 54 * 2 ^ j ∧ Q < c) ↔ ∀ u, P * u + Q < c + 54 * 2 ^ j * u := by
  constructor
  · intro h u
    have h1 : P * u ≤ (54 * 2 ^ j) * u := Nat.mul_le_mul_right u h.1
    omega
  · intro h
    have h0 := h 0
    simp at h0
    refine ⟨?_, h0⟩
    by_contra hgt
    push_neg at hgt
    have hgt' : 54 * 2 ^ j + 1 ≤ P := hgt
    have h1 := h (c + 1)
    have h2 : (54 * 2 ^ j + 1) * (c + 1) ≤ P * (c + 1) :=
      Nat.mul_le_mul_right (c + 1) hgt'
    have h3 : (54 * 2 ^ j + 1) * (c + 1)
        = (54 * 2 ^ j) * (c + 1) + (c + 1) := by ring
    omega

/-- Descent at the actual ternary children: a leaf `P*u + Q` is
below `d_j(3u+r)` for every `u ≥ 0` iff `P ≤ 54*2^j` and `Q` is
below the child intercept `7570 + (9+18r)*2^j`. -/
theorem descent_iff_children {j r P Q : ℕ} :
    (P ≤ 54 * 2 ^ j ∧ Q < 7570 + (9 + 18 * r) * 2 ^ j) ↔
    ∀ u, P * u + Q < dj j (3 * u + r) := by
  constructor
  · intro h u
    rw [children_formula]
    exact descent_iff.mp h u
  · intro h
    apply descent_iff.mpr
    intro u
    have hu := h u
    rw [children_formula] at hu
    exact hu

#print axioms children_formula
#print axioms diff_eq
#print axioms v2_eq_j
#print axioms pow_two_mod_three_cases
#print axioms even_iff_pow_two_mod_three_eq_one
#print axioms three_dvd_ej_iff
#print axioms exists_unique_r_dvd_ej
#print axioms descent_iff
#print axioms descent_iff_children

end CollatzConjecture.TernarySplitChildren
