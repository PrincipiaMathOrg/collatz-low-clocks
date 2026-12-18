import Collatz.Community.Ledger.LinkHelperClasses

/-!
# Shadow normal form of the link rule near `v = 1` (part lean-fa6d667f9746, note n-844de3bbf2 Lead 2)

For every `k m : ℕ`, the two arms `9 * v - 1` and `27 * v - 1` of the link rule
`G P v : P (4v - 1) → P (8v - 1)` at `v = 1 + 2^e * m` (`e ≥ 7`) shadow the orbits
of `8` and `26` into the `{1, 2}` cycle, reducing `G P v` to an explicit constant-offset
pair rule in `3`-powers:

1. `lower_odd`, `upper_odd`, `lower_even`, `upper_even`: exact affine identities for
   `shortcutStep^[7 + 2*k]` and `shortcutStep^[8 + 2*k]`.
2. `G_odd_iff`, `G_even_iff`: exact equivalences of `G P (1 + 2^e * m)` with
   `P (3^(k+4)*m + 1) → P (3^(k+5)*m + 2)` (`e = 7 + 2*k`) and
   `P (3^(k+5)*m + 2) → P (3^(k+5)*m + 1)` (`e = 8 + 2*k`).
3. `G_shift_two`: for every `e ≥ 9` and `m ≥ 1`, `G P (1 + 2^e * m) ↔ G P (1 + 2^(e - 2) * (3 * m))`.
4. `G_mod256_iff`: `(∀ v, v % 256 = 1 → 1 < v → G P v) ↔ (∀ c, 0 < c → c % 243 = 0 → P (c + 2) → P (c + 1))`.
   Also `G_mod128_iff`: `(∀ v, v % 128 = 1 → 1 < v → G P v) ↔ (∀ c, 0 < c → c % 81 = 0 → P (c + 1) → P (3 * c + 2))`.
-/

namespace CollatzConjecture.LinkShadowOne

open Function LinkHelperClasses

private theorem step_even (n : ℕ) (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  unfold shortcutStep
  rw [ite_eq_left (Nat.even_iff.mpr h)]

private theorem step_odd (n : ℕ) (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  rw [ite_eq_right (by rw [Nat.even_iff]; omega)]

private theorem step2_four_add_one (X : ℕ) : shortcutStep^[2] (4 * X + 1) = 3 * X + 1 := by
  have h1 : shortcutStep (4 * X + 1) = 6 * X + 2 := by rw [step_odd _ (by omega)]; omega
  have h2 : shortcutStep (6 * X + 2) = 3 * X + 1 := by rw [step_even _ (by omega)]; omega
  simp only [iterate_succ_apply, iterate_zero, id_eq, h1, h2]

private theorem step2_four_add_two (X : ℕ) : shortcutStep^[2] (4 * X + 2) = 3 * X + 2 := by
  have h1 : shortcutStep (4 * X + 2) = 2 * X + 1 := by rw [step_even _ (by omega)]; omega
  have h2 : shortcutStep (2 * X + 1) = 3 * X + 2 := by rw [step_odd _ (by omega)]; omega
  simp only [iterate_succ_apply, iterate_zero, id_eq, h1, h2]

private theorem lower_base (m : ℕ) :
    shortcutStep^[7] (9 * (1 + 2 ^ 7 * m) - 1) = 3 ^ 4 * m + 1 := by
  have h0 : 9 * (1 + 2 ^ 7 * m) - 1 = 1152 * m + 8 := by norm_num; omega
  have h1 : shortcutStep (1152 * m + 8) = 576 * m + 4 := by rw [step_even _ (by omega)]; omega
  have h2 : shortcutStep (576 * m + 4) = 288 * m + 2 := by rw [step_even _ (by omega)]; omega
  have h3 : shortcutStep (288 * m + 2) = 144 * m + 1 := by rw [step_even _ (by omega)]; omega
  have h4 : shortcutStep (144 * m + 1) = 216 * m + 2 := by rw [step_odd _ (by omega)]; omega
  have h5 : shortcutStep (216 * m + 2) = 108 * m + 1 := by rw [step_even _ (by omega)]; omega
  have h6 : shortcutStep (108 * m + 1) = 162 * m + 2 := by rw [step_odd _ (by omega)]; omega
  have h7 : shortcutStep (162 * m + 2) = 81 * m + 1 := by rw [step_even _ (by omega)]; omega
  rw [h0]
  simp only [iterate_succ_apply, iterate_zero, id_eq, h1, h2, h3, h4, h5, h6, h7]
  norm_num

private theorem upper_base (m : ℕ) :
    shortcutStep^[7] (27 * (1 + 2 ^ 7 * m) - 1) = 3 ^ 5 * m + 2 := by
  have h0 : 27 * (1 + 2 ^ 7 * m) - 1 = 3456 * m + 26 := by norm_num; omega
  have h1 : shortcutStep (3456 * m + 26) = 1728 * m + 13 := by rw [step_even _ (by omega)]; omega
  have h2 : shortcutStep (1728 * m + 13) = 2592 * m + 20 := by rw [step_odd _ (by omega)]; omega
  have h3 : shortcutStep (2592 * m + 20) = 1296 * m + 10 := by rw [step_even _ (by omega)]; omega
  have h4 : shortcutStep (1296 * m + 10) = 648 * m + 5 := by rw [step_even _ (by omega)]; omega
  have h5 : shortcutStep (648 * m + 5) = 972 * m + 8 := by rw [step_odd _ (by omega)]; omega
  have h6 : shortcutStep (972 * m + 8) = 486 * m + 4 := by rw [step_even _ (by omega)]; omega
  have h7 : shortcutStep (486 * m + 4) = 243 * m + 2 := by rw [step_even _ (by omega)]; omega
  rw [h0]
  simp only [iterate_succ_apply, iterate_zero, id_eq, h1, h2, h3, h4, h5, h6, h7]
  norm_num

/-- (1a) Odd-exponent lower arm identity. -/
theorem lower_odd (k m : ℕ) :
    shortcutStep^[7 + 2 * k] (9 * (1 + 2 ^ (7 + 2 * k) * m) - 1) = 3 ^ (k + 4) * m + 1 := by
  induction k generalizing m with
  | zero => exact lower_base m
  | succ k ih =>
    have he : 7 + 2 * (k + 1) = 2 + (7 + 2 * k) := by omega
    have hp : 2 ^ (7 + 2 * (k + 1)) * m = 2 ^ (7 + 2 * k) * (4 * m) := by
      rw [he, pow_add]; ring
    rw [hp, he, iterate_add_apply, ih (4 * m)]
    have h4 : 3 ^ (k + 4) * (4 * m) + 1 = 4 * (3 ^ (k + 4) * m) + 1 := by ring
    rw [h4, step2_four_add_one]
    have h3 : 3 * (3 ^ (k + 4) * m) = 3 ^ (k + 1 + 4) * m := by
      rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]; ring
    rw [h3]

/-- (1b) Odd-exponent upper arm identity. -/
theorem upper_odd (k m : ℕ) :
    shortcutStep^[7 + 2 * k] (27 * (1 + 2 ^ (7 + 2 * k) * m) - 1) = 3 ^ (k + 5) * m + 2 := by
  induction k generalizing m with
  | zero => exact upper_base m
  | succ k ih =>
    have he : 7 + 2 * (k + 1) = 2 + (7 + 2 * k) := by omega
    have hp : 2 ^ (7 + 2 * (k + 1)) * m = 2 ^ (7 + 2 * k) * (4 * m) := by
      rw [he, pow_add]; ring
    rw [hp, he, iterate_add_apply, ih (4 * m)]
    have h4 : 3 ^ (k + 5) * (4 * m) + 2 = 4 * (3 ^ (k + 5) * m) + 2 := by ring
    rw [h4, step2_four_add_two]
    have h3 : 3 * (3 ^ (k + 5) * m) = 3 ^ (k + 1 + 5) * m := by
      rw [show k + 1 + 5 = (k + 5) + 1 by omega, pow_succ]; ring
    rw [h3]

/-- (1c) Even-exponent lower arm identity. -/
theorem lower_even (k m : ℕ) :
    shortcutStep^[8 + 2 * k] (9 * (1 + 2 ^ (8 + 2 * k) * m) - 1) = 3 ^ (k + 5) * m + 2 := by
  have he : 8 + 2 * k = (7 + 2 * k) + 1 := by omega
  have hp : 2 ^ (8 + 2 * k) * m = 2 ^ (7 + 2 * k) * (2 * m) := by
    rw [he, pow_succ]; ring
  rw [hp, he, iterate_succ_apply', lower_odd k (2 * m)]
  have h2 : 3 ^ (k + 4) * (2 * m) + 1 = 2 * (3 ^ (k + 4) * m) + 1 := by ring
  rw [h2, step_odd _ (by omega)]
  have h3 : 3 ^ (k + 5) * m = 3 * (3 ^ (k + 4) * m) := by
    rw [show k + 5 = (k + 4) + 1 by omega, pow_succ]; ring
  omega

/-- (1d) Even-exponent upper arm identity. -/
theorem upper_even (k m : ℕ) :
    shortcutStep^[8 + 2 * k] (27 * (1 + 2 ^ (8 + 2 * k) * m) - 1) = 3 ^ (k + 5) * m + 1 := by
  have he : 8 + 2 * k = (7 + 2 * k) + 1 := by omega
  have hp : 2 ^ (8 + 2 * k) * m = 2 ^ (7 + 2 * k) * (2 * m) := by
    rw [he, pow_succ]; ring
  rw [hp, he, iterate_succ_apply', upper_odd k (2 * m)]
  have h2 : 3 ^ (k + 5) * (2 * m) + 2 = 2 * (3 ^ (k + 5) * m + 1) := by ring
  rw [h2, step_even _ (by omega)]
  omega

/-- (2a) Constant-offset pair rule for odd exponents `e = 7 + 2 * k`. -/
theorem G_odd_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k m : ℕ) (_hm : 1 ≤ m) :
    G P (1 + 2 ^ (7 + 2 * k) * m) ↔ (P (3 ^ (k + 4) * m + 1) → P (3 ^ (k + 5) * m + 2)) := by
  rw [G_iff hp _ (by omega), iter_iff hp (7 + 2 * k) (9 * (1 + 2 ^ (7 + 2 * k) * m) - 1),
    iter_iff hp (7 + 2 * k) (27 * (1 + 2 ^ (7 + 2 * k) * m) - 1), lower_odd, upper_odd]

/-- (2b) Constant-offset pair rule for even exponents `e = 8 + 2 * k`. -/
theorem G_even_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k m : ℕ) (_hm : 1 ≤ m) :
    G P (1 + 2 ^ (8 + 2 * k) * m) ↔ (P (3 ^ (k + 5) * m + 2) → P (3 ^ (k + 5) * m + 1)) := by
  rw [G_iff hp _ (by omega), iter_iff hp (8 + 2 * k) (9 * (1 + 2 ^ (8 + 2 * k) * m) - 1),
    iter_iff hp (8 + 2 * k) (27 * (1 + 2 ^ (8 + 2 * k) * m) - 1), lower_even, upper_even]

/-- (3) Level-2 shift equivalence: for every `e ≥ 9` and `m ≥ 1`,
`G P (1 + 2^e * m) ↔ G P (1 + 2^(e - 2) * (3 * m))`. -/
theorem G_shift_two {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (e m : ℕ) (he : 9 ≤ e) (hm : 1 ≤ m) :
    G P (1 + 2 ^ e * m) ↔ G P (1 + 2 ^ (e - 2) * (3 * m)) := by
  by_cases hpar : e % 2 = 1
  · obtain ⟨k, hk⟩ : ∃ k, e = 7 + 2 * (k + 1) := ⟨(e - 9) / 2, by omega⟩
    have he2 : e - 2 = 7 + 2 * k := by omega
    rw [he2, hk, G_odd_iff hp (k + 1) m hm, G_odd_iff hp k (3 * m) (by omega)]
    have h1 : 3 ^ (k + 1 + 4) * m = 3 ^ (k + 4) * (3 * m) := by
      rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]; ring
    have h2 : 3 ^ (k + 1 + 5) * m = 3 ^ (k + 5) * (3 * m) := by
      rw [show k + 1 + 5 = (k + 5) + 1 by omega, pow_succ]; ring
    rw [h1, h2]
  · obtain ⟨k, hk⟩ : ∃ k, e = 8 + 2 * (k + 1) := ⟨(e - 10) / 2, by omega⟩
    have he2 : e - 2 = 8 + 2 * k := by omega
    rw [he2, hk, G_even_iff hp (k + 1) m hm, G_even_iff hp k (3 * m) (by omega)]
    have h1 : 3 ^ (k + 1 + 5) * m = 3 ^ (k + 5) * (3 * m) := by
      rw [show k + 1 + 5 = (k + 5) + 1 by omega, pow_succ]; ring
    rw [h1]

/-- (4) Equivalence on `v ≡ 1 (mod 256)` with the consecutive-pair rule on `243 ∣ c`. -/
theorem G_mod256_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ v, v % 256 = 1 → 1 < v → G P v) ↔
      (∀ c, 0 < c → c % 243 = 0 → P (c + 2) → P (c + 1)) := by
  constructor
  · intro hG c hc h243
    set m := c / 243
    have hm : 1 ≤ m := by omega
    have hc_eq : c = 3 ^ 5 * m := by change c = 243 * m; omega
    have h1 := hG (1 + 2 ^ 8 * m) (by change (1 + 256 * m) % 256 = 1; omega)
      (by change 1 < 1 + 256 * m; omega)
    have h2 := (G_even_iff hp 0 m hm).mp h1
    simpa only [Nat.zero_add, ← hc_eq] using h2
  · intro hP v hv h1
    set m := v / 256
    have hm : 1 ≤ m := by omega
    have hv_eq : v = 1 + 2 ^ 8 * m := by change v = 1 + 256 * m; omega
    rw [hv_eq]
    have hstep := hP (3 ^ 5 * m) (by change 0 < 243 * m; omega)
      (by change (243 * m) % 243 = 0; omega)
    exact (G_even_iff hp 0 m hm).mpr (by simpa only [Nat.zero_add] using hstep)

/-- Companion equivalence on `v ≡ 1 (mod 128)` with `P (c + 1) → P (3 * c + 2)` for `81 ∣ c`. -/
theorem G_mod128_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ v, v % 128 = 1 → 1 < v → G P v) ↔
      (∀ c, 0 < c → c % 81 = 0 → P (c + 1) → P (3 * c + 2)) := by
  constructor
  · intro hG c hc h81
    set m := c / 81
    have hm : 1 ≤ m := by omega
    have hc_eq : c = 3 ^ 4 * m := by change c = 81 * m; omega
    have h3c : 3 * c = 3 ^ 5 * m := by rw [hc_eq]; ring
    have h1 := hG (1 + 2 ^ 7 * m) (by change (1 + 128 * m) % 128 = 1; omega)
      (by change 1 < 1 + 128 * m; omega)
    have h2 := (G_odd_iff hp 0 m hm).mp h1
    simpa only [Nat.zero_add, ← hc_eq, ← h3c] using h2
  · intro hP v hv h1
    set m := v / 128
    have hm : 1 ≤ m := by omega
    have hv_eq : v = 1 + 2 ^ 7 * m := by change v = 1 + 128 * m; omega
    rw [hv_eq]
    have hstep := hP (3 ^ 4 * m) (by change 0 < 81 * m; omega)
      (by change (81 * m) % 81 = 0; omega)
    have h3 : 3 * (3 ^ 4 * m) = 3 ^ 5 * m := by ring
    rw [h3] at hstep
    exact (G_odd_iff hp 0 m hm).mpr (by simpa only [Nat.zero_add] using hstep)

#print axioms lower_odd
#print axioms upper_odd
#print axioms lower_even
#print axioms upper_even
#print axioms G_odd_iff
#print axioms G_even_iff
#print axioms G_shift_two
#print axioms G_mod256_iff
#print axioms G_mod128_iff

end CollatzConjecture.LinkShadowOne
