import Mathlib

/-!
# Exact mod-5 distribution and sign law of the Böhm–Sontacchi cycle numerator

For a binary word `w` of length `S` with `K` odd steps (`true`), define its
Böhm–Sontacchi numerator by:
  `bohm [] = 0`,
  `bohm (false :: w) = 2 * bohm w`,
  `bohm (true :: w)  = 3 ^ (w.count true) + 2 * bohm w`.
(Equivalently, if the `true` positions are `0 ≤ t_0 < ... < t_{K-1} < S`, then
`bohm w = ∑_{i<K} 3^{K-1-i} 2^{t_i}`.)

Using zero complex numbers, zero cyclotomic fields, and zero matrices:
1. **`bohm_mod5_exact`:** Using `3 ≡ 2⁻¹ (mod 5)`,
   `2 ^ (w.count true) * 2 ^ k * bohm w ≡ 2 * pow2Sum (toNonAdj k w) (mod 5)`.
2. **`G_four_q_structure`:** The mod-5 independence polynomial 5-tuple
   `G (4 * q + 3)` has exact form `[D + C0 q, D, D, D + C3 q, D]` (so the residues
   `1, 2, 4` always coincide), and `G (4 * q + 2)` has exact form
   `[E + C0 q - X^2 * C0prev q, E, E, E + C3 q, E + C3 q]`. The two defect polynomials
   are linked by `key : (X - 1) * C3 q = X * (C0 q - X^2 * C0prev q)`.
3. **`T5_zero_sign` & `c3_sign`:** For every `q : ℕ` and `K ≤ 2 * q + 1`:
   - `0 < (-1)^K * (4 * (C0 q).coeff K - (C3 q).coeff K)`
   - For `1 ≤ K ≤ 2 * q + 1`, `0 < (-1)^K * (C3 q).coeff K`.

Note: This file makes no claim about either open Collatz step.
-/

namespace CollatzConjecture.BohmSontacchiMod5

open Finset Polynomial

/-! ## Part 1: Exact Böhm–Sontacchi numerator and mod-5 non-adjacent reduction -/

/-- Recursive Böhm–Sontacchi numerator of a binary word (`true` = odd step). -/
def bohm : List Bool → ℕ
  | [] => 0
  | false :: w => 2 * bohm w
  | true :: w => 3 ^ (w.count true) + 2 * bohm w

/-- Shifted position set `s_i = t_i + i` for a binary word, starting from offset `k`. -/
def toNonAdj (k : ℕ) : List Bool → Finset ℕ
  | [] => ∅
  | false :: w => toNonAdj (k + 1) w
  | true :: w => insert k (toNonAdj (k + 2) w)

/-- Sum of `2^s` over a finite set of indices. -/
def pow2Sum (I : Finset ℕ) : ℕ :=
  ∑ s ∈ I, 2 ^ s

lemma toNonAdj_gt (k : ℕ) : ∀ (w : List Bool) (x : ℕ), x ∈ toNonAdj k w → k ≤ x
  | [], _, h => by simp [toNonAdj] at h
  | false :: w, x, h => by
    have := toNonAdj_gt (k + 1) w x h; omega
  | true :: w, x, h => by
    simp only [toNonAdj, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact le_rfl
    · have := toNonAdj_gt (k + 2) w x h; omega

lemma toNonAdj_lt (k : ℕ) : ∀ (w : List Bool) (x : ℕ),
    x ∈ toNonAdj k w → x < k + w.length + w.count true
  | [], _, h => by simp [toNonAdj] at h
  | false :: w, x, h => by
    have ih := toNonAdj_lt (k + 1) w x h
    simp only [List.length_cons, List.count_cons_of_ne (by decide : false ≠ true)]
    omega
  | true :: w, x, h => by
    simp only [toNonAdj, Finset.mem_insert] at h
    simp only [List.length_cons, List.count_cons_self]
    rcases h with rfl | h
    · omega
    · have ih := toNonAdj_lt (k + 2) w x h; omega

lemma toNonAdj_nonAdj (k : ℕ) : ∀ (w : List Bool) (a : ℕ),
    a ∈ toNonAdj k w → a + 1 ∉ toNonAdj k w
  | [], _, h => by simp [toNonAdj] at h
  | false :: w, a, h => toNonAdj_nonAdj (k + 1) w a h
  | true :: w, a, h => by
    simp only [toNonAdj, Finset.mem_insert] at h ⊢
    rintro (h1 | h1)
    · rcases h with rfl | h
      · omega
      · have := toNonAdj_gt (k + 2) w a h; omega
    · rcases h with rfl | h
      · have := toNonAdj_gt (a + 2) w (a + 1) h1; omega
      · exact toNonAdj_nonAdj (k + 2) w a h h1

lemma toNonAdj_card (k : ℕ) : ∀ (w : List Bool), (toNonAdj k w).card = w.count true
  | [] => by simp [toNonAdj]
  | false :: w => by
    simp only [toNonAdj, List.count_cons_of_ne (by decide : false ≠ true)]
    exact toNonAdj_card (k + 1) w
  | true :: w => by
    have hnot : k ∉ toNonAdj (k + 2) w := fun h => by
      have := toNonAdj_gt (k + 2) w k h; omega
    simp only [toNonAdj, Finset.card_insert_of_notMem hnot, List.count_cons_self]
    rw [toNonAdj_card (k + 2) w]

private lemma six_pow_mod5 (n : ℕ) : (6 ^ n) % 5 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

/-- **Exact mod-5 equivalence:** `2^K * 2^k * bohm w ≡ 2 * ∑_{s ∈ toNonAdj k w} 2^s (mod 5)`. -/
theorem bohm_mod5_exact : ∀ (w : List Bool) (k : ℕ),
    (2 ^ (w.count true) * 2 ^ k * bohm w) % 5 =
      (2 * pow2Sum (toNonAdj k w)) % 5
  | [], k => by simp [bohm, toNonAdj, pow2Sum]
  | false :: w, k => by
    have ih := bohm_mod5_exact w (k + 1)
    simp only [bohm, toNonAdj, List.count_cons_of_ne (by decide : false ≠ true)]
    rw [show 2 ^ (w.count true) * 2 ^ k * (2 * bohm w) =
        2 ^ (w.count true) * 2 ^ (k + 1) * bohm w by rw [pow_succ]; ring]
    exact ih
  | true :: w, k => by
    have ih := bohm_mod5_exact w (k + 2)
    have hnot : k ∉ toNonAdj (k + 2) w := fun h => by
      have := toNonAdj_gt (k + 2) w k h; omega
    simp only [bohm, toNonAdj, List.count_cons_self, pow2Sum, Finset.sum_insert hnot]
    have hmul : 2 ^ (w.count true + 1) * 2 ^ k * (3 ^ w.count true + 2 * bohm w) =
        2 * 2 ^ k * 6 ^ w.count true + 2 ^ w.count true * 2 ^ (k + 2) * bohm w := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_pow, pow_succ, pow_succ, pow_succ]; ring
    rw [hmul, Nat.add_mod,
        show (2 * 2 ^ k * 6 ^ w.count true) % 5 = (2 * 2 ^ k) % 5 by
          rw [Nat.mul_mod, six_pow_mod5]; simp,
        ih, ← Nat.add_mod]
    congr 1; simp only [pow2Sum]; ring

/-- Special case `k = 0`: `2^K * bohm w ≡ 2 * ∑_{s ∈ toNonAdj 0 w} 2^s (mod 5)`. -/
theorem bohm_mod5_zero (w : List Bool) :
    (2 ^ (w.count true) * bohm w) % 5 = (2 * pow2Sum (toNonAdj 0 w)) % 5 := by
  simpa using bohm_mod5_exact w 0

/-! ## Part 2: Exact mod-5 independence polynomials `G m : Fin 5 → Polynomial ℤ` -/

/-- `G m r` is the polynomial whose `K`-th coefficient counts the `K`-element non-adjacent
    subsets of `range m` with `∑_{s ∈ I} 2^s ≡ r (mod 5)`. -/
noncomputable def G : ℕ → Fin 5 → Polynomial ℤ
  | 0 => fun r => if r = 0 then 1 else 0
  | 1 => fun r => if r = 0 then 1 else if r = 1 then X else 0
  | m + 2 => fun r =>
      G (m + 1) r +
        X * G m ⟨(r.val + 5 - (2 ^ (m + 1)) % 5) % 5, Nat.mod_lt _ (by norm_num)⟩

/-- Exact polynomials `C0, C3 : ℕ → Polynomial ℤ` giving the entire Fourier structure. -/
noncomputable def C0 : ℕ → Polynomial ℤ
  | 0 => 1 - X + X ^ 2
  | 1 => 1 - 2 * X + 4 * X ^ 2 - 3 * X ^ 3 + X ^ 4
  | q + 2 => (1 - X + 2 * X ^ 2) * C0 (q + 1) - X ^ 4 * C0 q

noncomputable def C3 : ℕ → Polynomial ℤ
  | 0 => -X
  | 1 => -X + X ^ 2 - 2 * X ^ 3
  | q + 2 => (1 - X + 2 * X ^ 2) * C3 (q + 1) - X ^ 4 * C3 q

private lemma pow2_mod5_cycle (k : ℕ) :
    (2 ^ (4 * k + 1)) % 5 = 2 ∧ (2 ^ (4 * k + 2)) % 5 = 4 ∧
    (2 ^ (4 * k + 3)) % 5 = 3 ∧ (2 ^ (4 * k + 4)) % 5 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h16 : (2 ^ 4) % 5 = 1 := by decide
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show 4 * (k + 1) + 1 = (4 * k + 1) + 4 by omega, pow_add, Nat.mul_mod, ih.1, h16]
    · rw [show 4 * (k + 1) + 2 = (4 * k + 2) + 4 by omega, pow_add, Nat.mul_mod, ih.2.1, h16]
    · rw [show 4 * (k + 1) + 3 = (4 * k + 3) + 4 by omega, pow_add, Nat.mul_mod, ih.2.2.1, h16]
    · rw [show 4 * (k + 1) + 4 = (4 * k + 4) + 4 by omega, pow_add, Nat.mul_mod, ih.2.2.2, h16]

private lemma G_step_of_mod (m p : ℕ) (hp : (2 ^ (m + 1)) % 5 = p) (r : Fin 5) :
    G (m + 2) r =
      G (m + 1) r + X * G m ⟨(r.val + 5 - p) % 5, Nat.mod_lt _ (by norm_num)⟩ := by
  change G (m + 1) r +
      X * G m ⟨(r.val + 5 - (2 ^ (m + 1)) % 5) % 5, Nat.mod_lt _ (by norm_num)⟩ = _
  simp only [hp]

/-- Helper `C0prev q`: equals `1` for `q = 0`, and `C0 (q - 1)` for `q ≥ 1`. -/
private noncomputable def C0prev : ℕ → Polynomial ℤ
  | 0 => 1
  | q + 1 => C0 q

theorem C0_next (q : ℕ) : C0 (q + 1) = (1 - X + 2 * X ^ 2) * C0 q - X ^ 4 * C0prev q := by
  cases q with
  | zero => simp only [C0, C0prev]; ring
  | succ k => simp only [C0, C0prev]

/-- The linking identity `(X - 1) * C3 q = X * (C0 q - X^2 * C0prev q)`. -/
theorem key : ∀ q : ℕ, (X - 1) * C3 q = X * (C0 q - X ^ 2 * C0prev q)
  | 0 => by simp only [C3, C0, C0prev]; ring
  | 1 => by simp only [C3, C0, C0prev]; ring
  | q + 2 => by
    have h1 := key (q + 1)
    have h0 := key q
    have hn := C0_next q
    simp only [C0prev] at h1
    rw [show C3 (q + 2) = (1 - X + 2 * X ^ 2) * C3 (q + 1) - X ^ 4 * C3 q from rfl,
      show C0 (q + 2) = (1 - X + 2 * X ^ 2) * C0 (q + 1) - X ^ 4 * C0 q from rfl,
      show C0prev (q + 2) = C0 (q + 1) from rfl]
    linear_combination (1 - X + 2 * X ^ 2) * h1 - X ^ 4 * h0 + X ^ 3 * hn

theorem cancel_X_sub_one {A B : Polynomial ℤ} (h : (X - 1) * A = (X - 1) * B) : A = B :=
  mul_left_cancel₀ (by simpa using X_sub_C_ne_zero (1 : ℤ)) h

/-- **Exact structure of `G (4q + 3)` and `G (4q + 2)` (no complex numbers or cyclotomic fields).**
    For every `q : ℕ`:
    - `G (4q + 3) = [D + C0 q, D, D, D + C3 q, D]`
    - `G (4q + 2) = [E + C0 q - X^2 * C0prev q, E, E, E + C3 q, E + C3 q]`. -/
theorem G_four_q_structure (q : ℕ) :
    (G (4 * q + 3) 1 = G (4 * q + 3) 2 ∧
     G (4 * q + 3) 1 = G (4 * q + 3) 4 ∧
     G (4 * q + 3) 0 - G (4 * q + 3) 1 = C0 q ∧
     G (4 * q + 3) 3 - G (4 * q + 3) 1 = C3 q) ∧
    (G (4 * q + 2) 1 = G (4 * q + 2) 2 ∧
     G (4 * q + 2) 3 = G (4 * q + 2) 4 ∧
     G (4 * q + 2) 0 - G (4 * q + 2) 1 = C0 q - X ^ 2 * C0prev q ∧
     G (4 * q + 2) 3 - G (4 * q + 2) 1 = C3 q) := by
  induction q with
  | zero =>
    have h0 : G 0 = fun r => if r = 0 then 1 else 0 := rfl
    have h1 : G 1 = fun r => if r = 0 then 1 else if r = 1 then X else 0 := rfl
    have h2 : ∀ r : Fin 5, G 2 r = G 1 r + X * G 0 ⟨(r.val + 5 - 2) % 5, by omega⟩ :=
      fun r => G_step_of_mod 0 2 (by decide) r
    have h3 : ∀ r : Fin 5, G 3 r = G 2 r + X * G 1 ⟨(r.val + 5 - 4) % 5, by omega⟩ :=
      fun r => G_step_of_mod 1 4 (by decide) r
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · simp only [Nat.mul_zero, zero_add, h3, h2, h1, h0]; norm_num
    · simp only [Nat.mul_zero, zero_add, h3, h2, h1, h0]; norm_num
    · simp only [Nat.mul_zero, zero_add, h3, h2, h1, h0, C0]; norm_num <;> ring
    · simp only [Nat.mul_zero, zero_add, h3, h2, h1, h0, C3]; norm_num <;> ring
    · simp only [Nat.mul_zero, zero_add, h2, h1, h0]; norm_num
    · simp only [Nat.mul_zero, zero_add, h2, h1, h0]; norm_num
    · simp only [Nat.mul_zero, zero_add, h2, h1, h0, C0, C0prev]; norm_num <;> ring
    · simp only [Nat.mul_zero, zero_add, h2, h1, h0, C3]; norm_num <;> ring
  | succ q ih =>
    obtain ⟨⟨ha12, ha14, ha0, ha3⟩, ⟨hb12, hb34, hb0, hb3⟩⟩ := ih
    obtain ⟨hp1, hp2, hp3, hp4⟩ := pow2_mod5_cycle q
    have hp5 : (2 ^ (4 * q + 5)) % 5 = 2 := (pow2_mod5_cycle (q + 1)).1
    have hp6 : (2 ^ (4 * q + 6)) % 5 = 4 := (pow2_mod5_cycle (q + 1)).2.1
    set m2 := 4 * q + 2
    set m3 := 4 * q + 3
    have s4 : ∀ r : Fin 5,
        G (4 * q + 4) r = G m3 r + X * G m2 ⟨(r.val + 5 - 3) % 5, by omega⟩ :=
      fun r => G_step_of_mod m2 3 hp3 r
    have s5 : ∀ r : Fin 5,
        G (4 * q + 5) r = G (4 * q + 4) r + X * G m3 ⟨(r.val + 5 - 1) % 5, by omega⟩ :=
      fun r => G_step_of_mod m3 1 hp4 r
    have s6 : ∀ r : Fin 5,
        G (4 * (q + 1) + 2) r = G (4 * q + 5) r + X * G (4 * q + 4) ⟨(r.val + 5 - 2) % 5, by omega⟩ :=
      fun r => G_step_of_mod (4 * q + 4) 2 hp5 r
    have s7 : ∀ r : Fin 5,
        G (4 * (q + 1) + 3) r = G (4 * (q + 1) + 2) r + X * G (4 * q + 5) ⟨(r.val + 5 - 4) % 5, by omega⟩ :=
      fun r => G_step_of_mod (4 * q + 5) 4 hp6 r
    set D := G m3 1
    set E := G m2 1
    have g3_0 : G m3 0 = D + C0 q := by linear_combination ha0
    have g3_1 : G m3 1 = D := rfl
    have g3_2 : G m3 2 = D := ha12.symm
    have g3_3 : G m3 3 = D + C3 q := by linear_combination ha3
    have g3_4 : G m3 4 = D := ha14.symm
    have g2_0 : G m2 0 = E + (C0 q - X ^ 2 * C0prev q) := by linear_combination hb0
    have g2_1 : G m2 1 = E := rfl
    have g2_2 : G m2 2 = E := hb12.symm
    have g2_3 : G m2 3 = E + C3 q := by linear_combination hb3
    have g2_4 : G m2 4 = E + C3 q := by rw [← hb34]; linear_combination hb3
    have hC0_next := C0_next q
    have hk := key q
    have h4_0 : G (4 * q + 4) 0 = D + C0 q + X * E := by rw [s4 0]; simpa [g3_0, g2_2]
    have h4_1 : G (4 * q + 4) 1 = D + X * (E + C3 q) := by rw [s4 1]; simpa [g2_3]
    have h4_2 : G (4 * q + 4) 2 = D + X * (E + C3 q) := by rw [s4 2]; simpa [g2_4]
    have h4_3 : G (4 * q + 4) 3 = D + C3 q + X * (E + (C0 q - X ^ 2 * C0prev q)) := by
      rw [s4 3]; simpa [g3_3, g2_0]
    have h4_4 : G (4 * q + 4) 4 = D + X * E := by rw [s4 4]; simpa [g3_4, g2_1]
    have h5_0 : G (4 * q + 5) 0 = G (4 * q + 4) 0 + X * D := by rw [s5 0]; simpa [g3_4]
    have h5_1 : G (4 * q + 5) 1 = G (4 * q + 4) 1 + X * (D + C0 q) := by rw [s5 1]; simpa [g3_0]
    have h5_2 : G (4 * q + 5) 2 = G (4 * q + 4) 2 + X * D := by rw [s5 2]; simpa [g3_1]
    have h5_3 : G (4 * q + 5) 3 = G (4 * q + 4) 3 + X * D := by rw [s5 3]; simpa [g3_2]
    have h5_4 : G (4 * q + 5) 4 = G (4 * q + 4) 4 + X * (D + C3 q) := by rw [s5 4]; simpa [g3_3]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [s7 1, s7 2, s6 1, s6 2]
      simp only [Fin.val_one, Fin.val_two]
      change (G (4 * q + 5) 1 + X * G (4 * q + 4) 4) + X * G (4 * q + 5) 2 =
             (G (4 * q + 5) 2 + X * G (4 * q + 4) 0) + X * G (4 * q + 5) 3
      rw [h5_1, h5_2, h5_3, h4_0, h4_1, h4_2, h4_3, h4_4]; linear_combination X * hk
    · rw [s7 1, s7 4, s6 1, s6 4]
      simp only [Fin.val_one, show (4 : Fin 5).val = 4 from rfl]
      change (G (4 * q + 5) 1 + X * G (4 * q + 4) 4) + X * G (4 * q + 5) 2 =
             (G (4 * q + 5) 4 + X * G (4 * q + 4) 2) + X * G (4 * q + 5) 0
      rw [h5_0, h5_1, h5_2, h5_4, h4_0, h4_1, h4_2, h4_4]; ring
    · rw [s7 0, s7 1, s6 0, s6 1]
      simp only [Fin.val_zero, Fin.val_one]
      change ((G (4 * q + 5) 0 + X * G (4 * q + 4) 3) + X * G (4 * q + 5) 1) -
             ((G (4 * q + 5) 1 + X * G (4 * q + 4) 4) + X * G (4 * q + 5) 2) = C0 (q + 1)
      rw [h5_0, h5_1, h5_2, h4_0, h4_1, h4_2, h4_3, h4_4, hC0_next]; ring
    · rw [s7 3, s7 1, s6 3, s6 1]
      simp only [Fin.val_one, show (3 : Fin 5).val = 3 from rfl]
      change ((G (4 * q + 5) 3 + X * G (4 * q + 4) 1) + X * G (4 * q + 5) 4) -
             ((G (4 * q + 5) 1 + X * G (4 * q + 4) 4) + X * G (4 * q + 5) 2) = C3 (q + 1)
      rw [h5_1, h5_2, h5_3, h5_4, h4_1, h4_2, h4_3, h4_4]
      apply cancel_X_sub_one
      rw [key (q + 1)]
      rw [show C0prev (q + 1) = C0 q from rfl]
      linear_combination (X ^ 2 - X + 1) * hk - X * hC0_next
    · rw [s6 1, s6 2]
      simp only [Fin.val_one, Fin.val_two]
      change G (4 * q + 5) 1 + X * G (4 * q + 4) 4 = G (4 * q + 5) 2 + X * G (4 * q + 4) 0
      rw [h5_1, h5_2, h4_0, h4_1, h4_2, h4_4]; ring
    · rw [s6 3, s6 4]
      simp only [show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]
      change G (4 * q + 5) 3 + X * G (4 * q + 4) 1 = G (4 * q + 5) 4 + X * G (4 * q + 4) 2
      rw [h5_3, h5_4, h4_1, h4_2, h4_3, h4_4]
      linear_combination (-1 : Polynomial ℤ) * hk
    · rw [s6 0, s6 1]
      simp only [Fin.val_zero, Fin.val_one]
      change (G (4 * q + 5) 0 + X * G (4 * q + 4) 3) -
             (G (4 * q + 5) 1 + X * G (4 * q + 4) 4) = C0 (q + 1) - X ^ 2 * C0prev (q + 1)
      rw [h5_0, h5_1, h4_0, h4_1, h4_3, h4_4, hC0_next]; simp only [C0prev]; ring
    · rw [s6 3, s6 1]
      simp only [Fin.val_one, show (3 : Fin 5).val = 3 from rfl]
      change (G (4 * q + 5) 3 + X * G (4 * q + 4) 1) -
             (G (4 * q + 5) 1 + X * G (4 * q + 4) 4) = C3 (q + 1)
      rw [h5_1, h5_3, h4_1, h4_3, h4_4]
      apply cancel_X_sub_one
      rw [key (q + 1)]
      rw [show C0prev (q + 1) = C0 q from rfl]
      linear_combination (X ^ 2 - X + 1) * hk - X * hC0_next

/-- Immediate corollary: in `G (4q + 3)`, the three ordinary nonzero classes coincide. -/
theorem G_four_q_add_three_ordinary_eq (q : ℕ) :
    G (4 * q + 3) 1 = G (4 * q + 3) 2 ∧ G (4 * q + 3) 1 = G (4 * q + 3) 4 :=
  ⟨(G_four_q_structure q).1.1, (G_four_q_structure q).1.2.1⟩

/-! ## Part 3: Exact sign laws via the 2-step recurrence `Htilde` and `C3tilde` -/

/-- `Htilde q = (4 * C0 q - C3 q).comp (-X)`. -/
noncomputable def Htilde : ℕ → Polynomial ℤ
  | 0 => 4 + 3 * X + 4 * X ^ 2
  | 1 => 4 + 7 * X + 15 * X ^ 2 + 10 * X ^ 3 + 4 * X ^ 4
  | q + 2 => (1 + X + 2 * X ^ 2) * Htilde (q + 1) - X ^ 4 * Htilde q

/-- `C3tilde q = (C3 q).comp (-X)`. -/
noncomputable def C3tilde : ℕ → Polynomial ℤ
  | 0 => X
  | 1 => X + X ^ 2 + 2 * X ^ 3
  | q + 2 => (1 + X + 2 * X ^ 2) * C3tilde (q + 1) - X ^ 4 * C3tilde q

/-- `Htilde q` equals `(4 * C0 q - C3 q).comp (-X)`. -/
theorem Htilde_eq_comp : ∀ q : ℕ, Htilde q = (4 * C0 q - C3 q).comp (-X)
  | 0 => by
    simp only [Htilde, C0, C3, sub_comp, add_comp, mul_comp, pow_comp, ofNat_comp, one_comp, X_comp, neg_comp]
    ring
  | 1 => by
    simp only [Htilde, C0, C3, sub_comp, add_comp, mul_comp, pow_comp, ofNat_comp, one_comp, X_comp, neg_comp]
    ring
  | q + 2 => by
    simp only [Htilde, C0, C3]
    rw [Htilde_eq_comp (q + 1), Htilde_eq_comp q]
    simp only [sub_comp, add_comp, mul_comp, pow_comp, ofNat_comp, one_comp, X_comp]
    ring

/-- `C3tilde q` equals `(C3 q).comp (-X)`. -/
theorem C3tilde_eq_comp : ∀ q : ℕ, C3tilde q = (C3 q).comp (-X)
  | 0 => by
    simp only [C3tilde, C3, neg_comp, X_comp]
    ring
  | 1 => by
    simp only [C3tilde, C3, sub_comp, add_comp, mul_comp, pow_comp, neg_comp, ofNat_comp, X_comp]
    ring
  | q + 2 => by
    simp only [C3tilde, C3]
    rw [C3tilde_eq_comp (q + 1), C3tilde_eq_comp q]
    simp only [sub_comp, add_comp, mul_comp, pow_comp, ofNat_comp, one_comp, X_comp]
    ring

private lemma rec_step_coeff (f : ℕ → Polynomial ℤ)
    (hrec : ∀ q, f (q + 2) = (1 + X + 2 * X ^ 2) * f (q + 1) - X ^ 4 * f q) (q m : ℕ) :
    (f (q + 2)).coeff m =
      (f (q + 1)).coeff m +
      (if 1 ≤ m then (f (q + 1)).coeff (m - 1) else 0) +
      2 * (if 2 ≤ m then (f (q + 1)).coeff (m - 2) else 0) -
      (if 4 ≤ m then (f q).coeff (m - 4) else 0) := by
  have e : (1 + X + 2 * X ^ 2) * f (q + 1) =
      f (q + 1) + X ^ 1 * f (q + 1) + C 2 * (X ^ 2 * f (q + 1)) := by
    rw [show (C (2 : ℤ)) = (2 : Polynomial ℤ) by simp]; ring
  rw [hrec q, coeff_sub, e, coeff_add, coeff_add, coeff_C_mul, coeff_X_pow_mul',
    coeff_X_pow_mul', coeff_X_pow_mul']

/-- Coefficientwise nonnegativity and shift domination for any sequence obeying
    `f (q+2) = (1 + X + 2X^2) * f (q+1) - X^4 * f q`. -/
lemma rec_coeff_nonneg_and_dom (f : ℕ → Polynomial ℤ)
    (hrec : ∀ q, f (q + 2) = (1 + X + 2 * X ^ 2) * f (q + 1) - X ^ 4 * f q)
    (h0_nn : ∀ m, 0 ≤ (f 0).coeff m)
    (h1_nn : ∀ m, 0 ≤ (f 1).coeff m)
    (h1_dom : ∀ m, (f 0).coeff m ≤ (f 1).coeff (m + 2)) :
    ∀ q, (∀ m, 0 ≤ (f q).coeff m) ∧
      (∀ m, (f q).coeff m ≤ (f (q + 1)).coeff (m + 2))
  | 0 => ⟨h0_nn, h1_dom⟩
  | q + 1 => by
    obtain ⟨hq_nn, hq_dom⟩ := rec_coeff_nonneg_and_dom f hrec h0_nn h1_nn h1_dom q
    have hq1_nn : ∀ m, 0 ≤ (f (q + 1)).coeff m := by
      intro m
      rcases lt_or_ge m 2 with hm | hm
      · cases q with
        | zero => exact h1_nn m
        | succ q' =>
          have hs := rec_step_coeff f hrec q' m
          simp only [show ¬(4 ≤ m) by omega, ↓reduceIte, sub_zero] at hs
          rw [hs]
          have h1 := hq_nn m
          split_ifs <;> linarith [hq_nn (m - 1), hq_nn (m - 2)]
      · have hd := hq_dom (m - 2)
        rw [show m - 2 + 2 = m by omega] at hd
        linarith [hq_nn (m - 2)]
    refine ⟨hq1_nn, ?_⟩
    intro m
    rw [rec_step_coeff f hrec q (m + 2)]
    have h_a : 0 ≤ (f (q + 1)).coeff (m + 2) := hq1_nn _
    have h_b : 0 ≤ (if 1 ≤ m + 2 then (f (q + 1)).coeff (m + 2 - 1) else 0) := by
      split_ifs <;> first | exact hq1_nn _ | exact le_rfl
    have h_c : (if 2 ≤ m + 2 then (f (q + 1)).coeff (m + 2 - 2) else 0) = (f (q + 1)).coeff m := by
      simp [show 2 ≤ m + 2 by omega]
    have h_d : (if 4 ≤ m + 2 then (f q).coeff (m + 2 - 4) else 0) ≤ (f (q + 1)).coeff m := by
      split_ifs with h4
      · have hd := hq_dom (m - 2)
        rw [show m - 2 + 2 = m by omega] at hd
        rw [show m + 2 - 4 = m - 2 by omega]
        exact hd
      · exact hq1_nn m
    rw [h_c]; linarith

private lemma Htilde_coeff_eval_0 (k : ℕ) :
    (Htilde 0).coeff k = if k = 0 then 4 else if k = 1 then 3 else if k = 2 then 4 else 0 := by
  rcases k with _ | _ | _ | _ | _ | k <;> simp [Htilde, coeff_X, coeff_X_pow]

private lemma Htilde_coeff_eval_1 (k : ℕ) :
    (Htilde 1).coeff k =
      if k = 0 then 4 else if k = 1 then 7 else if k = 2 then 15 else
      if k = 3 then 10 else if k = 4 then 4 else 0 := by
  rcases k with _ | _ | _ | _ | _ | k <;> simp [Htilde, coeff_X, coeff_X_pow]

private lemma C3tilde_coeff_eval_0 (k : ℕ) :
    (C3tilde 0).coeff k = if k = 1 then 1 else 0 := by
  rcases k with _ | _ | k <;> simp [C3tilde, coeff_X]

private lemma C3tilde_coeff_eval_1 (k : ℕ) :
    (C3tilde 1).coeff k =
      if k = 1 then 1 else if k = 2 then 1 else if k = 3 then 2 else 0 := by
  rcases k with _ | _ | _ | _ | k <;> simp [C3tilde, coeff_X, coeff_X_pow]

/-- Strict positivity of `Htilde q` on `0 ≤ m ≤ 2 * q + 1`. -/
theorem Htilde_coeff_pos (q m : ℕ) (hm : m ≤ 2 * q + 1) : 0 < (Htilde q).coeff m := by
  have hd := rec_coeff_nonneg_and_dom Htilde (fun _ => rfl)
    (fun k => by rw [Htilde_coeff_eval_0]; split_ifs <;> omega)
    (fun k => by rw [Htilde_coeff_eval_1]; split_ifs <;> omega)
    (fun k => by rw [Htilde_coeff_eval_0, Htilde_coeff_eval_1]; split_ifs <;> omega)
  induction q generalizing m with
  | zero => rw [Htilde_coeff_eval_0]; split_ifs <;> omega
  | succ q ih =>
    rcases lt_or_ge m 2 with hm2 | hm2
    · cases q with
      | zero => rw [Htilde_coeff_eval_1]; split_ifs <;> omega
      | succ q' =>
        have hs := rec_step_coeff Htilde (fun _ => rfl) q' m
        simp only [show ¬(4 ≤ m) by omega, ↓reduceIte, sub_zero] at hs
        rw [hs]
        have hp : 0 < (Htilde (q' + 1)).coeff m := ih m (by omega)
        have h1 : 0 ≤ (if 1 ≤ m then (Htilde (q' + 1)).coeff (m - 1) else 0) := by
          split_ifs <;> first | exact (hd (q' + 1)).1 _ | exact le_rfl
        have h2 : 0 ≤ (if 2 ≤ m then (Htilde (q' + 1)).coeff (m - 2) else 0) := by
          split_ifs <;> first | exact (hd (q' + 1)).1 _ | exact le_rfl
        linarith
    · have hdom := (hd q).2 (m - 2)
      rw [show m - 2 + 2 = m by omega] at hdom
      linarith [ih (m - 2) (by omega)]

/-- Strict positivity of `C3tilde q` on `1 ≤ m ≤ 2 * q + 1`. -/
theorem C3tilde_coeff_pos (q m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ 2 * q + 1) :
    0 < (C3tilde q).coeff m := by
  have hd := rec_coeff_nonneg_and_dom C3tilde (fun _ => rfl)
    (fun k => by rw [C3tilde_coeff_eval_0]; split_ifs <;> omega)
    (fun k => by rw [C3tilde_coeff_eval_1]; split_ifs <;> omega)
    (fun k => by rw [C3tilde_coeff_eval_0, C3tilde_coeff_eval_1]; split_ifs <;> omega)
  induction q generalizing m with
  | zero => rw [C3tilde_coeff_eval_0]; split_ifs <;> omega
  | succ q ih =>
    rcases lt_or_ge m 3 with hm3 | hm3
    · cases q with
      | zero => rw [C3tilde_coeff_eval_1]; split_ifs <;> omega
      | succ q' =>
        have hs := rec_step_coeff C3tilde (fun _ => rfl) q' m
        simp only [show ¬(4 ≤ m) by omega, ↓reduceIte, sub_zero] at hs
        rw [hs]
        have hp : 0 < (C3tilde (q' + 1)).coeff m := ih m h1 (by omega)
        have h_1 : 0 ≤ (if 1 ≤ m then (C3tilde (q' + 1)).coeff (m - 1) else 0) := by
          split_ifs <;> first | exact (hd (q' + 1)).1 _ | exact le_rfl
        have h_2 : 0 ≤ (if 2 ≤ m then (C3tilde (q' + 1)).coeff (m - 2) else 0) := by
          split_ifs <;> first | exact (hd (q' + 1)).1 _ | exact le_rfl
        linarith
    · have hdom := (hd q).2 (m - 2)
      rw [show m - 2 + 2 = m by omega] at hdom
      linarith [ih (m - 2) (by omega) (by omega)]

/-- **Exact Sign Law for `T_5(0)`:** `(-1)^K * (4 * c0 - c3) > 0` for all `K ≤ 2q + 1`. -/
theorem T5_zero_sign (q K : ℕ) (hK : K ≤ 2 * q + 1) :
    0 < (-1 : ℤ) ^ K * (4 * (C0 q).coeff K - (C3 q).coeff K) := by
  have hpos := Htilde_coeff_pos q K hK
  rw [Htilde_eq_comp, show (-X : Polynomial ℤ) = C (-1) * X by simp, comp_C_mul_X_coeff,
    coeff_sub, show (4 : Polynomial ℤ) * C0 q = C 4 * C0 q by simp, coeff_C_mul] at hpos
  rw [mul_comm]; exact hpos

/-- **Exact Sign Law for `A_5(2^S) - A_5(others)`:** `(-1)^K * c3 > 0` for all `1 ≤ K ≤ 2q + 1`. -/
theorem c3_sign (q K : ℕ) (h1 : 1 ≤ K) (hK : K ≤ 2 * q + 1) :
    0 < (-1 : ℤ) ^ K * (C3 q).coeff K := by
  have hpos := C3tilde_coeff_pos q K h1 hK
  rw [C3tilde_eq_comp, show (-X : Polynomial ℤ) = C (-1) * X by simp, comp_C_mul_X_coeff] at hpos
  rw [mul_comm]; exact hpos

end CollatzConjecture.BohmSontacchiMod5
