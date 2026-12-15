import Mathlib
import Collatz.Community.Ledger.GuardOorParityPrefix

/-!
# Parity word / residue bijection for the shortcut map

Convention: `word L x` is the list of parities `x % 2, (T x) % 2, ...`
of the first `L` inputs, where `T` is the accelerated shortcut map
`GuardOorParityPrefix.T` (`x/2` if even, `(3x+1)/2` if odd).
The length-`L` word is determined by, and determines, `x mod 2^L`.
-/

namespace ParityWordResidue

open GuardOorParityPrefix

/-- Length-`L` parity word of the shortcut orbit starting at `x`. -/
def word : ℕ → ℕ → List ℕ
  | 0, _ => []
  | L + 1, x => x % 2 :: word L (T x)

theorem word_succ (L x : ℕ) : word (L + 1) x = x % 2 :: word L (T x) := rfl

theorem word_length (L x : ℕ) : (word L x).length = L := by
  induction L generalizing x with
  | zero => rfl
  | succ L ih => simp [word_succ, ih]

private theorem modEq_of_eq_add_mul {n a b : ℕ} (h : ∃ m, a = b + n * m) :
    a ≡ b [MOD n] := by
  obtain ⟨m, rfl⟩ := h
  simp [Nat.ModEq, Nat.add_mul_mod_self_left]

private theorem eq_add_of_modEq {n a b : ℕ} (h : a ≡ b [MOD n]) :
    (∃ m, a = b + n * m) ∨ (∃ m, b = a + n * m) := by
  rcases le_total b a with hle | hle
  · left
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hle).mp h.symm
    exact ⟨m, by omega⟩
  · right
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hle).mp h
    exact ⟨m, by omega⟩

/-- One shortcut step drops exactly one bit of congruence. -/
theorem T_modEq {L x y : ℕ} (h : x ≡ y [MOD 2 ^ (L + 1)]) :
    T x ≡ T y [MOD 2 ^ L] := by
  have hpar : x % 2 = y % 2 :=
    h.of_dvd (dvd_pow_self 2 (Nat.succ_ne_zero L))
  have hpow : (2:ℕ) ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
  unfold T
  by_cases hx : Even x
  · have hy : Even y := by rw [Nat.even_iff] at hx ⊢; omega
    simp only [hx, hy, ↓reduceIte]
    rcases eq_add_of_modEq h with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hpow] at hm
      apply modEq_of_eq_add_mul
      refine ⟨m, ?_⟩
      have hx2 : x = 2 * (x / 2) := by have h := Nat.div_two_mul_two_of_even hx; omega
      have hy2 : y = 2 * (y / 2) := by have h := Nat.div_two_mul_two_of_even hy; omega
      have e1 : (2 * 2 ^ L) * m = 2 * (2 ^ L * m) := by ring
      have e2 : 2 ^ L * (3 * m) = 3 * (2 ^ L * m) := by ring
      omega
    · rw [hpow] at hm
      exact (modEq_of_eq_add_mul (n := 2 ^ L) ⟨m, by
        have hx2 : x = 2 * (x / 2) := by have h := Nat.div_two_mul_two_of_even hx; omega
        have hy2 : y = 2 * (y / 2) := by have h := Nat.div_two_mul_two_of_even hy; omega
        have e1 : (2 * 2 ^ L) * m = 2 * (2 ^ L * m) := by ring
        have e2 : 2 ^ L * (3 * m) = 3 * (2 ^ L * m) := by ring
        omega⟩).symm
  · have hy : ¬ Even y := by rw [Nat.even_iff] at hx ⊢; omega
    simp only [hx, hy, ↓reduceIte]
    rcases eq_add_of_modEq h with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hpow] at hm
      apply modEq_of_eq_add_mul
      refine ⟨3 * m, ?_⟩
      have hx2 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by rw [Nat.even_iff] at hx; omega
      have hy2 : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by rw [Nat.even_iff] at hy; omega
      have e1 : (2 * 2 ^ L) * m = 2 * (2 ^ L * m) := by ring
      have e2 : 2 ^ L * (3 * m) = 3 * (2 ^ L * m) := by ring
      omega
    · rw [hpow] at hm
      exact (modEq_of_eq_add_mul (n := 2 ^ L) ⟨3 * m, by
        have hx2 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by rw [Nat.even_iff] at hx; omega
        have hy2 : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by rw [Nat.even_iff] at hy; omega
        have e1 : (2 * 2 ^ L) * m = 2 * (2 ^ L * m) := by ring
        have e2 : 2 ^ L * (3 * m) = 3 * (2 ^ L * m) := by ring
        omega⟩).symm

/-- The length-`L` parity word depends only on `x mod 2^L`. -/
theorem word_eq_of_modEq (L : ℕ) {x y : ℕ} (h : x ≡ y [MOD 2 ^ L]) :
    word L x = word L y := by
  induction L generalizing x y with
  | zero => rfl
  | succ L ih =>
    rw [word_succ, word_succ]
    have hpar : x % 2 = y % 2 :=
      h.of_dvd (dvd_pow_self 2 (Nat.succ_ne_zero L))
    rw [hpar, ih (T_modEq h)]

/-- Conversely, equal length-`L` parity words force `x ≡ y (mod 2^L)`. -/
theorem modEq_of_word_eq (L : ℕ) {x y : ℕ} (h : word L x = word L y) :
    x ≡ y [MOD 2 ^ L] := by
  induction L generalizing x y with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ L ih =>
    rw [word_succ, word_succ] at h
    obtain ⟨hpar, htail⟩ := List.cons.inj h
    have hT : T x ≡ T y [MOD 2 ^ L] := ih htail
    have hpow : (2:ℕ) ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
    unfold T at hT
    by_cases hx : Even x
    · have hy : Even y := by rw [Nat.even_iff] at hx ⊢; omega
      simp only [hx, hy, ↓reduceIte] at hT
      rcases eq_add_of_modEq hT with ⟨m, hm⟩ | ⟨m, hm⟩
      · apply modEq_of_eq_add_mul
        refine ⟨m, ?_⟩
        have hx2 : x = 2 * (x / 2) := by have h := Nat.div_two_mul_two_of_even hx; omega
        have hy2 : y = 2 * (y / 2) := by have h := Nat.div_two_mul_two_of_even hy; omega
        rw [hpow]
        have e1 : (2 * 2 ^ L) * m = 2 * (2 ^ L * m) := by ring
        have e2 : 2 ^ L * (3 * m) = 3 * (2 ^ L * m) := by ring
        omega
      · exact (modEq_of_eq_add_mul (n := 2 ^ (L + 1)) ⟨m, by
          have hx2 : x = 2 * (x / 2) := by have h := Nat.div_two_mul_two_of_even hx; omega
          have hy2 : y = 2 * (y / 2) := by have h := Nat.div_two_mul_two_of_even hy; omega
          rw [hpow]
          have e1 : (2 * 2 ^ L) * m = 2 * (2 ^ L * m) := by ring
          omega⟩).symm
    · have hy : ¬ Even y := by rw [Nat.even_iff] at hx ⊢; omega
      simp only [hx, hy, ↓reduceIte] at hT
      rcases eq_add_of_modEq hT with ⟨m, hm⟩ | ⟨m, hm⟩
      · -- 2 * Tx = 2 * Ty + 2^(L+1) m and 3 coprime to 2^(L+1).
        have h3 : (2:ℕ) ^ (L + 1) ∣ 3 * (x - y) := by
          refine ⟨m, ?_⟩
          have hx2 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by rw [Nat.even_iff] at hx; omega
          have hy2 : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by rw [Nat.even_iff] at hy; omega
          rw [hpow]
          have e1 : (2 * 2 ^ L) * m = 2 * (2 ^ L * m) := by ring
          have e2 : 2 ^ L * (3 * m) = 3 * (2 ^ L * m) := by ring
          omega
        have hcop : Nat.Coprime (2 ^ (L + 1)) 3 :=
          Nat.Coprime.pow_left _ (by decide)
        have hdvd : (2:ℕ) ^ (L + 1) ∣ x - y := hcop.dvd_of_dvd_mul_left h3
        obtain ⟨k, hk⟩ := hdvd
        exact modEq_of_eq_add_mul ⟨k, by omega⟩
      · have h3 : (2:ℕ) ^ (L + 1) ∣ 3 * (y - x) := by
          refine ⟨m, ?_⟩
          have hx2 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by rw [Nat.even_iff] at hx; omega
          have hy2 : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by rw [Nat.even_iff] at hy; omega
          rw [hpow]
          have e1 : (2 * 2 ^ L) * m = 2 * (2 ^ L * m) := by ring
          have e2 : 2 ^ L * (3 * m) = 3 * (2 ^ L * m) := by ring
          omega
        have hcop : Nat.Coprime (2 ^ (L + 1)) 3 :=
          Nat.Coprime.pow_left _ (by decide)
        have hdvd : (2:ℕ) ^ (L + 1) ∣ y - x := hcop.dvd_of_dvd_mul_left h3
        obtain ⟨k, hk⟩ := hdvd
        exact (modEq_of_eq_add_mul (n := 2 ^ (L + 1)) ⟨k, by omega⟩).symm

/-- The bijection statement: word equality iff residue equality. -/
theorem word_eq_iff_modEq (L x y : ℕ) :
    word L x = word L y ↔ x ≡ y [MOD 2 ^ L] :=
  ⟨modEq_of_word_eq L, word_eq_of_modEq L⟩

end ParityWordResidue
