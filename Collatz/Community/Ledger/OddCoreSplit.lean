import Mathlib

/-!
# Odd-core split of the mod-3 discrepancy of a doubling-closed set

component-sqrt §2.2 (critic-34 item 4, CONFIRMED). For `B ⊆ ℕ` closed under doubling and halving
(`B (2x) ↔ B x`) put `w_n = 1_B(n)(1[n ≡ 1 (3)] − 1/3)` and `E₃(Z) = Σ_{n ≤ Z} w_n`. Then
`6·E₃(Z) = Σ_{odd m ∈ B, m ≤ Z} [L(m)(1 − 3·1_{3∣m}) + 3·1_{L(m) odd}·χ₃(m)]`
with `L(m) = ⌊log₂(Z/m)⌋ + 1` and `χ₃` the nontrivial character mod 3.
Stated division-free: `6E₃(Z) = 6·#{n ∈ B ∩ [1,Z] : n ≡ 1 (3)} − 2·#(B ∩ [1,Z])`.
Proof: `n = 2^a·m` with `m` odd, `m ∈ B`, `0 ≤ a < L(m)`, and `n ≡ (−1)^a m (mod 3)`.
-/

namespace CollatzConjecture.Ceiling.OddCoreSplit

open Finset

/-- The nontrivial Dirichlet character mod 3, as an integer. -/
def chi3 (m : ℕ) : ℤ := if m % 3 = 1 then 1 else if m % 3 = 2 then -1 else 0

/-- `L(m) = ⌊log₂(Z/m)⌋ + 1`: the length of the 2-chain `m, 2m, 4m, …` inside `[1, Z]`. -/
def chainLen (Z m : ℕ) : ℕ := Nat.log 2 (Z / m) + 1

/-- The summand of the odd-core split. -/
def coreTerm (Z m : ℕ) : ℤ :=
  (chainLen Z m : ℤ) * (1 - 3 * (if 3 ∣ m then 1 else 0)) +
    3 * (if Odd (chainLen Z m) then 1 else 0) * chi3 m

lemma two_pow_mul_le_iff {Z m a : ℕ} (hm : 0 < m) (hmZ : m ≤ Z) :
    2 ^ a * m ≤ Z ↔ a < chainLen Z m := by
  unfold chainLen
  rw [← Nat.le_div_iff_mul_le hm, Nat.lt_succ_iff]
  have : Z / m ≠ 0 := by
    have := Nat.div_pos hmZ hm; omega
  exact (Nat.le_log_iff_pow_le (by norm_num) this).symm

lemma mem_two_pow_mul {B : ℕ → Prop} (hB : ∀ x, B (2 * x) ↔ B x) (a m : ℕ) :
    B (2 ^ a * m) ↔ B m := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ, mul_comm (2 ^ a) 2, mul_assoc, hB, ih]

lemma two_pow_mul_mod_three (a m : ℕ) :
    (2 ^ a * m) % 3 = if m % 3 = 0 then 0 else if (Even a ↔ m % 3 = 1) then 1 else 2 := by
  induction a with
  | zero => simp only [pow_zero, one_mul, Even.zero, true_iff]; split_ifs <;> omega
  | succ a ih =>
    have h3 : 2 ^ (a + 1) * m % 3 = (2 * ((2 ^ a * m) % 3)) % 3 := by
      rw [pow_succ, mul_comm (2 ^ a) 2, mul_assoc]; omega
    rw [h3, ih]
    rcases Nat.even_or_odd a with he | he
    · have he' : ¬ Even (a + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
      simp only [he, he', true_iff, false_iff]
      split_ifs <;> omega
    · have hn : ¬ Even a := Nat.not_even_iff_odd.mpr he
      have he' : Even (a + 1) := he.add_one
      simp only [hn, he', true_iff, false_iff]
      split_ifs <;> omega

lemma two_pow_mul_inj {a b m m' : ℕ} (hm : Odd m) (hm' : Odd m')
    (h : 2 ^ a * m = 2 ^ b * m') : a = b ∧ m = m' := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using h
    | succ b =>
      exfalso; rw [pow_succ] at h
      have : Even (2 ^ 0 * m) := by rw [h]; exact ⟨2 ^ b * m', by ring⟩
      simp at this; exact (Nat.not_even_iff_odd.mpr hm) this
  | succ a ih =>
    cases b with
    | zero =>
      exfalso; rw [pow_succ] at h
      have : Even (2 ^ 0 * m') := by rw [← h]; exact ⟨2 ^ a * m, by ring⟩
      simp at this; exact (Nat.not_even_iff_odd.mpr hm') this
    | succ b =>
      have h2 : 2 ^ a * m = 2 ^ b * m' := by
        rw [pow_succ, pow_succ] at h
        have : 2 * (2 ^ a * m) = 2 * (2 ^ b * m') := by linarith
        omega
      have := ih h2; omega

/-- The 2-chain of one odd core: `Σ_{a < L} (6·1[2^a m ≡ 1] − 2)`. -/
lemma chain_sum (m L : ℕ) :
    ∑ a ∈ range L, ((if (2 ^ a * m) % 3 = 1 then 6 else 0 : ℤ) - 2) =
      (L : ℤ) * (1 - 3 * (if 3 ∣ m then 1 else 0)) + 3 * (if Odd L then 1 else 0) * chi3 m := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih, two_pow_mul_mod_three]
    unfold chi3
    have hd : (3 ∣ m) ↔ m % 3 = 0 := Nat.dvd_iff_mod_eq_zero
    rcases Nat.even_or_odd L with hL | hL
    · have hL' : Odd (L + 1) := hL.add_one
      have hn : ¬ Odd L := Nat.not_odd_iff_even.mpr hL
      by_cases h0 : m % 3 = 0
      · simp [hL', hn, h0, hd]; ring
      · by_cases h1 : m % 3 = 1
        · simp [hL, hL', hn, h1, hd]; ring
        · have h2 : m % 3 = 2 := by omega
          simp [hL, hL', hn, h2, hd]; ring
    · have hL' : ¬ Odd (L + 1) := Nat.not_odd_iff_even.mpr hL.add_one
      have hn : ¬ Even L := Nat.not_even_iff_odd.mpr hL
      by_cases h0 : m % 3 = 0
      · simp [hL, hL', h0, hd]; ring
      · by_cases h1 : m % 3 = 1
        · simp [hL, hL', hn, h1, hd]; ring
        · have h2 : m % 3 = 2 := by omega
          simp [hL, hL', hn, h2, hd]; ring

/-- **Odd-core split** (component-sqrt §2.2), division-free: for `B` closed under doubling and halving,
`6·#{n ∈ B ∩ [1,Z], n ≡ 1 (3)} − 2·#(B ∩ [1,Z]) (= 6·E₃(Z))` equals
`Σ_{odd m ∈ B, m ≤ Z} [L(m)(1 − 3·1_{3∣m}) + 3·1_{L(m) odd}·χ₃(m)]`. -/
theorem odd_core_split (B : ℕ → Prop) [DecidablePred B] (hB : ∀ x, B (2 * x) ↔ B x) (Z : ℕ) :
    6 * (((Icc 1 Z).filter (fun n => B n ∧ n % 3 = 1)).card : ℤ) - 2 * ((Icc 1 Z).filter B).card =
      ∑ m ∈ (Icc 1 Z).filter (fun m => B m ∧ Odd m), coreTerm Z m := by
  set S := (Icc 1 Z).filter B
  set T := (Icc 1 Z).filter (fun m => B m ∧ Odd m)
  have hlhs : 6 * (((Icc 1 Z).filter (fun n => B n ∧ n % 3 = 1)).card : ℤ) - 2 * S.card =
      ∑ n ∈ S, ((if n % 3 = 1 then 6 else 0 : ℤ) - 2) := by
    rw [sum_sub_distrib, sum_const, ← sum_filter, sum_const, ← filter_filter]
    simp [S]; ring
  rw [hlhs]
  have hcore : ∀ m ∈ T, coreTerm Z m =
      ∑ a ∈ range (chainLen Z m), ((if (2 ^ a * m) % 3 = 1 then 6 else 0 : ℤ) - 2) := by
    intro m _; rw [chain_sum]; rfl
  rw [sum_congr rfl hcore, sum_sigma']
  symm
  refine sum_bij (fun x _ => 2 ^ x.2 * x.1) ?_ ?_ ?_ ?_
  · rintro ⟨m, a⟩ hx
    simp only [mem_sigma, T, S, mem_filter, mem_Icc, mem_range] at hx ⊢
    obtain ⟨⟨⟨h1, hZ⟩, hBm, _⟩, ha⟩ := hx
    refine ⟨⟨?_, (two_pow_mul_le_iff (by omega) hZ).mpr ha⟩, (mem_two_pow_mul hB a m).mpr hBm⟩
    have := Nat.one_le_two_pow (n := a); nlinarith
  · rintro ⟨m, a⟩ hx ⟨m', a'⟩ hx' h
    simp only [mem_sigma, T, mem_filter] at hx hx'
    obtain ⟨rfl, rfl⟩ := two_pow_mul_inj hx.1.2.2 hx'.1.2.2 h
    rfl
  · intro n hn
    simp only [S, mem_filter, mem_Icc] at hn
    obtain ⟨⟨h1, hZ⟩, hBn⟩ := hn
    obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
    have hm0 : 0 < m := hm.pos
    have hmZ : m ≤ Z := le_trans (Nat.le_mul_of_pos_left m (by positivity)) hZ
    refine ⟨⟨m, a⟩, ?_, rfl⟩
    simp only [mem_sigma, T, mem_filter, mem_Icc, mem_range]
    exact ⟨⟨⟨hm0, hmZ⟩, (mem_two_pow_mul hB a m).mp hBn, hm⟩, (two_pow_mul_le_iff hm0 hmZ).mp hZ⟩
  · rintro ⟨m, a⟩ _; rfl

end CollatzConjecture.Ceiling.OddCoreSplit
