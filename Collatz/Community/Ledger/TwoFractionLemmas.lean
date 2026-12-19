import Collatz.Ledger.BasinDensityBridge

/-!
# Two-fraction bookkeeping and predecessor facts (n-5fa190cbf1, Lemmas 1–2)

Lemma 1 (`sq_min_le`, `sum_le_two_mul`): for finite counts `U_i, V_i` with
`∑ U_i ≤ N`, `∑ V_i ≤ N`, `B = ∑ U_i V_i` and `M = max_i min(U_i, V_i)`:
`M² ≤ B ≤ 2·N·M`.

Lemma 2 (`pred_facts`, `two_roots`): if `e ≥ 1` and `2^e m ≡ 4 (mod 9)`, then
`b = (2^e m − 1)/3` satisfies `3b + 1 = 2^e m`, `b ≡ 1 (mod 6)`, `c = 4b + 1` is odd and
`≡ 2 (mod 3)`, `T b = 2^{e−1} m`, `T c = 2^{e+1} m`, `T² c = 2^e m`, `T³ c = T b`
(so the merge of `c` with `b` happens after three steps of `c`; `T c = 2^{e+1} m`, not `2^e m`).
For `m` coprime to 6, exactly two `e ∈ [2, 13]` have `2^e m ≡ 4 (mod 9)`.
-/

namespace CollatzConjecture.TwoFractionLemmas

open Finset

theorem sq_min_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (U V : ι → ℕ) :
    (s.sup' hs (fun i => min (U i) (V i))) ^ 2 ≤ ∑ i ∈ s, U i * V i := by
  obtain ⟨i, hi, heq⟩ := s.exists_mem_eq_sup' hs (fun i => min (U i) (V i))
  rw [heq, sq]
  calc min (U i) (V i) * min (U i) (V i) ≤ U i * V i :=
        Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
    _ ≤ ∑ j ∈ s, U j * V j := single_le_sum (f := fun j => U j * V j) (fun _ _ => Nat.zero_le _) hi

theorem mul_le_min_mul (u v : ℕ) : u * v ≤ min u v * (u + v) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h]; exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  · rw [min_eq_right h, Nat.mul_comm u v]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem sum_le_two_mul {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (U V : ι → ℕ) (N : ℕ)
    (hU : ∑ i ∈ s, U i ≤ N) (hV : ∑ i ∈ s, V i ≤ N) :
    ∑ i ∈ s, U i * V i ≤ 2 * N * s.sup' hs (fun i => min (U i) (V i)) := by
  set M := s.sup' hs (fun i => min (U i) (V i))
  calc ∑ i ∈ s, U i * V i ≤ ∑ i ∈ s, M * (U i + V i) := by
        apply sum_le_sum
        intro i hi
        exact (mul_le_min_mul _ _).trans
          (Nat.mul_le_mul_right _ (le_sup' (fun i => min (U i) (V i)) hi))
    _ = M * (∑ i ∈ s, U i + ∑ i ∈ s, V i) := by rw [← mul_sum, sum_add_distrib]
    _ ≤ M * (N + N) := Nat.mul_le_mul_left _ (Nat.add_le_add hU hV)
    _ = 2 * N * M := by ring

theorem T_odd (n : ℕ) (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  rw [if_neg (by rw [Nat.even_iff]; omega)]

theorem T_even (n : ℕ) (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  unfold shortcutStep
  rw [if_pos (Nat.even_iff.mpr h)]

theorem pred_facts (m e : ℕ) (he : 1 ≤ e) (h9 : 2 ^ e * m % 9 = 4) :
    3 * ((2 ^ e * m - 1) / 3) + 1 = 2 ^ e * m ∧
    (2 ^ e * m - 1) / 3 % 6 = 1 ∧
    (4 * ((2 ^ e * m - 1) / 3) + 1) % 2 = 1 ∧
    (4 * ((2 ^ e * m - 1) / 3) + 1) % 3 = 2 ∧
    shortcutStep ((2 ^ e * m - 1) / 3) = 2 ^ (e - 1) * m ∧
    shortcutStep (4 * ((2 ^ e * m - 1) / 3) + 1) = 2 ^ (e + 1) * m ∧
    shortcutStep^[2] (4 * ((2 ^ e * m - 1) / 3) + 1) = 2 ^ e * m ∧
    shortcutStep^[3] (4 * ((2 ^ e * m - 1) / 3) + 1) = shortcutStep ((2 ^ e * m - 1) / 3) := by
  have hp : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
  have hX : 2 ^ e * m = 2 * (2 ^ (e - 1) * m) := by rw [hp, mul_assoc]
  have hX1 : 2 ^ (e + 1) * m = 2 * (2 * (2 ^ (e - 1) * m)) := by
    rw [pow_succ, hp]; ring
  rw [hX1]
  rw [hX] at h9 ⊢
  generalize 2 ^ (e - 1) * m = Y at h9 ⊢
  have hb : shortcutStep ((2 * Y - 1) / 3) = Y := by
    rw [T_odd _ (by omega)]; omega
  have hc1 : shortcutStep (4 * ((2 * Y - 1) / 3) + 1) = 2 * (2 * Y) := by
    rw [T_odd _ (by omega)]; omega
  have hc2 : shortcutStep (2 * (2 * Y)) = 2 * Y := by
    rw [T_even _ (by omega)]; omega
  have hc3 : shortcutStep (2 * Y) = Y := by
    rw [T_even _ (by omega)]; omega
  refine ⟨by omega, by omega, by omega, by omega, hb, hc1, ?_, ?_⟩
  · rw [Function.iterate_succ_apply', Function.iterate_one, hc1, hc2]
  · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
      hc1, hc2, hc3, hb]

theorem two_roots (m : ℕ) (h2 : m % 2 = 1) (h3 : m % 3 ≠ 0) :
    ((Icc 2 13).filter (fun e => 2 ^ e * m % 9 = 4)).card = 2 := by
  have hc : ∀ e, 2 ^ e * m % 9 = (2 ^ e % 9 * (m % 9)) % 9 := fun e => Nat.mul_mod _ _ _
  simp_rw [hc]
  have hr : m % 9 = 1 ∨ m % 9 = 2 ∨ m % 9 = 4 ∨ m % 9 = 5 ∨ m % 9 = 7 ∨ m % 9 = 8 := by omega
  rcases hr with h | h | h | h | h | h <;> rw [h] <;> decide

end CollatzConjecture.TwoFractionLemmas
