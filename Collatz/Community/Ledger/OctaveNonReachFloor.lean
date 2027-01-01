import Collatz.Community.Ledger.ReachesOneLowerDensity

/-! # Octave floor for non-reachers (hart-threshold Layer 2, Lemma "octave floor")

Let `V k = #{n ∈ [2^k, 2^(k+1)) : n does not reach 1}`. Non-reachers are closed under `n ↦ 2n`,
so `V` is nondecreasing, and `Σ_{j<K} V j` counts the non-reachers in `[1, 2^K)`. With the landed
lower-density theorem (Mazur) this gives:

* `octave_floor_of_not_collatz`: if Collatz fails, there is `c > 0` with `c·2^k ≤ V k` for all
  large `k`;
* `collatz_of_liminf_octave_share_zero`: hence if the octave share `V k / 2^k` is
  arbitrarily small infinitely often (`liminf = 0`), both open steps hold.

Proof: `δ(2^K - 1) ≤ Σ_{j<K} V j ≤ 2^(K-L) + L·V(K-1)` for a fixed `L` with `2^L ≥ 4/δ`. -/

namespace CollatzConjecture.OctaveNonReachFloor

open Finset CollatzConjecture.AffineCriterion

/-- Non-reachers in the octave `[2^k, 2^(k+1))`. -/
noncomputable def V (k : ℕ) : ℕ :=
  ((Ico (2 ^ k) (2 ^ (k + 1))).filter fun n => reachesOneBool n = false).card

theorem rb_false_iff (n : ℕ) : reachesOneBool n = false ↔ ¬ ReachesOne n := by
  unfold reachesOneBool
  by_cases h : ReachesOne n <;> simp [h]

theorem reachesOne_double (n : ℕ) : ReachesOne (2 * n) ↔ ReachesOne n := by
  have h := reachesOne_iff_iterate 1 (2 * n)
  have e : collatzStep^[1] (2 * n) = n := by
    simp [collatzStep]
  rw [e] at h
  exact h.symm

theorem V_le_succ (k : ℕ) : V k ≤ V (k + 1) := by
  unfold V
  apply card_le_card_of_injOn (fun n => 2 * n)
  · intro n hn
    simp only [coe_filter, Set.mem_setOf_eq, mem_Ico] at hn ⊢
    refine ⟨⟨by rw [pow_succ]; omega, by rw [pow_succ, pow_succ] at *; omega⟩, ?_⟩
    rw [rb_false_iff, reachesOne_double, ← rb_false_iff]
    exact hn.2
  · intro a _ b _ h
    simp only at h
    omega

theorem V_mono : Monotone V := monotone_nat_of_le_succ V_le_succ

/-- Indicator of a positive non-reacher. -/
noncomputable def ind (n : ℕ) : ℕ := if 0 < n ∧ reachesOneBool n = false then 1 else 0

theorem V_eq_sum (k : ℕ) : V k = ∑ n ∈ Ico (2 ^ k) (2 ^ (k + 1)), ind n := by
  unfold V ind
  rw [card_filter]
  apply sum_congr rfl
  intro n hn
  have : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos k) (mem_Ico.mp hn).1
  simp [this]

theorem sum_V (K : ℕ) : ∑ j ∈ range K, V j = ∑ n ∈ range (2 ^ K), ind n := by
  induction K with
  | zero =>
    rw [pow_zero, range_one, sum_singleton, range_zero, sum_empty]
    unfold ind; simp
  | succ K ih =>
    rw [sum_range_succ, ih, V_eq_sum]
    exact sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K))

theorem sum_V_le (K : ℕ) : ∑ j ∈ range K, V j ≤ 2 ^ K := by
  rw [sum_V]
  calc ∑ n ∈ range (2 ^ K), ind n ≤ ∑ _n ∈ range (2 ^ K), 1 :=
        sum_le_sum fun n _ => by unfold ind; split_ifs <;> omega
    _ = 2 ^ K := by simp

/-- The density count of `HasPosLowerDensity` at `N = 2^K - 1`. -/
theorem density_count (K : ℕ) :
    ((range (2 ^ K - 1)).filter fun i => reachesOneBool (i + 1) = false).card =
      ∑ j ∈ range K, V j := by
  rw [sum_V, card_filter]
  have h : 2 ^ K = (2 ^ K - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  rw [h, sum_range_succ', ← h]
  simp [ind]

theorem split_bound (K L : ℕ) (hL : L ≤ K) (hK : 0 < K) :
    ∑ j ∈ range K, V j ≤ 2 ^ (K - L) + L * V (K - 1) := by
  rw [← sum_range_add_sum_Ico _ (Nat.sub_le K L)]
  apply add_le_add (sum_V_le _)
  calc ∑ j ∈ Ico (K - L) K, V j ≤ ∑ _j ∈ Ico (K - L) K, V (K - 1) :=
        sum_le_sum fun j hj => V_mono (by have := mem_Ico.mp hj; omega)
    _ = L * V (K - 1) := by rw [sum_const, Nat.card_Ico, smul_eq_mul]; congr 1; omega

/-- **Octave floor.** If Collatz fails, the non-reacher share of the octaves is bounded below. -/
theorem octave_floor_of_not_collatz (hbad : ¬ (NoNontrivialCycle ∧ NoDivergentOrbit)) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, c * 2 ^ k ≤ (V k : ℝ) := by
  obtain ⟨δ, hδ, N₀, hN⟩ := (reachesOneBool_both_pos_lower_density_of_not_collatz hbad).2
  obtain ⟨L₀, hL₀⟩ := pow_unbounded_of_one_lt (4 / δ) (by norm_num : (1 : ℝ) < 2)
  set L := L₀ + 1
  have hL1 : (1 : ℝ) ≤ L := by simp [L]
  have hLpow : 4 / δ ≤ (2 : ℝ) ^ L := hL₀.le.trans (pow_le_pow_right₀ (by norm_num) (by simp [L]))
  refine ⟨δ / L, by positivity, N₀ + L + 2, fun k hk => ?_⟩
  have hd := hN (2 ^ (k + 1) - 1) (by
    have : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    omega)
  rw [density_count] at hd
  have hs := split_bound (k + 1) L (by omega) (by omega)
  rw [show k + 1 - 1 = k by omega] at hs
  have hsR : ((∑ j ∈ range (k + 1), V j : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1 - L) + L * V k := by
    exact_mod_cast hs
  have hcast : ((2 ^ (k + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; simp
  rw [hcast] at hd
  have hsplit : (2 : ℝ) ^ (k + 1 - L) * 2 ^ L = 2 ^ (k + 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have h4 : (4 : ℝ) ≤ 2 ^ (k + 1) := by
    have : 2 ≤ k + 1 := by omega
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) this
  have hsmall : (2 : ℝ) ^ (k + 1 - L) * 4 ≤ δ * 2 ^ (k + 1) := by
    have := mul_le_mul_of_nonneg_left hLpow (by positivity : (0 : ℝ) ≤ 2 ^ (k + 1 - L) * δ)
    rw [div_eq_mul_inv] at this
    calc (2 : ℝ) ^ (k + 1 - L) * 4 = 2 ^ (k + 1 - L) * δ * (4 * δ⁻¹) := by
          field_simp
      _ ≤ 2 ^ (k + 1 - L) * δ * 2 ^ L := this
      _ = δ * 2 ^ (k + 1) := by rw [← hsplit]; ring
  have key : δ * 2 ^ k ≤ L * V k := by
    rw [pow_succ] at h4 hsmall hd
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- **`liminf` of the octave share is zero ⇒ both open steps.** -/
theorem collatz_of_liminf_octave_share_zero
    (h : ∀ c : ℝ, 0 < c → ∀ K : ℕ, ∃ k ≥ K, (V k : ℝ) < c * 2 ^ k) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  by_contra hbad
  obtain ⟨c, hc, k₀, hk⟩ := octave_floor_of_not_collatz hbad
  obtain ⟨k, hk1, hk2⟩ := h c hc k₀
  exact absurd (hk k hk1) (not_le.mpr hk2)

#print axioms octave_floor_of_not_collatz
#print axioms collatz_of_liminf_octave_share_zero

end CollatzConjecture.OctaveNonReachFloor
