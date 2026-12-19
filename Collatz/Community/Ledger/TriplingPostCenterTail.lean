import Collatz.Community.Ledger.MersenneFairBitChainClockBound
import Collatz.Community.Ledger.TriplingPostCenterMismatch

/-!
# Post-center tail: count-form stopping bound for the exponent walk

For the fair-bit chain `child` of `TriplingPostCenterMismatch`, `esc R n s` is the number of
`n`-bit strings whose chain from `s` reaches exponent `d ≥ R` before reaching the killing set
`K = {(0, z) : 0 ≤ z < 2^128}`. Main result (`esc_start_le`): `R * esc R n (4, 10) ≤ 6 * 2^n`.

Proof: an explicit potential `W(d,z) = d + d/(d+1) + a(d)·(H(d,z) + U(d,z))` with
`a(d) = 1/(d+999)^5`, `U = √(|z|/3^d)` (`MersenneFairBitChain.U`) and the valuation counter
`H(d,z) = Σ_{k<T} [2^(k+1) ∣ z] + [2^T ∣ z]`, `T = v₂(3^d - 1)` (`H = 0` at `d = 0`), satisfies
`W(child s 0) + W(child s 1) ≤ 2 W(s)` at every state with `d = 0 → z ≥ 0` outside `K`
(`W_step`), `W ≥ d` and `W ≥ 0`; then `R * esc R n s ≤ 2^n W(s)` by induction on `n` (`esc_le`),
and `W(4,10) < 6`.
-/

namespace CollatzConjecture.TriplingPostCenterTail

open Finset CollatzConjecture.MersenneFairBitChain CollatzConjecture.TriplingPostCenterMismatch

/-- The killing set `K = {(0, z) : 0 ≤ z < 2^128}`. -/
def InK (s : ℕ × ℤ) : Prop := s.1 = 0 ∧ 0 ≤ s.2 ∧ s.2 < 2 ^ 128

instance (s : ℕ × ℤ) : Decidable (InK s) := by unfold InK; infer_instance

/-- Number of `n`-bit strings whose chain from `s` reaches `d ≥ R` (within `n` bits) before `K`. -/
def esc (R : ℕ) : ℕ → ℕ × ℤ → ℕ
  | 0, s => if R ≤ s.1 then 1 else 0
  | n + 1, s => if R ≤ s.1 then 2 ^ (n + 1) else if InK s then 0
      else esc R n (child s false) + esc R n (child s true)

theorem child_eq_step (s : ℕ × ℤ) (e : Bool) : child s e = step s e := by
  rcases s with ⟨d, z⟩
  cases e <;> rcases d with _ | d <;> by_cases hz : z % 2 = 0 <;>
    simp [child, step, MersenneFairBitChain.norm, hz] <;> (try split_ifs) <;> simp_all

/-- Every child has a nonnegative offset when its exponent is `0`. -/
theorem child_good (s : ℕ × ℤ) (e : Bool) (h : (child s e).1 = 0) : 0 ≤ (child s e).2 := by
  unfold child at h ⊢
  split_ifs at h ⊢ <;> simp_all

/-! ## The valuation exponent `T(d) = v₂(3^d - 1)` -/

/-- `T d` with `3^d - 1 = 2^T · u`, `u` odd (`0` at `d = 0`). -/
noncomputable def T (d : ℕ) : ℕ :=
  if h : 1 ≤ d then Classical.choose (three_pow_sub_one_split d h) else 0

theorem T_spec (d : ℕ) (hd : 1 ≤ d) :
    ∃ u : ℤ, u % 2 = 1 ∧ (3 : ℤ) ^ d - 1 = 2 ^ T d * u ∧ 2 ^ T d ≤ 4 * d := by
  unfold T; rw [dif_pos hd]; exact Classical.choose_spec (three_pow_sub_one_split d hd)

theorem T_dvd (d : ℕ) (hd : 1 ≤ d) : (2 : ℤ) ^ T d ∣ 3 ^ d - 1 := by
  obtain ⟨u, -, he, -⟩ := T_spec d hd; exact ⟨u, he⟩

theorem T_not_dvd (d : ℕ) (hd : 1 ≤ d) : ¬ (2 : ℤ) ^ (T d + 1) ∣ 3 ^ d - 1 := by
  obtain ⟨u, hu, he, -⟩ := T_spec d hd
  rintro ⟨w, hw⟩
  rw [he, pow_succ, mul_assoc] at hw
  have := mul_left_cancel₀ (pow_ne_zero (T d) (two_ne_zero : (2 : ℤ) ≠ 0)) hw
  omega

theorem T_pos (d : ℕ) (hd : 1 ≤ d) : 1 ≤ T d := by
  obtain ⟨u, hu, he, -⟩ := T_spec d hd
  rcases Nat.eq_zero_or_pos (T d) with h | h
  · rw [h, pow_zero, one_mul] at he
    obtain ⟨t, ht⟩ := odd_pow_three d
    omega
  · exact h

theorem T_succ_le (d : ℕ) (hd : 1 ≤ d) : T d + 1 ≤ 4 * d := by
  obtain ⟨u, -, -, hb⟩ := T_spec d hd
  exact (succ_le_two_pow (T d)).trans hb

/-! ## The valuation counter `H` -/

/-- Indicator of `2^k ∣ x`. -/
def I (k : ℕ) (x : ℤ) : ℕ := if (2 : ℤ) ^ k ∣ x then 1 else 0

theorem I_le_one (k : ℕ) (x : ℤ) : I k x ≤ 1 := by unfold I; split_ifs <;> omega

/-- `H(d,z) = Σ_{k<T} [2^(k+1) ∣ z] + [2^T ∣ z]` for `d ≥ 1`, and `0` at `d = 0`. -/
noncomputable def H (s : ℕ × ℤ) : ℕ :=
  if s.1 = 0 then 0 else (∑ k ∈ range (T s.1), I (k + 1) s.2) + I (T s.1) s.2

theorem H_le (s : ℕ × ℤ) : H s ≤ 4 * s.1 := by
  unfold H
  split_ifs with h
  · omega
  · have h1 : ∑ k ∈ range (T s.1), I (k + 1) s.2 ≤ T s.1 := by
      calc ∑ k ∈ range (T s.1), I (k + 1) s.2 ≤ ∑ _k ∈ range (T s.1), 1 :=
            sum_le_sum fun k _ => I_le_one _ _
        _ = T s.1 := by simp
    have := T_succ_le s.1 (by omega)
    have := I_le_one (T s.1) s.2
    omega

theorem I_half (k : ℕ) (z : ℤ) (hz : z % 2 = 0) : I k (z / 2) = I (k + 1) z := by
  unfold I
  congr 1
  apply propext
  constructor
  · exact half_dvd hz
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [hw, pow_succ, mul_comm ((2 : ℤ) ^ k) 2, mul_assoc,
      Int.mul_ediv_cancel_left _ (by norm_num)]

theorem dvd_three_mul_sub_iff {j : ℕ} {z c : ℤ} (hc : (2 : ℤ) ^ j ∣ c) :
    (2 : ℤ) ^ j ∣ 3 * z - c ↔ (2 : ℤ) ^ j ∣ z := by
  constructor
  · intro h
    exact dvd_of_three_mul (by simpa using dvd_add h hc)
  · intro h
    exact dvd_sub (Dvd.dvd.mul_left h 3) hc

/-- The even-offset step of `H`: `H` drops by at least `1` on average. -/
theorem H_even_step (d : ℕ) (hd : 1 ≤ d) (z : ℤ) (hz : z % 2 = 0) :
    H (d, z / 2) + H (d, (3 * z - (3 ^ d - 1)) / 2) + 2 ≤ 2 * H (d, z) := by
  set c : ℤ := 3 ^ d - 1 with hcdef
  have hc1 := T_dvd d hd
  have hc2 := T_not_dvd d hd
  obtain ⟨t, ht⟩ : ∃ t, T d = t + 1 := ⟨T d - 1, by have := T_pos d hd; omega⟩
  rw [ht] at hc1 hc2
  have c2 : c % 2 = 0 := by
    have : (2 : ℤ) ∣ c := (dvd_pow_self 2 (by omega : t + 1 ≠ 0)).trans hc1
    omega
  have hy : (3 * z - c) % 2 = 0 := by omega
  have hd0 : d ≠ 0 := by omega
  simp only [H, hd0, if_false, ht]
  -- rewrite children's indicators through the parent's
  have e0 : ∀ k, I k (z / 2) = I (k + 1) z := fun k => I_half k z hz
  have e1 : ∀ k, I k ((3 * z - c) / 2) = I (k + 1) (3 * z - c) := fun k => I_half k _ hy
  have e2 : ∀ k, k + 1 ≤ t + 1 → I (k + 1) (3 * z - c) = I (k + 1) z := by
    intro k hk
    unfold I
    have : (2 : ℤ) ^ (k + 1) ∣ c := (pow_dvd_pow 2 hk).trans hc1
    simp only [dvd_three_mul_sub_iff this]
  simp only [e0, e1]
  rw [sum_range_succ, sum_range_succ, sum_range_succ']
  have hs : ∑ k ∈ range t, I (k + 1 + 1) (3 * z - c) = ∑ k ∈ range t, I (k + 1 + 1) z :=
    sum_congr rfl fun k hk => e2 (k + 1) (by simp at hk; omega)
  rw [hs]
  have h1 : I (0 + 1) z = 1 := by
    unfold I; rw [if_pos]; simpa using Int.dvd_of_emod_eq_zero hz
  -- the top terms
  have htop : I (t + 1 + 1) z + I (t + 1 + 1) (3 * z - c) ≤ I (t + 1) z := by
    unfold I
    by_cases ha : (2 : ℤ) ^ (t + 1 + 1) ∣ z
    · have hb : ¬ (2 : ℤ) ^ (t + 1 + 1) ∣ 3 * z - c := by
        intro hb
        apply hc2
        have := dvd_sub (Dvd.dvd.mul_left ha 3) hb
        simpa using this
      have : (2 : ℤ) ^ (t + 1) ∣ z := (pow_dvd_pow 2 (by omega)).trans ha
      simp [ha, hb, this]
    · by_cases hb : (2 : ℤ) ^ (t + 1 + 1) ∣ 3 * z - c
      · have : (2 : ℤ) ^ (t + 1) ∣ z :=
          (dvd_three_mul_sub_iff hc1).mp ((pow_dvd_pow 2 (by omega)).trans hb)
        simp [ha, hb, this]
      · simp only [ha, hb, if_false]; omega
  omega

/-! ## The potential -/

noncomputable def a (d : ℕ) : ℝ := 1 / ((d : ℝ) + 999) ^ 5

theorem a_pos (d : ℕ) : 0 < a d := by unfold a; positivity

theorem a_anti {d e : ℕ} (h : d ≤ e) : a e ≤ a d := by
  unfold a
  apply one_div_le_one_div_of_le (by positivity)
  have : (d : ℝ) ≤ e := by exact_mod_cast h
  gcongr

/-- `ρ · a(e) ≤ a(e+1)`. -/
theorem rho_a_le (e : ℕ) : ρ * a e ≤ a (e + 1) := by
  have hρ := rho_lt
  have hρ0 := rho_nonneg
  unfold a
  set y : ℝ := (e : ℝ) + 999 with hy
  have hy0 : 999 ≤ y := by simp [hy]
  have hcast : ((e + 1 : ℕ) : ℝ) + 999 = y + 1 := by push_cast; ring
  rw [hcast]
  have h1 : y + 1 ≤ y * (1000 / 999) := by nlinarith
  have h2 : (y + 1) ^ 5 ≤ y ^ 5 * (1000 / 999) ^ 5 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 5
  have hy5 : 0 < y ^ 5 := by positivity
  rw [mul_one_div, div_le_div_iff₀ hy5 (by positivity), one_mul]
  have : ρ * (1000 / 999) ^ 5 ≤ 1 := by
    have : (97 / 100 : ℝ) * (1000 / 999) ^ 5 ≤ 1 := by norm_num
    nlinarith [pow_pos (show (0 : ℝ) < 1000 / 999 by norm_num) 5]
  nlinarith

noncomputable def W (s : ℕ × ℤ) : ℝ :=
  (s.1 : ℝ) + (s.1 : ℝ) / ((s.1 : ℝ) + 1) + a s.1 * ((H s : ℝ) + U s)

theorem U_nonneg (s : ℕ × ℤ) : 0 ≤ U s := Real.sqrt_nonneg _

theorem W_ge (s : ℕ × ℤ) : (s.1 : ℝ) ≤ W s := by
  unfold W
  have := a_pos s.1
  have := U_nonneg s
  have : (0 : ℝ) ≤ (s.1 : ℝ) / ((s.1 : ℝ) + 1) := by positivity
  have : (0 : ℝ) ≤ a s.1 * ((H s : ℝ) + U s) := by positivity
  linarith

theorem W_nonneg (s : ℕ × ℤ) : 0 ≤ W s := le_trans (by positivity) (W_ge s)

theorem mean_U (s : ℕ × ℤ) :
    U (child s false) + U (child s true) ≤ 2 * ρ * U s + 2 := by
  have := mean_U_le' s
  have := sqrt_half_le_one
  rw [child_eq_step, child_eq_step]
  linarith

theorem H_child_le (s : ℕ × ℤ) (e : Bool) : (H (child s e) : ℝ) ≤ 4 * (child s e).1 := by
  exact_mod_cast H_le _

theorem W_zero (s : ℕ × ℤ) (h : s.1 = 0) : W s = a 0 * U s := by
  have hH : H s = 0 := by simp [H, h]
  unfold W; rw [hH, h]; simp

theorem W_one (s : ℕ × ℤ) (h : s.1 = 1) : W s = 3 / 2 + a 1 * ((H s : ℝ) + U s) := by
  unfold W; rw [h]; push_cast; ring

theorem U_big (z : ℤ) (hz : (2 : ℤ) ^ 128 ≤ z) : (1000000000000000000 : ℝ) ≤ U (0, z) := by
  have h36 : (1000000000000000000000000000000000000 : ℤ) ≤ z := le_trans (by norm_num) hz
  have hz0 : (0 : ℝ) ≤ z := by exact_mod_cast (le_trans (by norm_num) h36)
  have hc : ((1000000000000000000000000000000000000 : ℤ) : ℝ) ≤ z := by exact_mod_cast h36
  show (1000000000000000000 : ℝ) ≤ Real.sqrt (|(z : ℝ)| / (3 : ℝ) ^ (0 : ℕ))
  apply Real.le_sqrt_of_sq_le
  rw [pow_zero, div_one, abs_of_nonneg hz0]
  norm_num at hc ⊢; linarith

theorem a_zero_eq : a 0 = 1 / 995009990004999 := by unfold a; norm_num

set_option linter.constructorNameAsVariable false in
/-- The supermartingale step outside `K`. -/
theorem W_step (s : ℕ × ℤ) (hg : s.1 = 0 → 0 ≤ s.2) (hK : ¬ InK s) :
    W (child s false) + W (child s true) ≤ 2 * W s := by
  rcases s with ⟨d, z⟩
  have hmU := mean_U (d, z)
  have hρ := rho_lt
  have hρ0 := rho_nonneg
  have hU := U_nonneg (d, z)
  by_cases hz : z % 2 = 0
  · -- even offset: the exponent stays
    have f0 : (child (d, z) false).1 = d := child_even d z false hz
    have f1 : (child (d, z) true).1 = d := child_even d z true hz
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · -- d = 0, z ≥ 2^128
      have hz0 := hg rfl
      have hbig : (2 : ℤ) ^ 128 ≤ z := by unfold InK at hK; push_neg at hK; exact hK rfl hz0
      have hUb := U_big z hbig
      rw [W_zero _ f0, W_zero _ f1, W_zero (0, z) rfl]
      have h1 : (3 / 100 : ℝ) * U (0, z) ≤ (1 - ρ) * U (0, z) :=
        mul_le_mul_of_nonneg_right (by linarith) hU
      have hs : U (child (0, z) false) + U (child (0, z) true) ≤ 2 * U (0, z) := by linarith
      have := mul_le_mul_of_nonneg_left hs (a_pos 0).le
      linarith
    · -- d ≥ 1: H drops by 1 on average, U grows by at most 2·(1)
      have hH := H_even_step d hd z hz
      have c0 : child (d, z) false = (d, z / 2) := by
        ext; · exact f0
        · exact child_false_snd d hd z hz
      have c1 : child (d, z) true = (d, (3 * z - (3 ^ d - 1)) / 2) := by
        ext; · exact f1
        · rw [child_true_snd d hd z hz]; congr 1; ring
      have hH' : (H (child (d, z) false) : ℝ) + H (child (d, z) true) + 2 ≤ 2 * H (d, z) := by
        rw [c0, c1]; exact_mod_cast hH
      have ha := a_pos d
      unfold W
      rw [f0, f1]
      have : a d * (U (child (d, z) false) + U (child (d, z) true)) ≤ a d * (2 * U (d, z) + 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) ha.le
      have : a d * ((H (child (d, z) false) : ℝ) + H (child (d, z) true) + 2) ≤
          a d * (2 * H (d, z)) := mul_le_mul_of_nonneg_left hH' ha.le
      nlinarith
  · -- odd offset
    have hz1 : z % 2 = 1 := by omega
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · -- d = 0: both children at exponent 1
      have hz0 := hg rfl
      have hbig : (2 : ℤ) ^ 128 ≤ z := by unfold InK at hK; push_neg at hK; exact hK rfl hz0
      have hUb := U_big z hbig
      have f0 : (child (0, z) false).1 = 1 := by simp [child, hz]
      have f1 : (child (0, z) true).1 = 1 := by simp [child, hz]
      have h0 := H_child_le (0, z) false
      have h1 := H_child_le (0, z) true
      rw [f0] at h0; rw [f1] at h1
      norm_num at h0 h1
      have h0' : (H (child (0, z) false) : ℝ) ≤ 4 := by exact_mod_cast h0
      have h1' : (H (child (0, z) true) : ℝ) ≤ 4 := by exact_mod_cast h1
      rw [W_one _ f0, W_one _ f1, W_zero (0, z) rfl]
      have ha1 : a 1 ≤ a 0 := a_anti (by norm_num)
      have hu0 := U_nonneg (child (0, z) false)
      have hu1 := U_nonneg (child (0, z) true)
      have hH0 := Nat.cast_nonneg (α := ℝ) (H (child (0, z) false))
      have hH1 := Nat.cast_nonneg (α := ℝ) (H (child (0, z) true))
      have hsum : a 1 * (U (child (0, z) false) + U (child (0, z) true)) ≤
          a 0 * (2 * ρ * U (0, z) + 2) :=
        mul_le_mul ha1 hmU (by positivity) (a_pos 0).le
      have hHs : a 1 * ((H (child (0, z) false) : ℝ) + H (child (0, z) true)) ≤ a 0 * 8 :=
        mul_le_mul ha1 (by linarith) (by positivity) (a_pos 0).le
      have hr : (3 / 100 : ℝ) ≤ 1 - ρ := by linarith
      have hp : (3 / 100 : ℝ) * 1000000000000000000 ≤ (1 - ρ) * U (0, z) :=
        mul_le_mul hr hUb (by norm_num) (by linarith)
      have hbig2 : 3 + 10 * a 0 ≤ 2 * a 0 * ((1 - ρ) * U (0, z)) := by
        have := mul_le_mul_of_nonneg_left hp (a_pos 0).le
        rw [a_zero_eq] at this ⊢; linarith
      linarith
    · -- d ≥ 1: the exponent moves ±1
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      have f0 : (child (e + 1, z) false).1 = e + 2 := by simp [child, hz]
      have f1 : (child (e + 1, z) true).1 = e := by simp [child, hz]
      have h0 := H_child_le (e + 1, z) false
      have h1 := H_child_le (e + 1, z) true
      rw [f0] at h0; rw [f1] at h1
      have hu0 := U_nonneg (child (e + 1, z) false)
      have hu1 := U_nonneg (child (e + 1, z) true)
      have hHs : (0 : ℝ) ≤ H (e + 1, z) := by positivity
      unfold W
      rw [f0, f1]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      set x : ℝ := (e : ℝ) with hx
      have hx0 : 0 ≤ x := by simp [hx]
      have ae := a_pos e
      have ae1 := a_pos (e + 1)
      have hae2 : a (e + 2) ≤ a e := a_anti (by omega)
      have hρa := rho_a_le e
      -- U terms
      have hUt : a (e + 2) * U (child (e + 1, z) false) + a e * U (child (e + 1, z) true) ≤
          2 * a (e + 1) * U (e + 1, z) + 2 * a e := by
        have : a (e + 2) * U (child (e + 1, z) false) ≤ a e * U (child (e + 1, z) false) :=
          mul_le_mul_of_nonneg_right hae2 hu0
        have : a e * (U (child (e + 1, z) false) + U (child (e + 1, z) true)) ≤
            a e * (2 * ρ * U (e + 1, z) + 2) := mul_le_mul_of_nonneg_left hmU ae.le
        nlinarith
      -- H terms
      have hHt : a (e + 2) * (H (child (e + 1, z) false) : ℝ) + a e * H (child (e + 1, z) true) ≤
          a e * (8 * x + 8) := by
        have : a (e + 2) * (H (child (e + 1, z) false) : ℝ) ≤ a e * (4 * (x + 2)) := by
          apply mul_le_mul hae2 (by simpa [hx] using h0) (by positivity) ae.le
        have : a e * (H (child (e + 1, z) true) : ℝ) ≤ a e * (4 * x) :=
          mul_le_mul_of_nonneg_left (by simpa [hx] using h1) ae.le
        nlinarith
      -- the margin of d/(d+1)
      have hmargin : a e * (8 * x + 10) ≤ 2 / ((x + 1) * (x + 2) * (x + 3)) := by
        unfold a
        rw [← hx, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        have hy : x + 3 ≤ x + 999 := by linarith
        have p3 : (x + 1) * (x + 2) * (x + 3) ≤ (x + 999) ^ 3 := by
          have := mul_le_mul (mul_le_mul (show x + 1 ≤ x + 999 by linarith)
            (show x + 2 ≤ x + 999 by linarith) (by positivity) (by positivity)) hy
            (by positivity) (by positivity)
          nlinarith
        have p2 : 8 * x + 10 ≤ (x + 999) ^ 2 := by nlinarith
        have := mul_le_mul p2 p3 (by positivity) (by positivity)
        nlinarith [pow_pos (show (0 : ℝ) < x + 999 by linarith) 5]
      have hfrac : (x + 2) / (x + 2 + 1) + x / (x + 1) + 2 / ((x + 1) * (x + 2) * (x + 3)) =
          2 * ((x + 1) / (x + 1 + 1)) := by
        field_simp; ring
      nlinarith

/-- The count bound: `R · esc R n s ≤ 2^n · W(s)` for every state with `d = 0 → z ≥ 0`. -/
theorem esc_le (R : ℕ) (n : ℕ) (s : ℕ × ℤ) (hg : s.1 = 0 → 0 ≤ s.2) :
    (R : ℝ) * esc R n s ≤ 2 ^ n * W s := by
  induction n generalizing s with
  | zero =>
    simp only [esc, pow_zero, one_mul]
    split_ifs with h
    · have := W_ge s
      have : (R : ℝ) ≤ s.1 := by exact_mod_cast h
      push_cast; linarith
    · simpa using W_nonneg s
  | succ n ih =>
    simp only [esc]
    split_ifs with h hK
    · have := W_ge s
      have : (R : ℝ) ≤ s.1 := by exact_mod_cast h
      push_cast
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (n + 1)]
    · simpa using mul_nonneg (pow_nonneg (two_pos.le : (0 : ℝ) ≤ 2) (n + 1)) (W_nonneg s)
    · have h0 := ih (child s false) (child_good s false)
      have h1 := ih (child s true) (child_good s true)
      have hs := W_step s hg hK
      push_cast
      rw [pow_succ]
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]

theorem W_start_lt : W (4, 10) < 6 := by
  have hH : (H (4, 10) : ℝ) ≤ 16 := by exact_mod_cast H_le (4, 10)
  have hU : U (4, 10) ≤ 1 := by
    unfold U A
    rw [Real.sqrt_le_one]
    norm_num
  have ha : a 4 = 1 / 1003 ^ 5 := by unfold a; norm_num
  unfold W
  simp only [ha]
  have := U_nonneg (4, 10)
  push_cast
  nlinarith

/-- **Main result.** `R · esc R n (4,10) ≤ 6 · 2^n` for all `R, n`. -/
theorem esc_start_le (R n : ℕ) : R * esc R n (4, 10) ≤ 6 * 2 ^ n := by
  have h := esc_le R n (4, 10) (by simp)
  have h6 := W_start_lt
  have : ((R * esc R n (4, 10) : ℕ) : ℝ) ≤ ((6 * 2 ^ n : ℕ) : ℝ) := by
    push_cast
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]
  exact_mod_cast this

end CollatzConjecture.TriplingPostCenterTail
