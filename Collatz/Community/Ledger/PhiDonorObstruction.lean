import Mathlib

set_option maxHeartbeats 8000000

namespace CollatzConjecture.PhiDonorObstruction

/-- Shortcut Collatz step: halve even numbers, `(3n+1)/2` on odd numbers.
This is `T` from notes n-203fe94229: `T(2m) = m`, `T(2m+1) = 3m+2`. -/
def step (n : ℕ) : ℕ := if Even n then n / 2 else (3 * n + 1) / 2

lemma step_even_form (m : ℕ) : step (2 * m) = m := by
  rw [step, if_pos ⟨m, by ring⟩]
  exact Nat.mul_div_cancel_left m (by norm_num)

lemma step_odd_form (m : ℕ) : step (2 * m + 1) = 3 * m + 2 := by
  rw [step, if_neg (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩)]
  omega

lemma step_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ step x := by
  by_cases h : Even x
  · obtain ⟨m, rfl⟩ := h
    rw [← two_mul, step_even_form]
    omega
  · have hodd : Odd x := Nat.not_even_iff_odd.mp h
    obtain ⟨m, rfl⟩ := hodd
    rw [step_odd_form]
    omega

lemma step_one : step 1 = 2 := by simpa using step_odd_form 0

lemma step_two : step 2 = 1 := by simpa using step_even_form 1

/-- Number of odd values among the first `t` iterates of `step` at `x`
(values at times `0, …, t-1`). -/
def oddCount : ℕ → ℕ → ℕ
  | _, 0 => 0
  | x, t + 1 => (if x % 2 = 1 then 1 else 0) + oddCount (step x) t

lemma oddCount_zero (x : ℕ) : oddCount x 0 = 0 := by simp [oddCount]

lemma oddCount_succ (x t : ℕ) :
    oddCount x (t + 1) = (if x % 2 = 1 then 1 else 0) + oddCount (step x) t := by
  simp [oddCount]

lemma oddCount_add (x a b : ℕ) :
    oddCount x (a + b) = oddCount x a + oddCount (step^[a] x) b := by
  induction a generalizing x with
  | zero => simp [oddCount_zero]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 from by omega, oddCount_succ, ih,
      oddCount_succ, Function.iterate_succ_apply, add_assoc]

/-- `A(x, t) = 2·o(x,t) − t = o − e` along the first `t` steps (notes n-203fe94229). -/
def Aexp (x t : ℕ) : ℤ := 2 * (oddCount x t : ℤ) - (t : ℤ)

/-- `Phi(x, t) = 2^{A(x,t)} · x` in `ℝ`. -/
noncomputable def Phi (x t : ℕ) : ℝ := (2 : ℝ) ^ Aexp x t * (x : ℝ)

lemma phi_step (x t : ℕ) (hx : 1 ≤ x) :
    Phi x (t + 1) = Phi (step x) t *
      (if x % 2 = 1 then 4 * (x : ℝ) / (3 * (x : ℝ) + 1) else 1) := by
  by_cases h2 : x % 2 = 1
  · obtain ⟨m, rfl⟩ := Nat.odd_iff.mpr h2
    have hstep : step (2 * m + 1) = 3 * m + 2 := step_odd_form m
    have hoc : oddCount (2 * m + 1) (t + 1) = 1 + oddCount (3 * m + 2) t := by
      rw [oddCount_succ, if_pos (by omega : (2 * m + 1) % 2 = 1), hstep]
    have hae : Aexp (2 * m + 1) (t + 1) = Aexp (3 * m + 2) t + 1 := by
      unfold Aexp
      rw [hoc]
      push_cast
      ring
    have hz1 : (2 : ℝ) ^ (Aexp (3 * m + 2) t + 1) = (2 : ℝ) ^ Aexp (3 * m + 2) t * 2 := by
      rw [zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num), zpow_one]
    unfold Phi
    rw [hae, hstep, if_pos (by omega : (2 * m + 1) % 2 = 1), hz1]
    have hne : (3 : ℝ) * (2 * (m : ℝ) + 1) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · have h2' : x % 2 = 0 := by omega
    obtain ⟨m, rfl⟩ : Even x := Nat.even_iff.mpr h2'
    have hstep : step (m + m) = m := by
      rw [← two_mul]
      exact step_even_form m
    have hoc : oddCount (m + m) (t + 1) = oddCount m t := by
      rw [oddCount_succ, if_neg (by omega : ¬ (m + m) % 2 = 1), hstep, zero_add]
    have hae : Aexp (m + m) (t + 1) = Aexp m t - 1 := by
      unfold Aexp
      rw [hoc]
      push_cast
      ring
    have hz : ∀ z : ℤ, (2 : ℝ) ^ (z - 1) * 2 = (2 : ℝ) ^ z := by
      intro z
      have h := zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num) (z - 1) 1
      rw [zpow_one] at h
      have hz1' : z - 1 + 1 = z := by ring
      rw [hz1'] at h
      exact h.symm
    unfold Phi
    rw [hae, hstep, if_neg (by omega : ¬ (m + m) % 2 = 1), mul_one]
    push_cast
    calc (2 : ℝ) ^ (Aexp m t - 1) * ((m : ℝ) + (m : ℝ))
        = ((2 : ℝ) ^ (Aexp m t - 1) * 2) * (m : ℝ) := by ring
      _ = (2 : ℝ) ^ Aexp m t * (m : ℝ) := by rw [hz]

lemma phi_ge_one {x t : ℕ} (hx : 1 ≤ x) (h : step^[t] x = 1) : 1 ≤ Phi x t := by
  induction t generalizing x with
  | zero =>
    have hx1 : x = 1 := h
    have hphi0 : Phi x 0 = 1 := by simp [Phi, Aexp, oddCount_zero, hx1]
    linarith
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    have hx' : 1 ≤ step x := step_pos hx
    have ih' := ih hx' h
    rw [phi_step x t hx]
    by_cases h2 : x % 2 = 1
    · rw [if_pos h2]
      have hr : (1 : ℝ) ≤ 4 * (x : ℝ) / (3 * (x : ℝ) + 1) := by
        rw [one_le_div (by positivity : (0 : ℝ) < 3 * (x : ℝ) + 1)]
        have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
        linarith
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ Phi (step x) t * (4 * (x : ℝ) / (3 * (x : ℝ) + 1)) :=
          mul_le_mul ih' hr zero_le_one (zero_le_one.trans ih')
    · rw [if_neg h2, mul_one]
      exact ih'

lemma phi_ge_one_form {x t : ℕ} (hx : 1 ≤ x) (h : step^[t] x = 1) :
    (1 : ℝ) ≤ (2 : ℝ) ^ Aexp x t * (x : ℝ) := phi_ge_one hx h

lemma phi_upper {x t : ℕ} (hx : 1 ≤ x) (h : step^[t] x = 1) :
    Phi x t ≤ (4 / 3 : ℝ) ^ oddCount x t ∧
      (0 < oddCount x t → Phi x t < (4 / 3 : ℝ) ^ oddCount x t) := by
  induction t generalizing x with
  | zero =>
    have hx1 : x = 1 := h
    have hphi0 : Phi x 0 = 1 := by simp [Phi, Aexp, oddCount_zero, hx1]
    have hpow0 : (4 / 3 : ℝ) ^ oddCount x 0 = 1 := by
      rw [oddCount_zero, pow_zero]
    constructor
    · linarith
    · intro hh
      rw [oddCount_zero] at hh
      exact absurd hh (lt_irrefl 0)
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    have hx' : 1 ≤ step x := step_pos hx
    obtain ⟨ihle, ihlt⟩ := ih hx' h
    have hphi1 : 1 ≤ Phi (step x) t := phi_ge_one hx' h
    rw [phi_step x t hx]
    by_cases h2 : x % 2 = 1
    · have hoc' : oddCount x (t + 1) = oddCount (step x) t + 1 := by
        rw [oddCount_succ, if_pos h2]
        omega
      rw [hoc', if_pos h2, pow_succ]
      have hden : (0 : ℝ) < 3 * (x : ℝ) + 1 := by positivity
      have hrlt : 4 * (x : ℝ) / (3 * (x : ℝ) + 1) < 4 / 3 := by
        rw [div_lt_iff₀ hden]
        linarith
      have hrn : (0 : ℝ) ≤ 4 * (x : ℝ) / (3 * (x : ℝ) + 1) := by positivity
      constructor
      · exact mul_le_mul ihle hrlt.le hrn (pow_nonneg (by norm_num) _)
      · intro _
        calc Phi (step x) t * (4 * (x : ℝ) / (3 * (x : ℝ) + 1))
            < Phi (step x) t * (4 / 3) :=
              mul_lt_mul_of_pos_left hrlt (by linarith)
          _ ≤ (4 / 3 : ℝ) ^ oddCount (step x) t * (4 / 3) :=
              mul_le_mul_of_nonneg_right ihle (by norm_num)
    · have hoc' : oddCount x (t + 1) = oddCount (step x) t := by
        rw [oddCount_succ, if_neg h2, zero_add]
      rw [hoc', if_neg h2, mul_one]
      constructor
      · exact ihle
      · intro hh
        exact ihlt hh

lemma phi_lower_first {x t : ℕ} (hx : 1 ≤ x) (h : step^[t] x = 1)
    (hfirst : ∀ i < t, step^[i] x ≠ 1) :
    (6 / 5 : ℝ) ^ oddCount x t ≤ Phi x t := by
  induction t generalizing x with
  | zero =>
    have hx1 : x = 1 := h
    have hphi0 : Phi x 0 = 1 := by simp [Phi, Aexp, oddCount_zero, hx1]
    have hpow0 : (6 / 5 : ℝ) ^ oddCount x 0 = 1 := by
      rw [oddCount_zero, pow_zero]
    linarith
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    have hx' : 1 ≤ step x := step_pos hx
    have hfirst' : ∀ i < t, step^[i] (step x) ≠ 1 := by
      intro i hi
      have hh := hfirst (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at hh
    have ih' := ih hx' h hfirst'
    have hphi1 : 1 ≤ Phi (step x) t := phi_ge_one hx' h
    rw [phi_step x t hx]
    by_cases h2 : x % 2 = 1
    · have hx1 : x ≠ 1 := hfirst 0 (by omega)
      have hx3 : 3 ≤ x := by
        obtain ⟨m, rfl⟩ := Nat.odd_iff.mpr h2
        omega
      have hoc' : oddCount x (t + 1) = oddCount (step x) t + 1 := by
        rw [oddCount_succ, if_pos h2]
        omega
      rw [hoc', if_pos h2, pow_succ]
      have hden : (0 : ℝ) < 3 * (x : ℝ) + 1 := by positivity
      have hr : (6 / 5 : ℝ) ≤ 4 * (x : ℝ) / (3 * (x : ℝ) + 1) := by
        rw [le_div_iff₀ hden]
        have hx3R : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx3
        linarith
      exact mul_le_mul ih' hr (by norm_num) (zero_le_one.trans hphi1)
    · have hoc' : oddCount x (t + 1) = oddCount (step x) t := by
        rw [oddCount_succ, if_neg h2, zero_add]
      rw [hoc', if_neg h2, mul_one]
      exact ih'

lemma even_pow_two {m : ℕ} (hm : 1 ≤ m) : Even (2 ^ m) := by
  refine ⟨2 ^ (m - 1), ?_⟩
  have h2m : (2 : ℕ) ^ m = 2 ^ (m - 1) * 2 := by
    conv_lhs => rw [show m = (m - 1) + 1 from by omega]
    rw [pow_succ]
  rw [h2m]
  ring

lemma step_pow_two {m : ℕ} (hm : 1 ≤ m) : step (2 ^ m) = 2 ^ (m - 1) := by
  have h2m : (2 : ℕ) ^ m = 2 ^ (m - 1) * 2 := by
    conv_lhs => rw [show m = (m - 1) + 1 from by omega]
    rw [pow_succ]
  rw [step, if_pos (even_pow_two hm), h2m]
  exact Nat.mul_div_cancel _ (by norm_num)

lemma iter_pow_two : ∀ {k m : ℕ}, k ≤ m → step^[k] (2 ^ m) = 2 ^ (m - k) := by
  intro k
  induction k with
  | zero =>
    intro m _
    simp
  | succ k ih =>
    intro m hkm
    rw [Function.iterate_succ_apply, step_pow_two (by omega : 1 ≤ m),
      ih (by omega : k ≤ m - 1)]
    congr 1
    omega

lemma oddCount_pow_two : ∀ {k m : ℕ}, k ≤ m → oddCount (2 ^ m) k = 0 := by
  intro k
  induction k with
  | zero =>
    intro m _
    exact oddCount_zero _
  | succ k ih =>
    intro m hkm
    have hm1 : 1 ≤ m := by omega
    have hpar : (2 : ℕ) ^ m % 2 = 0 := Nat.even_iff.mp (even_pow_two hm1)
    rw [oddCount_succ, if_neg (by omega : ¬ (2 : ℕ) ^ m % 2 = 1),
      step_pow_two hm1, ih (by omega : k ≤ m - 1), zero_add]

lemma step_one_iter : ∀ k : ℕ, step^[k] 1 = if Even k then 1 else 2 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hk : Even k
    · have hnk : ¬ Even (k + 1) := by
        rintro ⟨a, ha⟩
        obtain ⟨b, hb⟩ := hk
        omega
      rw [if_pos hk, step_one, if_neg hnk]
    · have hnk : Even (k + 1) := by
        obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp hk
        exact ⟨b + 1, by omega⟩
      rw [if_neg hk, step_two, if_pos hnk]

lemma oddCount_one_two : ∀ k : ℕ, oddCount 1 k = (k + 1) / 2 ∧ oddCount 2 k = k / 2 := by
  intro k
  induction k with
  | zero => exact ⟨by simp [oddCount_zero], by simp [oddCount_zero]⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · rw [oddCount_succ, if_pos (by norm_num : (1 : ℕ) % 2 = 1), step_one, ih2]
      omega
    · rw [oddCount_succ, if_neg (by norm_num : ¬ (2 : ℕ) % 2 = 1), step_two, ih1, zero_add]

lemma pow2_tail (m k0 : ℕ) :
    ∃ τ, step^[τ] (step^[k0] (2 ^ m)) = 1 ∧ oddCount (step^[k0] (2 ^ m)) τ = 0 ∧
      2 * (oddCount (2 ^ m) k0 : ℤ) - (k0 : ℤ) - (τ : ℤ) = -(m : ℤ) := by
  by_cases hle : k0 ≤ m
  · refine ⟨m - k0, ?_, ?_, ?_⟩
    · rw [iter_pow_two hle, iter_pow_two (le_refl _)]
      simp
    · rw [iter_pow_two hle]
      exact oddCount_pow_two (le_refl _)
    · rw [oddCount_pow_two hle, Nat.cast_sub hle]
      push_cast
      ring
  · push_neg at hle
    obtain ⟨j, hj, hj1⟩ : ∃ j, k0 = j + m ∧ 1 ≤ j := ⟨k0 - m, by omega, by omega⟩
    obtain rfl := hj
    have hu : step^[j + m] (2 ^ m) = step^[j] 1 := by
      rw [Function.iterate_add_apply, iter_pow_two (le_refl m)]
      simp only [Nat.sub_self, pow_zero]
    have hoc : oddCount (2 ^ m) (j + m) = (j + 1) / 2 := by
      rw [show j + m = m + j from by omega, oddCount_add,
        oddCount_pow_two (le_refl m), iter_pow_two (le_refl m)]
      simp only [Nat.sub_self, pow_zero, zero_add]
      exact (oddCount_one_two j).1
    by_cases hjpar : Even j
    · have hj2 : j % 2 = 0 := Nat.even_iff.mp hjpar
      have h2d : 2 * ((j + 1) / 2) = j := by omega
      refine ⟨0, ?_, ?_, ?_⟩
      · rw [hu, step_one_iter, if_pos hjpar]
        simp
      · rw [hu, step_one_iter, if_pos hjpar]
        exact oddCount_zero 1
      · rw [hoc]
        have hcast : (2 : ℤ) * (((j + 1) / 2 : ℕ) : ℤ) = (j : ℤ) := by
          exact_mod_cast h2d
        push_cast
        omega
    · have hj2 : j % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hjpar)
      have h2d : 2 * ((j + 1) / 2) = j + 1 := by omega
      have hoc2 : oddCount 2 1 = 0 := by
        have h := oddCount_succ 2 0
        rw [if_neg (by norm_num : ¬ (2 : ℕ) % 2 = 1), step_two, oddCount_zero] at h
        simpa using h
      refine ⟨1, ?_, ?_, ?_⟩
      · rw [hu, step_one_iter, if_neg hjpar, Function.iterate_one]
        exact step_two
      · rw [hu, step_one_iter, if_neg hjpar]
        exact hoc2
      · rw [hoc]
        have hcast : (2 : ℤ) * (((j + 1) / 2 : ℕ) : ℤ) = (j : ℤ) + 1 := by
          exact_mod_cast h2d
        push_cast
        omega

/-- The explicit family: `S = 123 + 486r`, `B = (2^S − 206)/81` (n-203fe94229). -/
def famB (r : ℕ) : ℕ := (2 ^ (123 + 486 * r) - 206) / 81

lemma pow486_mod729 : (2 : ℕ) ^ 486 % 729 = 1 := by decide

lemma pow117_mod81 : (2 : ℕ) ^ 117 % 81 = 26 := by decide

lemma pow123_mod729 : (2 : ℕ) ^ 123 % 729 = 287 := by decide

lemma modEq_pow_486_mul {n : ℕ} (h486 : (2 : ℕ) ^ 486 ≡ 1 [MOD n]) (r : ℕ) :
    (2 : ℕ) ^ (486 * r) ≡ 1 [MOD n] := by
  have h := h486.pow r
  rw [one_pow] at h
  rwa [pow_mul]

lemma modEq_pow_add_486 {n a b : ℕ} (ha : (2 : ℕ) ^ a ≡ b [MOD n])
    (h486 : (2 : ℕ) ^ 486 ≡ 1 [MOD n]) (r : ℕ) :
    (2 : ℕ) ^ (a + 486 * r) ≡ b [MOD n] := by
  calc (2 : ℕ) ^ (a + 486 * r) = (2 : ℕ) ^ a * (2 : ℕ) ^ (486 * r) := pow_add _ _ _
    _ ≡ b * 1 [MOD n] := ha.mul (modEq_pow_486_mul h486 r)
    _ = b := mul_one _

lemma pow486_modEq729 : (2 : ℕ) ^ 486 ≡ 1 [MOD 729] := pow486_mod729

lemma pow123_modEq729 : (2 : ℕ) ^ 123 ≡ 287 [MOD 729] := pow123_mod729

lemma pow117_modEq81 : (2 : ℕ) ^ 117 ≡ 26 [MOD 81] := pow117_mod81

lemma pow486_modEq81 : (2 : ℕ) ^ 486 ≡ 1 [MOD 81] := by
  have h : (2 : ℕ) ^ 486 % 81 = 1 := by
    have h729 := pow486_mod729
    omega
  exact h

lemma pow486_modEq27 : (2 : ℕ) ^ 486 ≡ 1 [MOD 27] := by
  have h : (2 : ℕ) ^ 486 % 27 = 1 := by
    have h729 := pow486_mod729
    omega
  exact h

lemma pow486_modEq9 : (2 : ℕ) ^ 486 ≡ 1 [MOD 9] := by
  have h : (2 : ℕ) ^ 486 % 9 = 1 := by
    have h729 := pow486_mod729
    omega
  exact h

lemma pow486_modEq3 : (2 : ℕ) ^ 486 ≡ 1 [MOD 3] := by
  have h : (2 : ℕ) ^ 486 % 3 = 1 := by
    have h729 := pow486_mod729
    omega
  exact h

lemma pow117_modEq27 : (2 : ℕ) ^ 117 ≡ 26 [MOD 27] := by
  have h : (2 : ℕ) ^ 117 % 27 = 26 := by
    have h81 := pow117_mod81
    omega
  exact h

lemma pow117_modEq9 : (2 : ℕ) ^ 117 ≡ 8 [MOD 9] := by
  have h : (2 : ℕ) ^ 117 % 9 = 8 := by
    have h81 := pow117_mod81
    omega
  exact h

lemma pow117_modEq3 : (2 : ℕ) ^ 117 ≡ 2 [MOD 3] := by
  have h : (2 : ℕ) ^ 117 % 3 = 2 := by
    have h81 := pow117_mod81
    omega
  exact h

lemma pow123_modEq81 : (2 : ℕ) ^ 123 ≡ 44 [MOD 81] := by
  have h : (2 : ℕ) ^ 123 % 81 = 44 := by
    have h729 := pow123_mod729
    omega
  exact h

lemma two_pow_eq_64_mul {S : ℕ} (hS : 6 ≤ S) : (2 : ℕ) ^ S = 64 * 2 ^ (S - 6) := by
  conv_lhs => rw [show S = (S - 6) + 6 from by omega]
  rw [pow_add, show (2 : ℕ) ^ 6 = 64 from by norm_num, Nat.mul_comm]

lemma famB_mul (r : ℕ) : 81 * famB r = 2 ^ (123 + 486 * r) - 206 := by
  have h2S81 : (2 : ℕ) ^ (123 + 486 * r) % 81 = 44 :=
    modEq_pow_add_486 pow123_modEq81 pow486_modEq81 r
  obtain ⟨k, hk⟩ : ∃ k, (2 : ℕ) ^ (123 + 486 * r) = 81 * k + 44 := by
    refine ⟨(2 : ℕ) ^ (123 + 486 * r) / 81, ?_⟩
    have hmd := Nat.mod_add_div ((2 : ℕ) ^ (123 + 486 * r)) 81
    rw [h2S81] at hmd
    omega
  have hge : 206 ≤ (2 : ℕ) ^ (123 + 486 * r) := by
    calc (206 : ℕ) ≤ 2 ^ 123 := by norm_num
      _ = 2 ^ 123 * 1 := (mul_one _).symm
      _ ≤ 2 ^ 123 * 2 ^ (486 * r) :=
        Nat.mul_le_mul (le_refl _) (pow_pos (show (0 : ℕ) < 2 by norm_num) _)
      _ = (2 : ℕ) ^ (123 + 486 * r) := by rw [pow_add]
  have hdvd : 81 ∣ (2 : ℕ) ^ (123 + 486 * r) - 206 := ⟨k - 2, by omega⟩
  show 81 * (((2 : ℕ) ^ (123 + 486 * r) - 206) / 81) = (2 : ℕ) ^ (123 + 486 * r) - 206
  exact Nat.mul_div_cancel' hdvd

lemma famB_mod576 (r : ℕ) : famB r % 576 = 82 := by
  have h729 : (2 : ℕ) ^ (123 + 486 * r) % 729 = 287 :=
    modEq_pow_add_486 pow123_modEq729 pow486_modEq729 r
  have h64 : (2 : ℕ) ^ (123 + 486 * r) % 64 = 0 := by
    rw [two_pow_eq_64_mul (show 6 ≤ 123 + 486 * r by omega)]
    omega
  obtain ⟨k, hk⟩ : ∃ k, (2 : ℕ) ^ (123 + 486 * r) = 287 + 729 * k := by
    refine ⟨(2 : ℕ) ^ (123 + 486 * r) / 729, ?_⟩
    have hmd := Nat.mod_add_div ((2 : ℕ) ^ (123 + 486 * r)) 729
    rw [h729] at hmd
    omega
  have hk9 : k % 64 = 9 := by omega
  obtain ⟨t, ht⟩ : ∃ t, k = 64 * t + 9 := ⟨k / 64, by omega⟩
  have hexp : (2 : ℕ) ^ (123 + 486 * r) = 6848 + 46656 * t := by omega
  have hBeq : famB r = 576 * t + 82 := by
    have hsub : (2 : ℕ) ^ (123 + 486 * r) - 206 = 81 * (576 * t + 82) := by omega
    show ((2 : ℕ) ^ (123 + 486 * r) - 206) / 81 = 576 * t + 82
    rw [hsub]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hBeq]
  omega

lemma orbit_aux {B Q : ℕ} (h81B : 81 * B = 64 * Q - 206)
    (hQ81 : Q % 81 = 26) (hQ27 : Q % 27 = 26) (hQ9 : Q % 9 = 8) (hQ3 : Q % 3 = 2)
    (hQge : 26 ≤ Q) (hQeven : Even Q) (hBeven : Even B) :
    step^[6] B = Q ∧ oddCount B 6 = 4 ∧ (∀ i < 6, 1 < step^[i] B) := by
  have hQ2 : Q % 2 = 0 := Nat.even_iff.mp hQeven
  have hB2 : B % 2 = 0 := Nat.even_iff.mp hBeven
  obtain ⟨j81, hj81⟩ : ∃ j, Q = 26 + 81 * j := by
    refine ⟨Q / 81, ?_⟩
    have hmd := Nat.mod_add_div Q 81
    rw [hQ81] at hmd
    omega
  obtain ⟨j27, hj27⟩ : ∃ j, Q = 26 + 27 * j := by
    refine ⟨Q / 27, ?_⟩
    have hmd := Nat.mod_add_div Q 27
    rw [hQ27] at hmd
    omega
  obtain ⟨j9, hj9⟩ : ∃ j, Q = 8 + 9 * j := by
    refine ⟨Q / 9, ?_⟩
    have hmd := Nat.mod_add_div Q 9
    rw [hQ9] at hmd
    omega
  obtain ⟨j3, hj3⟩ : ∃ j, Q = 2 + 3 * j := by
    refine ⟨Q / 3, ?_⟩
    have hmd := Nat.mod_add_div Q 3
    rw [hQ3] at hmd
    omega
  obtain ⟨x1, e1⟩ : ∃ x, 81 * x = 32 * Q - 103 := ⟨32 * j81 + 9, by omega⟩
  obtain ⟨x2, e2⟩ : ∃ x, 27 * x = 16 * Q - 38 := ⟨16 * j27 + 14, by omega⟩
  obtain ⟨x3, e3⟩ : ∃ x, 27 * x = 8 * Q - 19 := ⟨8 * j27 + 7, by omega⟩
  obtain ⟨x4, e4⟩ : ∃ x, 9 * x = 4 * Q - 5 := ⟨4 * j9 + 3, by omega⟩
  obtain ⟨x5, e5⟩ : ∃ x, 3 * x = 2 * Q - 1 := ⟨2 * j3 + 1, by omega⟩
  have hx12 : x1 % 2 = 1 := by omega
  have hx22 : x2 % 2 = 0 := by omega
  have hx32 : x3 % 2 = 1 := by omega
  have hx42 : x4 % 2 = 1 := by omega
  have hx52 : x5 % 2 = 1 := by omega
  have hsB : step B = x1 := by
    rw [step, if_pos hBeven]
    omega
  have hsx1 : step x1 = x2 := by
    rw [step, if_neg (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr hx12))]
    omega
  have hsx2 : step x2 = x3 := by
    rw [step, if_pos (Nat.even_iff.mpr hx22)]
    omega
  have hsx3 : step x3 = x4 := by
    rw [step, if_neg (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr hx32))]
    omega
  have hsx4 : step x4 = x5 := by
    rw [step, if_neg (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr hx42))]
    omega
  have hsx5 : step x5 = Q := by
    rw [step, if_neg (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr hx52))]
    omega
  have si0 : step^[0] B = B := by simp
  have si1 : step^[1] B = x1 := by
    rw [Function.iterate_one]
    exact hsB
  have si2 : step^[2] B = x2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', si1]
    exact hsx1
  have si3 : step^[3] B = x3 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', si2]
    exact hsx2
  have si4 : step^[4] B = x4 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply', si3]
    exact hsx3
  have si5 : step^[5] B = x5 := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply', si4]
    exact hsx4
  have si6 : step^[6] B = Q := by
    rw [show (6 : ℕ) = 5 + 1 from rfl, Function.iterate_succ_apply', si5]
    exact hsx5
  have hsmall : ∀ i < 6, 1 < step^[i] B := by
    intro i hi
    interval_cases i <;> simp only [si0, si1, si2, si3, si4, si5] <;> omega
  have ho6 : oddCount B 6 = 4 := by
    have st1 : oddCount B 6 = (if B % 2 = 1 then 1 else 0) + oddCount (step B) 5 :=
      oddCount_succ B 5
    have st2 : oddCount x1 5 = (if x1 % 2 = 1 then 1 else 0) + oddCount (step x1) 4 :=
      oddCount_succ x1 4
    have st3 : oddCount x2 4 = (if x2 % 2 = 1 then 1 else 0) + oddCount (step x2) 3 :=
      oddCount_succ x2 3
    have st4 : oddCount x3 3 = (if x3 % 2 = 1 then 1 else 0) + oddCount (step x3) 2 :=
      oddCount_succ x3 2
    have st5 : oddCount x4 2 = (if x4 % 2 = 1 then 1 else 0) + oddCount (step x4) 1 :=
      oddCount_succ x4 1
    have st6 : oddCount x5 1 = (if x5 % 2 = 1 then 1 else 0) + oddCount (step x5) 0 :=
      oddCount_succ x5 0
    rw [st1, hsB, st2, hsx1, st3, hsx2, st4, hsx3, st5, hsx4, st6, hsx5, oddCount_zero,
      if_neg (by omega : ¬ B % 2 = 1), if_pos hx12,
      if_neg (by omega : ¬ x2 % 2 = 1), if_pos hx32, if_pos hx42, if_pos hx52]
  exact ⟨si6, ho6, hsmall⟩

lemma famB_orbit (r : ℕ) :
    step^[6] (famB r) = 2 ^ (123 + 486 * r - 6) ∧
    oddCount (famB r) 6 = 4 ∧
    (∀ i < 6, 1 < step^[i] (famB r)) := by
  have hS6 : 123 + 486 * r - 6 = 117 + 486 * r := by omega
  have hQ81 : (2 : ℕ) ^ (123 + 486 * r - 6) % 81 = 26 := by
    rw [hS6]
    exact modEq_pow_add_486 pow117_modEq81 pow486_modEq81 r
  have hQ27 : (2 : ℕ) ^ (123 + 486 * r - 6) % 27 = 26 := by
    rw [hS6]
    exact modEq_pow_add_486 pow117_modEq27 pow486_modEq27 r
  have hQ9 : (2 : ℕ) ^ (123 + 486 * r - 6) % 9 = 8 := by
    rw [hS6]
    exact modEq_pow_add_486 pow117_modEq9 pow486_modEq9 r
  have hQ3 : (2 : ℕ) ^ (123 + 486 * r - 6) % 3 = 2 := by
    rw [hS6]
    exact modEq_pow_add_486 pow117_modEq3 pow486_modEq3 r
  have hQge : 26 ≤ (2 : ℕ) ^ (123 + 486 * r - 6) := by
    rw [hS6, pow_add]
    calc (26 : ℕ) ≤ 2 ^ 117 := by norm_num
      _ = 2 ^ 117 * 1 := (mul_one _).symm
      _ ≤ 2 ^ 117 * 2 ^ (486 * r) :=
        Nat.mul_le_mul (le_refl _) (pow_pos (show (0 : ℕ) < 2 by norm_num) _)
  have hQeven : Even ((2 : ℕ) ^ (123 + 486 * r - 6)) :=
    even_pow_two (by omega)
  have hBeven : Even (famB r) := by
    have h2 : (2 : ℕ) ^ (123 + 486 * r) % 2 = 0 :=
      Nat.even_iff.mp (even_pow_two (by omega))
    have h81 := famB_mul r
    have hB2 : famB r % 2 = 0 := by omega
    exact Nat.even_iff.mpr hB2
  have h81B : 81 * famB r = 64 * (2 : ℕ) ^ (123 + 486 * r - 6) - 206 := by
    have h81 := famB_mul r
    have h2SQ := two_pow_eq_64_mul (show 6 ≤ 123 + 486 * r by omega)
    omega
  exact orbit_aux h81B hQ81 hQ27 hQ9 hQ3 hQge hQeven hBeven

lemma famB_hitting_full (r : ℕ) :
    (∀ i < 123 + 486 * r, step^[i] (famB r) ≠ 1) ∧
    step^[123 + 486 * r] (famB r) = 1 ∧
    oddCount (famB r) (123 + 486 * r) = 4 := by
  obtain ⟨h6eq, ho6, hsmall⟩ := famB_orbit r
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    by_cases hi6 : i < 6
    · have hh := hsmall i hi6
      omega
    · have hsplit : step^[i] (famB r) = step^[i - 6] (2 ^ (123 + 486 * r - 6)) := by
        conv_lhs => rw [show i = (i - 6) + 6 from by omega]
        rw [Function.iterate_add_apply, h6eq]
      rw [hsplit, iter_pow_two (by omega : i - 6 ≤ 123 + 486 * r - 6)]
      obtain ⟨k', hk'⟩ : ∃ k', 123 + 486 * r - 6 - (i - 6) = k' + 1 :=
        ⟨123 + 486 * r - 6 - (i - 6) - 1, by omega⟩
      rw [hk', pow_succ]
      have hpos : 0 < (2 : ℕ) ^ k' := pow_pos (by norm_num) _
      omega
  · have hsplit : step^[123 + 486 * r] (famB r) =
        step^[123 + 486 * r - 6] (2 ^ (123 + 486 * r - 6)) := by
      conv_lhs => rw [show 123 + 486 * r = (123 + 486 * r - 6) + 6 from by omega]
      rw [Function.iterate_add_apply, h6eq]
    rw [hsplit, iter_pow_two (le_refl _)]
    simp
  · have hsplit : oddCount (famB r) (123 + 486 * r) =
        oddCount (famB r) 6 + oddCount (step^[6] (famB r)) (123 + 486 * r - 6) := by
      conv_lhs => rw [show 123 + 486 * r = 6 + (123 + 486 * r - 6) from by omega]
      exact oddCount_add _ _ _
    rw [hsplit, ho6, h6eq, oddCount_pow_two (le_refl _), add_zero]

lemma family_key (r : ℕ) :
    81 * famB r = 2 ^ (123 + 486 * r) - 206 ∧
    famB r % 576 = 82 ∧
    (∀ i < 6, 1 < step^[i] (famB r)) ∧
    step^[6] (famB r) = 2 ^ (123 + 486 * r - 6) ∧
    oddCount (famB r) 6 = 4 ∧
    (∀ i < 123 + 486 * r, step^[i] (famB r) ≠ 1) ∧
    step^[123 + 486 * r] (famB r) = 1 ∧
    oddCount (famB r) (123 + 486 * r) = 4 := by
  obtain ⟨h6eq, ho6, hsmall⟩ := famB_orbit r
  obtain ⟨hfirst, hhit, hoS⟩ := famB_hitting_full r
  exact ⟨famB_mul r, famB_mod576 r, hsmall, h6eq, ho6, hfirst, hhit, hoS⟩

lemma famB_mod (r : ℕ) : famB r % 576 = 82 := (family_key r).2.1

lemma famB_step6 (r : ℕ) : step^[6] (famB r) = 2 ^ (123 + 486 * r - 6) :=
  (family_key r).2.2.2.1

lemma famB_oddCount (r : ℕ) : oddCount (famB r) (123 + 486 * r) = 4 :=
  (family_key r).2.2.2.2.2.2.2

lemma famB_Aexp (r : ℕ) :
    Aexp (famB r) (123 + 486 * r) = 8 - ((123 + 486 * r : ℕ) : ℤ) := by
  unfold Aexp
  rw [famB_oddCount]
  push_cast
  ring

lemma famB_hitting (r : ℕ) :
    step^[123 + 486 * r] (famB r) = 1 ∧
      ∀ i < 123 + 486 * r, step^[i] (famB r) ≠ 1 :=
  ⟨(family_key r).2.2.2.2.2.2.1, (family_key r).2.2.2.2.2.1⟩

lemma famB_lt_powFour (r : ℕ) : famB r < 2 ^ (123 + 486 * r - 4) := by
  have h81 := (family_key r).1
  have h2S16 : (2 : ℕ) ^ (123 + 486 * r) = 16 * 2 ^ (123 + 486 * r - 4) := by
    calc (2 : ℕ) ^ (123 + 486 * r) = 2 ^ ((123 + 486 * r - 4) + 4) := by
          congr 1
          omega
      _ = 2 ^ (123 + 486 * r - 4) * 2 ^ 4 := pow_add _ _ _
      _ = 16 * 2 ^ (123 + 486 * r - 4) := by
          rw [show (2 : ℕ) ^ 4 = 16 from by norm_num]
          ring
  have hge : 206 ≤ 2 ^ (123 + 486 * r) := by
    calc (206 : ℕ) ≤ 2 ^ 123 := by norm_num
      _ = 2 ^ 123 * 1 := (mul_one _).symm
      _ ≤ 2 ^ 123 * 2 ^ (486 * r) :=
        Nat.mul_le_mul (le_refl _) (pow_pos (by norm_num : (0 : ℕ) < 2) _)
      _ = 2 ^ (123 + 486 * r) := by rw [pow_add]
  omega



/-- Lower contact at level `L` (n-f26d9c7af2 §1, σ = 4): the orbits meet after
`7 + L` steps from `C` and `11 + L` steps from `B`, with odd-count difference −4. -/
def LowerContact (r C L : ℕ) : Prop :=
  step^[7 + L] C = step^[11 + L] (famB r) ∧
    oddCount C (7 + L) + 4 = oddCount (famB r) (11 + L)

lemma donor_ge (r C L : ℕ) (hC0 : 0 < C) (hc : LowerContact r C L) :
    2 ^ (123 + 486 * r - 4) ≤ C := by
  obtain ⟨hcontact, hodd⟩ := hc
  set S := 123 + 486 * r with hSdef
  set B := famB r with hBdef
  set Q := 2 ^ (S - 6) with hQdef
  obtain ⟨-, -, -, h6, ho6, -, -, -⟩ := family_key r
  rw [← hBdef, ← hSdef, ← hQdef] at h6
  rw [← hBdef] at ho6
  have hu : step^[11 + L] B = step^[5 + L] Q := by
    rw [show 11 + L = (5 + L) + 6 from by omega, Function.iterate_add_apply, h6]
  obtain ⟨τ, hτ1, hτo, hτid⟩ := pow2_tail (S - 6) (5 + L)
  rw [← hQdef] at hτ1 hτo hτid
  have hτo_u : oddCount (step^[11 + L] B) τ = 0 := by
    rw [hu]
    exact hτo
  have hend : step^[(7 + L) + τ] C = 1 := by
    rw [show (7 + L) + τ = τ + (7 + L) from by omega, Function.iterate_add_apply,
      hcontact, hu]
    exact hτ1
  have hAexpB' : Aexp B ((11 + L) + τ) =
      2 * (oddCount B (11 + L) : ℤ) - ((11 + L : ℕ) : ℤ) - (τ : ℤ) := by
    unfold Aexp
    rw [oddCount_add, hτo_u]
    push_cast
    ring
  have hAexpB : Aexp B ((11 + L) + τ) = 8 - (S : ℤ) := by
    have hsplit : (11 + L) + τ = 6 + ((5 + L) + τ) := by omega
    unfold Aexp
    rw [hsplit, oddCount_add, ho6, h6, oddCount_add, ← hu, hτo_u]
    push_cast
    omega
  have hoddZ : (oddCount C (7 + L) : ℤ) + 4 = (oddCount B (11 + L) : ℤ) := by
    exact_mod_cast hodd
  have hAexpC : Aexp C ((7 + L) + τ) = 4 - (S : ℤ) := by
    have h1 : Aexp C ((7 + L) + τ) =
        2 * (oddCount C (7 + L) : ℤ) - ((7 + L : ℕ) : ℤ) - (τ : ℤ) := by
      unfold Aexp
      rw [oddCount_add, hcontact, hτo_u]
      push_cast
      ring
    omega
  have hPhi1 : (1 : ℝ) ≤ Phi C ((7 + L) + τ) := phi_ge_one hC0 hend
  unfold Phi at hPhi1
  rw [hAexpC] at hPhi1
  have hn : (4 : ℤ) - (S : ℤ) = -((S - 4 : ℕ) : ℤ) := by omega
  rw [hn, zpow_neg, zpow_natCast] at hPhi1
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (S - 4) := by positivity
  have hCle : (2 : ℝ) ^ (S - 4) ≤ (C : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hPhi1 hpos.le
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h
  exact_mod_cast hCle

theorem no_donor (r C L : ℕ) (hC0 : 0 < C) (hCmod : C % 576 = 424)
    (hClt : C < famB r) : ¬ LowerContact r C L := by
  intro hc
  have h1 := donor_ge r C L hC0 hc
  have h2 := famB_lt_powFour r
  omega

#print axioms phi_ge_one
#print axioms phi_lower_first
#print axioms phi_upper
#print axioms famB_Aexp
#print axioms no_donor

end CollatzConjecture.PhiDonorObstruction
