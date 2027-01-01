import Mathlib
import Collatz.Ledger.LastExit
import Collatz.Ledger.SignedShortcutClock
import Collatz.Community.Ledger.TriplingFullHorizonBallotCensus

/-!
# Counting the finite exit candidates

For every cutoff `X` and every horizon `L ≥ 3 ⌊log₃ X⌋ + 1`, at most `4 X ^ γ` numbers pass
the finite exit test `ExitCandidate X L`, with `γ = H(log 2 / log 3) / log 2 = 0.9499…`
(`H` the binary entropy).  The rounder exponent `log₃ (57/20) = 0.9533…` follows.

This is a count.  It gives no uniform bound on a weight at a single candidate.
-/

namespace CollatzConjecture.ExitCandidateCount

open Finset Function

/-! ### Clocks and growth along the exit test -/

theorem oddCount_succ (k x : ℕ) : shortcutOddCount (k + 1) x =
    shortcutOddCount k x + if Even (shortcutStep^[k] x) then 0 else 1 := by
  rw [shortcutOddCount_add]
  simp [shortcutOddCount]

theorem oddCount_mono (x : ℕ) {j k : ℕ} (h : j ≤ k) :
    shortcutOddCount j x ≤ shortcutOddCount k x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [shortcutOddCount_add]
  omega

/-- The ordinary clock of the `k`-th shortcut iterate is `k` plus the number of odd inputs. -/
theorem ordinary_clock (k x : ℕ) :
    collatzStep^[k + shortcutOddCount k x] x = shortcutStep^[k] x := by
  induction k with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    rw [oddCount_succ, iterate_succ_apply' shortcutStep k x]
    by_cases he : Even (shortcutStep^[k] x)
    · have hc : k + 1 + (shortcutOddCount k x + if Even (shortcutStep^[k] x) then 0 else 1) =
          (k + shortcutOddCount k x) + 1 := by simp only [he, ite_true]; omega
      rw [hc, iterate_succ_apply', ih]
      simp [collatzStep, shortcutStep, he]
    · have hc : k + 1 + (shortcutOddCount k x + if Even (shortcutStep^[k] x) then 0 else 1) =
          (k + shortcutOddCount k x) + 1 + 1 := by simp only [he, ite_false]; omega
      have h2 : Even (3 * shortcutStep^[k] x + 1) := by
        rw [Nat.even_iff] at he ⊢
        omega
      rw [hc, iterate_succ_apply', iterate_succ_apply', ih]
      simp [collatzStep, shortcutStep, he, h2]

/-- While the orbit stays above the cutoff, each odd step multiplies by at most `3 + 1/X`. -/
theorem growth {X x : ℕ} (hX : 0 < X) (hx : x ≤ X) (k : ℕ)
    (h : ∀ j, 1 ≤ j → j ≤ k → X < shortcutStep^[j] x) :
    (2 : ℝ) ^ k * (shortcutStep^[k] x : ℝ) ≤ X * (3 + 1 / (X : ℝ)) ^ shortcutOddCount k x ∧
      (2 : ℝ) ^ k ≤ (3 + 1 / (X : ℝ)) ^ shortcutOddCount k x := by
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hc : (X : ℝ) * (3 + 1 / (X : ℝ)) = 3 * X + 1 := by field_simp
  induction k with
  | zero =>
    have : (x : ℝ) ≤ X := by exact_mod_cast hx
    simpa [shortcutOddCount] using this
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj hk => h j hj (by omega))
    have first : (2 : ℝ) ^ (k + 1) * (shortcutStep^[k + 1] x : ℝ) ≤
        X * (3 + 1 / (X : ℝ)) ^ shortcutOddCount (k + 1) x := by
      rw [oddCount_succ, iterate_succ_apply']
      generalize shortcutStep^[k] x = y at h1 ⊢
      generalize (3 + 1 / (X : ℝ)) = c at h1 h2 hc ⊢
      generalize shortcutOddCount k x = a at h1 h2 ⊢
      by_cases he : Even y
      · have hN : shortcutStep y * 2 = y := by
          simp only [shortcutStep, he, ite_true]
          rw [Nat.even_iff] at he
          omega
        have hR : (shortcutStep y : ℝ) * 2 = y := by exact_mod_cast hN
        simp only [he, ite_true, Nat.add_zero]
        calc (2 : ℝ) ^ (k + 1) * (shortcutStep y : ℝ)
            = 2 ^ k * ((shortcutStep y : ℝ) * 2) := by ring
          _ = 2 ^ k * (y : ℝ) := by rw [hR]
          _ ≤ _ := h1
      · have hN : shortcutStep y * 2 = 3 * y + 1 := by
          simp only [shortcutStep, he, ite_false]
          rw [Nat.even_iff] at he
          omega
        have hR : (shortcutStep y : ℝ) * 2 = 3 * y + 1 := by exact_mod_cast hN
        simp only [he, ite_false]
        calc (2 : ℝ) ^ (k + 1) * (shortcutStep y : ℝ)
            = 2 ^ k * ((shortcutStep y : ℝ) * 2) := by ring
          _ = 3 * (2 ^ k * (y : ℝ)) + 2 ^ k := by rw [hR]; ring
          _ ≤ 3 * (X * c ^ a) + c ^ a := by linarith
          _ = X * c ^ (a + 1) := by rw [pow_succ]; linear_combination (-(c ^ a)) * hc
    refine ⟨first, ?_⟩
    have hbig : (X : ℝ) < shortcutStep^[k + 1] x := by
      exact_mod_cast h (k + 1) (by omega) le_rfl
    have h3 : (2 : ℝ) ^ (k + 1) * X ≤ 2 ^ (k + 1) * (shortcutStep^[k + 1] x : ℝ) :=
      mul_le_mul_of_nonneg_left hbig.le (by positivity)
    exact le_of_mul_le_mul_left (by linarith) hXR

theorem three_mul_le_pow (I : ℕ) : 3 * I ≤ 3 ^ I := by
  cases I with
  | zero => simp
  | succ I =>
    have : I < 3 ^ I := Nat.lt_pow_self (by norm_num)
    rw [pow_succ]
    omega

/-- The accumulated `+1` terms cost at most a factor `9/8`. -/
theorem slack {X a I : ℕ} (hX : 3 ^ I ≤ X) (ha : a ≤ I) :
    (3 + 1 / (X : ℝ)) ^ a ≤ 9 / 8 * 3 ^ a := by
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX0
  have h3a : (3 : ℝ) * a ≤ X := by
    have : 3 * a ≤ X := ((Nat.mul_le_mul_left 3 ha).trans (three_mul_le_pow I)).trans hX
    exact_mod_cast this
  have e1 : (3 + 1 / (X : ℝ)) = 3 * (1 / (3 * X) + 1) := by
    field_simp
    ring
  have e2 : (1 / (3 * (X : ℝ)) + 1) ^ a ≤ 9 / 8 := by
    calc (1 / (3 * (X : ℝ)) + 1) ^ a ≤ (Real.exp (1 / (3 * X))) ^ a := by
          gcongr
          exact Real.add_one_le_exp _
      _ = Real.exp (a * (1 / (3 * X))) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (1 / 9) := by
          apply Real.exp_le_exp.mpr
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
      _ ≤ 9 / 8 := by
          have h := Real.one_sub_le_exp_neg (1 / 9 : ℝ)
          rw [Real.exp_neg] at h
          have hp := Real.exp_pos (1 / 9 : ℝ)
          have h' : (8 / 9 : ℝ) * Real.exp (1 / 9) ≤ 1 := by
            calc (8 / 9 : ℝ) * Real.exp (1 / 9)
                ≤ (Real.exp (1 / 9))⁻¹ * Real.exp (1 / 9) := by
                  apply mul_le_mul_of_nonneg_right _ hp.le
                  linarith
              _ = 1 := inv_mul_cancel₀ hp.ne'
          linarith
  rw [e1, mul_pow]
  have : (0 : ℝ) < 3 ^ a := by positivity
  nlinarith

theorem clock_le {k a : ℕ} (h : (2 : ℝ) ^ k ≤ 9 / 8 * 3 ^ a) : k ≤ 2 * a := by
  by_contra! hk
  have h1 : (2 : ℝ) ^ (2 * a + 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have h2 : (2 : ℝ) ^ (2 * a + 1) = 2 * 4 ^ a := by rw [pow_succ, pow_mul]; norm_num; ring
  have h3 : (3 : ℝ) ^ a ≤ 4 ^ a := by gcongr; norm_num
  have h4 : (0 : ℝ) < 3 ^ a := by positivity
  linarith

/-- A candidate completes `⌊log₃ X⌋` odd steps inside the horizon, at a shortcut time `j`
with `2 ^ j ≤ (9/8) 3 ^ I`. -/
theorem exists_clock {X L I x : ℕ} (hI : 3 ^ I ≤ X) (hL : 3 * I + 1 ≤ L)
    (hx : ExitCandidate X L x) :
    ∃ j, shortcutOddCount j x = I ∧ (2 : ℝ) ^ j ≤ 9 / 8 * 3 ^ I := by
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hI
  have key (k : ℕ) (hk : k + shortcutOddCount k x ≤ L) (ha : shortcutOddCount k x ≤ I) :
      (2 : ℝ) ^ k ≤ 9 / 8 * 3 ^ shortcutOddCount k x := by
    refine (growth hX0 hx.1 k fun j hj hjk => ?_).2.trans (slack hI ha)
    have hm := oddCount_mono x hjk
    have := hx.2.2.2 (j + shortcutOddCount j x - 1) (by omega)
    rwa [show j + shortcutOddCount j x - 1 + 1 = j + shortcutOddCount j x by omega,
      ordinary_clock] at this
  have main (k : ℕ) : (∃ j, shortcutOddCount j x = I ∧ j + I ≤ L) ∨
      (shortcutOddCount k x < I ∧ k + shortcutOddCount k x ≤ L) := by
    induction k with
    | zero =>
      have h0 : shortcutOddCount 0 x = 0 := by simp [shortcutOddCount]
      rcases Nat.eq_zero_or_pos I with h | h
      · exact Or.inl ⟨0, by rw [h0, h], by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    | succ k ih =>
      rcases ih with h | ⟨h1, h2⟩
      · exact Or.inl h
      · have hk := clock_le (key k h2 h1.le)
        have hs : shortcutOddCount (k + 1) x ≤ shortcutOddCount k x + 1 := by
          rw [oddCount_succ]
          split_ifs <;> omega
        by_cases he : shortcutOddCount (k + 1) x = I
        · exact Or.inl ⟨k + 1, he, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
  rcases main (2 * I) with ⟨j, hj, hjL⟩ | ⟨h1, h2⟩
  · refine ⟨j, hj, ?_⟩
    have := key j (by omega) hj.le
    rwa [hj] at this
  · have := clock_le (key _ h2 h1.le)
    omega

/-! ### Counting one shortcut time -/

theorem card_fiber_le (X k I : ℕ) :
    ((range (X + 1)).filter (fun x => shortcutOddCount k x = I)).card ≤
      k.choose I * (X / 2 ^ k + 1) := by
  have hcard : k.choose I * (X / 2 ^ k + 1) =
      (((range (2 ^ k)).filter (fun n => shortcutOddCount k n = I)) ×ˢ
        range (X / 2 ^ k + 1)).card := by
    rw [card_product, FullHorizonOccupancy.binomial_odd_count, card_range]
  rw [hcard]
  apply card_le_card_of_injOn (fun x => (x % 2 ^ k, x / 2 ^ k))
  · intro x hx
    have hx' := mem_filter.mp (mem_coe.mp hx)
    have h1 : x ≤ X := Nat.lt_succ_iff.mp (mem_range.mp hx'.1)
    have hp := FullHorizonOccupancy.odd_count_period k (x % 2 ^ k) (x / 2 ^ k)
    rw [Nat.mod_add_div] at hp
    apply mem_coe.mpr
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h1))⟩
    exact hp.symm.trans hx'.2
  · intro x _ y _ hxy
    have h1 : x % 2 ^ k = y % 2 ^ k := congrArg Prod.fst hxy
    have h2 : x / 2 ^ k = y / 2 ^ k := congrArg Prod.snd hxy
    rw [← Nat.mod_add_div x (2 ^ k), h1, h2, Nat.mod_add_div]

theorem sum_choose_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (N I : ℕ) :
    ∑ k ∈ range N, (k.choose I : ℝ) * q ^ k ≤ q ^ I * (1 / (1 - q) ^ (I + 1)) := by
  have hs := hasSum_choose_mul_geometric_of_norm_lt_one I
    (show ‖q‖ < 1 by rwa [Real.norm_of_nonneg h0])
  calc ∑ k ∈ range N, (k.choose I : ℝ) * q ^ k
      ≤ ∑ k ∈ range (I + N), (k.choose I : ℝ) * q ^ k := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rw [mem_range] at hk ⊢
          omega
        · intros
          positivity
    _ = ∑ n ∈ range N, ((I + n).choose I : ℝ) * q ^ (I + n) := by
        rw [sum_range_add, sum_eq_zero, zero_add]
        intro k hk
        rw [Nat.choose_eq_zero_of_lt (mem_range.mp hk)]
        simp
    _ = q ^ I * ∑ n ∈ range N, ((n + I).choose I : ℝ) * q ^ n := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n _
        rw [Nat.add_comm I n, pow_add]
        ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_hasSum _ (fun n _ => by positivity) hs

/-! ### The exponent -/

/-- `log 2 / log 3`, the critical density of odd steps. -/
noncomputable def p : ℝ := Real.log 2 / Real.log 3

/-- The exponent `H(log 2 / log 3) / log 2`. -/
noncomputable def gamma : ℝ := Real.binEntropy (Real.log 2 / Real.log 3) / Real.log 2

/-- The rounder exponent `log₃ (57/20)`. -/
noncomputable def gammaPrime : ℝ := Real.logb 3 (57 / 20)

/-- The tilt `-log₂ (2 (1 - p))`. -/
noncomputable def c : ℝ := -Real.log (2 * (1 - p)) / Real.log 2

theorem log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
theorem log3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

theorem p_lower : 41 / 65 ≤ p := by
  have h : Real.log ((3 : ℝ) ^ 41) ≤ Real.log ((2 : ℝ) ^ 65) :=
    Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  rw [p, le_div_iff₀ log3_pos]
  linarith

theorem p_upper : p ≤ 53 / 84 := by
  have h : Real.log ((2 : ℝ) ^ 84) ≤ Real.log ((3 : ℝ) ^ 53) :=
    Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  rw [p, div_le_iff₀ log3_pos]
  linarith

theorem c_upper : c ≤ 11 / 25 := by
  have hq : (31 / 42 : ℝ) ≤ 2 * (1 - p) := by linarith [p_upper]
  have h : Real.log ((2 : ℝ)⁻¹ ^ 11) ≤ Real.log ((2 * (1 - p)) ^ 25) := by
    apply Real.log_le_log (by positivity)
    calc ((2 : ℝ)⁻¹) ^ 11 ≤ (31 / 42) ^ 25 := by norm_num
      _ ≤ _ := by gcongr
  rw [Real.log_pow, Real.log_pow, Real.log_inv] at h
  push_cast at h
  rw [c, div_le_iff₀ log2_pos]
  linarith

theorem c_lower : 3 / 7 ≤ c := by
  have hq : 2 * (1 - p) ≤ (48 / 65 : ℝ) := by linarith [p_lower]
  have hq0 : 0 < 2 * (1 - p) := by linarith [p_upper]
  have h : Real.log ((2 * (1 - p)) ^ 7) ≤ Real.log ((2 : ℝ)⁻¹ ^ 3) := by
    apply Real.log_le_log (by positivity)
    calc (2 * (1 - p)) ^ 7 ≤ (48 / 65 : ℝ) ^ 7 := by gcongr
      _ ≤ _ := by norm_num
  rw [Real.log_pow, Real.log_pow, Real.log_inv] at h
  push_cast at h
  rw [c, le_div_iff₀ log2_pos]
  linarith

theorem three_rpow_c_lower : (8 / 5 : ℝ) ≤ 3 ^ c := by
  rw [← Real.log_le_log_iff (by norm_num) (by positivity), Real.log_rpow (by norm_num)]
  have h : Real.log ((8 / 5 : ℝ) ^ 7) ≤ Real.log ((3 : ℝ) ^ 3) :=
    Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  nlinarith [mul_le_mul_of_nonneg_right c_lower log3_pos.le]

theorem three_rpow_c_upper : (3 : ℝ) ^ c ≤ 811 / 500 := by
  rw [← Real.log_le_log_iff (by positivity) (by norm_num), Real.log_rpow (by norm_num)]
  have h : Real.log ((3 : ℝ) ^ 11) ≤ Real.log ((811 / 500 : ℝ) ^ 25) :=
    Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  nlinarith [mul_le_mul_of_nonneg_right c_upper log3_pos.le]

theorem nine_eighths_rpow_c : (9 / 8 : ℝ) ^ c ≤ 1061 / 1000 := by
  rw [← Real.log_le_log_iff (by positivity) (by norm_num), Real.log_rpow (by norm_num)]
  have h : Real.log (9 / 8 : ℝ) ≤ Real.log ((1061 / 1000 : ℝ) ^ 2) :=
    Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow] at h
  push_cast at h
  have h0 : 0 ≤ Real.log (9 / 8 : ℝ) := Real.log_nonneg (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right c_upper h0]

theorem two_rpow_c : (2 : ℝ) ^ c = (2 * (1 - p))⁻¹ := by
  have hq0 : 0 < 2 * (1 - p) := by linarith [p_upper]
  rw [Real.rpow_def_of_pos (by norm_num), c, mul_div_cancel₀ _ log2_pos.ne', Real.exp_neg,
    Real.exp_log hq0]

private theorem exponent_algebra {P T a b : ℝ} (hP : P ≠ 0) (hT : T ≠ 0) :
    b + (-(P * T + b) / (P * T)) * T =
      a + ((P * (-a) + (1 - P) * (-b)) / (P * T) - 1) * T := by
  field_simp
  ring

/-- The rate `(q/p) 3^c` of the tilted count is `3^(γ-1)`. -/
theorem rate_eq : (1 - p) * 3 ^ c = p * 3 ^ (gamma - 1) := by
  have hp : 0 < p := by linarith [p_lower]
  have hq : 0 < 1 - p := by linarith [p_upper]
  have h2 : Real.log 2 = p * Real.log 3 := by rw [p, div_mul_cancel₀ _ log3_pos.ne']
  have hg : gamma = (p * (-Real.log p) + (1 - p) * (-Real.log (1 - p))) / (p * Real.log 3) := by
    have hH : Real.binEntropy (Real.log 2 / Real.log 3) =
        p * Real.log p⁻¹ + (1 - p) * Real.log (1 - p)⁻¹ := rfl
    rw [← h2, gamma, hH, Real.log_inv, Real.log_inv]
  have hc : c = -(p * Real.log 3 + Real.log (1 - p)) / (p * Real.log 3) := by
    rw [← h2, c, Real.log_mul (by norm_num) hq.ne']
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [Real.log_mul hq.ne' (by positivity), Real.log_mul hp.ne' (by positivity),
    Real.log_rpow (by norm_num), Real.log_rpow (by norm_num), hc, hg]
  exact exponent_algebra hp.ne' log3_pos.ne'

theorem gamma_lt_one : gamma < 1 := by
  rw [gamma, div_lt_one log2_pos, Real.binEntropy_lt_log_two]
  have := p_lower
  rw [p] at this
  intro h
  rw [h] at this
  norm_num at this

theorem gamma_le_gammaPrime : gamma ≤ gammaPrime := by
  have hp : 0 < p := by linarith [p_lower]
  rw [gammaPrime, Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
  have h1 : (3 : ℝ) ^ gamma = 3 * 3 ^ (gamma - 1) := by
    rw [Real.rpow_sub_one (by norm_num)]
    ring
  rw [h1]
  have h2 := rate_eq
  have h3 : (1 - p) * 3 ^ c ≤ (1 - p) * (811 / 500) :=
    mul_le_mul_of_nonneg_left three_rpow_c_upper (by linarith [p_upper])
  have h4 : (0 : ℝ) < 3 ^ (gamma - 1) := by positivity
  by_contra! hlt
  have h5 : p * (19 / 20) < p * 3 ^ (gamma - 1) := mul_lt_mul_of_pos_left (by linarith) hp
  linarith [p_lower]

/-! ### The count -/

open Classical in
/-- The numbers passing the `L`-step exit test at cutoff `X`. -/
noncomputable def exitCandidates (X L : ℕ) : Finset ℕ :=
  (range (X + 1)).filter (ExitCandidate X L)

theorem mem_exitCandidates {X L x : ℕ} : x ∈ exitCandidates X L ↔ ExitCandidate X L x := by
  classical
  rw [exitCandidates, mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le h.1, h⟩⟩

theorem tilt_weight {k I : ℕ} (h : (2 : ℝ) ^ k ≤ 9 / 8 * 3 ^ I) :
    (1 / 2 : ℝ) ^ k ≤ (1 - p) ^ k * ((9 / 8) ^ c * ((3 : ℝ) ^ c) ^ I) := by
  have hq : 0 < 1 - p := by linarith [p_upper]
  have hc0 : 0 ≤ c := by linarith [c_lower]
  have e1 : (1 / 2 : ℝ) ^ k = (1 - p) ^ k * ((2 : ℝ) ^ c) ^ k := by
    rw [two_rpow_c, ← mul_pow]
    congr 1
    field_simp
  have e2 : ((2 : ℝ) ^ c) ^ k = ((2 : ℝ) ^ k) ^ c := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  have e3 : ((3 : ℝ) ^ c) ^ I = ((3 : ℝ) ^ I) ^ c := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  rw [e1, e2, e3, ← Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow (by positivity) h hc0

/-- **Exit count, entropy exponent.**  For every cutoff `X` and every horizon
`L ≥ 3 ⌊log₃ X⌋ + 1`, at most `4 X ^ γ` numbers pass the exit test. -/
theorem card_exitCandidates_le (X L : ℕ) (hL : 3 * Nat.log 3 X + 1 ≤ L) :
    ((exitCandidates X L).card : ℝ) ≤ 4 * (X : ℝ) ^ gamma := by
  classical
  rcases Nat.eq_zero_or_pos X with hX | hX
  · have he : exitCandidates X L = ∅ := by
      ext x
      rw [mem_exitCandidates]
      constructor
      · intro h
        have h1 := h.1
        have h2 := h.2.1
        omega
      · intro h
        simp at h
    rw [he]
    simp only [card_empty, Nat.cast_zero]
    positivity
  set I := Nat.log 3 X with hIdef
  have hI : 3 ^ I ≤ X := Nat.pow_log_le_self 3 hX.ne'
  have hI' : X < 3 ^ (I + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hIR : (3 : ℝ) ^ I ≤ X := by exact_mod_cast hI
  have hp : 0 < p := by linarith [p_lower]
  have hq : 0 < 1 - p := by linarith [p_upper]
  let S := (range (9 * 3 ^ I + 1)).filter (fun k => 8 * 2 ^ k ≤ 9 * 3 ^ I)
  have hS {k : ℕ} (hk : k ∈ S) : (2 : ℝ) ^ k ≤ 9 / 8 * 3 ^ I := by
    have h : 8 * 2 ^ k ≤ 9 * 3 ^ I := (mem_filter.mp hk).2
    have h' : (8 : ℝ) * 2 ^ k ≤ 9 * 3 ^ I := by exact_mod_cast h
    linarith
  have hsub : exitCandidates X L ⊆
      S.biUnion (fun k => (range (X + 1)).filter (fun x => shortcutOddCount k x = I)) := by
    intro x hx
    have hx' := mem_exitCandidates.mp hx
    obtain ⟨j, hj, hj2⟩ := exists_clock hI hL hx'
    have hN : 8 * 2 ^ j ≤ 9 * 3 ^ I := by
      have : (8 : ℝ) * 2 ^ j ≤ 9 * 3 ^ I := by linarith
      exact_mod_cast this
    have hlt : j < 2 ^ j := Nat.lt_two_pow_self
    exact mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega), hN⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hx'.1), hj⟩⟩
  have h1 : ((exitCandidates X L).card : ℝ) ≤
      ∑ k ∈ S, (k.choose I : ℝ) * ((X / 2 ^ k : ℕ) + 1) := by
    have h := ((card_le_card hsub).trans card_biUnion_le).trans
      (sum_le_sum fun k _ => card_fiber_le X k I)
    exact_mod_cast h
  let W : ℝ := (9 / 8) ^ c * ((3 : ℝ) ^ c) ^ I
  have hW : 0 < W := by positivity
  have h2 : ∑ k ∈ S, (k.choose I : ℝ) * ((X / 2 ^ k : ℕ) + 1) ≤
      ∑ k ∈ S, (17 / 8 * X * W) * ((k.choose I : ℝ) * (1 - p) ^ k) := by
    apply sum_le_sum
    intro k hk
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hdiv : ((X / 2 ^ k : ℕ) : ℝ) ≤ X / 2 ^ k := by
      have := @Nat.cast_div_le ℝ _ _ _ X (2 ^ k)
      simpa using this
    have hb : ((X / 2 ^ k : ℕ) : ℝ) + 1 ≤ 17 / 8 * X * (1 / 2) ^ k := by
      have hk' := hS hk
      calc ((X / 2 ^ k : ℕ) : ℝ) + 1 ≤ X / 2 ^ k + 1 := by linarith
        _ = (X + 2 ^ k) * (1 / 2) ^ k := by
          rw [one_div, inv_pow]
          field_simp
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
    have hw := tilt_weight (hS hk)
    calc (k.choose I : ℝ) * ((X / 2 ^ k : ℕ) + 1)
        ≤ (k.choose I : ℝ) * (17 / 8 * X * ((1 - p) ^ k * W)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hb.trans (mul_le_mul_of_nonneg_left hw (by positivity))
      _ = _ := by ring
  have h3 : ∑ k ∈ S, (k.choose I : ℝ) * (1 - p) ^ k ≤ (1 - p) ^ I * (1 / p ^ (I + 1)) := by
    have h := sum_choose_le hq.le (by linarith) (9 * 3 ^ I + 1) I
    rw [sub_sub_cancel] at h
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) h
    intros
    positivity
  let t : ℝ := 3 ^ (gamma - 1)
  have ht : 0 < t := by positivity
  have hrate : (1 - p) * 3 ^ c = p * t := rate_eq
  have h4 : W * ((1 - p) ^ I * (1 / p ^ (I + 1))) = (9 / 8) ^ c / p * t ^ I := by
    have e : ((3 : ℝ) ^ c) ^ I * (1 - p) ^ I = p ^ I * t ^ I := by
      rw [← mul_pow, ← mul_pow, mul_comm, hrate]
    calc W * ((1 - p) ^ I * (1 / p ^ (I + 1)))
        = (9 / 8) ^ c * (((3 : ℝ) ^ c) ^ I * (1 - p) ^ I) * (1 / p ^ (I + 1)) := by
          simp only [W]; ring
      _ = _ := by
          rw [e, pow_succ]
          field_simp
  have h5 : t ^ I * t ≤ (X : ℝ) ^ gamma / X := by
    rw [← Real.rpow_sub_one hXR.ne', ← pow_succ]
    have e : t ^ (I + 1) = ((3 : ℝ) ^ (I + 1)) ^ (gamma - 1) := by
      simp only [t]
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    rw [e]
    apply Real.rpow_le_rpow_of_nonpos hXR _ (by linarith [gamma_lt_one])
    exact_mod_cast hI'.le
  have h6 : 17 / 8 * (9 / 8 : ℝ) ^ c ≤ 4 * (p * t) := by
    rw [← hrate]
    have a1 := nine_eighths_rpow_c
    have a2 : (31 / 84 : ℝ) * (8 / 5) ≤ (1 - p) * 3 ^ c :=
      mul_le_mul (by linarith [p_upper]) three_rpow_c_lower (by norm_num) hq.le
    linarith
  have h7 : 17 / 8 * X * ((9 / 8) ^ c / p * t ^ I) ≤ 4 * (X : ℝ) ^ gamma := by
    have e : 17 / 8 * X * ((9 / 8 : ℝ) ^ c / p * t ^ I) =
        (17 / 8 * (9 / 8 : ℝ) ^ c) * (X * (t ^ I / p)) := by ring
    rw [e]
    calc (17 / 8 * (9 / 8 : ℝ) ^ c) * (X * (t ^ I / p))
        ≤ (4 * (p * t)) * (X * (t ^ I / p)) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = 4 * (X * (t ^ I * t)) := by field_simp
      _ ≤ 4 * (X * ((X : ℝ) ^ gamma / X)) := by gcongr
      _ = _ := by field_simp
  calc ((exitCandidates X L).card : ℝ)
      ≤ ∑ k ∈ S, (17 / 8 * X * W) * ((k.choose I : ℝ) * (1 - p) ^ k) := h1.trans h2
    _ = (17 / 8 * X * W) * ∑ k ∈ S, (k.choose I : ℝ) * (1 - p) ^ k := by rw [mul_sum]
    _ ≤ (17 / 8 * X * W) * ((1 - p) ^ I * (1 / p ^ (I + 1))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 17 / 8 * X * (W * ((1 - p) ^ I * (1 / p ^ (I + 1)))) := by ring
    _ = 17 / 8 * X * ((9 / 8) ^ c / p * t ^ I) := by rw [h4]
    _ ≤ _ := h7

/-- **Exit count, round exponent.**  The bound of n-1a4144c3db: `|E_{X,L}| ≤ 4 X ^ γ'` with
`γ' = log₃ (57/20)`, for every `X` and every `L ≥ 3 ⌊log₃ X⌋ + 1`. -/
theorem card_exitCandidates_le_gammaPrime (X L : ℕ) (hL : 3 * Nat.log 3 X + 1 ≤ L) :
    ((exitCandidates X L).card : ℝ) ≤ 4 * (X : ℝ) ^ Real.logb 3 (57 / 20) := by
  rcases Nat.eq_zero_or_pos X with hX | hX
  · have he : exitCandidates X L = ∅ := by
      ext x
      rw [mem_exitCandidates]
      constructor
      · intro h
        have h1 := h.1
        have h2 := h.2.1
        omega
      · intro h
        simp at h
    rw [he]
    simp only [card_empty, Nat.cast_zero]
    positivity
  · refine (card_exitCandidates_le X L hL).trans ?_
    have h1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
    have := Real.rpow_le_rpow_of_exponent_le h1 gamma_le_gammaPrime
    rw [gammaPrime] at this
    linarith

#print axioms card_exitCandidates_le
#print axioms card_exitCandidates_le_gammaPrime

end CollatzConjecture.ExitCandidateCount
