import Collatz.Ledger.MixedResiduesMore

/-!
# No local Lyapunov weight of logarithmic-plus-local shape

Part lean-e312da54cfe4 (paper proof n-0118c01266). With `T = shortcutStep`,
`p r = 2^(r+1) - 2` and `s r = (3^(r+1) - 1)/4`:

* `orbit` : for odd `r`, `T^(r+3) (p r) = s r`
  (`T (p r) = 2^r - 1`, `T^j (2^r - 1) = 3^j 2^(r-j) - 1`, then `(3^r-1)/2` odd, then `s r`).
* `tuple_p`, `tuple_s` : for `r = 36m + 5` the five local valuations
  `(v₂ n, v₂ (n+1), v₃ n, v₃ (n+1), v₃ (2n+1))` are `(1,0,0,2,0)` at `p r` and
  `(1,0,0,1,0)` at `s r`.
* `no_local_lyapunov` : for every `α > 0`, `M ≥ 1`, every `F : ℕ⁵ → ℝ` and every
  `φ : ℕ → ℝ`, the weight `W n = α log n + F(tuple n) + φ(n mod M)` does **not** satisfy
  `W (T n) ≤ W n` for all `n > 1`.

The endpoint gap `log (s r / p r) ≥ (r+1) log (3/2) - log 8` is unbounded while the local
terms take fixed values on the family, which forces the contradiction.
-/

namespace CollatzConjecture.LocalLyapunovNoGo

open Function

/-- The five local valuations (`Nat.factorization n p` is the `p`-adic valuation). -/
def tuple (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (n.factorization 2, (n + 1).factorization 2, n.factorization 3, (n + 1).factorization 3,
    (2 * n + 1).factorization 3)

/-- A local Lyapunov weight. -/
noncomputable def W (α : ℝ) (M : ℕ) (F : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ) (φ : ℕ → ℝ) (n : ℕ) : ℝ :=
  α * Real.log n + F (tuple n) + φ (n % M)

theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  have he : Even n := Nat.even_iff.mpr h
  simp [shortcutStep, he] <;> omega

theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  have he : ¬ Even n := by rw [Nat.even_iff]; omega
  simp [shortcutStep, he] <;> omega

/-- The rising segment `T^j (2^j a - 1) = 3^j a - 1` for `a ≥ 1`. -/
theorem rise (j : ℕ) (a : ℕ) (ha : 1 ≤ a) :
    shortcutStep^[j] (2 ^ j * a - 1) = 3 ^ j * a - 1 := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply]
    have hz : 1 ≤ 2 ^ j * a := Nat.mul_pos (Nat.two_pow_pos j) ha
    have h2 : shortcutStep (2 * (2 ^ j * a) - 1) = 2 ^ j * (3 * a) - 1 := by
      rw [step_odd (n := 2 * (2 ^ j * a) - 1) (by omega)]
      have e : 2 ^ j * (3 * a) = 3 * (2 ^ j * a) := by ring
      rw [e]; omega
    rw [show 2 ^ (j + 1) * a = 2 * (2 ^ j * a) by ring, h2, ih (3 * a) (by omega),
      show 3 ^ j * (3 * a) = 3 ^ (j + 1) * a by ring]

/-- The orbit `T^(r+3) (2^(r+1) - 2) = (3^(r+1) - 1)/4` for odd `r`. -/
theorem orbit (r : ℕ) (hr : r % 2 = 1) :
    shortcutStep^[r + 3] (2 ^ (r + 1) - 2) = (3 ^ (r + 1) - 1) / 4 := by
  have hA : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3odd : 3 ^ r % 4 = 3 := by
    obtain ⟨t, rfl⟩ : ∃ t, r = 2 * t + 1 := ⟨r / 2, by omega⟩
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hX : 1 ≤ 3 ^ r := Nat.one_le_pow _ _ (by norm_num)
  -- first step
  have s1 : shortcutStep (2 ^ (r + 1) - 2) = 2 ^ r * 1 - 1 := by
    rw [pow_succ, step_even (n := 2 ^ r * 2 - 2) (by omega)]
    omega
  -- rise
  have s2 : shortcutStep^[r] (2 ^ r * 1 - 1) = 3 ^ r * 1 - 1 := rise r 1 le_rfl
  -- two more steps
  have s3 : shortcutStep (3 ^ r * 1 - 1) = (3 ^ r - 1) / 2 := by
    rw [mul_one, step_even (n := 3 ^ r - 1) (by omega)]
  have s4 : shortcutStep ((3 ^ r - 1) / 2) = (3 ^ (r + 1) - 1) / 4 := by
    rw [step_odd (n := (3 ^ r - 1) / 2) (by omega), pow_succ]
    omega
  rw [show r + 3 = (r + 1) + 1 + 1 by omega, iterate_succ_apply', iterate_succ_apply',
    iterate_succ_apply, s1, s2, s3, s4]

/-- Orbits started in `{0,1,2}` stay there. -/
theorem iterate_le_two {y : ℕ} (hy : y ≤ 2) (k : ℕ) : shortcutStep^[k] y ≤ 2 := by
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    rw [iterate_succ_apply']
    generalize hz : shortcutStep^[k] y = z at ih ⊢
    interval_cases z <;> first | decide | simp [shortcutStep, Nat.even_iff]

/-- If the endpoint exceeds `2`, every earlier point exceeds `1`. -/
theorem intermediates_gt_one {x k : ℕ} (hk : 2 < shortcutStep^[k] x) :
    ∀ i < k, 1 < shortcutStep^[i] x := by
  intro i hi
  by_contra h
  have hle : shortcutStep^[i] x ≤ 2 := by omega
  have := iterate_le_two hle (k - i)
  rw [← iterate_add_apply, Nat.sub_add_cancel hi.le] at this
  omega

/-- A weight that never increases on `n > 1` never increases along orbits that stay `> 1`. -/
theorem weight_descends {V : ℕ → ℝ} (hV : ∀ n, 1 < n → V (shortcutStep n) ≤ V n) :
    ∀ k x, (∀ i < k, 1 < shortcutStep^[i] x) → V (shortcutStep^[k] x) ≤ V x := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [iterate_succ_apply']
    exact le_trans (hV _ (hx k (by omega))) (ih x (fun i hi => hx i (by omega)))

theorem pval_eq {p a k : ℕ} [hp : Fact p.Prime] (ha : a ≠ 0) (h1 : p ^ k ∣ a)
    (h2 : ¬ p ^ (k + 1) ∣ a) : a.factorization p = k := by
  have e1 := (hp.out.pow_dvd_iff_le_factorization ha).mp h1
  have e2 : ¬ (k + 1 ≤ a.factorization p) := fun h =>
    h2 ((hp.out.pow_dvd_iff_le_factorization ha).mpr h)
  omega

theorem pow2_mod27 (m : ℕ) : 2 ^ (36 * m + 6) % 27 = 10 := by
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem pow2_mod3 (m : ℕ) : 2 ^ (36 * m + 6) % 3 = 1 := by
  have := pow2_mod27 m
  omega

theorem pow2_mod4 (m : ℕ) : 2 ^ (36 * m + 6) % 4 = 0 := by
  rw [pow_add, Nat.mul_mod]
  norm_num

theorem pow3_mod16 (m : ℕ) : 3 ^ (36 * m + 6) % 16 = 9 := by
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem pow3_mod27 (m : ℕ) : 3 ^ (36 * m + 6) % 27 = 0 := by
  rw [pow_add, Nat.mul_mod]
  norm_num

/-- Local valuations at `p r = 2^(r+1) - 2`, `r = 36m + 5`. -/
theorem tuple_p (m : ℕ) : tuple (2 ^ (36 * m + 6) - 2) = (1, 0, 0, 2, 0) := by
  have h27 := pow2_mod27 m
  have h4 := pow2_mod4 m
  generalize 2 ^ (36 * m + 6) = A at h27 h4 ⊢
  simp only [tuple, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact pval_eq (p := 2) (k := 1) (by omega) (by rw [pow_one]; omega) (by norm_num <;> omega)
  · exact Nat.factorization_eq_zero_of_not_dvd (by omega)
  · exact Nat.factorization_eq_zero_of_not_dvd (by omega)
  · exact pval_eq (p := 3) (k := 2) (by omega) (by norm_num <;> omega) (by norm_num <;> omega)
  · exact Nat.factorization_eq_zero_of_not_dvd (by omega)

/-- Local valuations at `s r = (3^(r+1) - 1)/4`, `r = 36m + 5`. -/
theorem tuple_s (m : ℕ) : tuple ((3 ^ (36 * m + 6) - 1) / 4) = (1, 0, 0, 1, 0) := by
  have h16 := pow3_mod16 m
  have h27 := pow3_mod27 m
  generalize 3 ^ (36 * m + 6) = B at h16 h27 ⊢
  simp only [tuple, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact pval_eq (p := 2) (k := 1) (by omega) (by rw [pow_one]; omega) (by norm_num <;> omega)
  · exact Nat.factorization_eq_zero_of_not_dvd (by omega)
  · exact Nat.factorization_eq_zero_of_not_dvd (by omega)
  · exact pval_eq (p := 3) (k := 1) (by omega) (by rw [pow_one]; omega) (by norm_num <;> omega)
  · exact Nat.factorization_eq_zero_of_not_dvd (by omega)

/-- **No-go.** No weight `α log n + F(local valuations) + φ(n mod M)` with `α > 0` is
nonincreasing under the shortcut map on all `n > 1`. -/
theorem no_local_lyapunov (α : ℝ) (hα : 0 < α) (M : ℕ) (hM : 1 ≤ M)
    (F : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ) (φ : ℕ → ℝ) :
    ¬ ∀ n : ℕ, 1 < n → W α M F φ (shortcutStep n) ≤ W α M F φ n := by
  intro hW
  set Φ : ℝ := ∑ i ∈ Finset.range M, |φ i| with hΦ
  have hφ : ∀ n : ℕ, |φ (n % M)| ≤ Φ := fun n =>
    Finset.single_le_sum (f := fun i => |φ i|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.mod_lt _ (by omega)))
  set L : ℝ := Real.log 3 - Real.log 2 with hL
  have hLpos : 0 < L := by
    have := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
    linarith
  set K : ℝ := F (1, 0, 0, 2, 0) - F (1, 0, 0, 1, 0) + 2 * Φ with hK
  obtain ⟨m, hm⟩ := exists_nat_gt ((K + α * Real.log 8) / (α * (36 * L)))
  have hm' : K + α * Real.log 8 < (m : ℝ) * (α * (36 * L)) :=
    (div_lt_iff₀ (mul_pos hα (by linarith))).mp hm
  -- the family member
  set r := 36 * m + 5 with hr
  have hr1 : r + 1 = 36 * m + 6 := by omega
  have horb := orbit r (by omega)
  rw [hr1] at horb
  set p := 2 ^ (36 * m + 6) - 2 with hp
  set s := (3 ^ (36 * m + 6) - 1) / 4 with hs
  have h16 := pow3_mod16 m
  have hB : 16 ≤ 3 ^ (36 * m + 6) := by
    calc 16 ≤ 3 ^ 6 := by norm_num
      _ ≤ 3 ^ (36 * m + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsgt : 2 < s := by omega
  have hdesc : W α M F φ s ≤ W α M F φ p := by
    have h := weight_descends (V := W α M F φ) hW (r + 3) p
    rw [horb] at h
    exact h (intermediates_gt_one (by rw [horb]; exact hsgt))
  -- unfold and use the fixed valuations
  have ts : tuple s = (1, 0, 0, 1, 0) := tuple_s m
  have tp : tuple p = (1, 0, 0, 2, 0) := tuple_p m
  simp only [W] at hdesc
  rw [ts, tp] at hdesc
  have hφs := hφ s
  have hφp := hφ p
  -- real bounds on the endpoints
  have hA6 : 64 ≤ 2 ^ (36 * m + 6) := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ (36 * m + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp_pos : (0 : ℝ) < p := by
    have : 0 < p := by omega
    exact_mod_cast this
  have hp_le : (p : ℝ) ≤ 2 ^ (36 * m + 6) := by
    have : p ≤ 2 ^ (36 * m + 6) := Nat.sub_le _ _
    exact_mod_cast this
  have hs_ge : (3 : ℝ) ^ (36 * m + 6) / 8 ≤ s := by
    have : 3 ^ (36 * m + 6) ≤ 8 * s := by omega
    have h' : ((3 : ℕ) ^ (36 * m + 6) : ℝ) ≤ 8 * (s : ℝ) := by exact_mod_cast this
    push_cast at h'
    linarith
  have hlog_s : ((36 * m + 6 : ℕ) : ℝ) * Real.log 3 - Real.log 8 ≤ Real.log s := by
    have h1 := Real.log_le_log (by positivity) hs_ge
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at h1
    exact h1
  have hlog_p : Real.log p ≤ ((36 * m + 6 : ℕ) : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log hp_pos hp_le
    rw [Real.log_pow] at h1
    exact h1
  have hgap : α * (((36 * m + 6 : ℕ) : ℝ) * L - Real.log 8) ≤ α * Real.log s - α * Real.log p := by
    have : ((36 * m + 6 : ℕ) : ℝ) * L - Real.log 8 ≤ Real.log s - Real.log p := by
      rw [hL]; nlinarith
    nlinarith
  have hbig : (m : ℝ) * (36 * L) ≤ ((36 * m + 6 : ℕ) : ℝ) * L := by
    push_cast
    nlinarith
  have hcontra : K < α * (((36 * m + 6 : ℕ) : ℝ) * L - Real.log 8) := by
    have := mul_le_mul_of_nonneg_left hbig hα.le
    nlinarith
  have habs1 := neg_abs_le (φ (s % M))
  have habs2 := le_abs_self (φ (p % M))
  rw [hK] at hcontra
  linarith

end CollatzConjecture.LocalLyapunovNoGo
