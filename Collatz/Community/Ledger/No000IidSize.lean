import Mathlib

/-!
# iid `no-000` super-atom baseline: the exact size tail

CLAUDE_SPEC_3, Item 4a.  If the offspring residues of the `no-000` super-atom tree were
independent and uniform in `{0,1,2}`, its size generating function `A(w) = 𝔼[w^{|T|/3}]`
(every super-atom has three nodes) is the power series solution of

  `3 A = w (1 + A + A²)`,  `A(0) = 0`.

Here `a k = [w^k] A = Pr(|T| = 3k)` is defined by the coefficient recursion of this equation
and `functional_equation` proves the equation in `PowerSeries ℚ`.

Main result (`tail_closed`): with `trinomial n = ∑ⱼ C(n,2j)·C(2j,j)` the central trinomial
coefficient (the coefficient of `x^n` in `(1+x+x²)^n`),

  `Pr(|T| > 3K) = 1 - ∑_{k ≤ K} a k = (trinomial K + trinomial (K+1)) / (2·3^K)`.

The proof is exact.  The powers `A^h` are the first-passage laws of the lazy walk with steps
`-1, 0, +1` (probability `1/3` each), so `s K h = 1 - ∑_{k ≤ K} [w^k] A^h` satisfies the
survival recursion (`s_succ`).  The reflection principle (`s_eq`) gives
`3^K s K h = ∑_{d = 1-h}^{h} N K d`, where `N K d` counts the lazy walks of length `K` ending at
`d`.  Finally `N K 0 = trinomial K` (`N_zero_eq_trinomial`).  The asymptotic
`Pr(|T| > n) ~ (3/√π) n^{-1/2}` is derived from this closed form in `No000IidSizeAsymptotic`.
-/

namespace CollatzConjecture.No000IidSize

open PowerSeries Finset

/-- `a k = Pr(|T| = 3k)` for the iid super-atom tree: the coefficient recursion of
`3A = w(1 + A + A²)`, `A(0) = 0`. -/
def a : ℕ → ℚ
  | 0 => 0
  | k + 1 => ((if k = 0 then 1 else 0) + a k + ∑ i : Fin (k + 1), a i * a (k - i)) / 3

theorem a_zero : a 0 = 0 := by simp [a]

theorem a_succ (k : ℕ) :
    a (k + 1) = ((if k = 0 then 1 else 0) + a k + ∑ i ∈ range (k + 1), a i * a (k - i)) / 3 := by
  rw [a, Fin.sum_univ_eq_sum_range (fun i => a i * a (k - i)) (k + 1)]

/-- The size generating function `A = ∑ a k w^k`. -/
noncomputable def A : PowerSeries ℚ := PowerSeries.mk a

theorem coeff_A (k : ℕ) : coeff k A = a k := by simp [A]

theorem constantCoeff_A : constantCoeff A = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_A, a_zero]

/-- **The functional equation** `3A = w(1 + A + A²)`. -/
theorem functional_equation : (3 : PowerSeries ℚ) * A = X * (1 + A + A ^ 2) := by
  ext n
  rcases n with _ | k
  · simp [coeff_A, a_zero]
  · rw [coeff_succ_X_mul]
    have h3 : (3 : PowerSeries ℚ) = C (3 : ℚ) := (map_ofNat C 3).symm
    rw [h3, coeff_C_mul, coeff_A, a_succ, map_add, map_add, coeff_one, coeff_A, pow_two,
      coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_A]
    ring

/-- `F h k = [w^k] A^h`, the law of the total size (in super-atoms) of `h` independent trees. -/
theorem coeff_pow_succ (h k : ℕ) :
    3 * coeff (k + 1) (A ^ (h + 1)) =
      coeff k (A ^ h) + coeff k (A ^ (h + 1)) + coeff k (A ^ (h + 2)) := by
  have e : (3 : PowerSeries ℚ) * A ^ (h + 1) = X * (A ^ h + A ^ (h + 1) + A ^ (h + 2)) := by
    calc (3 : PowerSeries ℚ) * A ^ (h + 1) = A ^ h * ((3 : PowerSeries ℚ) * A) := by ring
      _ = X * (A ^ h + A ^ (h + 1) + A ^ (h + 2)) := by rw [functional_equation]; ring
  have := congrArg (coeff (k + 1)) e
  have h3 : (3 : PowerSeries ℚ) = C (3 : ℚ) := (map_ofNat C 3).symm
  rw [h3, coeff_C_mul, coeff_succ_X_mul, map_add, map_add] at this
  exact this

theorem coeff_zero_pow_succ (h : ℕ) : coeff 0 (A ^ (h + 1)) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_A, zero_pow (Nat.succ_ne_zero h)]

/-- Survival function: the probability that `h` independent trees have more than `K`
super-atoms in total. -/
noncomputable def s (K h : ℕ) : ℚ := 1 - ∑ k ∈ range (K + 1), coeff k (A ^ h)

theorem s_zero_right (K : ℕ) : s K 0 = 0 := by
  simp [s, coeff_one]

theorem s_zero_left (h : ℕ) : s 0 (h + 1) = 1 := by
  simp [s, coeff_zero_pow_succ]

/-- The survival recursion of the lazy walk with steps `-1, 0, +1`. -/
theorem s_succ (K h : ℕ) : s (K + 1) (h + 1) = (s K h + s K (h + 1) + s K (h + 2)) / 3 := by
  unfold s
  rw [Finset.sum_range_succ' _ (K + 1), coeff_zero_pow_succ]
  have : ∀ k ∈ range (K + 1), coeff (k + 1) (A ^ (h + 1)) =
      (coeff k (A ^ h) + coeff k (A ^ (h + 1)) + coeff k (A ^ (h + 2))) / 3 := by
    intro k _
    have := coeff_pow_succ h k
    linarith
  rw [Finset.sum_congr rfl this, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  ring

/-- `N K d` = number of walks of length `K` with steps `-1, 0, +1` from `0` to `d`. -/
def N : ℕ → ℤ → ℕ
  | 0, d => if d = 0 then 1 else 0
  | K + 1, d => N K (d - 1) + N K d + N K (d + 1)

theorem N_succ (K : ℕ) (d : ℤ) : N (K + 1) d = N K (d - 1) + N K d + N K (d + 1) := rfl

theorem N_neg (K : ℕ) (d : ℤ) : N K (-d) = N K d := by
  induction K generalizing d with
  | zero => simp [N]
  | succ K ih =>
    rw [N_succ, N_succ, show -d - 1 = -(d + 1) by ring, show -d + 1 = -(d - 1) by ring, ih, ih,
      ih]
    ring

/-- **Reflection principle.** `3^K · s K h = ∑_{d = 1-h}^{h} N K d`. -/
theorem s_eq (K h : ℕ) :
    (3 : ℚ) ^ K * s K h = ∑ i ∈ range (2 * h), (N K ((i : ℤ) + 1 - h) : ℚ) := by
  induction K generalizing h with
  | zero =>
    rcases h with _ | h
    · simp [s_zero_right]
    · rw [s_zero_left, pow_zero, one_mul, Finset.sum_eq_single h]
      · simp [N]
      · intro i _ hi
        have : (i : ℤ) + 1 - ((h + 1 : ℕ) : ℤ) ≠ 0 := by push_cast; omega
        simp [N]; omega
      · intro hh; exact absurd (Finset.mem_range.mpr (by omega)) hh
  | succ K ih =>
    rcases h with _ | h
    · simp [s_zero_right]
    · rw [s_succ, pow_succ]
      have e : (3 : ℚ) ^ K * 3 * ((s K h + s K (h + 1) + s K (h + 2)) / 3) =
          3 ^ K * s K h + 3 ^ K * s K (h + 1) + 3 ^ K * s K (h + 2) := by ring
      rw [e, ih, ih, ih]
      set g : ℕ → ℚ := fun i => (N K ((i : ℤ) - h - 1) : ℚ) with hg
      have e1 : ∑ i ∈ range (2 * h), (N K ((i : ℤ) + 1 - h) : ℚ) =
          ∑ i ∈ range (2 * h), g (i + 2) :=
        Finset.sum_congr rfl fun i _ => by simp only [hg]; congr 2; push_cast; ring
      have e2 : ∑ i ∈ range (2 * (h + 1)), (N K ((i : ℤ) + 1 - ((h + 1 : ℕ) : ℤ)) : ℚ) =
          ∑ i ∈ range (2 * h + 2), g (i + 1) :=
        Finset.sum_congr (by ring_nf) fun i _ => by simp only [hg]; congr 2; push_cast; ring
      have e3 : ∑ i ∈ range (2 * (h + 2)), (N K ((i : ℤ) + 1 - ((h + 2 : ℕ) : ℤ)) : ℚ) =
          ∑ i ∈ range (2 * h + 4), g i :=
        Finset.sum_congr (by ring_nf) fun i _ => by simp only [hg]; congr 2; push_cast; ring
      have e4 : ∑ i ∈ range (2 * (h + 1)), (N (K + 1) ((i : ℤ) + 1 - ((h + 1 : ℕ) : ℤ)) : ℚ) =
          ∑ i ∈ range (2 * h + 2), (g i + g (i + 1) + g (i + 2)) := by
        refine Finset.sum_congr (by ring_nf) fun i _ => ?_
        rw [N_succ]
        simp only [hg]
        push_cast
        congr 3 <;> ring
      rw [e1, e2, e3, e4, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have f1 : ∑ i ∈ range (2 * h + 4), g i =
          ∑ i ∈ range (2 * h + 2), g i + g (2 * h + 2) + g (2 * h + 3) := by
        rw [show 2 * h + 4 = 2 * h + 2 + 1 + 1 by ring, Finset.sum_range_succ,
          Finset.sum_range_succ]
      have f2 : ∑ i ∈ range (2 * h + 2), g (i + 2) =
          ∑ i ∈ range (2 * h), g (i + 2) + g (2 * h + 2) + g (2 * h + 3) := by
        rw [show 2 * h + 2 = 2 * h + 1 + 1 by ring, Finset.sum_range_succ,
          Finset.sum_range_succ]
      rw [f1, f2]
      ring

/-- `Pr(|T| > 3K) = 1 - ∑_{k ≤ K} Pr(|T| = 3k)`. -/
def tail (K : ℕ) : ℚ := 1 - ∑ k ∈ range (K + 1), a k

theorem tail_eq_s (K : ℕ) : tail K = s K 1 := by
  simp [tail, s, coeff_A]

theorem tail_eq_N (K : ℕ) : (3 : ℚ) ^ K * tail K = N K 0 + N K 1 := by
  rw [tail_eq_s, s_eq]
  simp [Finset.sum_range_succ]

theorem N_succ_zero (K : ℕ) : N (K + 1) 0 = N K 0 + 2 * N K 1 := by
  rw [N_succ, zero_sub, N_neg, zero_add]; ring

/-- `W m d` = number of walks of length `m` with steps `±1` from `0` to `d`. -/
def W : ℕ → ℤ → ℕ
  | 0, d => if d = 0 then 1 else 0
  | m + 1, d => W m (d - 1) + W m (d + 1)

theorem W_succ (m : ℕ) (d : ℤ) : W (m + 1) d = W m (d - 1) + W m (d + 1) := rfl

theorem W_parity (m : ℕ) (d : ℤ) (h : ((m : ℤ) + d) % 2 = 1) : W m d = 0 := by
  induction m generalizing d with
  | zero => simp [W]; omega
  | succ m ih =>
    rw [W_succ, ih, ih] <;> push_cast at h ⊢ <;> omega

theorem W_support (m : ℕ) (d : ℤ) (h : d < -(m : ℤ)) : W m d = 0 := by
  induction m generalizing d with
  | zero => simp [W]; omega
  | succ m ih =>
    rw [W_succ, ih, ih] <;> push_cast at h ⊢ <;> omega

theorem W_choose (m i : ℕ) : W m (2 * (i : ℤ) - m) = m.choose i := by
  induction m generalizing i with
  | zero =>
    rcases i with _ | i
    · simp [W]
    · simp [W]; omega
  | succ m ih =>
    rw [W_succ]
    rcases i with _ | i
    · rw [W_support m _ (by push_cast; omega)]
      have := ih 0
      simp only [CharP.cast_eq_zero, mul_zero, zero_sub, Nat.choose_zero_right] at this ⊢
      rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring, this]
    · have h1 := ih i
      have h2 := ih (i + 1)
      rw [show 2 * ((i + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) - 1 = 2 * (i : ℤ) - m by push_cast; ring,
        show 2 * ((i + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) + 1 = 2 * ((i + 1 : ℕ) : ℤ) - m by
          push_cast; ring, h1, h2, Nat.choose_succ_succ']

theorem W_even_zero (j : ℕ) : W (2 * j) 0 = (2 * j).choose j := by
  rw [← W_choose (2 * j) j]; congr 1; push_cast; ring

theorem W_odd_zero (j : ℕ) : W (2 * j + 1) 0 = 0 :=
  W_parity _ _ (by push_cast; omega)

/-- Splitting a lazy walk into its `m` nonzero steps: `N K d = ∑ₘ C(K,m) W m d`. -/
theorem N_eq_sum (K : ℕ) (d : ℤ) : N K d = ∑ m ∈ range (K + 1), K.choose m * W m d := by
  induction K generalizing d with
  | zero => simp [N, W]
  | succ K ih =>
    rw [N_succ, ih, ih, ih]
    have hS : ∑ m ∈ range (K + 1), K.choose m * W m d =
        W 0 d + ∑ x ∈ range (K + 1), K.choose (x + 1) * (W x (d - 1) + W x (d + 1)) := by
      rw [Finset.sum_range_succ' _ K, Finset.sum_range_succ _ K, Nat.choose_succ_self, zero_mul,
        add_zero, Nat.choose_zero_right, one_mul]
      simp only [W_succ]
      ring
    rw [hS, Finset.sum_range_succ' _ (K + 1)]
    simp only [Nat.choose_succ_succ', W_succ, Nat.choose_zero_right, one_mul, add_mul, mul_add,
      Finset.sum_add_distrib]
    ring

/-- The central trinomial coefficient: the coefficient of `x^n` in `(1 + x + x²)^n`. -/
def trinomial (n : ℕ) : ℕ := ∑ j ∈ range (n + 1), n.choose (2 * j) * (2 * j).choose j

theorem sum_range_two_mul (f : ℕ → ℕ) (n : ℕ) :
    ∑ m ∈ range (2 * n), f m = ∑ j ∈ range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

theorem N_zero_eq_trinomial (K : ℕ) : N K 0 = trinomial K := by
  rw [N_eq_sum]
  have ext : ∑ m ∈ range (K + 1), K.choose m * W m 0 =
      ∑ m ∈ range (2 * (K + 1)), K.choose m * W m 0 := by
    apply Finset.sum_subset
    · intro m hm; simp at hm ⊢; omega
    · intro m _ hm
      simp at hm
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  rw [ext, sum_range_two_mul, trinomial]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [W_even_zero, W_odd_zero, mul_zero, add_zero]

/-- **Exact size tail of the iid `no-000` baseline.**
`Pr(|T| > 3K) = (T_K + T_{K+1}) / (2·3^K)`, with `T` the central trinomial coefficients. -/
theorem tail_closed (K : ℕ) :
    tail K = ((trinomial K : ℚ) + trinomial (K + 1)) / (2 * 3 ^ K) := by
  have h := tail_eq_N K
  have h2 := N_succ_zero K
  rw [← N_zero_eq_trinomial, ← N_zero_eq_trinomial, h2]
  push_cast
  rw [eq_div_iff (by positivity)]
  linarith

/-- The point law: `Pr(|T| = 3(k+1)) = tail k - tail (k+1)`. -/
theorem a_succ_eq_tail_sub (k : ℕ) : a (k + 1) = tail k - tail (k + 1) := by
  simp only [tail, Finset.sum_range_succ _ (k + 1)]; ring

/-- Sanity values: `Pr(|T| > 0) = 1`, `Pr(|T| > 3) = 2/3`, `Pr(|T| > 6) = 5/9`,
`Pr(|T| > 9) = 13/27`. -/
theorem tail_values : tail 0 = 1 ∧ tail 1 = 2 / 3 ∧ tail 2 = 5 / 9 ∧ tail 3 = 13 / 27 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [tail_closed] <;> simp [trinomial, Finset.sum_range_succ, Nat.choose] <;> norm_num

end CollatzConjecture.No000IidSize
