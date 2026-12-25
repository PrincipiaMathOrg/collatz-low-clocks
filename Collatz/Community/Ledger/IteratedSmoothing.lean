import Mathlib

/-! # W (19) from iterated W (9): the bookkeeping, with (9) as the single hypothesis

The research note W ("Two starting values and their arrival times", 14 Dec 2026; cited as [W] in
n-35a7408435, n-d567952f7e) proves its single-clock estimate (19) by "taking expectations in (9)"
and iterating the one-level smoothing down to a bounded level (W §16). This file does that
iteration abstractly; the analytic input (9) is a hypothesis.

* `f n i` is any family with `|f n i| ≤ 1` (in W: `f n i = E B^a_n(i)`, the mean of a transported
  observable at level `n`, index `i`).
* `avg ρ g i = ∑' j, ρ j · g (i + j)` averages over an integer pmf `ρ` (in W: `ρ q` is the law of
  `⌊G⌋`, `G ~ N(0, q/2)`, and `avg (ρ q)` is `P_q`).
* `W9Adm m q` is W's admissibility `m^{0.99} ≤ q ≤ m/40`.
* Hypothesis (9), in expectation form: `|f (m+q) i - avg (ρ q) (f m) i| ≤ C / (log m)^A` for
  admissible `(m, q)` with `m ≥ m₀` (W §16 uses (9) only through its expectation).

`telescope`: along any chain of admissible steps the errors add up. `sched M n` is a deterministic
schedule (steps `⌊N/41⌋`) from `n > 2M` to a level `l ∈ (M, 2M]` (`lev_sched`, `chain_sched`),
and `errs_sched` sums the errors by a telescoping potential, since the levels grow at least
geometrically (ratio `81/80`). Result (`iterated_smoothing`): for every `A` there are `C, M₀` such
that for `M ≥ M₀`, `n > 2M`, with `J - i` distributed as the sum of the independent rounded
Gaussians of the schedule (the composed averages `comp ρ qs`),
`|f n i - E f l (J)| ≤ C / (log M)^(A-1)`, uniformly over any family of `f` for which (9) is
uniform. This is W (19) with error `(log M)^{1-A}`.

Not here: (9) itself (W §§4–7, Tao (7.10), the merger estimate (7)), the conditional form of (9),
and the identification of `comp ρ qs` with the law of a sum of independent rounded Gaussians.
Collatz is not proved; `noNontrivialCycle`, `noDivergentOrbit` are not discharged. -/

namespace CollatzConjecture.IteratedSmoothing
open Real

/-! ### Averaging operators -/

/-- A probability mass function on `ℤ`. -/
structure IsPMF (ρ : ℤ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ ρ j
  hasSum : HasSum ρ 1

/-- `avg ρ g i = ∑' j, ρ j · g (i + j)`. -/
noncomputable def avg (ρ : ℤ → ℝ) (g : ℤ → ℝ) (i : ℤ) : ℝ := ∑' j, ρ j * g (i + j)

theorem summable_avg {ρ : ℤ → ℝ} (hρ : IsPMF ρ) {g : ℤ → ℝ} {B : ℝ} (hg : ∀ i, |g i| ≤ B)
    (i : ℤ) : Summable fun j => ρ j * g (i + j) :=
  Summable.of_norm_bounded (g := fun j => ρ j * B) (hρ.hasSum.summable.mul_right B) (fun j => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ.nonneg j)]
    exact mul_le_mul_of_nonneg_left (hg _) (hρ.nonneg j))

theorem avg_abs_le {ρ : ℤ → ℝ} (hρ : IsPMF ρ) {g : ℤ → ℝ} {B : ℝ} (hg : ∀ i, |g i| ≤ B)
    (i : ℤ) : |avg ρ g i| ≤ B := by
  have hs := summable_avg hρ hg i
  have hB : HasSum (fun j => ρ j * B) B := by simpa using hρ.hasSum.mul_right B
  have hnB : HasSum (fun j => ρ j * (-B)) (-B) := by simpa using hρ.hasSum.mul_right (-B)
  unfold avg
  rw [abs_le]
  constructor
  · exact hasSum_le (fun j => mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hg _)) (hρ.nonneg j))
      hnB hs.hasSum
  · exact hasSum_le (fun j => mul_le_mul_of_nonneg_left (le_of_abs_le (hg _)) (hρ.nonneg j))
      hs.hasSum hB

/-- Averaging is a contraction in the sup norm. -/
theorem avg_sub_abs_le {ρ : ℤ → ℝ} (hρ : IsPMF ρ) {g h : ℤ → ℝ} {B e : ℝ}
    (hg : ∀ i, |g i| ≤ B) (hh : ∀ i, |h i| ≤ B) (hgh : ∀ i, |g i - h i| ≤ e) (i : ℤ) :
    |avg ρ g i - avg ρ h i| ≤ e := by
  have h1 := summable_avg hρ hg i
  have h2 := summable_avg hρ hh i
  have hsub : avg ρ g i - avg ρ h i = avg ρ (fun x => g x - h x) i := by
    unfold avg
    rw [← (h1.hasSum.sub h2.hasSum).tsum_eq]
    congr 1
    funext j
    simp only [mul_sub]
  rw [hsub]
  exact avg_abs_le hρ hgh i

/-! ### Chains of steps -/

/-- The bottom level after the steps `qs` from level `N`. -/
def lev : ℕ → List ℕ → ℕ
  | N, [] => N
  | N, q :: qs => lev (N - q) qs

/-- The composed averages `avg (ρ q₁) ∘ avg (ρ q₂) ∘ ⋯` (the law of `J - i`). -/
noncomputable def comp (ρ : ℕ → ℤ → ℝ) : List ℕ → (ℤ → ℝ) → ℤ → ℝ
  | [], g => g
  | q :: qs, g => avg (ρ q) (comp ρ qs g)

/-- Every step `q` from level `N` satisfies `q ≤ N` and `P (N - q) q`. -/
def Chain (P : ℕ → ℕ → Prop) : ℕ → List ℕ → Prop
  | _, [] => True
  | N, q :: qs => q ≤ N ∧ P (N - q) q ∧ Chain P (N - q) qs

/-- The sum of the step errors `e (lower level)`. -/
noncomputable def errs (e : ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 0
  | N, q :: qs => e (N - q) + errs e (N - q) qs

theorem comp_abs_le {ρ : ℕ → ℤ → ℝ} (hρ : ∀ q, IsPMF (ρ q)) {g : ℤ → ℝ}
    (hg : ∀ i, |g i| ≤ 1) : ∀ (qs : List ℕ) (i : ℤ), |comp ρ qs g i| ≤ 1
  | [], i => by simp only [comp]; exact hg i
  | q :: qs, i => by simp only [comp]; exact avg_abs_le (hρ q) (comp_abs_le hρ hg qs) i

/-- **Telescoping.** If every admissible step has error at most `e (lower level)`, the composed
comparison along a chain has error at most the sum. -/
theorem telescope {ρ : ℕ → ℤ → ℝ} (hρ : ∀ q, IsPMF (ρ q)) {f : ℕ → ℤ → ℝ}
    (hf : ∀ n i, |f n i| ≤ 1) {P : ℕ → ℕ → Prop} {e : ℕ → ℝ}
    (h9 : ∀ m q, P m q → ∀ i, |f (m + q) i - avg (ρ q) (f m) i| ≤ e m) :
    ∀ (qs : List ℕ) (N : ℕ), Chain P N qs →
      ∀ i, |f N i - comp ρ qs (f (lev N qs)) i| ≤ errs e N qs := by
  intro qs
  induction qs with
  | nil => intro N _ i; simp [comp, lev, errs]
  | cons q qs ih =>
    intro N hC i
    simp only [Chain] at hC
    obtain ⟨hqN, hP, hC'⟩ := hC
    have hN : N - q + q = N := by omega
    have h1 := h9 (N - q) q hP i
    rw [hN] at h1
    have h2 := avg_sub_abs_le (hρ q) (hf (N - q)) (comp_abs_le hρ (hf _) qs) (ih (N - q) hC') i
    simp only [comp, lev, errs]
    calc |f N i - avg (ρ q) (comp ρ qs (f (lev (N - q) qs))) i|
        ≤ |f N i - avg (ρ q) (f (N - q)) i| +
          |avg (ρ q) (f (N - q)) i - avg (ρ q) (comp ρ qs (f (lev (N - q) qs))) i| :=
          abs_sub_le _ _ _
      _ ≤ e (N - q) + errs e (N - q) qs := add_le_add h1 h2

/-! ### The schedule -/

/-- W's admissibility for one smoothing step: `m^{0.99} ≤ q` and `q ≤ m/40`. -/
def W9Adm (m q : ℕ) : Prop := (m : ℝ) ^ (99 / 100 : ℝ) ≤ q ∧ 40 * q ≤ m

/-- Steps `⌊N/41⌋` from `N` until the level is at most `2M`. -/
def sched (M : ℕ) (N : ℕ) : List ℕ :=
  if h : N ≤ 2 * M ∨ N < 41 then [] else N / 41 :: sched M (N - N / 41)
termination_by N
decreasing_by omega

theorem sched_of_le {M N : ℕ} (h : N ≤ 2 * M) : sched M N = [] := by
  rw [sched, dif_pos (Or.inl h)]

theorem sched_of_gt {M N : ℕ} (hM : 20 ≤ M) (h : 2 * M < N) :
    sched M N = N / 41 :: sched M (N - N / 41) := by
  rw [sched, dif_neg (by omega)]

/-- The schedule from `N > M` ends at a level in `(M, 2M]`. -/
theorem lev_sched {M : ℕ} (hM : 20 ≤ M) :
    ∀ N, M < N → M < lev N (sched M N) ∧ lev N (sched M N) ≤ 2 * M := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    by_cases h : N ≤ 2 * M
    · rw [sched_of_le h]
      simp only [lev]
      omega
    · rw [sched_of_gt hM (by omega)]
      simp only [lev]
      exact ih _ (by omega) (by omega)

/-- `82 x^{0.99} ≤ x` for `x ≥ 82^100`. -/
theorem rpow_99_le {x : ℝ} (hx : (82 : ℝ) ^ 100 ≤ x) : 82 * x ^ (99 / 100 : ℝ) ≤ x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h1 : x ^ (99 / 100 : ℝ) * x ^ (1 / 100 : ℝ) = x := by
    rw [← Real.rpow_add hx0]
    norm_num
  have h2 : (82 : ℝ) ≤ x ^ (1 / 100 : ℝ) := by
    have h82 : ((82 : ℝ) ^ 100) ^ (1 / 100 : ℝ) = 82 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (82 : ℝ) = ((82 : ℝ) ^ 100) ^ (1 / 100 : ℝ) := h82.symm
      _ ≤ x ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) hx (by norm_num)
  have h3 : 0 ≤ x ^ (99 / 100 : ℝ) := Real.rpow_nonneg hx0.le _
  nlinarith

/-- Every step of the schedule is W-admissible and lands at a level `≥ M`. -/
theorem chain_sched {M : ℕ} (hM : (82 : ℝ) ^ 100 ≤ M) :
    ∀ N, M < N → Chain (fun m q => (M : ℝ) ≤ m ∧ W9Adm m q) N (sched M N) := by
  have hM80 : 80 ≤ M := by
    have : (80 : ℝ) ≤ M := le_trans (by norm_num) hM
    exact_mod_cast this
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    by_cases h : N ≤ 2 * M
    · rw [sched_of_le h]
      exact trivial
    · rw [sched_of_gt (by omega) (by omega)]
      simp only [Chain, W9Adm]
      have hmM : M ≤ N - N / 41 := by omega
      have hmq : N - N / 41 ≤ 82 * (N / 41) := by omega
      have hmMR : (M : ℝ) ≤ ((N - N / 41 : ℕ) : ℝ) := by exact_mod_cast hmM
      have hmqR : ((N - N / 41 : ℕ) : ℝ) ≤ 82 * ((N / 41 : ℕ) : ℝ) := by exact_mod_cast hmq
      have hr := rpow_99_le (hM.trans hmMR)
      refine ⟨by omega, ⟨hmMR, ?_, by omega⟩, ih _ (by omega) (by omega)⟩
      linarith

/-- Consecutive levels of the schedule differ by at least `c = log 81 - log 80` in `log`. -/
theorem log_gap {m : ℕ} (hm : 81 ≤ m) :
    Real.log 81 - Real.log 80 ≤ Real.log m - Real.log ((m - m / 41 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((m - m / 41 : ℕ) : ℝ) := by
    have : 0 < m - m / 41 := by omega
    exact_mod_cast this
  have hm0 : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hnat : (m - m / 41) * 81 ≤ m * 80 := by omega
  have hreal : ((m - m / 41 : ℕ) : ℝ) * 81 ≤ (m : ℝ) * 80 := by exact_mod_cast hnat
  have h := Real.log_le_log (mul_pos hpos (by norm_num)) hreal
  rw [Real.log_mul hpos.ne' (by norm_num), Real.log_mul hm0.ne' (by norm_num)] at h
  linarith

/-- `K/b² + K/(c b) ≤ K/(c a)` when `0 < a`, `b - a ≥ c > 0`. -/
theorem tele_ineq {a b c K : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (ha : 0 < a) (hab : c ≤ b - a) :
    K / b ^ 2 + K / c / b ≤ K / c / a := by
  have hb : 0 < b := by linarith
  have h1 : 0 ≤ (b - a) * b - c * a := by
    nlinarith [mul_le_mul_of_nonneg_right hab hb.le, mul_nonneg hc.le (by linarith : 0 ≤ b - a)]
  have key : K / b ^ 2 ≤ K / c / a - K / c / b := by
    rw [div_div, div_div, div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hK hc.le) hb.le) h1]
  linarith

/-- **Error sum along the schedule** (telescoping potential). -/
theorem errs_sched {M : ℕ} (hM : 81 ≤ M) {e : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (he : ∀ m : ℕ, M < m → e m ≤ K / Real.log m ^ 2) :
    ∀ N, 2 * M < N →
      errs e N (sched M N) +
          K / (Real.log 81 - Real.log 80) / Real.log ((N - N / 41 : ℕ) : ℝ) ≤
        K / (Real.log 81 - Real.log 80) / Real.log (lev N (sched M N)) +
          K / Real.log (lev N (sched M N)) ^ 2 := by
  have hc : 0 < Real.log 81 - Real.log 80 := by
    have := Real.log_lt_log (by norm_num : (0 : ℝ) < 80) (by norm_num : (80 : ℝ) < 81)
    linarith
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    rw [sched_of_gt (by omega) hN]
    simp only [errs, lev]
    by_cases h : N - N / 41 ≤ 2 * M
    · rw [sched_of_le h]
      simp only [errs, lev]
      have := he (N - N / 41) (by omega)
      linarith
    · push_neg at h
      have ih' := ih (N - N / 41) (by omega) h
      set m1 := N - N / 41 with hm1
      have he1 := he m1 (by omega)
      have hgap := log_gap (m := m1) (by omega)
      have hm2pos : 0 < Real.log ((m1 - m1 / 41 : ℕ) : ℝ) := by
        apply Real.log_pos
        have : 1 < m1 - m1 / 41 := by omega
        exact_mod_cast this
      have ht := tele_ineq hK hc hm2pos hgap
      linarith

theorem log_nat_nonneg (m : ℕ) : 0 ≤ Real.log m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    simp
  · exact Real.log_nonneg (by exact_mod_cast h)

/-! ### Main theorems -/

/-- **(19) from (9), explicit constants.** With `c = log 81 - log 80`, for `A ≥ 2`, `C ≥ 0`, if
(9) holds with `C / (log m)^A` for `m ≥ m₀`, then for `M ≥ max(m₀, 82^100)` and `n > 2M`, along
the schedule `sched M n` (ending at `l ∈ (M, 2M]`):
`|f n i - comp ρ (sched M n) (f l) i| ≤ C (1/c + 1) / (log M)^(A-1)`. -/
theorem smoothing_bound_explicit {ρ : ℕ → ℤ → ℝ} (hρ : ∀ q, IsPMF (ρ q)) {f : ℕ → ℤ → ℝ}
    (hf : ∀ n i, |f n i| ≤ 1) {A C m0 : ℝ} (hA : 2 ≤ A) (hC : 0 ≤ C)
    (h9 : ∀ m q : ℕ, m0 ≤ m → W9Adm m q → ∀ i,
      |f (m + q) i - avg (ρ q) (f m) i| ≤ C / Real.log m ^ A)
    {M n : ℕ} (hM : (82 : ℝ) ^ 100 ≤ M) (hm0 : m0 ≤ M) (hn : 2 * M < n) (i : ℤ) :
    |f n i - comp ρ (sched M n) (f (lev n (sched M n))) i| ≤
      C * (1 / (Real.log 81 - Real.log 80) + 1) / Real.log M ^ (A - 1) := by
  have hM81 : 81 ≤ M := by
    have : (81 : ℝ) ≤ M := le_trans (by norm_num) hM
    exact_mod_cast this
  have hc : 0 < Real.log 81 - Real.log 80 := by
    have := Real.log_lt_log (by norm_num : (0 : ℝ) < 80) (by norm_num : (80 : ℝ) < 81)
    linarith
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  have hlM1 : 1 ≤ Real.log M := by
    have he3 : Real.exp 1 ≤ M := by
      have := Real.exp_one_lt_d9
      have : (3 : ℝ) ≤ M := le_trans (by norm_num) hM
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos 1) he3
  have hlM : 0 < Real.log M := by linarith
  -- the chain and its levels
  have hchain := chain_sched hM n (by omega)
  have hlev := lev_sched (M := M) (by omega) n (by omega)
  have htel := telescope hρ hf (P := fun m q => (M : ℝ) ≤ m ∧ W9Adm m q)
    (e := fun m => C / Real.log m ^ A)
    (fun m q hP i => h9 m q (hm0.trans hP.1) hP.2 i) (sched M n) n hchain i
  -- the step errors in the form K / (log m)^2
  set K : ℝ := C / Real.log M ^ (A - 2) with hKdef
  have hpowM : 0 < Real.log M ^ (A - 2) := Real.rpow_pos_of_pos hlM _
  have hK : 0 ≤ K := div_nonneg hC hpowM.le
  have he : ∀ m : ℕ, M < m → C / Real.log m ^ A ≤ K / Real.log m ^ 2 := by
    intro m hm
    have hmR : (M : ℝ) ≤ m := by exact_mod_cast hm.le
    have hle : Real.log M ≤ Real.log m := Real.log_le_log hM0 hmR
    have hlm : 0 < Real.log m := lt_of_lt_of_le hlM hle
    have e1 : Real.log m ^ A = Real.log m ^ (A - 2) * Real.log m ^ 2 := by
      rw [← Real.rpow_natCast (Real.log m) 2, ← Real.rpow_add hlm]
      norm_num
    rw [e1, hKdef, div_div]
    apply div_le_div_of_nonneg_left hC (mul_pos hpowM (pow_pos hlm 2))
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hlM.le hle (by linarith))
      (pow_pos hlm 2).le
  have hsum := errs_sched hM81 hK he n hn
  -- the bottom level
  set L := lev n (sched M n) with hL
  have hLR : (M : ℝ) ≤ L := by exact_mod_cast hlev.1.le
  have hlL : Real.log M ≤ Real.log L := Real.log_le_log hM0 hLR
  have hm1pos : 0 < Real.log ((n - n / 41 : ℕ) : ℝ) := by
    apply Real.log_pos
    have : 1 < n - n / 41 := by omega
    exact_mod_cast this
  have hpot : 0 ≤ K / (Real.log 81 - Real.log 80) / Real.log ((n - n / 41 : ℕ) : ℝ) :=
    div_nonneg (div_nonneg hK hc.le) hm1pos.le
  have hb1 : K / (Real.log 81 - Real.log 80) / Real.log L ≤ K / (Real.log 81 - Real.log 80) / Real.log M :=
    div_le_div_of_nonneg_left (div_nonneg hK hc.le) hlM hlL
  have hb2 : K / Real.log L ^ 2 ≤ K / Real.log M ^ 2 :=
    div_le_div_of_nonneg_left hK (pow_pos hlM 2) (pow_le_pow_left₀ hlM.le hlL 2)
  have hb3 : K / Real.log M ^ 2 ≤ K / Real.log M :=
    div_le_div_of_nonneg_left hK hlM (by rw [sq]; exact le_mul_of_one_le_right hlM.le hlM1)
  have hfinal : K / (Real.log 81 - Real.log 80) / Real.log M + K / Real.log M =
      C * (1 / (Real.log 81 - Real.log 80) + 1) / Real.log M ^ (A - 1) := by
    have e2 : Real.log M ^ (A - 1) = Real.log M ^ (A - 2) * Real.log M := by
      rw [show A - 1 = (A - 2) + 1 by ring, Real.rpow_add hlM, Real.rpow_one]
    rw [e2, hKdef]
    have hc0 : Real.log 81 - Real.log 80 ≠ 0 := hc.ne'
    have hl0 : Real.log M ≠ 0 := hlM.ne'
    have hp0 : Real.log M ^ (A - 2) ≠ 0 := hpowM.ne'
    field_simp
    try ring
  have htel' : |f n i - comp ρ (sched M n) (f L) i| ≤
      errs (fun m => C / Real.log m ^ A) n (sched M n) := htel
  linarith

/-- **W (19) from W (9), uniform form.** Let `F` be a family of bounded level functions
(in W: the means `E B^a_n(i)` of all observables `a` with a fixed cutoff) for which (9) holds in
expectation form uniformly. Then for every `A` there are `C, M₀` such that for `M ≥ M₀` and
`n > 2M` there is one deterministic schedule `qs` of W-admissible steps, ending at a level
`l ∈ (M, 2M]`, with `|f n i - comp ρ qs (f l) i| ≤ C / (log M)^(A-1)` for all `f ∈ F` and all `i`. -/
theorem iterated_smoothing {ρ : ℕ → ℤ → ℝ} (hρ : ∀ q, IsPMF (ρ q)) (F : Set (ℕ → ℤ → ℝ))
    (hF : ∀ f ∈ F, ∀ n i, |f n i| ≤ 1)
    (h9 : ∀ A : ℝ, ∃ C m0 : ℝ, ∀ f ∈ F, ∀ m q : ℕ, m0 ≤ m → W9Adm m q → ∀ i,
      |f (m + q) i - avg (ρ q) (f m) i| ≤ C / Real.log m ^ A) :
    ∀ A : ℝ, ∃ C M0 : ℝ, ∀ M n : ℕ, M0 ≤ M → 2 * M < n →
      ∃ qs : List ℕ, Chain (fun m q => (M : ℝ) ≤ m ∧ W9Adm m q) n qs ∧
        M < lev n qs ∧ lev n qs ≤ 2 * M ∧
        ∀ f ∈ F, ∀ i, |f n i - comp ρ qs (f (lev n qs)) i| ≤ C / Real.log M ^ (A - 1) := by
  intro A
  obtain ⟨C, m0, hC9⟩ := h9 (max A 2)
  set C0 := max C 0 with hC0
  have hc : 0 < Real.log 81 - Real.log 80 := by
    have := Real.log_lt_log (by norm_num : (0 : ℝ) < 80) (by norm_num : (80 : ℝ) < 81)
    linarith
  refine ⟨C0 * (1 / (Real.log 81 - Real.log 80) + 1), max m0 ((82 : ℝ) ^ 100), ?_⟩
  intro M n hM hn
  have hM82 : (82 : ℝ) ^ 100 ≤ M := le_trans (le_max_right _ _) hM
  have hm0 : m0 ≤ M := le_trans (le_max_left _ _) hM
  have hM20 : 20 ≤ M := by
    have : (20 : ℝ) ≤ M := le_trans (by norm_num) hM82
    exact_mod_cast this
  have hlev := lev_sched hM20 n (by omega)
  refine ⟨sched M n, chain_sched hM82 n (by omega), hlev.1, hlev.2, fun f hf i => ?_⟩
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM82
  have hlM1 : 1 ≤ Real.log M := by
    have he3 : Real.exp 1 ≤ M := by
      have := Real.exp_one_lt_d9
      have : (3 : ℝ) ≤ M := le_trans (by norm_num) hM82
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos 1) he3
  have hlM : 0 < Real.log M := by linarith
  have h9' : ∀ m q : ℕ, m0 ≤ m → W9Adm m q → ∀ i,
      |f (m + q) i - avg (ρ q) (f m) i| ≤ C0 / Real.log m ^ (max A 2) := by
    intro m q hm hq j
    refine (hC9 f hf m q hm hq j).trans ?_
    exact div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (log_nat_nonneg m) _)
  have hb := smoothing_bound_explicit hρ (hF f hf) (le_max_right A 2) (le_max_right C 0) h9'
    hM82 hm0 hn i
  have hexp : Real.log M ^ (A - 1) ≤ Real.log M ^ (max A 2 - 1) :=
    Real.rpow_le_rpow_of_exponent_le hlM1 (by linarith [le_max_left A 2])
  have hCpos : 0 ≤ C0 * (1 / (Real.log 81 - Real.log 80) + 1) :=
    mul_nonneg (le_max_right C 0) (add_nonneg (div_nonneg zero_le_one hc.le) zero_le_one)
  refine hb.trans ?_
  exact div_le_div_of_nonneg_left hCpos (Real.rpow_pos_of_pos hlM _) hexp

end CollatzConjecture.IteratedSmoothing
