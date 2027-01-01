import Collatz.Community.Ledger.IntegerTritTrace

/-!
# The induction behind the certified Syracuse density floor

`h k y = 3ᵏ · P(Syrac(ℤ/3ᵏ) = y mod 3ᵏ)` is jtsonis's `TaoDensity.h` (called `g_k` in the notes).
From the landed exact recursion `IntegerTritTrace.trit_step` we get the one-step ladder identity

  `h (j+1) y = w y · h j (x₀ y) + ¼ · h (j+1) (4y)`   (`¬ 3 ∣ y`),

with `w = 3/4, x₀ = (4y−1)/3` for `y ≡ 1` and `w = 3/2, x₀ = (2y−1)/3` for `y ≡ 2 (mod 3)`, and
`x₀ (4y) = 4 x₀ y + 1`. Unrolling gives `h (j+1) y ≥ w y · Σ_{i<N} 4⁻ⁱ h j (Lⁱ x₀ y)`, `L x = 4x+1`.

`floor_induction`: let `ψ : ZMod (3ᵐ) → ℝ` be nonnegative, zero on non-units, `0 ≤ A₀`, `0 ≤ λ`, and
* (i)  `A₀ ψ(y mod 3ᵐ) ≤ h (m+1) y` for every unit `y`;
* (ii) `λ ψ(c) ≤ (Lmin ψ)(c)` for every unit `c < 3ᵐ`, where `Lmin` is the min-over-lifts operator
  `(Lmin ψ)(c) = min_{t<3} w(c + t3ᵐ) · Gψ(x₀(c + t3ᵐ) mod 3ᵐ)`, `Gψ(x) = Σ_{i≥0} 4⁻ⁱ ψ(Lⁱ x)`
  (for `m ≥ 1` the weight `w(c + t3ᵐ) = w(c)` does not depend on `t`; this is the operator of cert.c).

Then `A₀ λ^{k−m−1} ψ(y mod 3ᵐ) ≤ h k y` for every `k ≥ m+1` and every natural `y`.
`floor_min`: if moreover `μ ≤ ψ` on units, then `A₀ μ λ^{k−m−1} ≤ h k y` for every unit `y`.
`G_partial_le`: every truncation of `Gψ` is a lower bound, so (ii) may be certified by finite sums.
-/

namespace CollatzConjecture.Ceiling.SyracFloorInduction
open Finset CollatzConjecture.TaoDensity CollatzConjecture.Ceiling.IntegerTritTrace

/-- The ladder weight: `3/4` on `y ≡ 1`, `3/2` otherwise (mod 3). -/
noncomputable def wt (y : ℕ) : ℝ := if y % 3 = 1 then 3 / 4 else 3 / 2

/-- The first predecessor `x₀`: `(4y−1)/3` on `y ≡ 1`, `(2y−1)/3` otherwise (mod 3). -/
def x0 (y : ℕ) : ℕ := if y % 3 = 1 then (4 * y - 1) / 3 else (2 * y - 1) / 3

lemma wt_nonneg (y : ℕ) : 0 ≤ wt y := by unfold wt; split_ifs <;> norm_num

lemma wt_four (y : ℕ) : wt (4 * y) = wt y := by
  unfold wt; congr 1; apply propext; omega

lemma x0_four {y : ℕ} (hy : ¬ 3 ∣ y) : x0 (4 * y) = 4 * x0 y + 1 := by
  unfold x0; split_ifs <;> omega

/-- The one-step ladder identity, from `trit_step`. -/
theorem one_step (j y : ℕ) (hy : ¬ 3 ∣ y) :
    h (j + 1) y = wt y * h j (x0 y) + 1 / 4 * h (j + 1) (4 * y) := by
  have s1 := trit_step j y
  have s2 := trit_step j (2 * y)
  rw [show 2 * (2 * y) = 4 * y by ring] at s2
  unfold wt x0
  by_cases h1 : y % 3 = 1
  · have h2 : (2 * y) % 3 = 2 := by omega
    have h3 : ¬ y % 3 = 2 := by omega
    have e : inputAt (2 * y) = (4 * y - 1) / 3 := by unfold inputAt; congr 1; omega
    rw [ite_eq_right h3] at s1; rw [ite_eq_left h2, e] at s2
    rw [ite_eq_left h1, ite_eq_left h1]; rw [s1, s2]; ring
  · have h2 : y % 3 = 2 := by omega
    have h3 : ¬ (2 * y) % 3 = 2 := by omega
    rw [ite_eq_left h2] at s1; rw [ite_eq_right h3] at s2
    rw [ite_eq_right h1, ite_eq_right h1]; rw [s1, s2]; unfold inputAt; ring

/-- Unrolled ladder: a lower bound for `h (j+1) y` by `N` rungs. -/
theorem ladder_ge (j N : ℕ) : ∀ y : ℕ, ¬ 3 ∣ y →
    wt y * ∑ i ∈ range N, (1 / 4 : ℝ) ^ i * h j (x0 (4 ^ i * y)) ≤ h (j + 1) y := by
  induction N with
  | zero => intro y _; simp [h_nonneg]
  | succ N ih =>
    intro y hy
    have h4 : ¬ 3 ∣ 4 * y := by omega
    have := ih (4 * y) h4
    rw [wt_four] at this
    rw [one_step j y hy, sum_range_succ', mul_add]
    simp only [pow_zero, one_mul]
    have e : ∀ i, (1 / 4 : ℝ) ^ (i + 1) * h j (x0 (4 ^ (i + 1) * y)) =
        1 / 4 * ((1 / 4 : ℝ) ^ i * h j (x0 (4 ^ i * (4 * y)))) := by
      intro i; rw [pow_succ, show 4 ^ (i + 1) * y = 4 ^ i * (4 * y) by ring]; ring
    simp only [e, ← mul_sum]
    nlinarith [wt_nonneg y]

/-- `L x = 4x + 1` on `ZMod (3ᵐ)`. -/
def Lz (m : ℕ) (x : ZMod (3 ^ m)) : ZMod (3 ^ m) := 4 * x + 1

lemma x0_iter {y : ℕ} (hy : ¬ 3 ∣ y) (m i : ℕ) :
    ((x0 (4 ^ i * y) : ℕ) : ZMod (3 ^ m)) = (Lz m)^[i] (x0 y : ZMod (3 ^ m)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih, pow_succ, mul_comm (4 ^ i) 4, mul_assoc,
      x0_four (by
        intro d; apply hy
        exact (Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_right _ (by norm_num) : Nat.Coprime 3 (4 ^ i)) d))]
    simp [Lz]

/-- `Gψ(x) = Σ_{i≥0} 4⁻ⁱ ψ(Lⁱ x)`. -/
noncomputable def G (m : ℕ) (ψ : ZMod (3 ^ m) → ℝ) (x : ZMod (3 ^ m)) : ℝ :=
  ∑' i : ℕ, (1 / 4 : ℝ) ^ i * ψ ((Lz m)^[i] x)

/-- The min-over-lifts backward operator of cert.c. -/
noncomputable def Lmin (m : ℕ) (ψ : ZMod (3 ^ m) → ℝ) (c : ℕ) : ℝ :=
  min (wt c * G m ψ (x0 c)) (min (wt (c + 3 ^ m) * G m ψ (x0 (c + 3 ^ m)))
    (wt (c + 2 * 3 ^ m) * G m ψ (x0 (c + 2 * 3 ^ m))))

lemma G_summable (m : ℕ) {ψ : ZMod (3 ^ m) → ℝ} (hψ : ∀ c, 0 ≤ ψ c) (x : ZMod (3 ^ m)) :
    Summable fun i : ℕ => (1 / 4 : ℝ) ^ i * ψ ((Lz m)^[i] x) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (by positivity) (hψ _))
    (fun i => mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun c _ => hψ c) (Finset.mem_univ ((Lz m)^[i] x))) (by positivity))
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)

/-- Every truncation of `Gψ` is a lower bound for it. -/
theorem G_partial_le (m : ℕ) {ψ : ZMod (3 ^ m) → ℝ} (hψ : ∀ c, 0 ≤ ψ c) (x : ZMod (3 ^ m))
    (N : ℕ) : ∑ i ∈ range N, (1 / 4 : ℝ) ^ i * ψ ((Lz m)^[i] x) ≤ G m ψ x :=
  (G_summable m hψ x).sum_le_tsum _ (fun i _ => mul_nonneg (by positivity) (hψ _))

/-- `x₀ y mod 3ᵐ` and `w y` depend only on `y mod 3^{m+1}`. -/
lemma x0_congr {m y y' : ℕ} (hy : ¬ 3 ∣ y) (e : y % 3 ^ (m + 1) = y' % 3 ^ (m + 1)) :
    ((x0 y : ℕ) : ZMod (3 ^ m)) = (x0 y' : ZMod (3 ^ m)) := by
  have e3 : y % 3 = y' % 3 := by
    have := congrArg (· % 3) e
    simp only [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero m))] at this
    exact this
  rw [ZMod.natCast_eq_natCast_iff]
  apply Nat.ModEq.mul_left_cancel' (c := 3) (by norm_num)
  rw [← pow_succ']
  have em : y ≡ y' [MOD 3 ^ (m + 1)] := e
  unfold x0
  rw [← e3]
  split_ifs with h1
  · have a : 3 * ((4 * y - 1) / 3) + 1 = 4 * y := by omega
    have b : 3 * ((4 * y' - 1) / 3) + 1 = 4 * y' := by omega
    have := em.mul_left 4
    rw [← a, ← b] at this
    exact Nat.ModEq.add_right_cancel' 1 this
  · have a : 3 * ((2 * y - 1) / 3) + 1 = 2 * y := by omega
    have b : 3 * ((2 * y' - 1) / 3) + 1 = 2 * y' := by omega
    have := em.mul_left 2
    rw [← a, ← b] at this
    exact Nat.ModEq.add_right_cancel' 1 this

lemma wt_congr {m y y' : ℕ} (e : y % 3 ^ (m + 1) = y' % 3 ^ (m + 1)) : wt y = wt y' := by
  have e3 : y % 3 = y' % 3 := by
    have := congrArg (· % 3) e
    simp only [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero m))] at this
    exact this
  unfold wt; rw [e3]

/-- Hypothesis (ii) for the classes mod `3ᵐ` gives it at every unit `y`. -/
theorem lift_bound {m : ℕ} (hm : 1 ≤ m) {ψ : ZMod (3 ^ m) → ℝ} {lam : ℝ}
    (hL : ∀ c : ℕ, c < 3 ^ m → ¬ 3 ∣ c → lam * ψ (c : ZMod (3 ^ m)) ≤ Lmin m ψ c) (y : ℕ) (hy : ¬ 3 ∣ y) :
    lam * ψ (y : ZMod (3 ^ m)) ≤ wt y * G m ψ (x0 y : ZMod (3 ^ m)) := by
  set c := y % 3 ^ m
  set t := y % 3 ^ (m + 1) / 3 ^ m
  have hpos : 0 < 3 ^ m := by positivity
  have ht : t < 3 := by
    apply Nat.div_lt_of_lt_mul; rw [← pow_succ]; exact Nat.mod_lt _ (by positivity)
  have hc : y % 3 ^ (m + 1) = c + t * 3 ^ m := by
    have := Nat.mod_add_div (y % 3 ^ (m + 1)) (3 ^ m)
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (Nat.le_succ m)), mul_comm] at this
    exact this.symm
  have hcl : c + t * 3 ^ m < 3 ^ (m + 1) := by rw [← hc]; exact Nat.mod_lt _ (by positivity)
  have e : y % 3 ^ (m + 1) = (c + t * 3 ^ m) % 3 ^ (m + 1) := by rw [Nat.mod_eq_of_lt hcl]; exact hc
  have h3m : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
  have hcu : ¬ 3 ∣ c := by
    intro d; apply hy
    have := Nat.mod_add_div y (3 ^ m)
    rw [← this]; exact dvd_add d (dvd_mul_of_dvd_left h3m _)
  have hψ : ψ (y : ZMod (3 ^ m)) = ψ (c : ZMod (3 ^ m)) := by
    congr 1; simp [c]
  rw [hψ, wt_congr e, x0_congr hy e]
  refine (hL c (Nat.mod_lt _ hpos) hcu).trans ?_
  unfold Lmin
  interval_cases t
  · simp
  · simp
  · simp [mul_comm 2]

/-- **The induction lemma** for the certified floor. -/
theorem floor_induction {m : ℕ} (hm : 1 ≤ m) {ψ : ZMod (3 ^ m) → ℝ} {A₀ lam : ℝ}
    (hψ : ∀ c, 0 ≤ ψ c) (hψ0 : ∀ z : ℕ, 3 ∣ z → ψ z = 0) (hA : 0 ≤ A₀) (hlam : 0 ≤ lam)
    (hbase : ∀ y : ℕ, ¬ 3 ∣ y → A₀ * ψ (y : ZMod (3 ^ m)) ≤ h (m + 1) y)
    (hL : ∀ c : ℕ, c < 3 ^ m → ¬ 3 ∣ c → lam * ψ (c : ZMod (3 ^ m)) ≤ Lmin m ψ c) :
    ∀ k, m + 1 ≤ k → ∀ y : ℕ, A₀ * lam ^ (k - m - 1) * ψ (y : ZMod (3 ^ m)) ≤ h k y := by
  suffices H : ∀ (n : ℕ) (y : ℕ), A₀ * lam ^ n * ψ (y : ZMod (3 ^ m)) ≤ h (m + 1 + n) y by
    intro k hk y
    have := H (k - m - 1) y
    rwa [show m + 1 + (k - m - 1) = k by omega] at this
  intro n
  induction n with
  | zero =>
    intro y
    by_cases hy : 3 ∣ y
    · rw [hψ0 y hy]; simp [h_nonneg]
    · simpa using hbase y hy
  | succ n ih =>
    intro y
    by_cases hy : 3 ∣ y
    · rw [hψ0 y hy, mul_zero]; exact h_nonneg _ _
    set A := A₀ * lam ^ n
    have hA' : 0 ≤ A := mul_nonneg hA (pow_nonneg hlam n)
    have key : wt y * A * G m ψ (x0 y : ZMod (3 ^ m)) ≤ h (m + 1 + n + 1) y := by
      unfold G
      rw [← tsum_mul_left]
      refine Real.tsum_le_of_sum_range_le
        (fun i => mul_nonneg (mul_nonneg (wt_nonneg y) hA') (mul_nonneg (by positivity) (hψ _)))
        (fun N => ?_)
      refine le_trans ?_ (ladder_ge (m + 1 + n) N y hy)
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← x0_iter hy m i]
      have := ih (x0 (4 ^ i * y))
      have hw := wt_nonneg y
      have h4 : (0 : ℝ) ≤ (1 / 4) ^ i := by positivity
      calc wt y * A * ((1 / 4) ^ i * ψ (x0 (4 ^ i * y) : ZMod (3 ^ m)))
          = wt y * (1 / 4) ^ i * (A * ψ (x0 (4 ^ i * y) : ZMod (3 ^ m))) := by ring
        _ ≤ wt y * (1 / 4) ^ i * h (m + 1 + n) (x0 (4 ^ i * y)) :=
            mul_le_mul_of_nonneg_left this (mul_nonneg hw h4)
        _ = wt y * ((1 / 4) ^ i * h (m + 1 + n) (x0 (4 ^ i * y))) := by ring
    have lb := lift_bound hm hL y hy
    calc A₀ * lam ^ (n + 1) * ψ (y : ZMod (3 ^ m)) = A * (lam * ψ (y : ZMod (3 ^ m))) := by rw [pow_succ]; ring
      _ ≤ A * (wt y * G m ψ (x0 y : ZMod (3 ^ m))) := mul_le_mul_of_nonneg_left lb hA'
      _ = wt y * A * G m ψ (x0 y : ZMod (3 ^ m)) := by ring
      _ ≤ _ := key

/-- **Corollary**: `min_{units} h k ≥ A₀ μ λ^{k−m−1}` when `μ ≤ ψ` on units. -/
theorem floor_min {m : ℕ} (hm : 1 ≤ m) {ψ : ZMod (3 ^ m) → ℝ} {A₀ lam μ : ℝ}
    (hψ : ∀ c, 0 ≤ ψ c) (hψ0 : ∀ z : ℕ, 3 ∣ z → ψ z = 0) (hA : 0 ≤ A₀) (hlam : 0 ≤ lam)
    (hμ : ∀ y : ℕ, ¬ 3 ∣ y → μ ≤ ψ (y : ZMod (3 ^ m)))
    (hbase : ∀ y : ℕ, ¬ 3 ∣ y → A₀ * ψ (y : ZMod (3 ^ m)) ≤ h (m + 1) y)
    (hL : ∀ c : ℕ, c < 3 ^ m → ¬ 3 ∣ c → lam * ψ (c : ZMod (3 ^ m)) ≤ Lmin m ψ c) :
    ∀ k, m + 1 ≤ k → ∀ y : ℕ, ¬ 3 ∣ y → A₀ * μ * lam ^ (k - m - 1) ≤ h k y := by
  intro k hk y hy
  refine le_trans ?_ (floor_induction hm hψ hψ0 hA hlam hbase hL k hk y)
  have := mul_le_mul_of_nonneg_left (hμ y hy) (mul_nonneg hA (pow_nonneg hlam (k - m - 1)))
  linarith

/-- The base hypothesis (i) only needs the classes `y < 3^{m+1}`. -/
theorem base_of_classes {m : ℕ} {ψ : ZMod (3 ^ m) → ℝ} {A₀ : ℝ}
    (hb : ∀ y : ℕ, y < 3 ^ (m + 1) → ¬ 3 ∣ y → A₀ * ψ (y : ZMod (3 ^ m)) ≤ h (m + 1) y) :
    ∀ y : ℕ, ¬ 3 ∣ y → A₀ * ψ (y : ZMod (3 ^ m)) ≤ h (m + 1) y := by
  intro y hy
  have hyu : ¬ 3 ∣ y % 3 ^ (m + 1) := by
    intro d; apply hy
    rw [← Nat.mod_add_div y (3 ^ (m + 1))]
    exact dvd_add d (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero m)) _)
  have := hb _ (Nat.mod_lt _ (by positivity)) hyu
  rw [h_reduce] at this
  have e : ((y % 3 ^ (m + 1) : ℕ) : ZMod (3 ^ m)) = (y : ZMod (3 ^ m)) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact Nat.ModEq.of_dvd (pow_dvd_pow 3 (Nat.le_succ m)) (Nat.mod_modEq y _)
  rwa [e] at this

end CollatzConjecture.Ceiling.SyracFloorInduction

#print axioms CollatzConjecture.Ceiling.SyracFloorInduction.floor_induction
#print axioms CollatzConjecture.Ceiling.SyracFloorInduction.floor_min
#print axioms CollatzConjecture.Ceiling.SyracFloorInduction.base_of_classes
