import Mathlib
import Collatz.Community.Ledger.TaoNaturalDensity
import Collatz.Community.Ledger.MergingTheorem

/-!
# Every set invariant under the Collatz map has a natural density

`invariant_mean`: if `f : ℕ → [0,1]` satisfies `f (T x) = f x` for the shortcut map `T`, the averages
`(1/N) ∑_{x<N} f x` converge. `invariant_density`: a set that no orbit enters or leaves has a natural
density. `reach_one_density`: the starts that reach `1` have a natural density.

The statement and a paper proof are on pages 9-11 of the note n-11bdcbd5b3. The proof here:

1. `h_exact`, `abs_D_le`: the one-step inequalities for the Syracuse weights are equalities, so the
   signed defect `D` of `H n = h (kk n) n / n` satisfies `|D| ≤ E`, which is summable.
2. `flux`: for invariant `f`, `∑_{x<6M} f x D x` is exactly a difference of two windows near `M`.
3. `window`: in a window the weights average out. This uses Tao's mixing (`h_osc`) and the merging
   theorem, which makes `f` almost invariant under every fixed shift.
4. `near`: the averages are unchanged, up to `o(1)`, by the dilations `2` and `3`; since
   `log 2 / log 3` is irrational they are nearly constant on `[M, 6M]`.
5. The flux of `f` is thus the average times the flux of the constant `1`, whose limit is not `0`.
   Dividing gives convergence, with no subsequences and no explicit constant.

The theorem does not compute the density. In particular it does not say that the density of the starts
reaching `1` is `1`, and it excludes neither cycles nor divergent orbits.
-/

namespace CollatzConjecture.InvariantDensity
open TaoDensity Filter Topology

/-! ## The signed defect of the weights -/

lemma sum_three_mul (f : ℕ → ℝ) (n : ℕ) : ∑ r ∈ Finset.range (3 * n), f r =
    ∑ s ∈ Finset.range n, (f (3 * s) + f (3 * s + 1) + f (3 * s + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

lemma h_sum_lin (n e : ℕ) : ∑ a ∈ Finset.range (3 ^ n), h n (2 * a + e) = 3 ^ n := by
  have hu : IsUnit (2 : ZMod (3 ^ n)) := by
    have := (ZMod.isUnit_iff_coprime 2 (3 ^ n)).mpr ((by decide : Nat.Coprime 2 3).pow_right n)
    simpa using this
  have bij : Function.Bijective fun u : ZMod (3 ^ n) => 2 * u + e :=
    Finite.injective_iff_bijective.mp fun a b hab => hu.mul_left_cancel (add_right_cancel hab)
  rw [← h_sum n]
  have h1 := sum_range_zmod n fun u => (3 : ℝ) ^ n * Erdos1135.Tao.syracPMFMassVector n (2 * u + e)
  have h2 := sum_range_zmod n fun u => (3 : ℝ) ^ n * Erdos1135.Tao.syracPMFMassVector n u
  have h3 := bij.sum_comp fun u => (3 : ℝ) ^ n * Erdos1135.Tao.syracPMFMassVector n u
  calc _ = ∑ a ∈ Finset.range (3 ^ n),
        (3 : ℝ) ^ n * Erdos1135.Tao.syracPMFMassVector n (2 * (a : ZMod (3 ^ n)) + e) :=
        Finset.sum_congr rfl fun a _ => by unfold h; push_cast; rfl
    _ = _ := by rw [h1, h3, ← h2]; rfl

/-- The one-step inequalities for `h` are equalities, because the total masses agree. -/
lemma h_exact (k z : ℕ) (hz : z < 3 ^ (k + 1)) : h (k + 1) z =
    1 / 2 * h (k + 1) (2 * z) + if z % 3 = 2 then 3 / 2 * h k ((2 * z - 1) / 3) else 0 := by
  have nn : ∀ z ∈ Finset.range (3 ^ (k + 1)), 0 ≤ h (k + 1) z - (1 / 2 * h (k + 1) (2 * z) +
      if z % 3 = 2 then 3 / 2 * h k ((2 * z - 1) / 3) else 0) := by
    intro z _
    split_ifs with c
    · linarith [h_step k ((2 * z - 1) / 3) z (by omega)]
    · linarith [h_two k z]
  have tot : ∑ z ∈ Finset.range (3 ^ (k + 1)), (h (k + 1) z - (1 / 2 * h (k + 1) (2 * z) +
      if z % 3 = 2 then 3 / 2 * h k ((2 * z - 1) / 3) else 0)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h_sum]
    have a := h_sum_lin (k + 1) 0
    simp only [add_zero] at a
    have b : ∑ z ∈ Finset.range (3 ^ (k + 1)),
        (if z % 3 = 2 then 3 / 2 * h k ((2 * z - 1) / 3) else 0) = 3 / 2 * 3 ^ k := by
      rw [pow_succ, mul_comm, sum_three_mul, ← h_sum_lin k 1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show (2 * (3 * s + 2) - 1) / 3 = 2 * s + 1 by omega]
      ring
    rw [a, b, pow_succ]; ring
  have := (Finset.sum_eq_zero_iff_of_nonneg nn).mp tot z (Finset.mem_range.mpr hz)
  linarith

/-- The signed defect: `H` minus its sum over the preimages of `z` under `T`. -/
noncomputable def D (z : ℕ) : ℝ := H z - H (2 * z) - if z % 3 = 2 then H ((2 * z - 1) / 3) else 0

lemma abs_D_le (z : ℕ) : |D z| ≤ E z := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · have : D 0 = 0 := by simp [D, H]
    rw [this, abs_zero]; exact E_nonneg 0
  have ex := h_exact (Nat.log 3 z) z (Nat.lt_pow_succ_log_self (by norm_num) z)
  change h (kk z) z = 1 / 2 * h (kk z) (2 * z) + _ at ex
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  by_cases c : z % 3 = 2
  · obtain ⟨x, hx⟩ : ∃ x, 2 * z = 3 * x + 1 := ⟨(2 * z - 1) / 3, by omega⟩
    have e : (2 * z - 1) / 3 = x := by omega
    have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have ez : (z : ℝ) = (3 * x + 1) / 2 := by
      have : (2 : ℝ) * z = 3 * x + 1 := by exact_mod_cast hx
      linarith
    rw [if_pos c, e] at ex
    unfold D E
    rw [if_pos c, e, if_pos hx.symm]
    unfold H e1 e2
    rw [ex]
    push_cast
    have hu := h_nonneg (Nat.log 3 z) x
    generalize h (kk (2 * z)) (2 * z) = p at *
    generalize h (kk z) (2 * z) = q at *
    generalize h (kk x) x = s at *
    generalize h (Nat.log 3 z) x = u at *
    rw [ez]
    have : (1 / 2 * q + 3 / 2 * u) / ((3 * x + 1) / 2) - p / (2 * ((3 * x + 1) / 2)) - s / x =
        -((p - q) / (2 * ((3 * x + 1) / 2))) + -((s - u) / x) + -(u / (x * (3 * x + 1))) := by
      field_simp; ring
    rw [this]
    refine (abs_add_three _ _ _).trans (le_of_eq ?_)
    rw [abs_neg, abs_neg, abs_neg, abs_div, abs_div, abs_of_nonneg (show 0 ≤ u / (x * (3 * x + 1)) by
      positivity), abs_of_pos hx0, abs_of_pos (show (0 : ℝ) < 2 * ((3 * x + 1) / 2) by positivity)]
    ring
  · rw [if_neg c, add_zero] at ex
    unfold D E
    rw [if_neg c, if_neg (by omega), sub_zero, add_zero]
    unfold H e1
    rw [ex]
    push_cast
    have : 1 / 2 * h (kk z) (2 * z) / z - h (kk (2 * z)) (2 * z) / (2 * z) =
        -((h (kk (2 * z)) (2 * z) - h (kk z) (2 * z)) / (2 * z)) := by field_simp; ring
    rw [this, abs_neg, abs_div, abs_of_pos (show (0 : ℝ) < 2 * z by positivity)]

lemma fD_tendsto (f : ℕ → ℝ) (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1) :
    ∃ σ, Tendsto (fun N => ∑ x ∈ Finset.range N, f x * D x) atTop (𝓝 σ) := by
  have : Summable fun x => f x * D x := Summable.of_norm_bounded E_summable fun x => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (f0 x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (f1 x)).trans (abs_D_le x)
  exact ⟨_, this.hasSum.tendsto_sum_nat⟩

/-- **Exact flux identity.** Only two windows near the cutoff survive. -/
lemma flux (f : ℕ → ℝ) (hT : ∀ x, f (T x) = f x) (M : ℕ) :
    ∑ x ∈ Finset.range (6 * M), f x * D x =
      ∑ j ∈ Finset.Ico (2 * M) (3 * M), f (2 * j + 1) * H (2 * j + 1) -
        ∑ j ∈ Finset.Ico (3 * M) (6 * M), f (2 * j) * H (2 * j) := by
  have e2 : ∀ x, f (2 * x) = f x := fun x => by rw [← hT (2 * x), T_even]
  have o2 : ∀ s, f (3 * s + 2) = f (2 * s + 1) := fun s => by
    have := T_odd (odd_two_mul_add_one s)
    rw [← hT (2 * s + 1), show T (2 * s + 1) = 3 * s + 2 by omega]
  have a : ∑ x ∈ Finset.range (6 * M), f x * D x =
      ∑ x ∈ Finset.range (6 * M), f x * H x - ∑ x ∈ Finset.range (6 * M), f (2 * x) * H (2 * x) -
        ∑ x ∈ Finset.range (6 * M), (if x % 3 = 2 then f x * H ((2 * x - 1) / 3) else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [e2]; unfold D; split_ifs <;> ring
  have b : ∑ x ∈ Finset.range (6 * M), f x * H x = ∑ s ∈ Finset.range (3 * M), f (2 * s) * H (2 * s) +
      ∑ s ∈ Finset.range (3 * M), f (2 * s + 1) * H (2 * s + 1) := by
    rw [show 6 * M = 2 * (3 * M) by ring, sum_two_mul, Finset.sum_add_distrib]
  have c : ∑ x ∈ Finset.range (6 * M), (if x % 3 = 2 then f x * H ((2 * x - 1) / 3) else 0) =
      ∑ s ∈ Finset.range (2 * M), f (2 * s + 1) * H (2 * s + 1) := by
    rw [show 6 * M = 3 * (2 * M) by ring, sum_three_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), o2,
      show (2 * (3 * s + 2) - 1) / 3 = 2 * s + 1 by omega]
    ring
  rw [a, b, c, ← Finset.sum_range_add_sum_Ico (fun s => f (2 * s + 1) * H (2 * s + 1)) (show 2 * M ≤ 3 * M by omega),
    ← Finset.sum_range_add_sum_Ico (fun x => f (2 * x) * H (2 * x)) (show 3 * M ≤ 6 * M by omega)]
  ring

/-! ## The averages are slowly varying, uniformly over a bounded range of scales -/

noncomputable def Av (f : ℕ → ℝ) (n : ℕ) : ℝ := (∑ x ∈ Finset.range n, f x) / n

/-- Average disagreement between `f x` and `f (x + u)`. -/
noncomputable def dis (f : ℕ → ℝ) (u n : ℕ) : ℝ := (∑ x ∈ Finset.range n, |f (x + u) - f x|) / n

section
variable {f : ℕ → ℝ} (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1)
include f0 f1

lemma slow {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : |Av f n - Av f m| ≤ 2 * ((n : ℝ) - m) / m := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have n0 : (0 : ℝ) < n := by exact_mod_cast hm.trans_le h
  have mn : (m : ℝ) ≤ n := by exact_mod_cast h
  have s0 : 0 ≤ ∑ x ∈ Finset.range m, f x := Finset.sum_nonneg fun x _ => f0 x
  have s1 : ∑ x ∈ Finset.range m, f x ≤ m := by
    simpa using Finset.sum_le_sum fun x (_ : x ∈ Finset.range m) => f1 x
  have t0 : 0 ≤ ∑ x ∈ Finset.Ico m n, f x := Finset.sum_nonneg fun x _ => f0 x
  have t1 : ∑ x ∈ Finset.Ico m n, f x ≤ n - m := by
    have := Finset.sum_le_sum fun x (_ : x ∈ Finset.Ico m n) => f1 x
    simpa [Nat.cast_sub h] using this
  have e := Finset.sum_range_add_sum_Ico f h
  unfold Av
  rw [← e]
  set a := ∑ x ∈ Finset.range m, f x
  set b := ∑ x ∈ Finset.Ico m n, f x
  have k : (a + b) / n - a / m = (b * m - a * (n - m)) / (n * m) := by field_simp; ring
  rw [k, abs_div, abs_of_pos (mul_pos n0 m0), div_le_div_iff₀ (mul_pos n0 m0) m0]
  have d0 : (0 : ℝ) ≤ n - m := sub_nonneg.mpr mn
  have k2 : |b * m - a * (n - m)| ≤ 2 * (n - m) * m := by
    rw [abs_le]; constructor <;> nlinarith
  calc _ ≤ 2 * ((n : ℝ) - m) * m * m := mul_le_mul_of_nonneg_right k2 m0.le
    _ ≤ 2 * ((n : ℝ) - m) * m * n := mul_le_mul_of_nonneg_left mn (by positivity)
    _ = _ := by ring

omit f0 f1 in
lemma tendsto_mul_nat {c : ℕ} (hc : 0 < c) : Tendsto (fun n : ℕ => c * n) atTop atTop :=
  tendsto_id.const_mul_atTop' hc

omit f0 f1 in
lemma dil_two (hs : Tendsto (dis f 1) atTop (𝓝 0)) (e2 : ∀ x, f (2 * x) = f x) :
    Tendsto (fun n => Av f (2 * n) - Av f n) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_) (hs.comp (tendsto_mul_nat (c := 2) two_pos))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Av, dis]
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, dis, Av, Real.norm_eq_abs]
  push_cast
  have k : ∀ s : ℝ, s / (2 * n) - (∑ x ∈ Finset.range n, f x) / n =
      (s - 2 * ∑ x ∈ Finset.range n, f x) / (2 * n) := fun s => by field_simp
  rw [k, abs_div, abs_of_pos (show (0 : ℝ) < 2 * n by positivity)]
  gcongr
  have two : ∀ g : ℕ → ℝ, ∑ r ∈ Finset.range (2 * n), g r =
      ∑ s ∈ Finset.range n, (g (2 * s) + g (2 * s + 1)) := fun g => by
    clear * - ; induction n with
    | zero => simp
    | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
  rw [two, two, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [show f (2 * s) + f (2 * s + 1) - 2 * f s = f (2 * s + 1) - f (2 * s) by rw [e2]; ring]
  exact le_add_of_nonneg_right (abs_nonneg _)

omit f0 f1 in
lemma dil_three (hs : Tendsto (dis f 1) atTop (𝓝 0)) (e2 : ∀ x, f (2 * x) = f x)
    (e3 : ∀ s, f (3 * s + 2) = f (2 * s + 1)) :
    Tendsto (fun n => Av f (3 * n) - Av f n) atTop (𝓝 0) := by
  have t := ((hs.comp (tendsto_mul_nat (c := 3) three_pos)).const_mul 2).add
    ((hs.comp (tendsto_mul_nat (c := 2) two_pos)).const_mul 2)
  rw [mul_zero, add_zero] at t
  refine squeeze_zero_norm (fun n => ?_) t
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Av, dis]
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, dis, Av, Real.norm_eq_abs]
  push_cast
  have k : ∀ s : ℝ, s / (3 * n) - (∑ x ∈ Finset.range n, f x) / n =
      (s - 3 * ∑ x ∈ Finset.range n, f x) / (3 * n) := fun s => by field_simp
  have k' : ∀ s t : ℝ, 2 * (s / (3 * n)) + 2 * (t / (2 * n)) = (2 * s + 3 * t) / (3 * n) :=
    fun s t => by field_simp
  rw [k, k', abs_div, abs_of_pos (show (0 : ℝ) < 3 * n by positivity)]
  gcongr
  have two : ∀ g : ℕ → ℝ, ∑ r ∈ Finset.range (2 * n), g r =
      ∑ s ∈ Finset.range n, (g (2 * s) + g (2 * s + 1)) := fun g => by
    clear * - ; induction n with
    | zero => simp
    | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
  have three : ∀ g : ℕ → ℝ, ∑ r ∈ Finset.range (3 * n), g r =
      ∑ s ∈ Finset.range n, (g (3 * s) + g (3 * s + 1) + g (3 * s + 2)) := fun g => by
    clear * - ; induction n with
    | zero => simp
    | succ n ih => rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
  rw [three, three, two, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  have a1 := abs_le.mp (le_refl |f (3 * s + 1) - f (3 * s)|)
  have a2 := abs_le.mp (le_refl |f (3 * s + 2) - f (3 * s + 1)|)
  have a3 := abs_nonneg (f (3 * s + 2 + 1) - f (3 * s + 2))
  have a4 := abs_le.mp (le_refl |f (2 * s + 1) - f (2 * s)|)
  have a5 := abs_nonneg (f (2 * s + 1 + 1) - f (2 * s + 1))
  have a6 := e3 s
  have a7 := e2 s
  rw [show 3 * s + 1 + 1 = 3 * s + 2 from rfl]
  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a4.1, a4.2]

/-- `c` is a dilation that does not change the averages. -/
def Dil (f : ℕ → ℝ) (c : ℕ) : Prop := 0 < c ∧ Tendsto (fun n => Av f (c * n) - Av f n) atTop (𝓝 0)

omit f0 f1 in
lemma Dil.mul {c d : ℕ} (hc : Dil f c) (hd : Dil f d) : Dil f (c * d) := by
  refine ⟨Nat.mul_pos hc.1 hd.1, ?_⟩
  have := (hc.2.comp (tendsto_mul_nat hd.1)).add hd.2
  rw [add_zero] at this
  refine this.congr fun n => ?_
  simp only [Function.comp, mul_assoc]; ring

omit f0 f1 in
lemma Dil.pow {c : ℕ} (hc : Dil f c) (a : ℕ) : Dil f (c ^ a) := by
  induction a with
  | zero => exact ⟨by simp, by simp⟩
  | succ a ih => rw [pow_succ]; exact ih.mul hc

lemma phi_tendsto {c d : ℕ} (hc : Dil f c) (hd : Dil f d) :
    Tendsto (fun n => Av f (c * n / d) - Av f n) atTop (𝓝 0) := by
  have tφ : Tendsto (fun n => c * n / d) atTop atTop :=
    (Nat.tendsto_div_const_atTop hd.1.ne').comp (tendsto_mul_nat hc.1)
  have t1 := (hd.2.comp tφ).neg
  have t2 : Tendsto (fun n => Av f (c * n) - Av f (d * (c * n / d))) atTop (𝓝 0) := by
    have b : Tendsto (fun n => 2 / ((c * n / d : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tφ)
    refine squeeze_zero_norm' ?_ b
    filter_upwards [tφ.eventually_gt_atTop 0] with n hn
    have d0 : (0 : ℝ) < d := by exact_mod_cast hd.1
    have p0 : (0 : ℝ) < ((c * n / d : ℕ) : ℝ) := by exact_mod_cast hn
    refine (slow f0 f1 (Nat.mul_pos hd.1 hn) (Nat.mul_div_le _ _)).trans ?_
    have : ((c * n : ℕ) : ℝ) - ((d * (c * n / d) : ℕ) : ℝ) ≤ d := by
      have := Nat.lt_mul_div_succ (c * n) hd.1
      have : ((c * n : ℕ) : ℝ) < ((d * (c * n / d + 1) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this ⊢; linarith
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos hd.1 hn) p0]
    push_cast at this ⊢
    nlinarith
  have := (t1.add t2.neg).add hc.2
  rw [neg_zero, add_zero, add_zero] at this
  refine this.congr fun n => ?_
  simp only [Function.comp]; ring

omit f0 f1 in
lemma irr : Irrational (Real.log 2 / Real.log 3) := by
  rintro ⟨r, hr⟩
  have l2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have l3 := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
  have r0 : 0 < r := by have := div_pos l2 l3; rw [← hr] at this; exact_mod_cast this
  have hn : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg (Rat.num_pos.mpr r0).le
  have e : (r.den : ℝ) * Real.log 2 = r.num.toNat * Real.log 3 := by
    have h1 : (r : ℝ) = r.num.toNat / r.den := by
      have : (r : ℝ) = (r.num : ℝ) / r.den := by exact_mod_cast (Rat.num_div_den r).symm
      have q : ((r.num.toNat : ℤ) : ℝ) = r.num := by rw [hn]
      rw [this, ← q, Int.cast_natCast]
    rw [h1, eq_div_iff l3.ne'] at hr
    have d0 : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
    field_simp at hr; linarith
  rw [← Real.log_pow, ← Real.log_pow] at e
  have e' := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) e
  have e'' : 2 ^ r.den = 3 ^ r.num.toNat := by exact_mod_cast e'
  have h2 : 2 ^ r.den % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 r.den_nz)
  have h3 : 3 ^ r.num.toNat % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
  omega

omit f0 f1 in
lemma ratio (h2 : Dil f 2) (h3 : Dil f 3) (δ : ℝ) (hδ : 0 < δ) : ∃ c d : ℕ, Dil f c ∧ Dil f d ∧
    (d : ℝ) < c ∧ (c : ℝ) < (1 + δ) * d := by
  have dn := dense_addSubgroupClosure_pair_iff.mpr irr
  obtain ⟨z, hz, z1, z2⟩ := dn.exists_between (Real.log_pos (show 1 < 1 + δ by linarith))
  obtain ⟨m, n, e⟩ := AddSubgroup.mem_closure_pair.mp hz
  refine ⟨2 ^ m.toNat * 3 ^ n.toNat, 2 ^ (-m).toNat * 3 ^ (-n).toNat, (h2.pow _).mul (h3.pow _),
    (h2.pow _).mul (h3.pow _), ?_⟩
  have pc : (0 : ℝ) < 2 ^ m.toNat * 3 ^ n.toNat := by positivity
  have pd : (0 : ℝ) < 2 ^ (-m).toNat * 3 ^ (-n).toNat := by positivity
  have key : Real.log (2 ^ m.toNat * 3 ^ n.toNat) - Real.log (2 ^ (-m).toNat * 3 ^ (-n).toNat) = z := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, ← e, zsmul_eq_mul, zsmul_eq_mul]
    have hm : ((m.toNat : ℤ) : ℝ) - (((-m).toNat : ℤ) : ℝ) = m := by
      exact_mod_cast (show (m.toNat : ℤ) - (-m).toNat = m by omega)
    have hn : ((n.toNat : ℤ) : ℝ) - (((-n).toNat : ℤ) : ℝ) = n := by
      exact_mod_cast (show (n.toNat : ℤ) - (-n).toNat = n by omega)
    rw [← hm, ← hn]; push_cast; ring
  push_cast
  constructor
  · exact (Real.log_lt_log_iff pd pc).mp (by linarith)
  · refine (Real.log_lt_log_iff pc (by positivity)).mp ?_
    rw [Real.log_mul (by positivity) pd.ne']; linarith

/-- **Uniform slow variation** of the averages over `[M, 6M]`. -/
theorem near (h2 : Dil f 2) (h3 : Dil f 3) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ n, M ≤ n → n ≤ 6 * M → |Av f n - Av f M| ≤ ε := by
  obtain ⟨c, d, hc, hd, r1, r2⟩ := ratio h2 h3 (ε / 3) (by positivity)
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd.1
  set φ : ℕ → ℕ := fun n => c * n / d with hφ
  set κ : ℝ := ((c : ℝ) / d - 1) / 2 with hκ
  have κ0 : 0 < κ := by rw [hκ]; have := (one_lt_div d0).mpr r1; linarith
  have up : ∀ n, (φ n : ℝ) ≤ (1 + ε / 3) * n := fun n => by
    refine (Nat.cast_div_le (α := ℝ)).trans ?_
    rw [div_le_iff₀ d0]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have lo : ∀ n : ℕ, 1 / κ ≤ n → (1 + κ) * n ≤ φ n := fun n hn => by
    have a : ((c * n : ℕ) : ℝ) < ((d * (c * n / d + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_mul_div_succ (c * n) hd.1
    push_cast at a
    have b : (c : ℝ) / d * n < φ n + 1 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ d0]; simp only [hφ]; linarith
    have e : (c : ℝ) / d = 1 + 2 * κ := by rw [hκ]; ring
    rw [div_le_iff₀ κ0] at hn
    rw [e] at b; linarith
  obtain ⟨I, hI⟩ := pow_unbounded_of_one_lt (6 : ℝ) (show 1 < 1 + κ by linarith)
  have it : ∀ n : ℕ, 1 / κ ≤ n → ∀ i, (1 + κ) ^ i * n ≤ (φ^[i] n : ℕ) := fun n hn i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have g : (n : ℝ) ≤ (φ^[i] n : ℕ) :=
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by linarith))).trans ih
      refine le_trans ?_ (lo _ (hn.trans g))
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by linarith)
  have tφ : Tendsto φ atTop atTop :=
    (Nat.tendsto_div_const_atTop hd.1.ne').comp (tendsto_mul_nat hc.1)
  have ti : ∀ i, Tendsto (fun n => Av f (φ^[i] n) - Av f n) atTop (𝓝 0) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have := (ih.comp tφ).add (phi_tendsto f0 f1 hc hd)
      rw [add_zero] at this
      refine this.congr fun n => ?_
      simp only [Function.comp, Function.iterate_succ_apply]; ring
  have ev : ∀ᶠ n in atTop, ∀ i ∈ Finset.range I, |Av f (φ^[i] n) - Av f n| ≤ ε / 3 := by
    refine (Filter.eventually_all_finset _).mpr fun i _ => ?_
    filter_upwards [Metric.tendsto_nhds.mp (ti i) (ε / 3) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero] at hn; exact hn.le
  obtain ⟨N1, hN1⟩ := exists_nat_ge (1 / κ)
  filter_upwards [ev, eventually_ge_atTop N1, eventually_gt_atTop 0] with M hM hM1 hM0 n h1 h2
  have M1 : 1 / κ ≤ (M : ℝ) := hN1.trans (by exact_mod_cast hM1)
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM0
  have ex : ∃ i, n < φ^[i] M := ⟨I, by
    have a := it M M1 I
    have b : (6 : ℝ) * M < (φ^[I] M : ℕ) := (mul_lt_mul_of_pos_right hI M0).trans_le a
    have b' : 6 * M < φ^[I] M := by exact_mod_cast b
    omega⟩
  classical
  set j := Nat.find ex with hj
  have j1 := Nat.find_spec ex
  have jI : j ≤ I := Nat.find_min' ex (by
    have a := it M M1 I
    have b : (6 : ℝ) * M < (φ^[I] M : ℕ) := (mul_lt_mul_of_pos_right hI M0).trans_le a
    have b' : 6 * M < φ^[I] M := by exact_mod_cast b
    omega)
  have j0 : j ≠ 0 := fun h => by
    rw [← hj, h] at j1; simp at j1; omega
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero j0
  have i1 : φ^[i] M ≤ n := not_lt.mp (Nat.find_min ex (show i < j by omega))
  rw [← hj, hi, Function.iterate_succ_apply'] at j1
  have m0 : (0 : ℝ) < (φ^[i] M : ℕ) :=
    (mul_pos (pow_pos (by linarith) i) M0).trans_le (it M M1 i)
  have s := slow f0 f1 (by exact_mod_cast m0) i1
  have s' : 2 * ((n : ℝ) - (φ^[i] M : ℕ)) / (φ^[i] M : ℕ) ≤ 2 * (ε / 3) := by
    rw [div_le_iff₀ m0]
    have a := up (φ^[i] M)
    have b : (n : ℝ) < φ (φ^[i] M) := by exact_mod_cast j1
    linarith
  have t := hM i (Finset.mem_range.mpr (by omega))
  have := abs_sub_le (Av f n) (Av f (φ^[i] M)) (Av f M)
  linarith

omit f0 f1 in
/-- Weighted sums over windows see only the average. -/
lemma abel (a ε : ℝ) (M p q : ℕ) (hM : 0 < M) (hp : M ≤ p) (hpq : p ≤ q) (hq : q ≤ 6 * M)
    (h : ∀ n, M ≤ n → n ≤ 6 * M → |Av f n - a| ≤ ε) :
    |∑ j ∈ Finset.Ico p q, f j / j - a * ∑ j ∈ Finset.Ico p q, 1 / (j : ℝ)| ≤ 8 * ε := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (h p hp (hpq.trans hq))
  set R : ℕ → ℝ := fun n => ∑ x ∈ Finset.range n, f x - a * n with hR
  have key : ∀ q, p ≤ q → ∑ j ∈ Finset.Ico p q, f j / j - a * ∑ j ∈ Finset.Ico p q, 1 / (j : ℝ) =
      R q / q - R p / p + ∑ j ∈ Finset.Ico p q, R (j + 1) / ((j + 1 : ℕ) : ℝ) / j := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => simp
    | succ q hq ih =>
      have q0 : (0 : ℝ) < q := by exact_mod_cast hM.trans_le (hp.trans hq)
      rw [Finset.sum_Ico_succ_top hq, Finset.sum_Ico_succ_top hq, Finset.sum_Ico_succ_top hq]
      have r : R (q + 1) = R q + (f q - a) := by
        simp only [hR, Finset.sum_range_succ]; push_cast; ring
      have : f q / q - a * (1 / q) = R (q + 1) / ((q + 1 : ℕ) : ℝ) - R q / q +
          R (q + 1) / ((q + 1 : ℕ) : ℝ) / q := by
        rw [r]; push_cast; field_simp; ring
      linarith
  have rb : ∀ n, M ≤ n → n ≤ 6 * M → |R n / n| ≤ ε := fun n h1 h2 => by
    have n0 : (0 : ℝ) < n := by exact_mod_cast hM.trans_le h1
    have : R n / n = Av f n - a := by simp only [hR, Av]; field_simp
    rw [this]; exact h n h1 h2
  rw [key q hpq]
  have b3 : |∑ j ∈ Finset.Ico p q, R (j + 1) / ((j + 1 : ℕ) : ℝ) / j| ≤ 6 * ε := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j ∈ Finset.Ico p q, |R (j + 1) / ((j + 1 : ℕ) : ℝ) / j| ≤ ε / M := fun j hj => by
      obtain ⟨j1, j2⟩ := Finset.mem_Ico.mp hj
      have jM : (M : ℝ) ≤ j := by exact_mod_cast hp.trans j1
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
      exact div_le_div₀ ε0 (rb _ (by omega) (by omega)) M0 jM
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have c : ((q - p : ℕ) : ℝ) ≤ 6 * M := by exact_mod_cast (show q - p ≤ 6 * M by omega)
    calc _ ≤ 6 * M * (ε / M) := mul_le_mul_of_nonneg_right c (by positivity)
      _ = 6 * ε := by field_simp
  have b1 := rb q (hp.trans hpq) hq
  have b2 := rb p hp (hpq.trans hq)
  rw [abs_le] at *
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

end

/-! ## The weights average out over the two windows -/

lemma shell_osc {C : ℝ} (osc : ∀ m n : ℕ, 1 ≤ m → m ≤ n →
    ∑ a ∈ Finset.range (3 ^ n), |h n a - h m a| ≤ 3 ^ n * (C / (m : ℝ) ^ 6)) {l L : ℕ} (hl : 1 ≤ l)
    (hL : l ≤ L + 1) : ∑ y ∈ Finset.Ico (3 ^ L) (3 ^ (L + 1)), |h (kk y) y - h l y| / y ≤
      3 * (C / (l : ℝ) ^ 6) := by
  have p0 : (0 : ℝ) < 3 ^ L := by positivity
  have t : ∀ y ∈ Finset.Ico (3 ^ L) (3 ^ (L + 1)), |h (kk y) y - h l y| / y ≤
      (3 ^ L)⁻¹ * |h (L + 1) y - h l y| := fun y hy => by
    obtain ⟨y1, y2⟩ := Finset.mem_Ico.mp hy
    have : (3 : ℝ) ^ L ≤ y := by exact_mod_cast y1
    rw [show kk y = L + 1 by unfold kk; rw [shell_kk y1 y2], div_eq_inv_mul]
    gcongr
  refine (Finset.sum_le_sum t).trans ?_
  rw [← Finset.mul_sum]
  have s : ∑ y ∈ Finset.Ico (3 ^ L) (3 ^ (L + 1)), |h (L + 1) y - h l y| ≤
      3 ^ (L + 1) * (C / (l : ℝ) ^ 6) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => Finset.mem_range.mpr
      (Finset.mem_Ico.mp ha).2) fun _ _ _ => abs_nonneg _).trans (osc l (L + 1) hl hL)
  refine (mul_le_mul_of_nonneg_left s (by positivity)).trans (le_of_eq ?_)
  rw [pow_succ]; field_simp

lemma window_osc {C : ℝ} (osc : ∀ m n : ℕ, 1 ≤ m → m ≤ n →
    ∑ a ∈ Finset.range (3 ^ n), |h n a - h m a| ≤ 3 ^ n * (C / (m : ℝ) ^ 6)) {l M : ℕ} (hl : 1 ≤ l)
    (hM : 3 ^ l ≤ M) : ∑ y ∈ Finset.Ico (2 * M) (12 * M), |h (kk y) y - h l y| / y ≤
      9 * (C / (l : ℝ) ^ 6) := by
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  set L := Nat.log 3 (2 * M) with hL
  have L1 : 3 ^ L ≤ 2 * M := Nat.pow_log_le_self 3 (by omega)
  have L2 : 2 * M < 3 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have lL : l ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have nn : ∀ y : ℕ, 0 ≤ |h (kk y) y - h l y| / y := fun y => by positivity
  have sub : Finset.Ico (2 * M) (12 * M) ⊆ Finset.Ico (3 ^ L) (3 ^ (L + 3)) := by
    refine Finset.Ico_subset_Ico L1 ?_
    have : 3 ^ (L + 3) = 9 * 3 ^ (L + 1) := by ring
    omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => nn _).trans ?_
  rw [← Finset.sum_Ico_consecutive _ (Nat.pow_le_pow_right (by norm_num) (show L ≤ L + 1 by omega))
      (Nat.pow_le_pow_right (by norm_num) (show L + 1 ≤ L + 3 by omega)),
    ← Finset.sum_Ico_consecutive _ (Nat.pow_le_pow_right (by norm_num) (show L + 1 ≤ L + 2 by omega))
      (Nat.pow_le_pow_right (by norm_num) (show L + 2 ≤ L + 3 by omega))]
  linarith [shell_osc osc hl (show l ≤ L + 1 by omega), shell_osc osc hl (show l ≤ L + 1 + 1 by omega),
    shell_osc osc hl (show l ≤ L + 2 + 1 by omega)]

lemma sum_lin_le (φ : ℕ → ℝ) (h0 : ∀ y, 0 ≤ φ y) {M p q e : ℕ} (hp : M ≤ p) (hq : q ≤ 6 * M)
    (he : e ≤ 1) : ∑ j ∈ Finset.Ico p q, φ (2 * j + e) ≤ ∑ y ∈ Finset.Ico (2 * M) (12 * M), φ y := by
  rw [← Finset.sum_image (g := fun j => 2 * j + e) (f := φ) (fun a _ b _ h => by simpa using h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun _ _ _ => h0 _
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
  have := Finset.mem_Ico.mp hj
  exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

section
variable {f : ℕ → ℝ} (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1)
include f0 f1

/-- Doubling step: `f (2j+e)/(2j+e)` against `f j / (2j)`. -/
lemma step_double (e2 : ∀ x, f (2 * x) = f x) (l : ℕ) {M p q e : ℕ} (hM : 0 < M) (hp : M ≤ p)
    (hq : q ≤ 6 * M) (he : e ≤ 1) :
    |∑ j ∈ Finset.Ico p q, f (2 * j + e) * (h l (2 * j + e) / (2 * j + e : ℕ)) -
      1 / 2 * ∑ j ∈ Finset.Ico p q, f j * h l (2 * j + e) / j| ≤
      3 ^ l * (6 * dis f 1 (12 * M) + 6 / M) := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have t : ∀ j ∈ Finset.Ico p q, |f (2 * j + e) * (h l (2 * j + e) / (2 * j + e : ℕ)) -
      1 / 2 * (f j * h l (2 * j + e) / j)| ≤
      3 ^ l * (|f (2 * j + 0 + 1) - f (2 * j + 0)| / (2 * M) + 1 / (M * M)) := fun j hj => by
    have jM : (M : ℝ) ≤ j := by exact_mod_cast hp.trans (Finset.mem_Ico.mp hj).1
    have j0 : (0 : ℝ) < j := M0.trans_le jM
    have g0 := h_nonneg l (2 * j + e)
    have g1 := h_le l (2 * j + e)
    have E0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    have E1 : (e : ℝ) ≤ 1 := by exact_mod_cast he
    have k : f (2 * j + e) * (h l (2 * j + e) / (2 * j + e : ℕ)) - 1 / 2 * (f j * h l (2 * j + e) / j) =
        h l (2 * j + e) * ((f (2 * j + e) - f j) / (2 * j + e) - f j * (e / (2 * j * (2 * j + e)))) := by
      push_cast; field_simp; ring
    have d : |f (2 * j + e) - f j| ≤ |f (2 * j + 0 + 1) - f (2 * j + 0)| := by
      rw [add_zero, ← e2 j]
      interval_cases e
      · simp
      · exact le_rfl
    rw [k, abs_mul, abs_of_nonneg g0]
    refine mul_le_mul g1 ((abs_sub _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) (by positivity)
    · rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * j + e by positivity)]
      exact div_le_div₀ (abs_nonneg _) d (by positivity) (by linarith)
    · rw [abs_mul, abs_of_nonneg (f0 j), abs_of_nonneg (by positivity)]
      refine (mul_le_of_le_one_left (by positivity) (f1 j)).trans ?_
      exact div_le_div₀ zero_le_one E1 (by positivity) (by nlinarith)
  refine (Finset.sum_le_sum t).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · have a := sum_lin_le (fun x => |f (x + 1) - f x|) (fun _ => abs_nonneg _) hp hq zero_le_one
    have b : ∑ y ∈ Finset.Ico (2 * M) (12 * M), |f (y + 1) - f y| ≤
        ∑ y ∈ Finset.range (12 * M), |f (y + 1) - f y| :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => Finset.mem_range.mpr
        (Finset.mem_Ico.mp ha).2) fun _ _ _ => abs_nonneg _
    have c : 6 * dis f 1 (12 * M) = (∑ y ∈ Finset.range (12 * M), |f (y + 1) - f y|) / (2 * M) := by
      unfold dis; push_cast; field_simp; ring
    rw [c]
    exact div_le_div_of_nonneg_right (a.trans b) (by positivity)
  · rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have c : ((q - p : ℕ) : ℝ) ≤ 6 * M := by exact_mod_cast (show q - p ≤ 6 * M by omega)
    calc _ ≤ 6 * (M : ℝ) * (1 / (M * M)) := mul_le_mul_of_nonneg_right c (by positivity)
      _ = 6 / M := by field_simp

/-- Averaging over shifts removes the periodic weight. -/
lemma step_shift (l e : ℕ) {M p q : ℕ} (hM : 0 < M) (hp : M ≤ p) (hpq : p ≤ q) (hq : q ≤ 6 * M) :
    |∑ j ∈ Finset.Ico p q, f j * h l (2 * j + e) / j - ∑ j ∈ Finset.Ico p q, f j / j| ≤
      ∑ u ∈ Finset.range (3 ^ l), 3 ^ l * (6 * dis f u (6 * M) + 7 * u / M) := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  set F : ℕ → ℝ := fun j => f j * h l (2 * j + e) / j with hF
  have Fb : ∀ j, M ≤ j → 0 ≤ F j ∧ F j ≤ 3 ^ l / M := fun j hj => by
    have jM : (M : ℝ) ≤ j := by exact_mod_cast hj
    have g0 := h_nonneg l (2 * j + e)
    refine ⟨div_nonneg (mul_nonneg (f0 j) g0) (Nat.cast_nonneg _), ?_⟩
    exact div_le_div₀ (by positivity) ((mul_le_of_le_one_left g0 (f1 j)).trans (h_le l _)) M0 jM
  have A : ∀ u : ℕ, |∑ j ∈ Finset.Ico p q, F j - ∑ j ∈ Finset.Ico p q, F (j + u)| ≤
      u * (3 ^ l / M) := fun u => by
    induction u with
    | zero => simp
    | succ u ih =>
      have tel : ∑ j ∈ Finset.Ico p q, F (j + u) - ∑ j ∈ Finset.Ico p q, F (j + (u + 1)) =
          F (p + u) - F (q + u) := by
        have := Finset.sum_Ico_sub (fun j => F (j + u)) hpq
        rw [Finset.sum_sub_distrib] at this
        have r : ∀ j, F (j + 1 + u) = F (j + (u + 1)) := fun j => by congr 1; ring
        simp only [r] at this
        linarith
      have b1 := Fb (p + u) (by omega)
      have b2 := Fb (q + u) (by omega)
      have tl : |∑ j ∈ Finset.Ico p q, F (j + u) - ∑ j ∈ Finset.Ico p q, F (j + (u + 1))| ≤
          3 ^ l / M := by rw [tel, abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
      have := abs_sub_le (∑ j ∈ Finset.Ico p q, F j) (∑ j ∈ Finset.Ico p q, F (j + u))
        (∑ j ∈ Finset.Ico p q, F (j + (u + 1)))
      push_cast; linarith
  have B : ∀ u : ℕ, |∑ j ∈ Finset.Ico p q, F (j + u) -
      ∑ j ∈ Finset.Ico p q, f j / j * h l (2 * u + (2 * j + e))| ≤
      3 ^ l * (6 * dis f u (6 * M) + 6 * u / M) := fun u => by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have t : ∀ j ∈ Finset.Ico p q, |F (j + u) - f j / j * h l (2 * u + (2 * j + e))| ≤
        3 ^ l * (|f (j + u) - f j| / M + u / (M * M)) := fun j hj => by
      have jM : (M : ℝ) ≤ j := by exact_mod_cast hp.trans (Finset.mem_Ico.mp hj).1
      have j0 : (0 : ℝ) < j := M0.trans_le jM
      have u0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
      simp only [hF]
      rw [show 2 * (j + u) + e = 2 * u + (2 * j + e) by ring]
      have g0 := h_nonneg l (2 * u + (2 * j + e))
      have g1 := h_le l (2 * u + (2 * j + e))
      generalize h l (2 * u + (2 * j + e)) = g at *
      have k : f (j + u) * g / (j + u : ℕ) - f j / j * g =
          g * ((f (j + u) - f j) / (j + u) - f j * (u / (j * (j + u)))) := by
        push_cast; field_simp; ring
      rw [k, abs_mul, abs_of_nonneg g0]
      refine mul_le_mul g1 ((abs_sub _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) (by positivity)
      · rw [abs_div, abs_of_pos (show (0 : ℝ) < j + u by positivity)]
        exact div_le_div₀ (abs_nonneg _) le_rfl M0 (by linarith)
      · rw [abs_mul, abs_of_nonneg (f0 j), abs_of_nonneg (by positivity)]
        refine (mul_le_of_le_one_left (by positivity) (f1 j)).trans ?_
        exact div_le_div₀ u0 le_rfl (by positivity) (by nlinarith)
    refine (Finset.sum_le_sum t).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · have b : ∑ y ∈ Finset.Ico p q, |f (y + u) - f y| ≤ ∑ y ∈ Finset.range (6 * M), |f (y + u) - f y| :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => Finset.mem_range.mpr
          ((Finset.mem_Ico.mp ha).2.trans_le hq)) fun _ _ _ => abs_nonneg _
      have c : 6 * dis f u (6 * M) = (∑ y ∈ Finset.range (6 * M), |f (y + u) - f y|) / M := by
        unfold dis; push_cast; field_simp
      rw [c]; exact div_le_div_of_nonneg_right b M0.le
    · rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have c : ((q - p : ℕ) : ℝ) ≤ 6 * M := by exact_mod_cast (show q - p ≤ 6 * M by omega)
      calc _ ≤ 6 * (M : ℝ) * (u / (M * M)) := mul_le_mul_of_nonneg_right c (by positivity)
        _ = 6 * u / M := by field_simp
  have P0 : (1 : ℝ) ≤ 3 ^ l := one_le_pow₀ (by norm_num)
  have tot : ∑ u ∈ Finset.range (3 ^ l), ∑ j ∈ Finset.Ico p q, f j / j * h l (2 * u + (2 * j + e)) =
      3 ^ l * ∑ j ∈ Finset.Ico p q, f j / j := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, h_sum_lin, mul_comm]
  have tot' : ∑ _u ∈ Finset.range (3 ^ l), ∑ j ∈ Finset.Ico p q, F j =
      3 ^ l * ∑ j ∈ Finset.Ico p q, F j := by simp
  refine (le_mul_of_one_le_left (abs_nonneg _) P0).trans ?_
  rw [← abs_of_pos (show (0 : ℝ) < 3 ^ l by positivity), ← abs_mul,
    abs_of_pos (show (0 : ℝ) < 3 ^ l by positivity), mul_sub, ← tot, ← tot', ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  refine (abs_sub_le _ (∑ j ∈ Finset.Ico p q, F (j + u)) _).trans ((add_le_add (A u) (B u)).trans
    (le_of_eq ?_))
  field_simp; ring

/-- **Window estimate.** -/
theorem window (e2 : ∀ x, f (2 * x) = f x) (hd : ∀ u, Tendsto (dis f u) atTop (𝓝 0)) {a b e : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 6) (he : e ≤ 1) :
    Tendsto (fun M => ∑ j ∈ Finset.Ico (a * M) (b * M), f (2 * j + e) * H (2 * j + e) -
      1 / 2 * ∑ j ∈ Finset.Ico (a * M) (b * M), f j / j) atTop (𝓝 0) := by
  obtain ⟨C, hC, osc⟩ := h_osc
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨l', hl'⟩ := exists_nat_gt (18 * C / ε)
  set l := l' + 1
  have l1 : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have small : 9 * (C / (l : ℝ) ^ 6) < ε / 2 := by
    have a1 : (l : ℝ) ≤ (l : ℝ) ^ 6 := le_self_pow₀ l1 (by norm_num)
    have a2 : 18 * C / ε < l := hl'.trans (by simp [l])
    rw [div_lt_iff₀ hε] at a2
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  have nat : ∀ c : ℕ, 0 < c → ∀ u, Tendsto (fun M => dis f u (c * M)) atTop (𝓝 0) := fun c hc u =>
    (hd u).comp (tendsto_mul_nat hc)
  have inv : ∀ c : ℝ, Tendsto (fun M : ℕ => c / (M : ℝ)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun M : ℕ => 3 ^ l * (6 * dis f 1 (12 * M) + 6 / M) + 1 / 2 *
      ∑ u ∈ Finset.range (3 ^ l), 3 ^ l * (6 * dis f u (6 * M) + 7 * u / M)) atTop (𝓝 0) := by
    have t1 := ((((nat 12 (by norm_num) 1).const_mul 6).add (inv 6)).const_mul (3 ^ l))
    have t2 := (tendsto_finsetSum (Finset.range (3 ^ l)) fun u _ =>
      (((nat 6 (by norm_num) u).const_mul 6).add (inv (7 * u))).const_mul ((3 : ℝ) ^ l)).const_mul (1 / 2)
    simpa using t1.add t2
  filter_upwards [Metric.tendsto_nhds.mp lim (ε / 2) (by positivity), eventually_ge_atTop (3 ^ l)]
    with M hM hMl
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) hMl
  rw [Real.dist_eq, sub_zero] at hM ⊢
  have p1 : M ≤ a * M := Nat.le_mul_of_pos_left M ha
  have p2 : a * M ≤ b * M := Nat.mul_le_mul_right M hab
  have p3 : b * M ≤ 6 * M := Nat.mul_le_mul_right M hb
  have s1 : |∑ j ∈ Finset.Ico (a * M) (b * M), f (2 * j + e) * H (2 * j + e) -
      ∑ j ∈ Finset.Ico (a * M) (b * M), f (2 * j + e) * (h l (2 * j + e) / (2 * j + e : ℕ))| ≤
      9 * (C / (l : ℝ) ^ 6) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun j _ => ?_)
      ((sum_lin_le (fun y => |h (kk y) y - h l y| / y) (fun y => by positivity) p1 p3 he).trans
        (window_osc osc (by omega) hMl)))
    unfold H
    rw [← mul_sub, ← sub_div, abs_mul, abs_of_nonneg (f0 _), abs_div, abs_of_nonneg
      (Nat.cast_nonneg (α := ℝ) (2 * j + e))]
    exact mul_le_of_le_one_left (by positivity) (f1 _)
  have s2 := step_double f0 f1 e2 l M0 p1 p3 he
  have s3 := step_shift f0 f1 l e M0 p1 p2 p3
  have hM' := (le_abs_self _).trans_lt hM
  rw [abs_le] at s1 s2 s3
  rw [abs_lt]
  constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, s3.1, s3.2]

end

/-! ## Convergence of the averages -/

lemma harm_const {M : ℕ} (hM : 0 < M) : ∑ j ∈ Finset.Ico (2 * M) (3 * M), 1 / (j : ℝ) -
    ∑ j ∈ Finset.Ico (3 * M) (6 * M), 1 / (j : ℝ) ≤ -1 / 12 := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have lo : ∀ a b : ℕ, a ≤ b → 0 < a → ((b : ℝ) - a) / b ≤ ∑ j ∈ Finset.Ico (a * M) (b * M), 1 / (j : ℝ) := by
    intro a b hab ha
    have b0 : (0 : ℝ) < b := by exact_mod_cast ha.trans_le hab
    have := Finset.card_nsmul_le_sum (Finset.Ico (a * M) (b * M)) (fun j : ℕ => 1 / (j : ℝ))
      (1 / (b * M)) fun j hj => by
        obtain ⟨j1, j2⟩ := Finset.mem_Ico.mp hj
        have j0 : (0 : ℝ) < j := by exact_mod_cast (Nat.mul_pos ha hM).trans_le j1
        have : (j : ℝ) ≤ b * M := by exact_mod_cast j2.le
        exact one_div_le_one_div_of_le j0 this
    rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (Nat.mul_le_mul_right M hab)] at this
    refine le_trans (le_of_eq ?_) this
    push_cast; field_simp
  have up : ∑ j ∈ Finset.Ico (2 * M) (3 * M), 1 / (j : ℝ) ≤ 1 / 2 := by
    have := Finset.sum_le_card_nsmul (Finset.Ico (2 * M) (3 * M)) (fun j : ℕ => 1 / (j : ℝ))
      (1 / (2 * M)) fun j hj => by
        have : (2 : ℝ) * M ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
        exact one_div_le_one_div_of_le (by positivity) this
    rw [Nat.card_Ico, nsmul_eq_mul, show 3 * M - 2 * M = M by omega] at this
    refine this.trans (le_of_eq ?_); field_simp
  have a := lo 3 4 (by norm_num) (by norm_num)
  have b := lo 4 6 (by norm_num) (by norm_num)
  rw [← Finset.sum_Ico_consecutive _ (show 3 * M ≤ 4 * M by omega) (show 4 * M ≤ 6 * M by omega)]
  norm_num at a b up ⊢
  linarith

lemma flux_limit {f : ℕ → ℝ} (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1) (hT : ∀ x, f (T x) = f x)
    (hd : ∀ u, Tendsto (dis f u) atTop (𝓝 0)) : ∃ σ, Tendsto (fun M : ℕ =>
      Av f M * (∑ j ∈ Finset.Ico (2 * M) (3 * M), 1 / (j : ℝ) -
        ∑ j ∈ Finset.Ico (3 * M) (6 * M), 1 / (j : ℝ))) atTop (𝓝 σ) := by
  have e2 : ∀ x, f (2 * x) = f x := fun x => by rw [← hT (2 * x), T_even]
  have e3 : ∀ s, f (3 * s + 2) = f (2 * s + 1) := fun s => by
    have := T_odd (odd_two_mul_add_one s)
    rw [← hT (2 * s + 1), show T (2 * s + 1) = 3 * s + 2 by omega]
  obtain ⟨σ, hσ⟩ := fD_tendsto f f0 f1
  have F := hσ.comp (tendsto_mul_nat (c := 6) (by norm_num))
  have w1 := window f0 f1 e2 hd (a := 2) (b := 3) (e := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl
  have w2 := window f0 f1 e2 hd (a := 3) (b := 6) (e := 0) (by norm_num) (by norm_num) (by norm_num)
    zero_le_one
  have g := (F.sub (w1.sub w2)).const_mul 2
  have ab : Tendsto (fun M : ℕ => (∑ j ∈ Finset.Ico (2 * M) (3 * M), f j / j -
      ∑ j ∈ Finset.Ico (3 * M) (6 * M), f j / j) - Av f M * (∑ j ∈ Finset.Ico (2 * M) (3 * M), 1 / (j : ℝ) -
        ∑ j ∈ Finset.Ico (3 * M) (6 * M), 1 / (j : ℝ))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [near f0 f1 ⟨two_pos, dil_two (hd 1) e2⟩ ⟨three_pos, dil_three (hd 1) e2 e3⟩
      (ε / 17) (by positivity), eventually_gt_atTop 0] with M hM M0
    have a1 := abel (Av f M) (ε / 17) M (2 * M) (3 * M) M0 (by omega) (by omega) (by omega) hM
    have a2 := abel (Av f M) (ε / 17) M (3 * M) (6 * M) M0 (by omega) (by omega) (by omega) hM
    rw [Real.dist_eq, sub_zero, abs_lt]
    rw [abs_le] at a1 a2
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  refine ⟨_, (g.sub ab).congr fun M => ?_⟩
  simp only [Function.comp, flux f hT M, add_zero]
  ring

/-- The averages of a bounded function invariant under `T` converge, once shifts are negligible. -/
theorem average_tendsto {f : ℕ → ℝ} (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1) (hT : ∀ x, f (T x) = f x)
    (hd : ∀ u, Tendsto (dis f u) atTop (𝓝 0)) : ∃ d, Tendsto (Av f) atTop (𝓝 d) := by
  obtain ⟨σ, hσ⟩ := flux_limit f0 f1 hT hd
  obtain ⟨τ, hτ⟩ := flux_limit (f := fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
    (fun _ => rfl) (fun u => by
      have : dis (fun _ => (1 : ℝ)) u = fun _ => 0 := by funext n; simp [dis]
      rw [this]; exact tendsto_const_nhds)
  have one : ∀ᶠ M : ℕ in atTop, Av (fun _ => 1) M = 1 := by
    filter_upwards [eventually_gt_atTop 0] with M hM
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    simp [Av, this]
  have hc : Tendsto (fun M : ℕ => ∑ j ∈ Finset.Ico (2 * M) (3 * M), 1 / (j : ℝ) -
        ∑ j ∈ Finset.Ico (3 * M) (6 * M), 1 / (j : ℝ)) atTop (𝓝 τ) :=
    hτ.congr' (by filter_upwards [one] with M hM; rw [hM, one_mul])
  have τ0 : τ ≠ 0 := by
    have := le_of_tendsto hc (by filter_upwards [eventually_gt_atTop 0] with M hM using harm_const hM)
    linarith
  refine ⟨σ / τ, (hσ.div hc τ0).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with M hM
  exact mul_div_cancel_right₀ _ ((harm_const hM).trans_lt (by norm_num)).ne

/-- **Every function `ℕ → [0,1]` invariant under the shortcut map has a mean.** -/
theorem invariant_mean {f : ℕ → ℝ} (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1)
    (hT : ∀ x, f (shortcutStep x) = f x) :
    ∃ d, Tendsto (fun N : ℕ => (∑ x ∈ Finset.range N, f x) / N) atTop (𝓝 d) := by
  refine average_tendsto f0 f1 hT fun u => ?_
  have it : ∀ k x, f (shortcutStep^[k] x) = f x := fun k => by
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [Function.iterate_succ_apply, ih, hT]
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, h⟩ := MergingTheorem.merging_theorem u (ε / 2) (by positivity)
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have N1 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have nn : 0 ≤ dis f u N := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) N1.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg nn]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  unfold dis
  rw [div_le_iff₀ N1]
  refine le_trans ?_ (h N (by omega))
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases c : AdjacentMergeFraction.Merges u x
  · obtain ⟨k, hk⟩ := c
    rw [← it k (x + u), ← hk, it, sub_self, abs_zero]
    positivity
  · rw [if_pos c, abs_le]
    push_cast
    constructor <;> linarith [f0 x, f1 x, f0 (x + u), f1 (x + u)]

/-- **Every set invariant under the shortcut map has a natural density.** -/
theorem invariant_density (P : ℕ → Prop) [DecidablePred P] (hP : ∀ m, P m ↔ P (shortcutStep m)) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧
      Tendsto (fun N : ℕ => (((Finset.range N).filter P).card : ℝ) / N) atTop (𝓝 d) := by
  obtain ⟨d, hd⟩ := invariant_mean (f := fun x => if P x then 1 else 0)
    (fun x => ite_nonneg zero_le_one le_rfl) (fun x => ite_le_one le_rfl zero_le_one)
    (fun x => if_congr (hP x).symm rfl rfl)
  have e : ∀ N : ℕ, ((∑ x ∈ Finset.range N, if P x then (1 : ℝ) else 0) / N) =
      (((Finset.range N).filter P).card : ℝ) / N := fun N => by
    rw [Finset.sum_boole]
  simp only [e] at hd
  refine ⟨d, ge_of_tendsto' hd fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), le_of_tendsto' hd fun N => ?_, hd⟩
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range N).le

/-- The starts whose shortcut orbit reaches `1` have a natural density. -/
theorem reach_one_density : ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ Tendsto (fun N : ℕ =>
    (Nat.card {x : ℕ // x < N ∧ ∃ k, shortcutStep^[k] x = 1} : ℝ) / N) atTop (𝓝 d) := by
  classical
  obtain ⟨d, d0, d1, h⟩ := invariant_density (fun x => ∃ k, shortcutStep^[k] x = 1) fun m => by
    constructor
    · rintro ⟨k, hk⟩
      rcases k with _ | k
      · have : m = 1 := hk
        subst this
        exact ⟨1, by decide⟩
      · exact ⟨k, by rwa [Function.iterate_succ_apply] at hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
  refine ⟨d, d0, d1, h.congr fun N => ?_⟩
  rw [Nat.subtype_card ((Finset.range N).filter fun x => ∃ k, shortcutStep^[k] x = 1) (by simp)]

end CollatzConjecture.InvariantDensity
