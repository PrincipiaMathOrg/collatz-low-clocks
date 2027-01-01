import Mathlib

/-!
# Asymptotic linearity from approximate doubling and 4/3-scaling

Let `N : ℕ → ℕ` be monotone and `1`-Lipschitz.  If `N (2W) ≈ 2 N W` and
`3 N (4W) ≈ 4 N (3W)` up to `o(W)`, then `N V / V ≈ N W / W` uniformly for `V ≤ W`
in the sense `|N V * W - V * N W| = o(W ^ 2)`.

Proof outline.
* A ratio `c > 0` is *good* if `N ⌊c W⌋₊ = c N W + o(W)`.  Good ratios contain `1`, `2`
  and `4/3` and are closed under products and inverses (using the Lipschitz bound),
  hence contain every `2 ^ m (4/3) ^ n` with `m n : ℤ`.
* `log 2 / log (4/3)` is irrational, so these numbers are dense in `(0, ∞)`
  (`dense_two_zpow_four_thirds_zpow`).  A compactness argument gives a finite net of
  them on any interval `[τ, 1]` (`finite_net`), which yields a uniform `W₀`.
* For `V ≥ τ W` apply the uniform estimate with `u = V / W`; for `V < τ W` use the
  trivial bound.

Label-free step (d) of the core of `collatz_of_adjChanges_sqrt_saving`
(part lean-15b24a1b4fab; @matthewhart n-68676185e9 Part IV, `H(u) = αu`): it is applied to
the counting function of a finite-defect label, whose doubling law comes from
`g (2v) = g v` and whose `4/3` law from the dilation estimate `AdjSqrtDilation`. This alone
proves neither `noNontrivialCycle` nor `noDivergentOrbit`.
-/

namespace CollatzConjecture.AdjSqrtLinearity

open Filter Topology

/-! ### Irrationality of `log 2 / log (4/3)` and density -/

lemma nat_mul_log_two_eq (p q : ℕ) (h : (p : ℝ) * Real.log 2 = q * Real.log (4 / 3)) :
    q = 0 := by
  by_contra hq
  have h' : Real.log ((2 : ℝ) ^ p) = Real.log ((4 / 3 : ℝ) ^ q) := by
    rw [Real.log_pow, Real.log_pow]; exact h
  have h'' : (2 : ℝ) ^ p = (4 / 3 : ℝ) ^ q :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) h'
  have h1 : (2 : ℝ) ^ p * 3 ^ q = 4 ^ q := by
    rw [h'', ← mul_pow]; norm_num
  have h2 : 2 ^ p * 3 ^ q = 4 ^ q := by exact_mod_cast h1
  have h3 : 3 ∣ 4 ^ q := by
    rw [← h2]; exact dvd_mul_of_dvd_right (dvd_pow_self 3 hq) _
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
  norm_num at this

lemma irrational_log_two_div_log_four_thirds :
    Irrational (Real.log 2 / Real.log (4 / 3)) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  rw [irrational_iff_ne_rational]
  intro a b hb0 hab
  have hb : (b : ℝ) ≠ 0 := by exact_mod_cast hb0
  rw [div_eq_div_iff h43.ne' hb] at hab
  -- hab : log 2 * b = a * log (4/3)
  have habs := congrArg abs hab
  rw [abs_mul, abs_mul, abs_of_pos h2, abs_of_pos h43, ← Int.cast_abs, ← Int.cast_abs,
    ← Nat.cast_natAbs, ← Nat.cast_natAbs] at habs
  have key : ((b.natAbs : ℕ) : ℝ) * Real.log 2 = (a.natAbs : ℕ) * Real.log (4 / 3) := by
    rw [mul_comm]; exact_mod_cast habs
  have hq := nat_mul_log_two_eq _ _ key
  rw [hq, Nat.cast_zero, zero_mul] at key
  have hp : (b.natAbs : ℝ) = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exact h
    · exact absurd h h2.ne'
  have : b = 0 := by exact_mod_cast Int.natAbs_eq_zero.mp (by exact_mod_cast hp)
  exact hb0 this

/-- The numbers `2 ^ m * (4/3) ^ n` (`m n : ℤ`) are dense in `(0, ∞)`. -/
theorem dense_two_zpow_four_thirds_zpow (u : ℝ) (hu : 0 < u) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m n : ℤ, |(2 : ℝ) ^ m * (4 / 3 : ℝ) ^ n - u| < δ := by
  obtain ⟨δ', hδ', hcont⟩ := Metric.continuous_iff.mp Real.continuous_exp (Real.log u) δ hδ
  obtain ⟨y, hy, hdist⟩ := (dense_addSubgroupClosure_pair_iff.mpr
    irrational_log_two_div_log_four_thirds).exists_dist_lt (Real.log u) hδ'
  rw [SetLike.mem_coe, AddSubgroup.mem_closure_pair] at hy
  obtain ⟨m, n, rfl⟩ := hy
  refine ⟨m, n, ?_⟩
  have h := hcont _ (by rw [dist_comm]; exact hdist)
  rw [Real.exp_log hu, Real.dist_eq] at h
  have e : Real.exp (m • Real.log 2 + n • Real.log (4 / 3)) =
      (2 : ℝ) ^ m * (4 / 3 : ℝ) ^ n := by
    rw [Real.exp_add, zsmul_eq_mul, zsmul_eq_mul, mul_comm (m : ℝ), mul_comm (n : ℝ),
      ← Real.rpow_def_of_pos (by norm_num), ← Real.rpow_def_of_pos (by norm_num),
      Real.rpow_intCast, Real.rpow_intCast]
  rwa [e] at h

/-- Finite nets: on any compact interval `[a, b]` with `a > 0`, finitely many numbers
`2 ^ m * (4/3) ^ n` are `η`-dense. -/
theorem finite_net (a b : ℝ) (ha : 0 < a) (η : ℝ) (hη : 0 < η) :
    ∃ t : Finset (ℤ × ℤ), ∀ u ∈ Set.Icc a b,
      ∃ i ∈ t, |(2 : ℝ) ^ i.1 * (4 / 3 : ℝ) ^ i.2 - u| < η := by
  have hcover : Set.Icc a b ⊆ ⋃ i : ℤ × ℤ, Metric.ball ((2 : ℝ) ^ i.1 * (4 / 3 : ℝ) ^ i.2) η := by
    intro u hu
    obtain ⟨m, n, h⟩ := dense_two_zpow_four_thirds_zpow u (ha.trans_le hu.1) η hη
    exact Set.mem_iUnion.mpr ⟨(m, n), by rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]; exact h⟩
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hcover
  refine ⟨t, fun u hu => ?_⟩
  obtain ⟨i, hi, hui⟩ := Set.mem_iUnion₂.mp (ht hu)
  refine ⟨i, hi, ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hui
  exact hui

/-- Uniform density of `2 ^ a * (3/4) ^ b` in `[1, 2]` with bounded integer exponents. -/
theorem dense_two_pow_three_quarter_pow (η : ℝ) (hη : 0 < η) :
    ∃ M : ℕ, ∀ u : ℝ, 1 ≤ u → u ≤ 2 →
      ∃ a b : ℤ, |a| ≤ M ∧ |b| ≤ M ∧ |(2 : ℝ) ^ a * (3 / 4 : ℝ) ^ b - u| ≤ η := by
  obtain ⟨t, ht⟩ := finite_net 1 2 one_pos η hη
  refine ⟨t.sup (fun i => max i.1.natAbs i.2.natAbs), fun u hu1 hu2 => ?_⟩
  obtain ⟨i, hi, hui⟩ := ht u ⟨hu1, hu2⟩
  have hle : max i.1.natAbs i.2.natAbs ≤ t.sup (fun i => max i.1.natAbs i.2.natAbs) :=
    Finset.le_sup (f := fun i : ℤ × ℤ => max i.1.natAbs i.2.natAbs) hi
  refine ⟨i.1, -i.2, ?_, ?_, ?_⟩
  · rw [Int.abs_eq_natAbs]; exact_mod_cast (le_max_left _ _).trans hle
  · rw [abs_neg, Int.abs_eq_natAbs]; exact_mod_cast (le_max_right _ _).trans hle
  · rw [← inv_zpow', inv_div]; exact hui.le

/-! ### Good scaling ratios -/

/-- `c` is a good ratio for `N` if `N ⌊c W⌋₊ = c N W + o(W)`. -/
def Good (N : ℕ → ℕ) (c : ℝ) : Prop :=
  0 < c ∧ ∀ ε > (0 : ℝ), ∀ᶠ W : ℕ in atTop, |(N ⌊c * W⌋₊ : ℝ) - c * N W| ≤ ε * W

lemma lip_real {N : ℕ → ℕ} (hmono : Monotone N)
    (hlip : ∀ a b : ℕ, a ≤ b → N b ≤ N a + (b - a)) (a b : ℕ) :
    |(N a : ℝ) - N b| ≤ |(a : ℝ) - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm (a : ℝ)]
    exact this b a ((le_total a b).resolve_left hab)
  have h1 : (N a : ℝ) ≤ N b := by exact_mod_cast hmono hab
  have h2 : (N b : ℝ) ≤ N a + ((b - a : ℕ) : ℝ) := by exact_mod_cast hlip a b hab
  rw [Nat.cast_sub hab] at h2
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  rw [abs_of_nonpos (by linarith : (a : ℝ) - b ≤ 0), abs_le]
  constructor <;> linarith

lemma floor_sub_floor (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(⌊x⌋₊ : ℝ) - ⌊y⌋₊| ≤ |x - y| + 1 := by
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one x
  have h3 := Nat.floor_le hy
  have h4 := Nat.lt_floor_add_one y
  have h5 := le_abs_self (x - y)
  have h6 := neg_abs_le (x - y)
  rw [abs_le]; constructor <;> linarith

lemma good_one (N : ℕ → ℕ) : Good N 1 := by
  refine ⟨one_pos, fun ε hε => Eventually.of_forall fun W => ?_⟩
  rw [one_mul, one_mul, Nat.floor_natCast, sub_self, abs_zero]
  positivity

lemma good_two {N : ℕ → ℕ}
    (h2 : ∀ η > (0 : ℝ), ∃ W₀ : ℕ, ∀ W ≥ W₀,
      |((N (2 * W) : ℕ) : ℝ) - 2 * (N W : ℝ)| ≤ η * W) : Good N 2 := by
  refine ⟨two_pos, fun ε hε => ?_⟩
  obtain ⟨W₀, hW₀⟩ := h2 ε hε
  filter_upwards [eventually_ge_atTop W₀] with W hW
  have e : ⌊(2 : ℝ) * W⌋₊ = 2 * W := by
    rw [show (2 : ℝ) * W = ((2 * W : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  rw [e]; exact hW₀ W hW

section Lipschitz

variable {N : ℕ → ℕ} (hL : ∀ a b : ℕ, |(N a : ℝ) - N b| ≤ |(a : ℝ) - b|)
include hL

lemma N_floor_sub (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(N ⌊x⌋₊ : ℝ) - N ⌊y⌋₊| ≤ |x - y| + 1 :=
  (hL _ _).trans (floor_sub_floor x y hx hy)

lemma N_le_add (W : ℕ) : (N W : ℝ) ≤ N 0 + W := by
  have h := (le_abs_self _).trans (hL W 0)
  rw [Nat.cast_zero, sub_zero, Nat.abs_cast] at h
  linarith

lemma good_four_thirds
    (h43 : ∀ η > (0 : ℝ), ∃ W₀ : ℕ, ∀ W ≥ W₀,
      |3 * ((N (4 * W) : ℕ) : ℝ) - 4 * (N (3 * W) : ℝ)| ≤ η * W) : Good N (4 / 3) := by
  refine ⟨by norm_num, fun ε hε => ?_⟩
  obtain ⟨W₀, hW₀⟩ := h43 ε hε
  filter_upwards [eventually_ge_atTop (3 * W₀),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (24 / ε)] with W hW hW'
  obtain ⟨q, r, hr, hWqr⟩ : ∃ q r : ℕ, r < 3 ∧ W = 3 * q + r :=
    ⟨W / 3, W % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod W 3).symm⟩
  have hq : W₀ ≤ q := by omega
  have hWr : (W : ℝ) = 3 * q + r := by exact_mod_cast hWqr
  have hr' : (r : ℝ) ≤ 2 := by exact_mod_cast (by omega : r ≤ 2)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h1 := hW₀ q hq
  have h2 : |(N ⌊(4 / 3 : ℝ) * W⌋₊ : ℝ) - N (4 * q)| ≤ 11 / 3 := by
    have := N_floor_sub hL ((4 / 3 : ℝ) * W) ((4 * q : ℕ) : ℝ) (by positivity) (by positivity)
    rw [Nat.floor_natCast] at this
    have e : (4 / 3 : ℝ) * W - ((4 * q : ℕ) : ℝ) = 4 / 3 * r := by rw [hWr]; push_cast; ring
    rw [e, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / 3 * r)] at this
    linarith
  have h3 : |(N W : ℝ) - N (3 * q)| ≤ 2 := by
    have := hL W (3 * q)
    have e : (W : ℝ) - ((3 * q : ℕ) : ℝ) = r := by rw [hWr]; push_cast; ring
    rw [e, abs_of_nonneg hr0] at this
    linarith
  have e4 : ε * q ≤ ε * W := by
    apply mul_le_mul_of_nonneg_left _ hε.le
    rw [hWr]; linarith
  have e5 : 24 ≤ ε * W := by
    rw [div_le_iff₀ hε] at hW'; linarith
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

lemma good_mul {c d : ℝ} (hc : Good N c) (hd : Good N d) : Good N (c * d) := by
  obtain ⟨hc0, hc⟩ := hc
  obtain ⟨hd0, hd⟩ := hd
  refine ⟨mul_pos hc0 hd0, fun ε hε => ?_⟩
  have hT : Tendsto (fun W : ℕ => ⌊d * (W : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hd0)
  filter_upwards [hT.eventually (hc (ε / (3 * d)) (by positivity)),
    hd (ε / (3 * c)) (by positivity),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (3 * (c + 1) / ε)] with W h1 h2 h3
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hV1 : (⌊d * (W : ℝ)⌋₊ : ℝ) ≤ d * W := Nat.floor_le (by positivity)
  have hV2 : d * (W : ℝ) < ⌊d * (W : ℝ)⌋₊ + 1 := Nat.lt_floor_add_one _
  have h4 : |(N ⌊c * d * W⌋₊ : ℝ) - N ⌊c * (⌊d * (W : ℝ)⌋₊ : ℝ)⌋₊|
      ≤ |c * d * W - c * (⌊d * (W : ℝ)⌋₊ : ℝ)| + 1 :=
    N_floor_sub hL _ _ (by positivity) (by positivity)
  have h5 : |c * d * W - c * (⌊d * (W : ℝ)⌋₊ : ℝ)| ≤ c := by
    rw [show c * d * W - c * (⌊d * (W : ℝ)⌋₊ : ℝ) = c * (d * W - ⌊d * (W : ℝ)⌋₊) by ring,
      abs_mul, abs_of_pos hc0, abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right hc0.le (by linarith)
  have h6 : ε / (3 * d) * (⌊d * (W : ℝ)⌋₊ : ℝ) ≤ ε * W / 3 := by
    calc ε / (3 * d) * (⌊d * (W : ℝ)⌋₊ : ℝ) ≤ ε / (3 * d) * (d * W) := by gcongr
      _ = ε * W / 3 := by field_simp
  have h7 : |c * (N ⌊d * (W : ℝ)⌋₊ : ℝ) - c * d * N W| ≤ ε * W / 3 := by
    rw [show c * (N ⌊d * (W : ℝ)⌋₊ : ℝ) - c * d * N W
        = c * ((N ⌊d * (W : ℝ)⌋₊ : ℝ) - d * N W) by ring, abs_mul, abs_of_pos hc0]
    calc c * |(N ⌊d * (W : ℝ)⌋₊ : ℝ) - d * N W| ≤ c * (ε / (3 * c) * W) := by gcongr
      _ = ε * W / 3 := by field_simp
  have h8 : c + 1 ≤ ε * W / 3 := by
    rw [div_le_iff₀ hε] at h3; linarith
  have t1 := abs_sub_le (N ⌊c * d * W⌋₊ : ℝ) (N ⌊c * (⌊d * (W : ℝ)⌋₊ : ℝ)⌋₊)
    (c * d * N W)
  have t2 := abs_sub_le (N ⌊c * (⌊d * (W : ℝ)⌋₊ : ℝ)⌋₊ : ℝ) (c * (N ⌊d * (W : ℝ)⌋₊ : ℝ))
    (c * d * N W)
  linarith

lemma good_inv {c : ℝ} (hc : Good N c) : Good N c⁻¹ := by
  obtain ⟨hc0, hc⟩ := hc
  have hci : 0 < c⁻¹ := inv_pos.mpr hc0
  refine ⟨hci, fun ε hε => ?_⟩
  have hT : Tendsto (fun W : ℕ => ⌊c⁻¹ * (W : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hci)
  filter_upwards [hT.eventually (hc (ε * c ^ 2 / 2) (by positivity)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (c + 1) / (c * ε))] with W h1 h3
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  set V := ⌊c⁻¹ * (W : ℝ)⌋₊ with hV
  have hV1 : (V : ℝ) ≤ c⁻¹ * W := Nat.floor_le (by positivity)
  have hV2 : c⁻¹ * (W : ℝ) < V + 1 := Nat.lt_floor_add_one _
  have h4 : |(N ⌊c * (V : ℝ)⌋₊ : ℝ) - N W| ≤ |c * (V : ℝ) - W| + 1 := by
    have := N_floor_sub hL (c * V) W (by positivity) hW0
    rwa [Nat.floor_natCast] at this
  have e1 : c * (V : ℝ) ≤ W := by
    calc c * (V : ℝ) ≤ c * (c⁻¹ * W) := by gcongr
      _ = W := by field_simp
  have e2 : (W : ℝ) < c * V + c := by
    calc (W : ℝ) = c * (c⁻¹ * W) := by field_simp
      _ < c * (V + 1) := by gcongr
      _ = c * V + c := by ring
  have h5 : |c * (V : ℝ) - W| ≤ c := by
    rw [abs_le]; constructor <;> linarith
  have key : |c * (N V : ℝ) - N W| ≤ ε * c ^ 2 / 2 * V + c + 1 := by
    have t := abs_sub_le (c * (N V : ℝ)) (N ⌊c * (V : ℝ)⌋₊) (N W)
    have t' := abs_sub_comm (c * (N V : ℝ)) (N ⌊c * (V : ℝ)⌋₊ : ℝ)
    linarith
  have e3 : ε * c ^ 2 / 2 * V ≤ ε * c / 2 * W := by
    calc ε * c ^ 2 / 2 * V = ε * c / 2 * (c * V) := by ring
      _ ≤ ε * c / 2 * W := by gcongr
  have e4 : 2 * (c + 1) ≤ W * (c * ε) := (div_le_iff₀ (by positivity)).mp h3
  have e : (N V : ℝ) - c⁻¹ * N W = c⁻¹ * (c * N V - N W) := by field_simp
  rw [e, abs_mul, abs_of_pos hci, inv_mul_le_iff₀ hc0]
  nlinarith

lemma good_pow {c : ℝ} (hc : Good N c) (n : ℕ) : Good N (c ^ n) := by
  induction n with
  | zero => simpa using good_one N
  | succ n ih => rw [pow_succ]; exact good_mul hL ih hc

lemma good_zpow {c : ℝ} (hc : Good N c) (n : ℤ) : Good N (c ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact good_pow hL hc n
  | negSucc n => rw [zpow_negSucc]; exact good_inv hL (good_pow hL hc (n + 1))

lemma uniform_ratio (hgood : ∀ m n : ℤ, Good N ((2 : ℝ) ^ m * (4 / 3 : ℝ) ^ n))
    {τ : ℝ} (hτ : 0 < τ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ W : ℕ in atTop, ∀ u ∈ Set.Icc τ 1, |(N ⌊u * W⌋₊ : ℝ) - u * N W| ≤ ε * W := by
  obtain ⟨t, ht⟩ := finite_net τ 1 hτ (ε / 4) (by positivity)
  have hall : ∀ᶠ W : ℕ in atTop, ∀ i ∈ t,
      |(N ⌊(2 : ℝ) ^ i.1 * (4 / 3 : ℝ) ^ i.2 * W⌋₊ : ℝ)
        - (2 : ℝ) ^ i.1 * (4 / 3 : ℝ) ^ i.2 * N W| ≤ ε / 4 * W :=
    (eventually_all_finset t).2 fun i _ => (hgood i.1 i.2).2 (ε / 4) (by positivity)
  filter_upwards [hall,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((4 + ε * N 0) / ε)] with W hW hW'
  intro u hu
  obtain ⟨i, hi, hui⟩ := ht u hu
  have h1 := hW i hi
  set c := (2 : ℝ) ^ i.1 * (4 / 3 : ℝ) ^ i.2 with hc
  have hc0 : 0 < c := by positivity
  have hu0 : 0 ≤ u := hτ.le.trans hu.1
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have h2 := N_floor_sub hL (u * W) (c * W) (by positivity) (by positivity)
  have h3 : |u * (W : ℝ) - c * W| ≤ ε / 4 * W := by
    rw [← sub_mul, abs_mul, Nat.abs_cast, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hui.le hW0
  have h4 : |c * (N W : ℝ) - u * N W| ≤ ε / 4 * (N 0 + W) := by
    rw [← sub_mul, abs_mul, Nat.abs_cast]
    exact mul_le_mul hui.le (N_le_add hL W) (Nat.cast_nonneg _) (by positivity)
  have h5 : 4 + ε * N 0 ≤ ε * W := by
    rw [div_le_iff₀ hε] at hW'; linarith
  have h6 := abs_sub_le (N ⌊u * W⌋₊ : ℝ) (N ⌊c * W⌋₊) (u * N W)
  have h7 := abs_sub_le (N ⌊c * W⌋₊ : ℝ) (c * N W) (u * N W)
  linarith

end Lipschitz

/-- Approximate doubling and 4/3-scaling laws force a counting function to be asymptotically
linear at every scale. -/
theorem linear_of_scaling (N : ℕ → ℕ) (hmono : Monotone N)
    (hlip : ∀ a b : ℕ, a ≤ b → N b ≤ N a + (b - a))
    (h2 : ∀ η > (0:ℝ), ∃ W₀ : ℕ, ∀ W ≥ W₀, |((N (2 * W) : ℕ) : ℝ) - 2 * (N W : ℝ)| ≤ η * W)
    (h43 : ∀ η > (0:ℝ), ∃ W₀ : ℕ, ∀ W ≥ W₀,
      |3 * ((N (4 * W) : ℕ) : ℝ) - 4 * (N (3 * W) : ℝ)| ≤ η * W) :
    ∀ η > (0:ℝ), ∃ W₀ : ℕ, ∀ W ≥ W₀, ∀ V ≤ W,
      |(N V : ℝ) * W - (V : ℝ) * N W| ≤ η * (W : ℝ) ^ 2 := by
  have hL := lip_real hmono hlip
  have hgood : ∀ m n : ℤ, Good N ((2 : ℝ) ^ m * (4 / 3 : ℝ) ^ n) := fun m n =>
    good_mul hL (good_zpow hL (good_two h2) m) (good_zpow hL (good_four_thirds hL h43) n)
  intro η hη
  obtain ⟨W₀, hW₀⟩ := eventually_atTop.mp
    (((uniform_ratio hL hgood (by positivity : (0 : ℝ) < η / 4) η hη).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * N 0 / η))).and
      (eventually_gt_atTop 0))
  refine ⟨W₀, fun W hW V hV => ?_⟩
  obtain ⟨⟨hU, hW'⟩, hWpos⟩ := hW₀ W hW
  have hWpos' : (0 : ℝ) < W := by exact_mod_cast hWpos
  have hVW : (V : ℝ) ≤ W := by exact_mod_cast hV
  have hV0 : (0 : ℝ) ≤ V := Nat.cast_nonneg V
  have hNV := N_le_add hL V
  have hNW := N_le_add hL W
  have hN0 : (0 : ℝ) ≤ N 0 := Nat.cast_nonneg _
  have hNV0 : (0 : ℝ) ≤ N V := Nat.cast_nonneg _
  have hNW0 : (0 : ℝ) ≤ N W := Nat.cast_nonneg _
  by_cases hVτ : η / 4 * W ≤ V
  · have hu : (V : ℝ) / W ∈ Set.Icc (η / 4) 1 :=
      ⟨(le_div_iff₀ hWpos').mpr hVτ, div_le_one_of_le₀ hVW hWpos'.le⟩
    have h := hU _ hu
    rw [div_mul_cancel₀ _ hWpos'.ne', Nat.floor_natCast] at h
    have e : (N V : ℝ) * W - V * N W = W * (N V - V / W * N W) := by
      field_simp
    rw [e, abs_mul, Nat.abs_cast, sq]
    calc (W : ℝ) * |(N V : ℝ) - V / W * N W| ≤ W * (η * W) := by gcongr
      _ = η * (W * W) := by ring
  · push Not at hVτ
    have e1 : (N V : ℝ) * W ≤ (N 0 + V) * W := mul_le_mul_of_nonneg_right hNV hWpos'.le
    have e2 : (V : ℝ) * W ≤ η / 4 * W * W := mul_le_mul_of_nonneg_right hVτ.le hWpos'.le
    have e3 : 4 * (N 0 : ℝ) ≤ η * W := by
      rw [div_le_iff₀ hη] at hW'; linarith
    have e3' : 4 * (N 0 : ℝ) * W ≤ η * W * W := mul_le_mul_of_nonneg_right e3 hWpos'.le
    have e4 : (V : ℝ) * N W ≤ V * (N 0 + W) := mul_le_mul_of_nonneg_left hNW hV0
    have e5 : (V : ℝ) * N 0 ≤ W * N 0 := mul_le_mul_of_nonneg_right hVW hN0
    have hA : 0 ≤ (N V : ℝ) * W := by positivity
    have hB : 0 ≤ (V : ℝ) * N W := by positivity
    have hC : 0 ≤ (N 0 : ℝ) * W := by positivity
    rw [abs_le, sq]
    constructor <;> linarith

#print axioms dense_two_pow_three_quarter_pow
#print axioms linear_of_scaling

end CollatzConjecture.AdjSqrtLinearity
