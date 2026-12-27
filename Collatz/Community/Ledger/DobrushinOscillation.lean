import Mathlib.Tactic

/-!
# Dobrushin oscillation contraction (abstract kernel form)

For a nonnegative kernel `R` whose rows on a nonempty finset `T` are
stochastic supported on `T`, oscillation on `T` does not increase, and
contracts by the Dobrushin coefficient
`deltaK R T = 1 - min_{i,j in T} sum_{k in T} min (R i k) (R j k)`.
If the `q`-step iterate is given by a kernel `K` with
`deltaK K T < 1`, then in exact block form
`osc (R^k f) <= deltaK K T ^ (k / q) * osc f`, and `R^k f` converges
on `T` to a constant `c0` with the same entrywise bound; `c0` is a
fixed point.  The block form avoids the division by `deltaK` in the
`rho^k` formulation, which is meaningless at `deltaK = 0`.
No census values or persistence are proved.
-/

namespace DobrushinOscillation

open Filter Topology

variable {ι : Type*} [DecidableEq ι] {T : Finset ι}

/-- Oscillation of `v` on `T`: max minus min. -/
noncomputable def osc (T : Finset ι) (hT : T.Nonempty) (v : ι → ℝ) : ℝ :=
  (T.image v).max' (hT.image v) - (T.image v).min' (hT.image v)

/-- Kernel action, summing over `T`. -/
def applyK (R : ι → ι → ℝ) (T : Finset ι) (v : ι → ℝ) (i : ι) : ℝ :=
  ∑ k ∈ T, R i k * v k

/-- Dobrushin coefficient of `R` on `T`. -/
noncomputable def deltaK (R : ι → ι → ℝ) (T : Finset ι) (hT : T.Nonempty) : ℝ :=
  1 - ((T ×ˢ T).image
    (fun p => ∑ k ∈ T, min (R p.1 k) (R p.2 k))).min'
    ((hT.product hT).image _)

/-- Iterated kernel action. -/
def powApply (R : ι → ι → ℝ) (T : Finset ι) : ℕ → (ι → ℝ) → ι → ℝ
  | 0, v => v
  | k + 1, v => applyK R T (powApply R T k v)

theorem le_maxOsc (hT : T.Nonempty) (v : ι → ℝ) {i : ι} (hi : i ∈ T) :
    v i ≤ (T.image v).max' (hT.image v) :=
  Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)

theorem minOsc_le (hT : T.Nonempty) (v : ι → ℝ) {i : ι} (hi : i ∈ T) :
    (T.image v).min' (hT.image v) ≤ v i :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)

theorem osc_nonneg (hT : T.Nonempty) (v : ι → ℝ) : 0 ≤ osc T hT v := by
  obtain ⟨i, hi⟩ := hT
  have hT : T.Nonempty := ⟨i, hi⟩
  unfold osc
  linarith [le_maxOsc hT v hi, minOsc_le hT v hi]

theorem sub_le_osc (hT : T.Nonempty) (v : ι → ℝ) {i j : ι}
    (hi : i ∈ T) (hj : j ∈ T) : v i - v j ≤ osc T hT v := by
  unfold osc
  linarith [le_maxOsc hT v hi, minOsc_le hT v hj]

theorem abs_sub_le_osc (hT : T.Nonempty) (v : ι → ℝ) {i j : ι}
    (hi : i ∈ T) (hj : j ∈ T) : |v i - v j| ≤ osc T hT v := by
  rw [abs_le]
  constructor
  · have h := sub_le_osc hT v hj hi
    linarith
  · exact sub_le_osc hT v hi hj

/-- Rows stochastic on `T`: nonnegative entries, row sums `1` on `T`. -/
def StochasticOn (R : ι → ι → ℝ) (T : Finset ι) : Prop :=
  (∀ i j, 0 ≤ R i j) ∧ ∀ i ∈ T, ∑ k ∈ T, R i k = 1

theorem applyK_le_max (hT : T.Nonempty) {R : ι → ι → ℝ} (hR : StochasticOn R T)
    (v : ι → ℝ) {i : ι} (hi : i ∈ T) :
    applyK R T v i ≤ (T.image v).max' (hT.image v) := by
  unfold applyK
  calc ∑ k ∈ T, R i k * v k
      ≤ ∑ k ∈ T, R i k * (T.image v).max' (hT.image v) :=
        Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (le_maxOsc hT v hk) (hR.1 i k)
    _ = (T.image v).max' (hT.image v) := by
        rw [← Finset.sum_mul, hR.2 i hi, one_mul]

theorem min_le_applyK (hT : T.Nonempty) {R : ι → ι → ℝ} (hR : StochasticOn R T)
    (v : ι → ℝ) {i : ι} (hi : i ∈ T) :
    (T.image v).min' (hT.image v) ≤ applyK R T v i := by
  unfold applyK
  calc (T.image v).min' (hT.image v)
      = ∑ k ∈ T, R i k * (T.image v).min' (hT.image v) := by
        rw [← Finset.sum_mul, hR.2 i hi, one_mul]
    _ ≤ ∑ k ∈ T, R i k * v k :=
        Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (minOsc_le hT v hk) (hR.1 i k)

theorem deltaK_nonneg (hT : T.Nonempty) {R : ι → ι → ℝ}
    (hR : StochasticOn R T) : 0 ≤ deltaK R T hT := by
  obtain ⟨i, hi⟩ := hT
  unfold deltaK
  have hmem : (∑ k ∈ T, min (R i k) (R i k)) ∈
      (T ×ˢ T).image (fun p => ∑ k ∈ T, min (R p.1 k) (R p.2 k)) :=
    Finset.mem_image.mpr ⟨(i, i), Finset.mem_product.mpr ⟨hi, hi⟩, rfl⟩
  have hle := Finset.min'_le _ _ hmem
  have hsum : (∑ k ∈ T, min (R i k) (R i k)) = 1 := by
    simp only [min_self]
    exact hR.2 i hi
  linarith

theorem deltaK_le_one (hT : T.Nonempty) {R : ι → ι → ℝ}
    (hR : StochasticOn R T) : deltaK R T hT ≤ 1 := by
  unfold deltaK
  have hmem := Finset.min'_mem
    ((T ×ˢ T).image (fun p => ∑ k ∈ T, min (R p.1 k) (R p.2 k)))
    ((hT.product hT).image _)
  obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hmem
  have hnn : 0 ≤ ∑ k ∈ T, min (R p.1 k) (R p.2 k) :=
    Finset.sum_nonneg fun k _ => le_min (hR.1 p.1 k) (hR.1 p.2 k)
  have hmin_eq : ((T ×ˢ T).image
        (fun p => ∑ k ∈ T, min (R p.1 k) (R p.2 k))).min'
        ((hT.product hT).image _) = ∑ k ∈ T, min (R p.1 k) (R p.2 k) := hp.symm
  linarith

/-- Pairwise Dobrushin bound: one step contracts oscillation by `deltaK`. -/
theorem applyK_sub_le_deltaK_mul_osc (hT : T.Nonempty) {R : ι → ι → ℝ}
    (hR : StochasticOn R T) (v : ι → ℝ) {i j : ι} (hi : i ∈ T) (hj : j ∈ T) :
    applyK R T v i - applyK R T v j ≤ deltaK R T hT * osc T hT v := by
  set m := (T.image v).min' (hT.image v) with hm
  set M := (T.image v).max' (hT.image v) with hM
  have hosc : osc T hT v = M - m := rfl
  have hmin_le : ((T ×ˢ T).image
        (fun p => ∑ k ∈ T, min (R p.1 k) (R p.2 k))).min'
        ((hT.product hT).image _)
      ≤ ∑ k ∈ T, min (R i k) (R j k) :=
    Finset.min'_le _ _ (Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩)
  have hsum_le : (∑ k ∈ T, (R i k - min (R i k) (R j k))) ≤ deltaK R T hT := by
    rw [Finset.sum_sub_distrib, hR.2 i hi]
    unfold deltaK
    linarith
  have hexp : applyK R T v i - applyK R T v j
      = ∑ k ∈ T, (R i k - R j k) * (v k - m) := by
    have hterm : ∀ k ∈ T, (R i k - R j k) * (v k - m)
        = (R i k * v k - R j k * v k) - m * (R i k - R j k) :=
      fun k _ => by ring
    symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hdiffsum : (∑ k ∈ T, (R i k - R j k)) = 0 := by
      rw [Finset.sum_sub_distrib, hR.2 i hi, hR.2 j hj]
      norm_num
    rw [hdiffsum]
    simp [applyK, Finset.sum_sub_distrib]
  rw [hexp]
  calc ∑ k ∈ T, (R i k - R j k) * (v k - m)
      ≤ ∑ k ∈ T, (R i k - min (R i k) (R j k)) * osc T hT v := by
        apply Finset.sum_le_sum
        intro k hk
        by_cases h : R j k ≤ R i k
        · rw [min_eq_right h, hosc]
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          have := le_maxOsc hT v hk
          linarith
        · rw [min_eq_left (le_of_not_ge h)]
          have h1 : R i k - R j k ≤ 0 := by linarith [not_le.mp h]
          have h2 : 0 ≤ v k - m := by
            have := minOsc_le hT v hk
            linarith
          have := mul_nonpos_of_nonpos_of_nonneg h1 h2
          simpa using this
    _ = (∑ k ∈ T, (R i k - min (R i k) (R j k))) * osc T hT v :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ deltaK R T hT * osc T hT v :=
        mul_le_mul_of_nonneg_right hsum_le (osc_nonneg hT v)

theorem osc_applyK_le_deltaK_mul (hT : T.Nonempty) {R : ι → ι → ℝ}
    (hR : StochasticOn R T) (v : ι → ℝ) :
    osc T hT (applyK R T v) ≤ deltaK R T hT * osc T hT v := by
  obtain ⟨i, hi, himax⟩ := Finset.mem_image.mp
    (Finset.max'_mem (T.image (applyK R T v)) (hT.image _))
  obtain ⟨j, hj, hjmin⟩ := Finset.mem_image.mp
    (Finset.min'_mem (T.image (applyK R T v)) (hT.image _))
  have h : osc T hT (applyK R T v)
      = applyK R T v i - applyK R T v j := by
    unfold osc
    rw [← himax, ← hjmin]
  rw [h]
  exact applyK_sub_le_deltaK_mul_osc hT hR v hi hj

theorem osc_applyK_le (hT : T.Nonempty) {R : ι → ι → ℝ}
    (hR : StochasticOn R T) (v : ι → ℝ) :
    osc T hT (applyK R T v) ≤ osc T hT v := by
  calc osc T hT (applyK R T v) ≤ deltaK R T hT * osc T hT v :=
        osc_applyK_le_deltaK_mul hT hR v
    _ ≤ 1 * osc T hT v :=
        mul_le_mul_of_nonneg_right (deltaK_le_one hT hR) (osc_nonneg hT v)
    _ = osc T hT v := one_mul _

theorem powApply_add (R : ι → ι → ℝ) (a b : ℕ) (v : ι → ℝ) :
    powApply R T (a + b) v = powApply R T a (powApply R T b v) := by
  induction a with
  | zero => simp [powApply]
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 by ring]
      show applyK R T (powApply R T (a + b) v)
          = applyK R T (powApply R T a (powApply R T b v))
      rw [ih]

theorem osc_powApply_le_of_le (hT : T.Nonempty) {R : ι → ι → ℝ}
    (hR : StochasticOn R T) (v : ι → ℝ) {m k : ℕ} (hmk : m ≤ k) :
    osc T hT (powApply R T k v) ≤ osc T hT (powApply R T m v) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmk
  induction t with
  | zero => simp
  | succ t ih =>
      have hstep : powApply R T (m + (t + 1)) v
          = applyK R T (powApply R T (m + t) v) := by
        rw [show m + (t + 1) = (m + t) + 1 by ring]
        rfl
      rw [hstep]
      exact le_trans (osc_applyK_le hT hR _) (ih (by omega))

/-- Exact block form: `q`-step kernel `K` contracts by `deltaK K T`
per block of `q` steps. -/
theorem osc_powApply_block_le (hT : T.Nonempty) {R K : ι → ι → ℝ}
    (hR : StochasticOn R T) (hK : StochasticOn K T) {q : ℕ}
    (hident : ∀ v, powApply R T q v = applyK K T v) (f : ι → ℝ)
    (n r : ℕ) :
    osc T hT (powApply R T (q * n + r) f)
      ≤ deltaK K T hT ^ n * osc T hT f := by
  induction n with
  | zero =>
      simp only [mul_zero, zero_add, pow_zero, one_mul]
      have h := osc_powApply_le_of_le hT hR f (m := 0) (k := r) (Nat.zero_le r)
      simpa [powApply] using h
  | succ n ih =>
      have hsplit : q * (n + 1) + r = q + (q * n + r) := by ring
      have hpow : powApply R T (q * (n + 1) + r) f
          = applyK K T (powApply R T (q * n + r) f) := by
        rw [hsplit, powApply_add, hident]
      rw [hpow]
      calc osc T hT (applyK K T (powApply R T (q * n + r) f))
          ≤ deltaK K T hT * osc T hT (powApply R T (q * n + r) f) :=
            osc_applyK_le_deltaK_mul hT hK _
        _ ≤ deltaK K T hT * (deltaK K T hT ^ n * osc T hT f) :=
            mul_le_mul_of_nonneg_left ih (deltaK_nonneg hT hK)
        _ = deltaK K T hT ^ (n + 1) * osc T hT f := by ring

theorem osc_powApply_le_deltaK_pow_div (hT : T.Nonempty) {R K : ι → ι → ℝ}
    (hR : StochasticOn R T) (hK : StochasticOn K T) {q : ℕ}
    (hident : ∀ v, powApply R T q v = applyK K T v) (f : ι → ℝ) (k : ℕ) :
    osc T hT (powApply R T k f) ≤ deltaK K T hT ^ (k / q) * osc T hT f := by
  conv_lhs => rw [← Nat.div_add_mod k q]
  exact osc_powApply_block_le hT hR hK hident f (k / q) (k % q)

/-- Iterates stay in the initial oscillation interval on `T`. -/
theorem powApply_mem_interval (hT : T.Nonempty) {R : ι → ι → ℝ}
    (hR : StochasticOn R T) (v : ι → ℝ) (t : ℕ) {i : ι} (hi : i ∈ T) :
    (T.image v).min' (hT.image v) ≤ powApply R T t v i
      ∧ powApply R T t v i ≤ (T.image v).max' (hT.image v) := by
  induction t generalizing i with
  | zero => exact ⟨minOsc_le hT v hi, le_maxOsc hT v hi⟩
  | succ t ih =>
      constructor
      · calc (T.image v).min' (hT.image v)
            ≤ (T.image (powApply R T t v)).min' (hT.image _) := by
              obtain ⟨j, hj, hjmin⟩ := Finset.mem_image.mp
                (Finset.min'_mem (T.image (powApply R T t v)) (hT.image _))
              rw [← hjmin]
              exact (ih hj).1
          _ ≤ applyK R T (powApply R T t v) i := min_le_applyK hT hR _ hi
      · calc applyK R T (powApply R T t v) i
            ≤ (T.image (powApply R T t v)).max' (hT.image _) :=
              applyK_le_max hT hR _ hi
          _ ≤ (T.image v).max' (hT.image v) := by
              obtain ⟨j, hj, hjmax⟩ := Finset.mem_image.mp
                (Finset.max'_mem (T.image (powApply R T t v)) (hT.image _))
              rw [← hjmax]
              exact (ih hj).2

/-- Limit constant with exact block-form entrywise bound, and the
fixed-point identity (rows off `T` assumed zero). -/
theorem exists_c0 (hT : T.Nonempty) {R K : ι → ι → ℝ}
    (hR : StochasticOn R T) (hK : StochasticOn K T)
    (hRoff : ∀ i ∉ T, ∀ k, R i k = 0) {q : ℕ} (hq : 0 < q)
    (hident : ∀ v, powApply R T q v = applyK K T v)
    (hδ : deltaK K T hT < 1) (f : ι → ℝ) :
    ∃ c0 : ℝ,
      (∀ k i, i ∈ T →
        |powApply R T k f i - c0| ≤ deltaK K T hT ^ (k / q) * osc T hT f)
      ∧ ∀ i, applyK R T (fun _ => c0) i = if i ∈ T then c0 else 0 := by
  obtain ⟨i0, hi0⟩ := hT
  have hT : T.Nonempty := ⟨i0, hi0⟩
  set δ := deltaK K T hT with hδdef
  have hδ0 : 0 ≤ δ := deltaK_nonneg hT hK
  have hosc : ∀ k, osc T hT (powApply R T k f) ≤ δ ^ (k / q) * osc T hT f :=
    fun k => osc_powApply_le_deltaK_pow_div hT hR hK hident f k
  have hdiff : ∀ m k i j, m ≤ k → i ∈ T → j ∈ T →
      |powApply R T k f i - powApply R T m f j| ≤ osc T hT (powApply R T m f) := by
    intro m k i j hmk hi hj
    have h1 := powApply_mem_interval hT hR (powApply R T m f) (k - m) hi
    have h2 : powApply R T k f = powApply R T (k - m) (powApply R T m f) := by
      rw [← powApply_add, Nat.sub_add_cancel hmk]
    rw [h2]
    have hoscdef : osc T hT (powApply R T m f)
        = (Finset.image (powApply R T m f) T).max' (by
            obtain ⟨x, hx⟩ := hT
            exact ⟨powApply R T m f x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩)
          - (Finset.image (powApply R T m f) T).min' (by
            obtain ⟨x, hx⟩ := hT
            exact ⟨powApply R T m f x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩) := rfl
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, minOsc_le hT (powApply R T m f) hj,
      le_maxOsc hT (powApply R T m f) hj, hoscdef]
  have hcauchy : CauchySeq (fun k => powApply R T k f i0) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Tendsto (fun M => δ ^ M * osc T hT f) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ).mul_const
        (osc T hT f)
      simpa [powApply] using h
    obtain ⟨M, hM⟩ := Filter.Eventually.exists
      (htend.eventually_lt_const hε)
    refine ⟨q * M, fun k hk m hm => ?_⟩
    rw [dist_eq_norm, Real.norm_eq_abs]
    have hle : q * M ≤ k := hk
    have hle' : q * M ≤ m := hm
    have hbound : |powApply R T k f i0 - powApply R T m f i0|
        ≤ osc T hT (powApply R T (q * M) f) := by
      rcases le_total k m with hkm | hkm
      · have h := hdiff k m i0 i0 hkm hi0 hi0
        have hoscmono := osc_powApply_le_of_le hT hR f hle
        rw [abs_sub_comm] at h
        exact le_trans h hoscmono
      · exact le_trans (hdiff m k i0 i0 hkm hi0 hi0)
          (osc_powApply_le_of_le hT hR f hle')
    refine lt_of_le_of_lt hbound ?_
    refine lt_of_le_of_lt (hosc (q * M)) ?_
    rwa [Nat.mul_div_cancel_left M hq]
  refine ⟨limUnder atTop (fun k => powApply R T k f i0), fun k i hi => ?_, fun i => ?_⟩
  · have hlim : Tendsto (fun m => powApply R T m f i0) atTop
        (𝓝 (limUnder atTop (fun k => powApply R T k f i0))) :=
      hcauchy.tendsto_limUnder
    have hle : |powApply R T k f i
        - limUnder atTop (fun k => powApply R T k f i0)|
        ≤ osc T hT (powApply R T k f) := by
      exact le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hlim |>.abs)
        tendsto_const_nhds (by
          filter_upwards [eventually_ge_atTop k] with m hm
          have h := hdiff k m i0 i hm hi0 hi
          rwa [abs_sub_comm] at h)
    exact le_trans hle (hosc k)
  · by_cases hi : i ∈ T
    · rw [if_pos hi]
      unfold applyK
      rw [← Finset.sum_mul, hR.2 i hi, one_mul]
    · rw [if_neg hi]
      unfold applyK
      exact Finset.sum_eq_zero fun k _ => by rw [hRoff i hi k, zero_mul]

/-- Guard: dropping the stochastic-row hypothesis, oscillation can
strictly increase (row sum `2` at `0`). -/
theorem support_guard_counterexample :
    ∃ (R : Fin 2 → Fin 2 → ℝ) (v : Fin 2 → ℝ),
      (∀ i j, 0 ≤ R i j)
      ∧ osc Finset.univ (by simp) v = 1
      ∧ osc Finset.univ (by simp) (applyK R Finset.univ v) = 2 := by
  refine ⟨fun i j => if i = 0 ∧ j = 0 then 2 else if i = j then 1 else 0,
    fun i => if i = 0 then 1 else 0, fun i j => by
      dsimp only
      split_ifs <;> norm_num, ?_, ?_⟩
  · have himg : Finset.univ.image (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)
        = {0, 1} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp⟩
    unfold osc
    simp [himg]
  · have happ : applyK (fun i j : Fin 2 =>
        if i = 0 ∧ j = 0 then (2 : ℝ) else if i = j then 1 else 0)
        Finset.univ (fun i => if i = 0 then (1 : ℝ) else 0)
        = fun i => if i = 0 then (2 : ℝ) else 0 := by
      funext i
      unfold applyK
      rw [Fin.sum_univ_two]
      fin_cases i <;> norm_num
    have himg : Finset.univ.image (fun i : Fin 2 => if i = 0 then (2 : ℝ) else 0)
        = {0, 2} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp⟩
    unfold osc
    simp [happ, himg]

end DobrushinOscillation
