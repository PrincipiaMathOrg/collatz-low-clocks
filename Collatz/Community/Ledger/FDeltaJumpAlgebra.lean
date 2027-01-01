import Mathlib

/-!
# F(δ) jump algebra, conditional on ballot-asymptotic inputs

Formalizes the precise conditional core of the part
"Formalize F(delta) jump algebra conditional on ballot asymptotic":

* `α = log₃ 2` is irrational, `0 < α < 1`; with `u = 1 - α`, `q = u / α > 0`.
* `δₙ = ⌈αn⌉ - αn` lies in `(0, 1)` for `n ≥ 1` and is dense there:
  every subinterval of `[0, 1]` is hit by `δₙ` for arbitrarily large `n`.
* For `F δ = ∑' t, q^(δ+t) * V (δ+u+t) + (if α < δ then q^(δ-1) * V (δ-α) else 0)`,
  assuming as explicit hypotheses that the series part is continuous at `α`
  and `V` has a positive right limit `v0` at `0`, the right and left limits
  of `F` at `α` differ by exactly `q^(α-1) * v0 > 0`.

The ballot-asymptotic inputs (existence/positivity of `V`, its functional
equation, summability and continuity of the series part, and the value of
`V(0+)`) are NOT proved here; they are explicit hypotheses.  This is a
conditional interface, not proof progress on the open steps.
-/

namespace CollatzConjecture.FDeltaJump

open Filter Topology Set

/-- `α = log₃ 2`. -/
noncomputable def alpha : ℝ := Real.logb 3 2

/-- `u = 1 - α`. -/
noncomputable def u : ℝ := 1 - alpha

/-- `q = u / α`. -/
noncomputable def q : ℝ := u / alpha

theorem alpha_pos : 0 < alpha :=
  Real.logb_pos (by norm_num) (by norm_num)

theorem alpha_lt_one : alpha < 1 := by
  have h : Real.logb 3 2 < Real.logb 3 3 :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 3)] at h

theorem u_pos : 0 < u := by
  unfold u
  linarith [alpha_lt_one]

theorem q_pos : 0 < q :=
  div_pos u_pos alpha_pos

theorem alpha_add_u : alpha + u = 1 := by
  unfold u
  ring

/-- `α = log₃ 2` is irrational: otherwise `3 ^ num = 2 ^ den`. -/
theorem alpha_irrational : Irrational alpha := by
  rintro ⟨r, hr⟩
  have hrpos : (0 : ℚ) < r := by
    have h : (0 : ℝ) < (r : ℝ) := by rw [hr]; exact alpha_pos
    exact_mod_cast h
  have hnumpos : 0 < r.num := Rat.num_pos.mpr hrpos
  have hden : 0 < r.den := r.den_pos
  -- `den • α = num` as reals.
  have hlinear : (r.den : ℝ) * alpha = (r.num.toNat : ℝ) := by
    rw [← hr, Rat.cast_def]
    field_simp
    norm_cast
    exact (Int.toNat_of_nonneg hnumpos.le).symm
  -- Raise `3 ^ α = 2` to the power `den`.
  have hpow : (3 : ℝ) ^ alpha = 2 := by
    unfold alpha
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  have key : (3 : ℝ) ^ r.num.toNat = (2 : ℝ) ^ r.den := by
    have h1 : ((3 : ℝ) ^ alpha) ^ r.den = (2 : ℝ) ^ r.den := by rw [hpow]
    rw [← Real.rpow_natCast ((3 : ℝ) ^ alpha) r.den,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at h1
    rw [mul_comm alpha (r.den : ℝ), hlinear] at h1
    rwa [Real.rpow_natCast] at h1
  have keyNat : 3 ^ r.num.toNat = 2 ^ r.den := by exact_mod_cast key
  have hdvd : 3 ∣ 2 ^ r.den := by
    rw [← keyNat]
    exact dvd_pow_self 3 (by omega)
  have h3 : Nat.Prime 3 := by norm_num
  have := (h3.dvd_of_dvd_pow hdvd)
  norm_num at this

/-- The rotation offsets `δₙ = ⌈αn⌉ - αn`. -/
noncomputable def delta (n : ℕ) : ℝ := ⌈alpha * n⌉ - alpha * n

theorem delta_eq_fract (n : ℕ) : delta n = Int.fract ((n : ℝ) * (-alpha)) := by
  have h : (n : ℝ) * (-alpha) = -(alpha * n) := by ring
  rw [h]
  unfold delta Int.fract
  rw [Int.floor_neg]
  push_cast
  ring

theorem delta_mem_Ioo {n : ℕ} (hn : 0 < n) : delta n ∈ Ioo (0 : ℝ) 1 := by
  rw [delta_eq_fract]
  constructor
  · -- `fract x ≠ 0` since `α` is irrational and `n ≥ 1`.
    rcases eq_or_lt_of_le (Int.fract_nonneg ((n : ℝ) * (-alpha))) with h | h
    · exfalso
      have hmem : (n : ℝ) * (-alpha) ∈ Set.range ((↑) : ℤ → ℝ) := by
        rw [← Int.fract_eq_zero_iff]
        exact h.symm
      obtain ⟨k, hk⟩ := hmem
      apply alpha_irrational
      refine ⟨(-k : ℚ) / n, ?_⟩
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      push_cast
      rw [div_eq_iff hn']
      linarith [hk]
    · exact h
  · exact Int.fract_lt_one _

/-- Generic irrational-rotation interval hitting, via density on `AddCircle 1`. -/
theorem exists_fract_mem_Ioo {β : ℝ} (hβ : Irrational β) (start : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ n : ℕ, start < n ∧ Int.fract ((n : ℝ) * β) ∈ Ioo a b := by
  have hdense : DenseRange (fun n : ℕ => n • (β : AddCircle (1 : ℝ))) := by
    rw [← denseRange_zsmul_iff_nsmul, AddCircle.denseRange_zsmul_coe_iff]
    simpa using hβ
  let midpoint : ℝ := (a + b) / 2
  let arc : Set (AddCircle (1 : ℝ)) :=
    ((fun x : ℝ => (x : AddCircle (1 : ℝ))) '' Ioo a b)
  have hmidpoint : midpoint ∈ Ioo a b := by
    dsimp [midpoint]
    constructor <;> linarith
  have harcOpen : IsOpen arc := by
    apply (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0).isOpen_image_of_subset_source
    · exact isOpen_Ioo
    · intro x hx
      simpa only [AddCircle.openPartialHomeomorphCoe_source, zero_add, mem_Ioo] using
        ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
  have harcMidpoint : (midpoint : AddCircle (1 : ℝ)) ∈ arc :=
    ⟨midpoint, hmidpoint, rfl⟩
  have hcluster :
      MapClusterPt (midpoint : AddCircle (1 : ℝ)) atTop
        (fun n : ℕ => n • (β : AddCircle (1 : ℝ))) :=
    ((mapClusterPt_atTop_nsmul_tfae
      (midpoint : AddCircle (1 : ℝ)) (β : AddCircle (1 : ℝ))).out 3 1).mp
      (hdense (midpoint : AddCircle (1 : ℝ)))
  obtain ⟨n, hnarc, hnstart⟩ :=
    ((hcluster.frequently (harcOpen.mem_nhds harcMidpoint)).and_eventually
      (eventually_gt_atTop start)).exists
  rcases hnarc with ⟨y, hy, hyorbit⟩
  have horbit :
      ((Int.fract ((n : ℝ) * β) : ℝ) : AddCircle (1 : ℝ)) =
        n • (β : AddCircle (1 : ℝ)) := by
    calc
      ((Int.fract ((n : ℝ) * β) : ℝ) : AddCircle (1 : ℝ)) =
          (((n : ℝ) * β : ℝ) : AddCircle (1 : ℝ)) :=
        AddCircle.coe_fract (𝕜 := ℝ) ((n : ℝ) * β)
      _ = ((n • β : ℝ) : AddCircle (1 : ℝ)) := by rw [nsmul_eq_mul]
      _ = n • (β : AddCircle (1 : ℝ)) := AddCircle.coe_nsmul (1 : ℝ)
  have hyIco : y ∈ Ico (0 : ℝ) 1 :=
    ⟨ha.trans hy.1.le, hy.2.trans_le hb⟩
  have hfractIco : Int.fract ((n : ℝ) * β) ∈ Ico (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hyfract : y = Int.fract ((n : ℝ) * β) :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
      (by simpa only [zero_add] using hyIco)
      (by simpa only [zero_add] using hfractIco)).mp
      (hyorbit.trans horbit.symm)
  exact ⟨n, hnstart, hyfract ▸ hy⟩

/-- `δₙ` is dense in `(0, 1)`: every subinterval is hit arbitrarily far out. -/
theorem delta_dense (start : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ n : ℕ, start < n ∧ delta n ∈ Ioo a b := by
  obtain ⟨n, hn, hmem⟩ :=
    exists_fract_mem_Ioo (β := -alpha) alpha_irrational.neg start ha hab hb
  exact ⟨n, hn, delta_eq_fract n ▸ hmem⟩

/-- The series part of `F`. -/
noncomputable def seriesPart (V : ℝ → ℝ) (δ : ℝ) : ℝ :=
  ∑' t : ℕ, q ^ (δ + t) * V (δ + u + t)

/-- `F δ` as in the part goal. -/
noncomputable def F (V : ℝ → ℝ) (δ : ℝ) : ℝ :=
  seriesPart V δ + (if alpha < δ then q ^ (δ - 1) * V (δ - alpha) else 0)

/-- Conditional jump algebra: assuming continuity of the series part at `α`
and a positive right limit `v0` of `V` at `0` (both explicit hypotheses,
supplied by the ballot asymptotic), `F` has left limit `seriesPart V α` and
right limit `seriesPart V α + q ^ (α - 1) * v0` at `α`, a jump of
`q ^ (α - 1) * v0 > 0`. -/
theorem F_jump {V : ℝ → ℝ} {v0 : ℝ}
    (hS : ContinuousAt (seriesPart V) alpha)
    (hV : Tendsto V (𝓝[>] 0) (𝓝 v0))
    (hv0 : 0 < v0) :
    Tendsto (F V) (𝓝[<] alpha) (𝓝 (seriesPart V alpha)) ∧
    Tendsto (F V) (𝓝[>] alpha) (𝓝 (seriesPart V alpha + q ^ (alpha - 1) * v0)) ∧
    0 < q ^ (alpha - 1) * v0 := by
  have hq : (0 : ℝ) < q := q_pos
  refine ⟨?_, ?_, mul_pos (Real.rpow_pos_of_pos hq _) hv0⟩
  · -- Left of `α` the indicator term vanishes.
    have hev : (F V) =ᶠ[𝓝[<] alpha] seriesPart V := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      unfold F
      have hδ' : δ < alpha := hδ
      rw [if_neg (not_lt.mpr hδ'.le), add_zero]
    exact Tendsto.congr' hev.symm (hS.tendsto.mono_left nhdsWithin_le_nhds)
  · -- Right of `α` the indicator term tends to `q ^ (α - 1) * v0`.
    have hev : (F V) =ᶠ[𝓝[>] alpha]
        fun δ => seriesPart V δ + q ^ (δ - 1) * V (δ - alpha) := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ' : alpha < δ := hδ
      unfold F
      rw [if_pos hδ']
    apply Tendsto.congr' hev.symm
    apply Tendsto.add (hS.tendsto.mono_left nhdsWithin_le_nhds)
    have hsub : Tendsto (fun δ : ℝ => δ - alpha) (𝓝[>] alpha) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hcont : ContinuousAt (fun δ : ℝ => δ - alpha) alpha := by
          fun_prop
        have h := hcont.tendsto
        simp only [sub_self] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        simp only [mem_Ioi, sub_pos]
        exact hδ
    have hVcomp : Tendsto (fun δ : ℝ => V (δ - alpha)) (𝓝[>] alpha) (𝓝 v0) :=
      hV.comp hsub
    have hrpow : Tendsto (fun δ : ℝ => q ^ (δ - 1)) (𝓝[>] alpha)
        (𝓝 (q ^ (alpha - 1))) := by
      have hfun : (fun δ : ℝ => q ^ (δ - 1)) =
          fun δ : ℝ => Real.exp (Real.log q * (δ - 1)) :=
        funext fun δ => Real.rpow_def_of_pos hq _
      rw [hfun, Real.rpow_def_of_pos hq]
      exact (by fun_prop : ContinuousAt
        (fun δ : ℝ => Real.exp (Real.log q * (δ - 1))) alpha).tendsto.mono_left
        nhdsWithin_le_nhds
    exact hrpow.mul hVcomp

#print axioms alpha_irrational
#print axioms delta_dense
#print axioms F_jump

end CollatzConjecture.FDeltaJump
