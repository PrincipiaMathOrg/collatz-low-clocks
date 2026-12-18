import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open Set Topology Filter

namespace CollatzConjecture.PhiEntropyBound

noncomputable def pConst : ℝ := Real.log 2 / Real.log 3
noncomputable def hConst : ℝ := Real.binEntropy pConst / Real.log 2
noncomputable def tauConst : ℝ := Real.log (pConst / (1 - pConst)) / Real.log 3
noncomputable def phi (b : ℝ) : ℝ :=
  Real.binEntropy b - hConst * Real.log 2 + tauConst * (b * Real.log 3 - Real.log 2)

lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
lemma log3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
lemma pConst_pos : 0 < pConst := div_pos log2_pos log3_pos
lemma pConst_lt_one : pConst < 1 := by
  rw [pConst, div_lt_one log3_pos]
  exact Real.log_lt_log (by norm_num) (by norm_num)
lemma pConst_mul_log3 : pConst * Real.log 3 = Real.log 2 := by
  rw [pConst]; field_simp
lemma hConst_mul_log2 : hConst * Real.log 2 = Real.binEntropy pConst := by
  rw [hConst]; field_simp
lemma tauConst_mul_log3 :
    tauConst * Real.log 3 = Real.log (pConst / (1 - pConst)) := by
  rw [tauConst]; field_simp

lemma phi_pConst : phi pConst = 0 := by
  rw [phi, hConst_mul_log2, pConst_mul_log3]
  simp

noncomputable def phiDeriv (b : ℝ) : ℝ :=
  Real.log (1 - b) - Real.log b + tauConst * Real.log 3

lemma hasDerivAt_phi {b : ℝ} (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    HasDerivAt phi (phiDeriv b) b := by
  have h1 : HasDerivAt Real.binEntropy (Real.log (1 - b) - Real.log b) b := by
    rw [← Real.deriv_binEntropy]
    exact (Real.differentiableAt_binEntropy hb0 hb1).hasDerivAt
  have h2 : HasDerivAt (fun x : ℝ => tauConst * (x * Real.log 3 - Real.log 2))
      (tauConst * Real.log 3) b := by
    simpa using ((hasDerivAt_id b).mul_const (Real.log 3) |>.sub_const (Real.log 2)).const_mul tauConst
  have := (h1.sub_const (hConst * Real.log 2)).add h2
  convert this using 1
  · ext x; simp [phi]
  · simp [phiDeriv]

lemma deriv_phi {b : ℝ} (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    deriv phi b = phiDeriv b := (hasDerivAt_phi hb0 hb1).deriv

lemma phiDeriv_pConst : phiDeriv pConst = 0 := by
  have hp0 : (0:ℝ) < pConst := pConst_pos
  have hp1 : (0:ℝ) < 1 - pConst := sub_pos.mpr pConst_lt_one
  rw [phiDeriv, tauConst_mul_log3, Real.log_div hp0.ne' hp1.ne']
  ring

lemma hasDerivAt_phiDeriv {b : ℝ} (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    HasDerivAt phiDeriv (-1 / (b * (1 - b))) b := by
  have h1 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - b)⁻¹) b := by
    have := (Real.hasDerivAt_log (sub_ne_zero.mpr hb1.symm)).comp b
      ((hasDerivAt_const b (1:ℝ)).sub (hasDerivAt_id b))
    convert this using 1
    · ext x; simp
    · ring
  have h2 : HasDerivAt Real.log b⁻¹ b := Real.hasDerivAt_log hb0
  have := ((h1.sub h2).add_const (tauConst * Real.log 3))
  convert this using 1
  · ext x; simp [phiDeriv]
  · field_simp
    ring

lemma deriv_phiDeriv {b : ℝ} (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    deriv phiDeriv b = -1 / (b * (1 - b)) :=
  (hasDerivAt_phiDeriv hb0 hb1).deriv

lemma deriv2_phi {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    deriv (deriv phi) b = -1 / (b * (1 - b)) := by
  have hev : deriv phi =ᶠ[𝓝 b] phiDeriv := by
    filter_upwards [Ioo_mem_nhds hb0 hb1] with x hx
    exact deriv_phi hx.1.ne' hx.2.ne
  rw [hev.deriv_eq]
  exact deriv_phiDeriv hb0.ne' hb1.ne

lemma deriv2_phi_le {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    deriv (deriv phi) b ≤ -4 := by
  rw [deriv2_phi hb0 hb1]
  have hprod : b * (1 - b) ≤ 1 / 4 := by nlinarith [sq_nonneg (b - 1/2)]
  have hpos : 0 < b * (1 - b) := mul_pos hb0 (sub_pos.mpr hb1)
  rw [neg_div, neg_le_neg_iff]
  calc (4:ℝ) = 1 / (1/4) := by norm_num
    _ ≤ 1 / (b * (1 - b)) := by
        apply one_div_le_one_div_of_le hpos hprod

lemma phiDeriv_add_le {x : ℝ} (hx0 : pConst ≤ x) (hx1 : x < 1) :
    phiDeriv x + 4 * (x - pConst) ≤ 0 := by
  set G : ℝ → ℝ := fun u => phiDeriv u + 4 * (u - pConst) with hG
  have hanti : AntitoneOn G (Icc pConst x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc pConst x)
    · have hlog1 : ContinuousOn (fun u : ℝ => Real.log (1 - u)) (Icc pConst x) := by
        apply ContinuousOn.log (continuousOn_const.sub continuousOn_id)
        intro u hu
        exact (sub_pos.mpr (lt_of_le_of_lt hu.2 hx1)).ne'
      have hlog2 : ContinuousOn (fun u : ℝ => Real.log u) (Icc pConst x) := by
        apply ContinuousOn.log continuousOn_id
        intro u hu
        exact (lt_of_lt_of_le pConst_pos hu.1).ne'
      exact ((hlog1.sub hlog2).add continuousOn_const).add
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    · intro u hu
      rw [interior_Icc] at hu
      have hu0 : u ≠ 0 := (lt_of_lt_of_le pConst_pos hu.1.le).ne'
      have hu1 : u ≠ 1 := (lt_trans hu.2 hx1).ne
      exact ((hasDerivAt_phiDeriv hu0 hu1).add
        (((hasDerivAt_id u).sub_const pConst).const_mul 4)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu0 : 0 < u := lt_of_lt_of_le pConst_pos hu.1.le
      have hu1 : u < 1 := lt_trans hu.2 hx1
      have hderiv : deriv G u = -1 / (u * (1 - u)) + 4 := by
        have h := (hasDerivAt_phiDeriv hu0.ne' hu1.ne).add
          (((hasDerivAt_id u).sub_const pConst).const_mul 4)
        have h' : HasDerivAt G (-1 / (u * (1 - u)) + 4) u := by
          convert h using 1
          · ext y; simp [hG]
          · ring
        exact h'.deriv
      rw [hderiv]
      have hprod : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1/2)]
      have hpos : 0 < u * (1 - u) := mul_pos hu0 (sub_pos.mpr hu1)
      have h4 : (4:ℝ) ≤ 1 / (u * (1 - u)) := by
        calc (4:ℝ) = 1 / (1/4) := by norm_num
          _ ≤ 1 / (u * (1 - u)) := one_div_le_one_div_of_le hpos hprod
      rw [neg_div]
      linarith
  have h := hanti (left_mem_Icc.mpr hx0) (right_mem_Icc.mpr hx0) hx0
  simp [hG, phiDeriv_pConst] at h
  exact h

lemma phi_le {b : ℝ} (hb0 : pConst ≤ b) (hb1 : b ≤ 1) :
    phi b ≤ -2 * (b - pConst) ^ 2 := by
  set g : ℝ → ℝ := fun u => phi u + 2 * (u - pConst) ^ 2 with hg
  have hanti : AntitoneOn g (Icc pConst 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc pConst 1)
    · apply ContinuousOn.add
      · exact ((Real.binEntropy_continuous.continuousOn.sub continuousOn_const).add
          (continuousOn_const.mul ((continuousOn_id.mul continuousOn_const).sub continuousOn_const)))
      · exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)
    · intro u hu
      rw [interior_Icc] at hu
      have hu0 : u ≠ 0 := (lt_of_lt_of_le pConst_pos hu.1.le).ne'
      have hu1 : u ≠ 1 := hu.2.ne
      exact ((hasDerivAt_phi hu0 hu1).add
        ((((hasDerivAt_id u).sub_const pConst).pow 2).const_mul 2)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hderiv : deriv g u = phiDeriv u + 4 * (u - pConst) := by
        have h := (hasDerivAt_phi (lt_of_lt_of_le pConst_pos hu.1.le).ne' hu.2.ne).add
          ((((hasDerivAt_id u).sub_const pConst).pow 2).const_mul 2)
        have h' : HasDerivAt g (phiDeriv u + 4 * (u - pConst)) u := by
          convert h using 1
          · ext y; simp [hg]
          · simp; ring
        exact h'.deriv
      rw [hderiv]
      exact phiDeriv_add_le hu.1.le hu.2
  have h := hanti (left_mem_Icc.mpr pConst_lt_one.le) ⟨hb0, hb1⟩ hb0
  simp [hg, phi_pConst] at h
  linarith

lemma choose_le_exp_entropy (t o : ℕ) :
    (t.choose o : ℝ) ≤ Real.exp (t * Real.binEntropy (o / t)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · cases o <;> simp
  rcases le_or_gt o t with hot | hot
  · rcases eq_or_ne o 0 with rfl | ho
    · simp
    rcases eq_or_ne o t with rfl | hot'
    · rw [div_self (show ((o:ℝ)) ≠ 0 from Nat.cast_ne_zero.mpr ht)]; simp
    set b : ℝ := o / t with hb
    have htR : (0:ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
    have hb0 : 0 < b := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ho)) htR
    have hb1 : b < 1 := by
      rw [hb, div_lt_one htR]
      exact Nat.cast_lt.mpr (lt_of_le_of_ne hot hot')
    have hterm : (t.choose o : ℝ) * b ^ o * (1 - b) ^ (t - o) ≤ 1 := by
      have hsum := add_pow b (1 - b) t
      have hsingle : b ^ o * (1 - b) ^ (t - o) * (t.choose o : ℝ)
          ≤ ∑ k ∈ Finset.range (t + 1), b ^ k * (1 - b) ^ (t - k) * (t.choose k : ℝ) := by
        apply Finset.single_le_sum (f := fun k => b ^ k * (1 - b) ^ (t - k) * (t.choose k : ℝ))
        · intro k _
          positivity
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hot)
      have h1 : (b + (1 - b)) ^ t = 1 := by simp
      rw [h1] at hsum
      rw [← hsum] at hsingle
      linarith [hsingle]
    have hexp : Real.exp (t * Real.binEntropy b)
        = (b ^ o * (1 - b) ^ (t - o))⁻¹ := by
      have htb : (t:ℝ) * b = o := by rw [hb]; field_simp
      have ht1b : (t:ℝ) * (1 - b) = (t - o : ℕ) := by
        rw [Nat.cast_sub hot]; linarith [htb]
      rw [Real.binEntropy]
      rw [show (t:ℝ) * (b * Real.log b⁻¹ + (1 - b) * Real.log (1 - b)⁻¹)
          = o * Real.log b⁻¹ + (t - o : ℕ) * Real.log (1 - b)⁻¹ by
        linear_combination (Real.log b⁻¹) * htb + (Real.log (1 - b)⁻¹) * ht1b]
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (inv_pos.mpr hb0), Real.exp_log (inv_pos.mpr (sub_pos.mpr hb1))]
      rw [inv_pow, inv_pow, ← mul_inv]
    rw [hexp, ← one_div, le_div_iff₀ (by positivity)]
    calc (t.choose o : ℝ) * (b ^ o * (1 - b) ^ (t - o))
        = (t.choose o : ℝ) * b ^ o * (1 - b) ^ (t - o) := by ring
      _ ≤ 1 := hterm
  · simp [Nat.choose_eq_zero_of_lt hot, Real.exp_nonneg]

lemma rpow_identity :
    (2:ℝ) ^ (-hConst) * Real.exp (tauConst * Real.log (3 / 2)) = pConst := by
  have hexp : (2:ℝ) ^ (-hConst) * Real.exp (tauConst * Real.log (3 / 2))
      = Real.exp (Real.log pConst) := by
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
    congr 1
    have hbin : Real.binEntropy pConst
        = -pConst * Real.log pConst - (1 - pConst) * Real.log (1 - pConst) := by
      rw [Real.binEntropy, Real.log_inv, Real.log_inv]; ring
    have htau : tauConst * Real.log 3
        = Real.log pConst - Real.log (1 - pConst) := by
      rw [tauConst_mul_log3, Real.log_div pConst_pos.ne' (sub_pos.mpr pConst_lt_one).ne']
    have hlog32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num)]
    rw [hlog32]
    have hL3 : Real.log 3 ≠ 0 := log3_pos.ne'
    have hL2 : Real.log 2 ≠ 0 := log2_pos.ne'
    -- multiply through by log 3 and use pConst * log 3 = log 2
    apply (mul_right_cancel₀ hL3)
    have hh : hConst * Real.log 2 = Real.binEntropy pConst := hConst_mul_log2
    have hp := pConst_mul_log3
    rw [hbin] at hh
    have htau2 : tauConst * (Real.log 3 - Real.log 2) * Real.log 3
        = (Real.log pConst - Real.log (1 - pConst)) * (Real.log 3 - Real.log 2) := by
      linear_combination (Real.log 3 - Real.log 2) * htau
    rw [add_mul, htau2]
    linear_combination (-Real.log 3) * hh + (Real.log pConst - Real.log (1 - pConst)) * hp
  rw [hexp, Real.exp_log pConst_pos]

lemma coeff_bound {x : ℝ} (hx : 0 ≤ x) :
    Real.log 3 * (x * Real.exp (-2 * x ^ 2)) ≤ 0.34 := by
  have hexp_half : (1.64:ℝ) ≤ Real.exp (1 / 2) := by
    by_contra h
    push Not at h
    have hsq : Real.exp (1 / 2) ^ 2 < 1.64 ^ 2 := by
      apply pow_lt_pow_left₀ h (Real.exp_nonneg _) (by norm_num)
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq
    linarith [Real.exp_one_gt_d9, hsq]
  have hxbound : x * Real.exp (-2 * x ^ 2) ≤ 1 / (2 * Real.exp (1 / 2)) := by
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp [Real.exp_pos]
    have h1 : 2 * x ≤ Real.exp (2 * x ^ 2 - 1 / 2) := by
      calc 2 * x ≤ 1 + (2 * x ^ 2 - 1 / 2) := by nlinarith [sq_nonneg (x - 1/2)]
        _ ≤ Real.exp (2 * x ^ 2 - 1 / 2) := by rw [add_comm]; exact Real.add_one_le_exp _
    have h2 : 2 * x * Real.exp (1 / 2) ≤ Real.exp (2 * x ^ 2) := by
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (1/2))
      rw [← Real.exp_add] at this
      have harg : (1:ℝ)/2 + (2 * x ^ 2 - 1/2) = 2 * x ^ 2 := by ring
      rw [harg] at this
      linarith [this]
    rw [show (-2 * x ^ 2 : ℝ) = -(2 * x ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < 2 * Real.exp (1/2))]
    linarith [h2]
  calc Real.log 3 * (x * Real.exp (-2 * x ^ 2))
      ≤ 1.0986122888 * (1 / (2 * 1.64)) := by
        apply mul_le_mul Real.log_three_lt_d9.le _ (by positivity) (by norm_num)
        apply le_trans hxbound
        apply one_div_le_one_div_of_le (by positivity)
        linarith [hexp_half]
    _ ≤ 0.34 := by norm_num

lemma factor_bound (t o : ℕ)
    (hs : 0 < o * Real.log 3 - t * Real.log 2) :
    (t.choose o : ℝ) * (2:ℝ) ^ (-hConst * t) *
        Real.exp (tauConst * (o * Real.log 3 - t * Real.log 2)) *
        (1 + (o * Real.log 3 - t * Real.log 2))
      ≤ 1 + 0.34 * Real.sqrt t := by
  set s : ℝ := o * Real.log 3 - t * Real.log 2 with hsdef
  rcases eq_or_ne t 0 with rfl | ht
  · cases o with
    | zero => rw [hsdef] at hs; simp at hs
    | succ o => rw [Nat.choose_eq_zero_of_lt (Nat.succ_pos o)]; simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero, add_zero]; norm_num
  rcases le_or_gt o t with hot | hot
  · have htR : (0:ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
    set b : ℝ := o / t with hb
    have hb1 : b ≤ 1 := by
      rw [hb, div_le_one htR]; exact Nat.cast_le.mpr hot
    have hbp : pConst ≤ b := by
      have : pConst * t ≤ o := by
        rw [pConst, div_mul_eq_mul_div, div_le_iff₀ log3_pos]
        nlinarith [hs]
      rw [hb, le_div_iff₀ htR]
      linarith [this]
    have hchoose := choose_le_exp_entropy t o
    have hfactor_nonneg : 0 ≤ (2:ℝ) ^ (-hConst * t) *
        Real.exp (tauConst * s) * (1 + s) := by positivity
    have step1 : (t.choose o : ℝ) * (2:ℝ) ^ (-hConst * t) *
          Real.exp (tauConst * s) * (1 + s)
        ≤ Real.exp (t * phi b) * (1 + s) := by
      have hprod : Real.exp (t * Real.binEntropy b) * (2:ℝ) ^ (-hConst * t) *
            Real.exp (tauConst * s) = Real.exp (t * phi b) := by
        rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [phi, hsdef, hb]
        field_simp
        ring
      calc (t.choose o : ℝ) * (2:ℝ) ^ (-hConst * t) * Real.exp (tauConst * s) * (1 + s)
          ≤ Real.exp (t * Real.binEntropy b) * (2:ℝ) ^ (-hConst * t) *
              Real.exp (tauConst * s) * (1 + s) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
            exact mul_le_mul_of_nonneg_right hchoose (Real.rpow_nonneg (by norm_num) _)
        _ = Real.exp (t * phi b) * (1 + s) := by rw [hprod]
    have step2 : Real.exp (t * phi b) * (1 + s)
        ≤ Real.exp (-2 * (Real.sqrt t * (b - pConst)) ^ 2) * (1 + s) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith [hs])
      apply Real.exp_le_exp.mpr
      have hphi := phi_le hbp hb1
      have hsq : (Real.sqrt t * (b - pConst)) ^ 2 = t * (b - pConst) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt htR.le]
      rw [hsq]
      nlinarith [hphi, htR]
    refine le_trans step1 (le_trans step2 ?_)
    set x : ℝ := Real.sqrt t * (b - pConst) with hxdef
    have hx : 0 ≤ x := mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hbp)
    have hs_eq : s = Real.sqrt t * (Real.log 3 * x) := by
      have hsqrt : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt htR.le
      have hp2 : (t:ℝ) * (pConst * Real.log 3) = t * Real.log 2 := by
        rw [pConst_mul_log3]
      rw [hsdef, hxdef, hb]
      field_simp
      nlinarith [hsqrt, hp2]
    have hexp_le : Real.exp (-2 * x ^ 2) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith [sq_nonneg x]
    calc Real.exp (-2 * x ^ 2) * (1 + s)
        = Real.exp (-2 * x ^ 2) +
            Real.sqrt t * (Real.log 3 * (x * Real.exp (-2 * x ^ 2))) := by
          rw [hs_eq]; ring
      _ ≤ 1 + Real.sqrt t * 0.34 := by
          apply add_le_add hexp_le
          exact mul_le_mul_of_nonneg_left (coeff_bound hx) (Real.sqrt_nonneg _)
      _ = 1 + 0.34 * Real.sqrt t := by ring
  · simp [Nat.choose_eq_zero_of_lt hot]
    positivity


end CollatzConjecture.PhiEntropyBound
