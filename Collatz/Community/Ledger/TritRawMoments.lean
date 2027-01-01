import Collatz.Community.Ledger.TritPhaseMoments
import Collatz.Community.Ledger.TritCollision

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Uses Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
below. No assertion of either open Collatz step.
-/

/-!
# Plain complex moments of two trit tables suffice

Let chi(y)=exp(2 pi i log_2 y). Write
  Z(k,m)=sum_{y odd, 0<y<3^k} h_k(y) chi(y)^m / y.
There is no threshold, baseline or first-visit term in this sum.

* chord_raw_test. All orbits are bounded iff for every epsilon>0,
  arbitrarily large N admit arbitrarily late common starting
  depths k for which
    |Z(k+t,m)-Z(k,m)| <= epsilon N    for every 1<=t,m<=N.
* chord_window. After subtracting a simple endpoint term, the
  window limit at fixed frequency and length is exactly the one
  in TritPhaseMoments. For m>0 put c=2 pi i m/log 2 and subtract
  chi(3^k)^m/(2c). For m=0 subtract log(3^k)/2.
* chord_shell. Each new interval [3^k,3^(k+1)) contributes the
  difference of these endpoint terms up to o(1) at fixed m.
  The proof groups consecutive odd rows by a fixed smaller trit
  period. The trigonometrical approximation uses a derivative at 1.
  The mean over the period is exact. The two-depth error tends
  to zero by the community estimate TaoDensity.h_osc.

No estimate proving the small side of the test and no cycle
exclusion are claimed.
-/

namespace CollatzConjecture.Ceiling.TritRawMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- The factor 2 in the denominator accounts for restriction to
odd rows. -/
noncomputable def chordRate (m : ℕ) : ℂ :=
  m * ((2 * Real.pi / Real.log 2 : ℝ):ℂ) * Complex.I

noncomputable def chordBase (m : ℕ) (u : ℝ) : ℂ :=
  if m = 0 then (Real.log u:ℂ)/2 else (prism u:ℂ)^m/(2*chordRate m)

lemma chord_rate_ne (p : 0 < m) : chordRate m ≠ 0 := by
  have v := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold chordRate
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr p.ne')
    (Complex.ofReal_ne_zero.mpr (by positivity))) Complex.I_ne_zero

lemma chord_deriv (m : ℕ) :
    HasDerivAt (fun u : ℝ => (prism u:ℂ)^m) (chordRate m) 1 := by
  have e : (fun u : ℝ => (prism u:ℂ)^m) =
      fun u => Complex.exp ((Real.log u:ℂ) * chordRate m) := by
    funext u
    rw [prism,Circle.coe_exp,← Complex.exp_nat_mul,chordRate]
    push_cast
    congr 1
    ring
  rw [e]
  simpa using (((Real.hasDerivAt_log one_ne_zero).ofReal_comp.mul_const (chordRate m)).cexp)

lemma chord_base_deriv (m : ℕ) :
    HasDerivAt (chordBase m) (1/2:ℂ) 1 := by
  unfold chordBase
  by_cases e : m = 0
  · simpa only [ite_eq_left e,inv_one,Complex.ofReal_one] using
      ((Real.hasDerivAt_log one_ne_zero).ofReal_comp.div_const (2:ℂ))
  have g : chordRate m / (2*chordRate m) = 1/2 := by
    have := chord_rate_ne (Nat.pos_of_ne_zero e)
    field_simp
  simpa only [ite_eq_right e,g] using (chord_deriv m).div_const (2*chordRate m)

lemma chord_base_shift (m : ℕ) (p : 0 < a₁) (q : 0 < a₂) :
    chordBase m (a₁*a₂) - chordBase m a₁ =
      (prism a₁:ℂ)^m * (chordBase m a₂ - chordBase m 1) := by
  have h : prism 1 = 1 := by simp [prism]
  by_cases e : m = 0
  · simp [chordBase,e,Real.log_mul p.ne' q.ne'];ring
  simp only [chordBase,ite_eq_right e,prism_mul p q,h,Circle.coe_one,one_pow,
    Circle.coe_mul,mul_pow]
  ring

end CollatzConjecture.Ceiling.TritRawMoments

namespace CollatzConjecture.Ceiling.TritRawMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def chordRatio (i b : ℕ) : ℝ := 1 + (2:ℝ)*i/b

noncomputable def chordCalc (m j b : ℕ) : ℂ :=
  ∑ i ∈ range (3^j), (h j (2*i):ℂ) *
    ((prism (chordRatio i b):ℂ)^m / (chordRatio i b:ℂ))

noncomputable def chordSpan (m j b : ℕ) : ℂ :=
  (b:ℂ) * (chordBase m (chordRatio (3^j) b) - chordBase m 1)

lemma chord_ratio_limit (i : ℕ) : Tendsto (chordRatio i) atTop (𝓝 1) := by
  have t : Tendsto (fun b : ℕ => 2*(i:ℝ)/b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  unfold chordRatio
  simpa only [add_zero] using t.const_add 1

lemma chord_calc_limit (m j : ℕ) :
    Tendsto (chordCalc m j) atTop (𝓝 ((3:ℂ)^j)) := by
  have r : (∑ i ∈ range (3^j), (h j (2*i):ℂ)) = (3:ℂ)^j := by
    have e := ((per_weight j).sum_binary 1 0).trans (h_sum j)
    simp only [pow_one,add_zero] at e
    exact_mod_cast e
  rw [← r]
  refine tendsto_finsetSum _ fun i _ => ?_
  have t := chord_ratio_limit i
  have g := ((prism_coe_cont.tendsto _).comp
    ((prism_cont zero_lt_one).tendsto.comp t)).pow m
  have f := (Complex.continuous_ofReal.tendsto _).comp t
  have z : prism 1 = 1 := by simp [prism]
  simpa only [Function.comp_apply,Pi.div_apply,z,Circle.coe_one,one_pow,Complex.ofReal_one,
      div_one,mul_one] using (g.div f (by simp)).const_mul (h j (2*i):ℂ)

lemma chord_span_limit (m j : ℕ) :
    Tendsto (chordSpan m j) atTop (𝓝 ((3:ℂ)^j)) := by
  let L : ℕ := 3^j
  have u : 0 < L := by unfold L; positivity
  have a : Tendsto (fun b : ℕ => 2*(L:ℝ)/b) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
      tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop 0] with b v
    exact (by positivity : 0 < 2*(L:ℝ)/b).ne'
  have r := ((chord_base_deriv m).tendsto_slope_zero.comp a).const_mul (2*(L:ℂ))
  have g : 2*(L:ℂ)*(1/2) = 3^j := by unfold L;push_cast;ring
  rw [g] at r
  refine r.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b v
  simp only [Function.comp_apply,Complex.real_smul,chordSpan,chordRatio,← show L=3^j from rfl]
  push_cast
  have nz : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr u.ne'
  field_simp

end CollatzConjecture.Ceiling.TritRawMoments

namespace CollatzConjecture.Ceiling.TritRawMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def chordAt (m j y : ℕ) : ℂ :=
  (hRow j y:ℂ) * (prism y:ℂ)^m

lemma chord_ratio_pos (i b : ℕ) : 0 < chordRatio i b := by
  unfold chordRatio
  positivity

lemma chord_ratio_at (i : ℕ) (u : 0 < b) :
    ((b+2*i:ℕ):ℝ) = b * chordRatio i b := by
  unfold chordRatio
  push_cast
  field_simp

lemma chord_cell (m : ℕ) (v : 3^j ∣ b) (u : 0 < b) (i : ℕ) :
    chordAt m j (b+2*i) = (prism b:ℂ)^m / b *
      ((h j (2*i):ℂ) * ((prism (chordRatio i b):ℂ)^m / (chordRatio i b:ℂ))) := by
  have g : h j (b+2*i) = h j (2*i) := by
    apply per_weight
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr v).add_right (2*i)
  rw [chordAt,hRow,g,chord_ratio_at i u,prism_mul (by positivity) (chord_ratio_pos _ _),
    Circle.coe_mul,mul_pow,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast]
  simp only [div_eq_mul_inv,mul_inv]
  ring

noncomputable def chordCost (m j b : ℕ) :=
  (∑ i ∈ range (3^j), chordAt m j (b+2*i)) -
    (chordBase m (b+2*3^j:ℕ) - chordBase m b)

lemma chord_cost (m : ℕ) (v : 3^j ∣ b) (u : 0 < b) :
    chordCost m j b = (prism b:ℂ)^m / b * (chordCalc m j b - chordSpan m j b) := by
  unfold chordCost
  simp_rw [chord_cell m v u,← mul_sum]
  rw [chord_ratio_at _ u,chord_base_shift _ (by positivity) (chord_ratio_pos ..),
    mul_sub _ _ (chordSpan m j b),chordCalc,chordSpan,← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr u.ne' : (b:ℂ) ≠ 0)]

lemma chord_cost_small (m j : ℕ) (e : 0 < C) :
    ∀ᶠ b in atTop, 3^j ∣ b → ‖chordCost m j b‖ ≤ C / b := by
  have t := ((chord_calc_limit m j).sub (chord_span_limit m j)).norm
  rw [sub_self,norm_zero] at t
  filter_upwards [eventually_gt_atTop 0,t.eventually (gt_mem_nhds e)] with b u p v
  rw [chord_cost m v u,norm_mul,norm_div,norm_pow,Circle.norm_coe,one_pow,Complex.norm_natCast,
    div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_right p.le (by positivity)

end CollatzConjecture.Ceiling.TritRawMoments

namespace CollatzConjecture.Ceiling.TritRawMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

lemma chord_odd (g : ℕ → ℂ) (u : Odd N) :
    (∑ y ∈ Ico N (3*N), if Odd y then g y else 0) =
      ∑ i ∈ range N, g (N+2*i) := by
  rw [← sum_filter]
  symm
  refine sum_bij' (fun i _ => N+2*i) (fun y _ => (y-N)/2) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i e
    have := mem_range.mp e
    exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),u.add_even (even_two_mul i)⟩
  · intro y e
    have := mem_Ico.mp (mem_filter.mp e).1
    exact mem_range.mpr (by omega)
  · intro i _
    omega
  intro y e
  have := mem_Ico.mp (mem_filter.mp e).1
  have := Nat.odd_iff.mp (mem_filter.mp e).2
  have := Nat.odd_iff.mp u
  omega

lemma chord_telescope (m j N r : ℕ) :
    (∑ i ∈ range (r*3^j), chordAt m j (N+2*i)) -
        (chordBase m (N+2*(r*3^j):ℕ) - chordBase m N) =
      ∑ a ∈ range r, chordCost m j (N+2*(a*3^j)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,← ih,chordCost,Nat.succ_mul,sum_range_add]
    simp only [Nat.mul_add,Nat.add_assoc]
    ring

noncomputable def chordShell (m j k : ℕ) :=
  ∑ y ∈ Ico (3^k) (3^(k+1)), if Odd y then chordAt m j y else 0

noncomputable def chordEdge (m k : ℕ) :=
  chordBase m (3^(k+1):ℕ) - chordBase m (3^k:ℕ)

lemma chord_grid (m : ℕ) (u : j ≤ k) :
    chordShell m j k - chordEdge m k =
      ∑ a ∈ range (3^(k-j)), chordCost m j (3^k+2*(a*3^j)) := by
  have h : Odd (3^k) := (by decide : Odd (3:ℕ)).pow
  rw [chordShell,chordEdge,← chord_telescope,← pow_add,Nat.sub_add_cancel u,
    pow_succ',chord_odd _ h,show 3^k+2*3^k=3*3^k by ring]

end CollatzConjecture.Ceiling.TritRawMoments

namespace CollatzConjecture.Ceiling.TritRawMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

lemma chord_approx (m j : ℕ) :
    Tendsto (fun k => chordShell m j k - chordEdge m k) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨B,h⟩ := eventually_atTop.mp (chord_cost_small m j (half_pos e))
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop j] with k v u
  have p : 0 < (3:ℝ)^k := by positivity
  rw [dist_zero_right,chord_grid m u]
  refine lt_of_le_of_lt (norm_sum_le ..) ?_
  refine lt_of_le_of_lt (b:=∑ _a ∈ range (3^(k-j)), (ε/2)/3^k)
    (sum_le_sum fun a _ => ?_) ?_
  · have l : 3^k ≤ 3^k+2*(a*3^j) := Nat.le_add_right .. 
    have f : B ≤ 3^k+2*(a*3^j) :=
      v.trans ((Nat.lt_pow_self (by decide : 1 < 3)).le.trans l)
    refine (h _ f (dvd_add (pow_dvd_pow _ u) (dvd_mul_of_dvd_right (dvd_mul_left ..) _))).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) p (by exact_mod_cast l)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have z := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (Nat.sub_le k j)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right z (by positivity)) ?_
  rw [mul_div_cancel₀ _ p.ne']
  exact half_lt_self e

lemma chord_shell_compare (p : DepthBound C) (m : ℕ) (u : 0 < j) (v : j ≤ k) :
    ‖chordShell m (k+1) k - chordShell m j k‖ ≤ 3 * (C / (j:ℝ)^6) := by
  rw [chordShell,chordShell,← sum_sub_distrib]
  refine le_trans (norm_sum_le ..) ?_
  refine le_trans (b:=∑ y ∈ Ico (3^k) (3^(k+1)), |h (k+1) y - h j y|/(3:ℝ)^k)
    (sum_le_sum fun y e => ?_) ?_
  · by_cases o : Odd y
    · rw [ite_eq_left o,ite_eq_left o,chordAt,chordAt,← sub_mul,norm_mul,
        ← Complex.ofReal_sub,Complex.norm_real,norm_pow,Circle.norm_coe,one_pow,mul_one,
        hRow,hRow,← sub_div,Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg y : (0:ℝ) ≤ y)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (by exact_mod_cast (mem_Ico.mp e).1)
    rw [ite_eq_right o,ite_eq_right o,sub_zero,norm_zero]
    positivity
  have d := p.2 j (k+1) u (by omega)
  have f : Ico (3^k) (3^(k+1)) ⊆ range (3^(k+1)) :=
    fun _ e => mem_range.mpr (mem_Ico.mp e).2
  rw [← sum_div]
  refine (div_le_div_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg f
    (fun _ _ _ => abs_nonneg _)).trans d) (by positivity : 0 ≤ (3:ℝ)^k)).trans_eq ?_
  rw [pow_succ]
  field_simp

theorem chord_shell (m : ℕ) :
    Tendsto (fun k => chordShell m (k+1) k - chordEdge m k) atTop (𝓝 0) := by
  obtain ⟨C,p⟩ : ∃ C, DepthBound C := h_osc
  have t : Tendsto (fun j : ℕ => 3 * (C / (j:ℝ)^6)) atTop (𝓝 0) := by
    have d : Tendsto (fun j : ℕ => C / (j:ℝ)^6) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa only [mul_zero] using d.const_mul 3
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨j,u,h⟩ := ((eventually_gt_atTop 0).and (t.eventually (gt_mem_nhds (half_pos e)))).exists
  filter_upwards [eventually_ge_atTop j,
    (chord_approx m j).norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < ε/2 by
      rw [norm_zero];exact half_pos e))] with k v g
  rw [dist_zero_right]
  have f := dist_triangle (chordShell m (k+1) k) (chordShell m j k) (chordEdge m k)
  simp only [dist_eq_norm] at f
  exact lt_of_le_of_lt f
    ((add_lt_add ((chord_shell_compare p m u v).trans_lt h) g).trans_eq (add_halves ε))

end CollatzConjecture.Ceiling.TritRawMoments

namespace CollatzConjecture.Ceiling.TritRawMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- Raw moment of the odd rows of the Syracuse distribution. -/
noncomputable def chordRaw (k m : ℕ) :=
  ∑ y ∈ range (3^k), if Odd y then chordAt m k y else 0

/-- Only the elementary continuum term is subtracted. -/
noncomputable def chordTable (k m : ℕ) :=
  chordRaw k m - chordBase m (3^k:ℕ)

noncomputable def chordBirth (m y : ℕ) :=
  if Odd y then (TaoDensity.H y:ℂ) * (prism y:ℂ)^m else 0

lemma chord_birth (m : ℕ) (u : 0 < k) :
    chordRaw k m - prismTable k m = ∑ y ∈ range (3^k), chordBirth m y := by
  rw [chordRaw,prismTable,← sum_sub_distrib]
  refine sum_congr rfl fun y e => ?_
  by_cases o : Odd y
  · rw [ite_eq_left o,ite_eq_left o,chordBirth,ite_eq_left o,chordAt,
      pulse_inside ((fits_trits u).mpr (mem_range.mp e)),Complex.ofReal_sub,sub_mul,sub_sub_cancel]
  simp [o,chordBirth]

lemma chord_birth_step (m k : ℕ) :
    (∑ y ∈ range (3^(k+1)), chordBirth m y) - ∑ y ∈ range (3^k), chordBirth m y =
      chordShell m (k+1) k := by
  rw [← sum_Ico_eq_sub _ (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (Nat.le_succ k))]
  refine sum_congr rfl fun y e => ?_
  rw [chordBirth,foil_level (mem_Ico.mp e).1 (mem_Ico.mp e).2,chordAt]

noncomputable def chordAdjust (m k : ℕ) := chordTable k m - prismTable k m

lemma chord_one (m : ℕ) :
    Tendsto (fun k => chordAdjust m (k+1) - chordAdjust m k) atTop (𝓝 0) := by
  refine (chord_shell m).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k u
  rw [← chord_birth_step,← chord_birth m (Nat.succ_pos k),← chord_birth m u,
    chordEdge,chordAdjust,chordAdjust,chordTable,chordTable]
  ring

/-- The window law on the raw table with an explicit elementary
endpoint correction. -/
theorem chord_window : prismWindowLaw chordTable := by
  apply prism_transmit
  intro m t
  induction t with
  | zero => simp
  | succ t ih =>
    have v := ih.add ((chord_one m).comp (tendsto_add_atTop_nat t))
    rw [add_zero] at v
    refine v.congr fun k => ?_
    simp only [Function.comp_apply,chordAdjust,Nat.add_succ]
    ring

theorem chord_test : NoDivergentOrbit ↔ prismSmall chordTable :=
  prism_test chord_window

end CollatzConjecture.Ceiling.TritRawMoments

namespace CollatzConjecture.Ceiling.TritRawMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

lemma chord_primitive_bound (u : 0 < m) (t : ℝ) : ‖chordBase m t‖ ≤ 1 := by
  have a := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have f : 1 ≤ 2*Real.pi/Real.log 2 := by
    rw [le_div_iff₀ a]
    linarith [Real.pi_gt_three,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have l : (1:ℝ) ≤ m := by exact_mod_cast u
  rw [chordBase,ite_eq_right u.ne',norm_div,norm_pow,Circle.norm_coe,one_pow,norm_mul,
    chordRate,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity),Complex.norm_I,mul_one]
  rw [show ‖(2:ℂ)‖ = 2 by norm_num,div_le_iff₀ (by positivity)]
  have v := one_le_mul_of_one_le_of_one_le l f
  linarith only [v]

lemma chord_near (k : ℕ) (u : 0 < m) : ‖chordRaw k m - chordTable k m‖ ≤ 1 := by
  rw [chordTable,sub_sub_cancel]
  exact chord_primitive_bound u _

lemma chord_compare {Y Z : ℕ → ℕ → ℂ}
    (h : ∀ k m, 0 < m → ‖Y k m - Z k m‖ ≤ 1) (f : prismSmall Y) : prismSmall Z := by
  intro ε e M
  obtain ⟨A,g⟩ := exists_nat_gt (4/ε)
  obtain ⟨N,l,p⟩ := f (ε/2) (half_pos e) (max M A)
  refine ⟨N,(le_max_left ..).trans l,fun K => ?_⟩
  obtain ⟨k,v,r⟩ := p K
  refine ⟨k,v,fun t qt ut m qm um => ?_⟩
  have x := dist_triangle (Z (k+t) m) (Y (k+t) m) (Z k m)
  have y := dist_triangle (Y (k+t) m) (Y k m) (Z k m)
  rw [dist_comm (Z (k+t) m) (Y (k+t) m)] at x
  simp only [dist_eq_norm] at x y
  have b := (div_lt_iff₀ e).mp (g.trans_le (Nat.cast_le.mpr ((le_max_right ..).trans l)))
  linarith [h k m qm,h (k+t) m qm,r t qt ut m qm um]

/-- The nonzero-frequency square test needs only ordinary,
unclipped moments of the two tables at the endpoints. -/
theorem chord_raw_test : NoDivergentOrbit ↔ prismSmall chordRaw := by
  rw [chord_test]
  exact ⟨chord_compare (fun k _ u => (norm_sub_rev ..).trans_le (chord_near k u)),
    chord_compare (fun k _ u => chord_near k u)⟩

end CollatzConjecture.Ceiling.TritRawMoments
