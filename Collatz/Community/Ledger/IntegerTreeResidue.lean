import Collatz.Community.Ledger.MaximalOccupation
import Collatz.Community.Ledger.PassageCount
import Collatz.Community.Ledger.TritPeakSlope
import Collatz.Community.Ledger.StoppingDateMargin
import Mathlib.NumberTheory.LSeries.SumCoeff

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
# Real leading coefficients of every integer tree

For Ryan Sandford n-e465ab2118 and Matthew Hart n-d9bdcaa9fd.
Use the homogeneous branch factors (time weight one, constant
source one, all positive states). With j_i(x) the number of odd
departures and T the shortcut step, the tree sum G_s(y) is

  sum_{x,i : T^i x = y} (3^j_i(x)/2^i)^s.

This uses MaximalOccupation, IntegerTritTrace and the project
trit and density theorems by jtsonis based on work by Lech Mazur.
The Abelian step uses Mathlib's LSeries theorem for nonnegative
coefficients.

* spur_all. Absolute convergence for s>1 and EVERY y>0, including
  all laps if y is periodic. Each initial product p is corrected
  by 1/(1-a^s) with a the one-lap product. See spur_return.
* spur_residue. With lambda = log(4/3)/2, the one-sided real
  limit of lambda (s-1) G_s(y) as s decreases to 1 is exactly
  traceValue y, the integer limit of the community trit table.
  No analytic continuation assertion.
* spur_variation. For every VisitTest, weighted l1 convergence
  after dividing the left side by y^s and the right side by y.
* spur_total_variation. The same convergence holds for the loss
  1-factor y at ALL states, including multiples of three.
* spur_escape. The limiting total loss equals lambda exactly
  when there is no divergent orbit.
* spur_home and spur_criterion. Sum the losses at y settled by
  ANY date n(s) going to infinity. The limit is lambda b(1),
  and reaches lambda exactly when both open steps hold.

The stronger tree problem with an exponential time weight is
untouched. No lower bound settling an open step is assumed or proved.
-/

namespace CollatzConjecture.Ceiling.IntegerTreeResidue
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors
open PassageCount (fee_numerator)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


/-- All visits, with the homogeneous affine multiplier raised to
the real power β, before restoring the ratio of the two states. -/
noncomputable def spurKernel (β : ℝ) (y x : ℕ) :=
  ∑' i, (visitAt y x i)^β

noncomputable def spurHand (y x t : ℕ) := lapGap y * onHand y x t

lemma spur_hand (u : ¬3 ∣ y) (x i : ℕ) :
    spurHand y x i = pathWeight x i * firstWeight y (T^[i] x) := by
  rw [spurHand,onHand,occupation,mul_left_comm,mul_div_cancel₀ _ (lap_positive u).ne']

lemma spur_start (u : ¬3 ∣ y) (x : ℕ) :
    spurHand y x 0 = firstWeight y x := by rw [spur_hand u,pathWeight,one_mul];rfl

lemma spur_gap (u : ¬3 ∣ y) : 0 < lapGap y ∧ lapGap y ≤ 1 := by
  refine ⟨lap_positive u,?_⟩
  rw [lapGap]
  exact sub_le_self _ (mul_nonneg (factor_pos _).le (first_range ..).1)

lemma spur_one (y x t : ℕ) : visitAt y x t ≤ 1 :=
  (mul_le_of_le_one_left (flag_bounds _).1 (path_range ..).2).trans (flag_bounds _).2

lemma spur_sum (u : ¬3 ∣ y) (s : 1 ≤ β) (x : ℕ) :
    Summable fun i => (visitAt y x i)^β :=
  Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (visitAt_nn ..) _)
    (fun _ => Real.rpow_le_self_of_le_one (visitAt_nn ..) (spur_one ..) s) (discounted_visit_sum u x)

lemma spur_nonneg (β : ℝ) (y x : ℕ) : 0 ≤ spurKernel β y x :=
  tsum_nonneg fun _ => Real.rpow_nonneg (visitAt_nn ..) _

lemma spur_upper (u : ¬3 ∣ y) (s : 1 ≤ β) (x : ℕ) :
    spurKernel β y x ≤ occupation y x := by
  rw [← (occupation_series u x).tsum_eq]
  exact (spur_sum u s x).tsum_le_tsum (fun _ =>
    Real.rpow_le_self_of_le_one (visitAt_nn ..) (spur_one ..) s) (discounted_visit_sum u x)

end CollatzConjecture.Ceiling.IntegerTreeResidue

namespace CollatzConjecture.Ceiling.IntegerTreeResidue
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors
open PassageCount (fee_numerator)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


lemma spur_step (u : ¬3 ∣ y) (x i : ℕ) :
    spurHand y x (i+1) = spurHand y x i - lapGap y * visitAt y x i := by
  have v := segment_identity u x (i+1)
  rw [sum_range_succ,← segment_identity u x i] at v
  have h : onHand y x (i+1) = onHand y x i - visitAt y x i := by linarith only [v]
  rw [spurHand,h,mul_sub,spurHand]

lemma spur_payment (u : ¬3 ∣ y) (s : 1 ≤ β) (x i : ℕ) :
    (1-(1-lapGap y)^β) * (visitAt y x i)^β =
    (spurHand y x i)^β-(spurHand y x (i+1))^β := by
  rw [spur_step u]
  by_cases a : T^[i] x = y
  · have g := (spur_gap u).2
    rw [visitAt,flag_yes a,mul_one,spur_hand u,a,at_anchor,mul_one,
      show pathWeight x i - lapGap y*pathWeight x i =
        (1-lapGap y)*pathWeight x i by ring,
      Real.mul_rpow (sub_nonneg.mpr g) (path_range ..).1.le]
    ring
  rw [visitAt,flag_no a,mul_zero,mul_zero,sub_zero,sub_self,Real.zero_rpow (by linarith only [s]),mul_zero]

theorem spur_return (u : ¬3 ∣ y) (s : 1 ≤ β) (x : ℕ) :
    (1-(1-lapGap y)^β) * spurKernel β y x = (firstWeight y x)^β := by
  have t := (onHand_limit u x).const_mul (lapGap y)
  rw [mul_zero] at t
  have v : Tendsto (fun n => (spurHand y x n)^β) atTop (𝓝 0) := by
    have q := (Real.continuous_rpow_const (by linarith only [s] : 0 ≤ β)).continuousAt.tendsto.comp t
    rw [Real.zero_rpow (by linarith only [s] : β ≠ 0)] at q
    exact q
  have a := (spur_sum u s x).hasSum.tendsto_sum_nat.const_mul (1-(1-lapGap y)^β)
  have b := v.const_sub ((firstWeight y x)^β)
  rw [sub_zero] at b
  refine tendsto_nhds_unique a (b.congr ?_)
  intro n
  rw [mul_sum]
  simp_rw [spur_payment u s]
  rw [sum_range_sub' (fun i => (spurHand y x i)^β),spur_start u]

end CollatzConjecture.Ceiling.IntegerTreeResidue

namespace CollatzConjecture.Ceiling.IntegerTreeResidue
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors
open PassageCount (fee_numerator)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


lemma spur_bernoulli (s : 1 ≤ β) (a : 0 ≤ X) :
    1+β*(X-1) ≤ X^β := by
  simpa only [show 1+(X-1) = X by ring] using
    one_add_mul_self_le_rpow_one_add (show -1 ≤ X-1 by linarith only [a]) s

lemma spur_first (u : ¬3 ∣ y) (x : ℕ) :
    lapGap y * occupation y x = firstWeight y x := by
  rw [occupation,mul_div_cancel₀ _ (lap_positive u).ne']

/-- Uniform in the original start, even for long waits and
arbitrarily many returns to a periodic target. -/
theorem spur_price (u : ¬3 ∣ y) (s : 1 ≤ β) (x : ℕ) :
    occupation y x - spurKernel β y x ≤ (β-1)/lapGap y := by
  have a : 1-(1-lapGap y)^β ≤ β*lapGap y := by
    linarith only [spur_bernoulli s (sub_nonneg.mpr (spur_gap u).2)]
  have d := mul_le_mul_of_nonneg_right a (spur_nonneg β y x)
  rw [spur_return u s] at d
  have b := (spur_bernoulli s (first_range y x).1).trans d
  rw [le_div_iff₀ (lap_positive u),mul_comm, mul_sub,spur_first u x]
  apply le_of_mul_le_mul_left _ (by linarith only [s] : 0 < β)
  linarith only [b,sq_nonneg (β-1)]

lemma spur_max (u : ¬3 ∣ y) (x : ℕ) :
    occupation y x ≤ 1/lapGap y :=
  div_le_div_of_nonneg_right (first_range ..).2 (lap_positive u).le

end CollatzConjecture.Ceiling.IntegerTreeResidue

namespace CollatzConjecture.Ceiling.IntegerTreeResidue
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors
open PassageCount (fee_numerator)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


/-- We include n=0 in this notation. It contributes zero for
every positive exponent by the convention for real division. -/
noncomputable def spurDirichlet (f : ℕ → ℝ) (β : ℝ) :=
  ∑' x : ℕ, f x/(x:ℝ)^β

lemma spur_complex (h : 1 < β) (f : ℕ → ℝ) :
    (↑(spurDirichlet f β):ℂ) = LSeries (fun x => (f x:ℂ)) β := by
  rw [spurDirichlet,Complex.ofReal_tsum,LSeries]
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl|a
  · simp [Real.zero_rpow (by linarith only [h] : β ≠ 0)]
  rw [LSeries.term_of_ne_zero a.ne',Complex.ofReal_div,Complex.ofReal_cpow (by positivity),
    Complex.ofReal_natCast]

theorem spur_abel (p : Tendsto (fun n => initialMean n f) atTop (𝓝 X)) (a : ∀ n, 0 ≤ f n) :
    Tendsto (fun β : ℝ => (β-1)*spurDirichlet f β) (𝓝[>] 1) (𝓝 X) := by
  have v := LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg f p a
  have w := (Complex.continuous_re.tendsto _).comp v
  rw [Complex.ofReal_re] at w
  refine w.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β h
  change 1 < β at h
  simp only [Function.comp_apply,← spur_complex h f,Complex.mul_re,Complex.sub_re,
    Complex.one_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

noncomputable def spurZeta (β : ℝ) := spurDirichlet (fun _ => 1) β

lemma spur_zeta :
    Tendsto (fun β : ℝ => (β-1)*spurZeta β) (𝓝[>] 1) (𝓝 1) := by
  refine spur_abel (f:=fun _ => 1) (tendsto_const_nhds.congr' ?_) fun _ => zero_le_one
  filter_upwards [eventually_gt_atTop 0] with n a
  simp only [initialMean,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_one]
  rw [div_self (by positivity)]

end CollatzConjecture.Ceiling.IntegerTreeResidue

namespace CollatzConjecture.Ceiling.IntegerTreeResidue
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors
open PassageCount (fee_numerator)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


lemma spur_bounded (s : 1 < β) (a : ∀ i, 0 ≤ f i) (b : ∀ i, f i ≤ B) :
    Summable fun i : ℕ => f i/(i:ℝ)^β := by
  refine Summable.of_nonneg_of_le (fun i => div_nonneg (a i) (by positivity)) ?_
    ((Real.summable_one_div_nat_rpow.mpr s).mul_left B)
  intro i
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (b i) (by positivity)

lemma spur_major (u : ¬3 ∣ y) (s : 1 < β) :
    Summable fun i : ℕ => occupation y i/(i:ℝ)^β :=
  spur_bounded s (occupation_nn u) (spur_max u)

theorem spur_series (u : ¬3 ∣ y) (s : 1 < β) :
    Summable fun i : ℕ => spurKernel β y i/(i:ℝ)^β :=
  spur_bounded s (spur_nonneg β y) fun i => (spur_upper u s.le i).trans (spur_max u i)

lemma spur_dir_pos (β : ℝ) (y : ℕ) :
    0 ≤ spurDirichlet (spurKernel β y) β :=
  tsum_nonneg fun _ => div_nonneg (spur_nonneg ..) (by positivity)

lemma spur_dir_upper (u : ¬3 ∣ y) (s : 1 < β) :
    spurDirichlet (spurKernel β y) β ≤ spurDirichlet (occupation y) β :=
  (spur_series u s).tsum_le_tsum (fun i =>
    div_le_div_of_nonneg_right (spur_upper u s.le i) (by positivity)) (spur_major u s)

lemma spur_dir_lower (u : ¬3 ∣ y) (s : 1 < β) :
    spurDirichlet (occupation y) β - spurDirichlet (spurKernel β y) β ≤
      ((β-1)/lapGap y)*spurZeta β := by
  rw [spurDirichlet,spurDirichlet,← (spur_major u s).tsum_sub (spur_series u s),
    spurZeta,spurDirichlet,← tsum_mul_left]
  refine ((spur_major u s).sub (spur_series u s)).tsum_le_tsum ?_
    ((Real.summable_one_div_nat_rpow.mpr s).mul_left _)
  intro i
  rw [← sub_div,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (spur_price u s.le i) (by positivity)

end CollatzConjecture.Ceiling.IntegerTreeResidue

namespace CollatzConjecture.Ceiling.IntegerTreeResidue
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors
open PassageCount (fee_numerator)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


noncomputable def spurProfile (β : ℝ) (y : ℕ) :=
  scale * ((β-1)*spurDirichlet (spurKernel β y) β)

lemma spur_main (u : ¬3 ∣ y) :
    Tendsto (fun β : ℝ => (β-1)*spurDirichlet (occupation y) β)
      (𝓝[>] 1) (𝓝 (rootValue y/scale)) := by
  refine spur_abel ?_ (occupation_nn u)
  have v := (occupation_limit u).div_const scale
  exact v.congr fun n => mul_div_cancel_left₀ _ scale_pos.ne'

lemma spur_cost (y : ℕ) :
    Tendsto (fun β : ℝ => ((β-1)/lapGap y)*((β-1)*spurZeta β))
      (𝓝[>] 1) (𝓝 0) := by
  have v := (((tendsto_id.mono_left (nhdsWithin_le_nhds :
    𝓝[>] (1:ℝ) ≤ 𝓝 1)).sub_const 1).div_const (lapGap y)).mul spur_zeta
  rw [sub_self,zero_div,zero_mul] at v
  exact v

/-- All visits on the actual integer tree, including every lap,
in the limit from exponents strictly larger than one. -/
theorem spur_pole (u : ¬3 ∣ y) :
    Tendsto (fun β => spurProfile β y) (𝓝[>] 1) (𝓝 (rootValue y)) := by
  have d := (spur_main u).sub (spur_cost y)
  rw [sub_zero] at d
  have v : Tendsto (fun β : ℝ => (β-1)*spurDirichlet (spurKernel β y) β)
      (𝓝[>] 1) (𝓝 (rootValue y/scale)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' d (spur_main u) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with β h
      change 1 < β at h
      have g := mul_le_mul_of_nonneg_left (spur_dir_lower u h) (sub_nonneg.mpr h.le)
      linarith only [g]
    filter_upwards [self_mem_nhdsWithin] with β h
    change 1 < β at h
    exact mul_le_mul_of_nonneg_left (spur_dir_upper u h) (sub_nonneg.mpr h.le)
  have t := v.const_mul scale
  rw [mul_div_cancel₀ _ scale_pos.ne'] at t
  exact t

end CollatzConjecture.Ceiling.IntegerTreeResidue

namespace CollatzConjecture.Ceiling.IntegerTreeResidue
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors
open PassageCount (fee_numerator)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


/-- A maximal inequality for unweighted prefixes transfers, with
unchanged constant, to every nonnegative decreasing weight. -/
lemma spur_partial (h : ∀ n : ℕ, ∑ i ∈ Icc 1 n, f i ≤ X*n)
    (w : ℕ → ℝ) (a : ∀ i ≥ 1, 0 ≤ w i) (b : ∀ i ≥ 1, w (i+1) ≤ w i) (n : ℕ) :
    ∑ i ∈ Icc 1 n, w i * f i ≤ X * ∑ i ∈ Icc 1 n, w i := by
  suffices v : ∑ i ∈ Icc 1 n, w i * f i + w (n+1)*(X*n-∑ i ∈ Icc 1 n, f i) ≤
      X * ∑ i ∈ Icc 1 n, w i from
    (le_add_of_nonneg_right (mul_nonneg (a _ (by omega)) (sub_nonneg.mpr (h n)))).trans v
  induction n with
  | zero => simp
  | succ n ih =>
    have c := mul_le_mul_of_nonneg_right (b (n+1) (by omega)) (sub_nonneg.mpr (h (n+1)))
    rw [sum_Icc_succ_top (show 1 ≤ n+1 by omega),Nat.cast_succ] at c
    rw [sum_Icc_succ_top (show 1 ≤ n+1 by omega),sum_Icc_succ_top (show 1 ≤ n+1 by omega),
        sum_Icc_succ_top (show 1 ≤ n+1 by omega),Nat.cast_succ]
    linarith only [c,ih]

lemma spur_prefix_series (f : ℕ → ℝ) (u : f 0 = 0) (v : Summable f) :
    Tendsto (fun n => ∑ i ∈ Icc 1 n, f i) atTop (𝓝 (∑' i, f i)) := by
  refine (v.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr ?_
  intro n
  have g : range (n+1) = insert 0 (Icc 1 n) := by
    ext x
    simp only [mem_insert,mem_range,mem_Icc];omega
  rw [Function.comp_apply,g,sum_insert (by simp),u,zero_add]

lemma spur_translate (s : 1 < β) (h : ∀ n : ℕ, ∑ i ∈ Icc 1 n, f i ≤ X*n)
    (a : Summable fun i : ℕ => f i/(i:ℝ)^β) :
    spurDirichlet f β ≤ X * spurZeta β := by
  have d := Real.summable_one_div_nat_rpow.mpr s
  apply le_of_tendsto_of_tendsto' (spur_prefix_series _ (by simp [Real.zero_rpow
    (by linarith only [s] : β ≠ 0)]) a)
    ((spur_prefix_series _ (by simp [Real.zero_rpow (by linarith only [s] : β ≠ 0)]) d).const_mul X)
  intro n
  have v := spur_partial h (fun i => 1/(i:ℝ)^β) (fun _ _ => by positivity) (fun i p =>
    one_div_le_one_div_of_le (by
      have : 0 < i := by omega
      positivity)
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (Nat.le_succ i)) (by linarith only [s]))) n
  simpa only [one_div,inv_mul_eq_div] using v

end CollatzConjecture.Ceiling.IntegerTreeResidue

namespace CollatzConjecture.Ceiling.IntegerTreeResidue
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors
open PassageCount (fee_numerator)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


lemma spur_initial (p : ∀ n : ℕ, scale * initialMean n f ≤ B) :
    ∀ n : ℕ, ∑ i ∈ Icc 1 n, f i ≤ (B/scale)*n := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl|u
  · simp
  rw [← div_le_iff₀ (by positivity),le_div_iff₀ scale_pos,mul_comm]
  exact p n

lemma spur_profile_nn (s : 1 < β) (y : ℕ) :
    0 ≤ spurProfile β y :=
  mul_nonneg scale_pos.le (mul_nonneg (sub_nonneg.mpr s.le) (spur_dir_pos _ _))

theorem spur_envelope :
    ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, 1 < β → ∀ y : ℕ, ¬3 ∣ y →
      spurProfile β y ≤ B*((β-1)*spurZeta β)*rootValue y := by
  obtain ⟨B,h,v⟩ := maximal_occupation
  refine ⟨B,h,?_⟩
  intro β s y u
  have g := (spur_dir_upper u s).trans
    (spur_translate s (spur_initial (v y u)) (spur_major u s))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g
    (sub_nonneg.mpr s.le)) scale_pos.le).trans_eq ?_
  have c := scale_pos
  field_simp

lemma spur_uniform :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ β in 𝓝[>] (1:ℝ), ∀ y, ¬3 ∣ y →
      spurProfile β y ≤ B*rootValue y := by
  obtain ⟨B,h,v⟩ := spur_envelope
  refine ⟨B*2,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,spur_zeta.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))]
    with β u q y z
  exact (v β u y z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left q.le h.le) (root_nonneg _))

end CollatzConjecture.Ceiling.IntegerTreeResidue

namespace CollatzConjecture.Ceiling.IntegerTreeResidue
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors
open PassageCount (fee_numerator)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


lemma spur_mark (p : VisitTest f) (y : ℕ) :
    Tendsto (fun β => f y*spurProfile β y) (𝓝[>] 1) (𝓝 (f y * rootValue y)) := by
  by_cases u : 3 ∣ y
  · simp [p.1 y u]
  exact (spur_pole u).const_mul _

lemma spur_domination (p : VisitTest f) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ β in 𝓝[>] (1:ℝ), ∀ y,
      ‖f y * spurProfile β y‖ ≤ B * ‖f y * rootValue y‖ := by
  obtain ⟨B,h,v⟩ := spur_uniform
  refine ⟨B,h,?_⟩
  filter_upwards [v,self_mem_nhdsWithin] with β a s y
  by_cases u : 3 ∣ y
  · rw [p.1 _ u,zero_mul,zero_mul,norm_zero,mul_zero]
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (spur_profile_nn s _),
    Real.norm_of_nonneg (root_nonneg _),mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (a y u) (norm_nonneg _)

theorem spur_integral (p : VisitTest f) :
    Tendsto (fun β => ∑' y, f y * spurProfile β y) (𝓝[>] 1)
      (𝓝 (∑' y, f y * rootValue y)) := by
  obtain ⟨B,_,h⟩ := spur_domination p
  exact tendsto_tsum_of_dominated_convergence (p.2.norm.mul_left B) (spur_mark p) h

theorem spur_variation (p : VisitTest f) :
    Tendsto (fun β => ∑' y, ‖f y * spurProfile β y - f y * rootValue y‖)
      (𝓝[>] 1) (𝓝 0) := by
  obtain ⟨B,_,h⟩ := spur_domination p
  have t : Tendsto (fun β => ∑' y, ‖f y * spurProfile β y - f y * rootValue y‖)
      (𝓝[>] 1) (𝓝 (∑' _ : ℕ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((p.2.norm.mul_left B).add p.2.norm) ?_ ?_
    · intro y
      simpa only [sub_self,norm_zero] using ((spur_mark p y).sub_const
        (f y * rootValue y)).norm
    filter_upwards [h] with β v y
    rw [norm_norm]
    exact (norm_sub_le ..).trans (add_le_add_left (v y) _)
  simpa only [tsum_zero] using t

end CollatzConjecture.Ceiling.IntegerTreeResidue

namespace CollatzConjecture.Ceiling.IntegerTreeResidue
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors
open PassageCount (fee_numerator)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open NeighbourSlopeWalk

/-- At time weight one, each actual preimage path carries the
β-th power of the homogeneous affine multiplier. -/
noncomputable def spurWord (β : ℝ) (y x t : ℕ) :=
  ((3:ℝ)^(odds t x)/2^t)^β * flag (T^[t] x=y)

noncomputable def spurTree (β : ℝ) (y : ℕ) :=
  ∑' x : ℕ, ∑' i : ℕ, spurWord β y x i

lemma spur_word_nn (β : ℝ) (y x t : ℕ) : 0 ≤ spurWord β y x t :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (flag_bounds _).1

lemma spur_zero (t : ℕ) : T^[t] 0 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',ih];rfl

lemma spur_word (a : 0 < y) (s : 1 < β) (x i : ℕ) :
    spurWord β y x i = (y:ℝ)^β*((visitAt y x i)^β/(x:ℝ)^β) := by
  by_cases e : T^[i] x=y
  · have b : 0 < x := by
      by_contra! h
      rw [show x=0 by omega,spur_zero] at e
      omega
    have d := fee_numerator x i
    rw [e] at d
    have g : (3:ℝ)^(odds i x)/2^i = y * (pathWeight x i/(x:ℝ)) := by
      field_simp
      linarith only [d]
    rw [spurWord,visitAt,flag_yes e,mul_one,mul_one,g,
      Real.mul_rpow (by positivity) (div_nonneg (path_range ..).1.le (by positivity)),
      Real.div_rpow (path_range ..).1.le (by positivity)]
  rw [spurWord,visitAt,flag_no e,mul_zero,mul_zero,Real.zero_rpow (by linarith only [s]),
    zero_div,mul_zero]

lemma spur_branch (a : 0 < y) (s : 1 < β) (x : ℕ) :
    (∑' i, spurWord β y x i) = (y:ℝ)^β*(spurKernel β y x/(x:ℝ)^β) := by
  simp_rw [spur_word a s]
  rw [tsum_mul_left,tsum_div_const,spurKernel]

theorem spur_tree (a : 0 < y) (s : 1 < β) :
    spurTree β y = (y:ℝ)^β * spurDirichlet (spurKernel β y) β := by
  simp_rw [spurTree,spur_branch a s]
  rw [tsum_mul_left,spurDirichlet]

end CollatzConjecture.Ceiling.IntegerTreeResidue

namespace CollatzConjecture.Ceiling.IntegerTreeResidue
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors
open PassageCount (fee_numerator)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open NeighbourSlopeWalk

theorem spur_tree_unit (u : ¬3 ∣ y) (s : 1 < β) :
    Summable (fun z : ℕ × ℕ => spurWord β y z.1 z.2) := by
  have a : 0 < y := by omega
  rw [summable_prod_of_nonneg (fun _ => spur_word_nn ..)]
  constructor
  · intro x
    simp_rw [spur_word a s]
    exact ((spur_sum u s.le x).div_const _).mul_left _
  simp_rw [spur_branch a s]
  exact (spur_series u s).mul_left _

lemma spur_tree_limit (u : ¬3 ∣ y) :
    Tendsto (fun β : ℝ => scale * ((β-1)*spurTree β y)) (𝓝[>] 1) (𝓝 (traceValue y)) := by
  have a : 0 < y := by omega
  have g : Tendsto (fun β : ℝ => (y:ℝ)^β) (𝓝[>] 1) (𝓝 (y:ℝ)) := by
    simpa only [Real.rpow_one] using (Real.continuousAt_const_rpow
      (show (y:ℝ) ≠ 0 by positivity) (b:=1)).continuousWithinAt.tendsto (s:=Set.Ioi 1)
  refine ((spur_pole u).mul g).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β s
  rw [spurProfile,spur_tree a s]
  ring

lemma spur_zero_root (p : 3 ∣ y) : rootValue y = 0 := by
  have g := (root_limit y).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique g (tendsto_const_nhds.congr fun n => ?_)
  rw [Function.comp_apply,shiftedH,show kk y + (n+1)=kk y+n+1 by omega,h_three _ _ p,zero_div]

lemma spur_cost_zero (p : 3 ∣ y) : traceCost y = 0 := by rw [cost_eq,paid,spur_zero_root p,mul_zero]

end CollatzConjecture.Ceiling.IntegerTreeResidue

namespace CollatzConjecture.Ceiling.IntegerTreeResidue
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors
open PassageCount (fee_numerator)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open NeighbourSlopeWalk

lemma spur_back (a : 3 ∣ y) (e : T x=y) : x=2*y := by
  rcases Nat.even_or_odd x with p|p
  · rw [T,ite_eq_left p] at e
    rw [Nat.even_iff] at p
    omega
  have g := T_odd p
  rw [e] at g
  omega

lemma spur_only (p : 3 ∣ y) (t x : ℕ) (g : T^[t] x=y) :
    x=2^t*y ∧ odds t x=0 := by
  induction t generalizing x with
  | zero => simpa [odds] using g
  | succ t ih =>
    rw [Function.iterate_succ_apply] at g
    obtain ⟨e,b⟩ := ih _ g
    have d := spur_back (y:=2^t*y) (dvd_mul_of_dvd_right p _) e
    rw [odds_succ',pow_succ',mul_assoc]
    change x=2*(2^t*y) ∧ x%2+odds t (T x)=0
    rw [b]
    exact ⟨d,by omega⟩

lemma spur_child (y t : ℕ) : T^[t] (2^t*y)=y := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ',mul_assoc,Function.iterate_succ_apply,T_even,ih]

lemma spur_only_word (p : 3 ∣ y) (β : ℝ) (t x : ℕ) :
    spurWord β y x t = if x=2^t*y then ((1:ℝ)/2^β)^t else 0 := by
  by_cases a : x=2^t*y
  · subst x
    have e := spur_child y t
    rw [ite_eq_left rfl,spurWord,flag_yes e,mul_one,(spur_only p _ _ e).2,pow_zero,
      Real.div_rpow (by norm_num) (by positivity),Real.one_rpow,div_pow,one_pow,
      ← Real.rpow_natCast_mul (by norm_num),← Real.rpow_mul_natCast (by norm_num),mul_comm]
  have g : ¬T^[t] x=y := fun h => a (spur_only p _ _ h).1
  rw [ite_eq_right a,spurWord,flag_no g,mul_zero]

end CollatzConjecture.Ceiling.IntegerTreeResidue

namespace CollatzConjecture.Ceiling.IntegerTreeResidue
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors
open PassageCount (fee_numerator)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open NeighbourSlopeWalk

lemma spur_even (p : 3 ∣ y) (β : ℝ) (t : ℕ) :
    HasSum (fun x => spurWord β y x t) ((1/(2:ℝ)^β)^t) := by
  simp_rw [spur_only_word p]
  exact hasSum_ite_eq _ _

lemma spur_ratio (s : 1 < β) : 1/(2:ℝ)^β < 1 := by
  rw [div_lt_iff₀ (by positivity),one_mul]
  exact Real.one_lt_rpow (by norm_num) (by linarith only [s])

/-- Absolute summability of the full tree. No acyclicity hypothesis. -/
theorem spur_all (_a : 0 < y) (s : 1 < β) :
    Summable (fun z : ℕ × ℕ => spurWord β y z.1 z.2) := by
  by_cases p : 3 ∣ y
  · have g : Summable (fun z : ℕ × ℕ => spurWord β y z.2 z.1) := by
      rw [summable_prod_of_nonneg (fun _ => spur_word_nn ..)]
      refine ⟨fun i => (spur_even p β i).summable,?_⟩
      simp_rw [fun i => (spur_even p β i).tsum_eq]
      exact summable_geometric_of_lt_one (by positivity) (spur_ratio s)
    exact g.prod_symm
  exact spur_tree_unit p s

theorem spur_multiple (a : 0 < y) (p : 3 ∣ y) (s : 1 < β) :
    spurTree β y = (1-1/(2:ℝ)^β)⁻¹ := by
  have g : Summable (Function.uncurry (spurWord β y)) := spur_all a s
  rw [spurTree,← g.tsum_comm]
  simp_rw [fun i => (spur_even p β i).tsum_eq]
  exact (hasSum_geometric_of_lt_one (by positivity) (spur_ratio s)).tsum_eq

/-- At every positive integer the one-sided leading coefficient
is exactly the integer value of the limiting trit table. -/
theorem spur_residue (a : 0 < y) :
    Tendsto (fun β : ℝ => scale * ((β-1)*spurTree β y)) (𝓝[>] 1) (𝓝 (traceValue y)) := by
  by_cases p : 3 ∣ y
  · have v : ContinuousAt (fun β : ℝ => scale * ((β-1)*(1-1/(2:ℝ)^β)⁻¹)) 1 := by
      have c : (1:ℝ) - 1/(2:ℝ)^(1:ℝ) ≠ 0 := by norm_num
      fun_prop (disch := first | exact c | positivity)
    have w := v.continuousWithinAt.tendsto (s:=Set.Ioi 1)
    rw [traceValue,spur_zero_root p,zero_mul]
    simp only [sub_self,zero_mul,mul_zero] at w
    refine w.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β s
    rw [spur_multiple a p s]
  exact spur_tree_limit p

end CollatzConjecture.Ceiling.IntegerTreeResidue

namespace CollatzConjecture.Ceiling.IntegerTreeResidue
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors
open PassageCount (fee_numerator)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


lemma spur_scale (a : 0 < y) (s : 1 < β) :
    spurProfile β y = scale*((β-1)*(spurTree β y/(y:ℝ)^β)) := by
  rw [spurProfile,spur_tree a s,mul_div_cancel_left₀ _ (by positivity)]

lemma spur_profile_three (a : 0 < y) (p : 3 ∣ y) (s : 1 < β) :
    spurProfile β y ≤ scale*((β-1)*(2/(y:ℝ)^β)) := by
  have g : (2:ℝ) ≤ 2^β := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) s.le
  have d : 1/(2:ℝ)^β ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) g
  have v : (1-1/(2:ℝ)^β)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith only [d])]
    linarith only [d]
  rw [spur_scale a s,spur_multiple a p s]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right v (by positivity)) (sub_nonneg.mpr s.le)) scale_pos.le

lemma spur_profile_limit (a : 0 < y) :
    Tendsto (fun β => spurProfile β y) (𝓝[>] 1) (𝓝 (rootValue y)) := by
  have g : Tendsto (fun β : ℝ => (y:ℝ)^β) (𝓝[>] 1) (𝓝 (y:ℝ)) := by
    simpa only [Real.rpow_one] using (Real.continuousAt_const_rpow
      (show (y:ℝ) ≠ 0 by positivity) (b:=1)).continuousWithinAt.tendsto (s:=Set.Ioi 1)
  have v := (spur_residue a).div g (by positivity)
  rw [traceValue,mul_div_cancel_right₀ _ (by positivity)] at v
  refine v.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β s
  rw [Pi.div_apply,spur_scale a s,mul_div_assoc,mul_div_assoc]

noncomputable def spurLoss (β : ℝ) (y : ℕ) := (1-factor y)*spurProfile β y

lemma spur_loss_limit (y : ℕ) :
    Tendsto (fun β => spurLoss β y) (𝓝[>] 1) (𝓝 (traceCost y)) := by
  rw [cost_eq,paid]
  rcases Nat.eq_zero_or_pos y with rfl|a
  · simp [spurLoss,factor]
  exact (spur_profile_limit a).const_mul _

end CollatzConjecture.Ceiling.IntegerTreeResidue

namespace CollatzConjecture.Ceiling.IntegerTreeResidue
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors
open PassageCount (fee_numerator)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


lemma spur_loss_nn (s : 1 < β) (y : ℕ) :
    0 ≤ spurLoss β y :=
  mul_nonneg (sub_nonneg.mpr (factor_le _)) (spur_profile_nn s _)

lemma spur_fee (a : 0 < y) : 1-factor y ≤ 1/(y:ℝ) := by
  have v : (0:ℝ) < y := by positivity
  rw [factor]
  split
  · have g : (1:ℝ) - 3*y/(3*y+1) = 1/(3*y+1) := by field_simp;ring
    rw [g]
    exact one_div_le_one_div_of_le v (by linarith only [v])
  rw [sub_self]
  positivity

lemma spur_loss_three (p : 3 ∣ y) (s : 1 < β) (t : β ≤ 2) :
    spurLoss β y ≤ 2*scale*(1/(y:ℝ)^2) := by
  rcases Nat.eq_zero_or_pos y with rfl|a
  · simp [spurLoss,factor]
  have z : (1:ℝ) ≤ y := by exact_mod_cast a
  have g : (y:ℝ) ≤ (y:ℝ)^β := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le z s.le
  have v := (spur_profile_three a p s).trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (by positivity) (show β-1 ≤ 1 by linarith only [t])) scale_pos.le)
  have w := v.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num)
    (by positivity) g) scale_pos.le)
  exact (mul_le_mul (spur_fee a) w (spur_profile_nn s y) (by positivity)).trans_eq (by ring)

lemma spur_loss_major :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ β in 𝓝[>] (1:ℝ), ∀ y, spurLoss β y ≤
      B*traceCost y+2*scale*(1/(y:ℝ)^2) := by
  obtain ⟨B,h,v⟩ := spur_uniform
  refine ⟨B,h,?_⟩
  filter_upwards [v,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with β a s t y
  by_cases p : 3 ∣ y
  · rw [spur_cost_zero p,mul_zero,zero_add]
    exact spur_loss_three p s t.le
  have d := scale_pos
  refine (le_add_of_le_of_nonneg ?_ (by positivity))
  rw [spurLoss,cost_eq,paid,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (a y p) (sub_nonneg.mpr (factor_le _))

end CollatzConjecture.Ceiling.IntegerTreeResidue

namespace CollatzConjecture.Ceiling.IntegerTreeResidue
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors
open PassageCount (fee_numerator)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


lemma spur_enough :
    ∃ r : ℕ → ℝ, Summable r ∧ ∀ᶠ β in 𝓝[>] (1:ℝ), ∀ y, ‖spurLoss β y‖ ≤ r y := by
  obtain ⟨B,_,h⟩ := spur_loss_major
  refine ⟨_,(trace_cost_sum.mul_left B).add
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (2*scale)),?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with β a s y
  rw [Real.norm_of_nonneg (spur_loss_nn s _)]
  exact a y

/-- All tree losses jointly, including the multiples of three. -/
theorem spur_total_variation :
    Tendsto (fun β => ∑' y, ‖spurLoss β y - traceCost y‖)
      (𝓝[>] 1) (𝓝 0) := by
  obtain ⟨r,a,h⟩ := spur_enough
  have t : Tendsto (fun β => ∑' y, ‖spurLoss β y - traceCost y‖)
      (𝓝[>] 1) (𝓝 (∑' _ : ℕ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (a.add trace_cost_sum.norm) ?_ ?_
    · intro y
      simpa only [sub_self,norm_zero] using ((spur_loss_limit y).sub_const (traceCost y)).norm
    filter_upwards [h] with β v y
    rw [norm_norm]
    exact (norm_sub_le ..).trans (add_le_add_left (v y) _)
  simpa only [tsum_zero] using t

theorem spur_total :
    Tendsto (fun β => ∑' y, spurLoss β y) (𝓝[>] 1) (𝓝 (scale-netLimit)) := by
  obtain ⟨r,a,h⟩ := spur_enough
  rw [← trace_total,add_sub_cancel_right]
  exact tendsto_tsum_of_dominated_convergence a spur_loss_limit h

theorem spur_portion (P : ℕ → Prop) :
    Tendsto (fun β => portion P (spurLoss β)) (𝓝[>] 1) (𝓝 (portion P traceCost)) := by
  obtain ⟨r,a,h⟩ := spur_enough
  refine tendsto_tsum_of_dominated_convergence a
    (fun y => (spur_loss_limit y).const_mul _) ?_
  filter_upwards [h] with β v y
  rw [norm_mul,Real.norm_of_nonneg (flag_bounds _).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (flag_bounds _).2).trans (v y)

end CollatzConjecture.Ceiling.IntegerTreeResidue

namespace CollatzConjecture.Ceiling.IntegerTreeResidue
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors
open PassageCount (fee_numerator)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


lemma spur_home_mass (p : DensityList f) :
    portion ReachesOne traceCost = scale*f 1 := by
  have g : NeedsVisit 2 ReachesOne := by
    intro x h
    obtain ⟨i,e⟩ := (settled_eventually x).exists
    have d := e.mpr h
    exact ⟨i,by unfold Settled at d;omega⟩
  have t : Tendsto (positiveStartsFraction ReachesOne) atTop (𝓝 (f 1)) := p 1
  have l : ∀ x, ReachesOne (T x) = ReachesOne x := fun x => propext (shortcut_one x 1).symm
  have v := finite_visit_trace g (R:=0) (fun x _ => iff_of_eq (l x)) t
  simpa only [edgeToll,l,sub_self,zero_mul,sum_const_zero,sub_zero] using v

noncomputable def spurHome (β : ℝ) (n : ℕ) :=
  ∑' y, flag (Settled n y)*spurLoss β y

theorem spur_home (p : DensityList f) (n : ℝ → ℕ)
    (q : Tendsto n (𝓝[>] 1) atTop) :
    Tendsto (fun β => spurHome β (n β)) (𝓝[>] 1) (𝓝 (scale*f 1)) := by
  obtain ⟨r,a,h⟩ := spur_enough
  rw [← spur_home_mass p]
  unfold spurHome portion
  refine tendsto_tsum_of_dominated_convergence a ?_ ?_
  · intro y
    refine ((spur_loss_limit y).const_mul (flag (ReachesOne y))).congr' ?_
    filter_upwards [q.eventually (settled_eventually y)] with β e
    change Settled (n β) y ↔ ReachesOne y at e
    rw [e]
  filter_upwards [h] with β v y
  rw [norm_mul,Real.norm_of_nonneg (flag_bounds _).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (flag_bounds _).2).trans (v y)

theorem spur_balance (p : DensityList f) (n : ℝ → ℕ)
    (q : Tendsto n (𝓝[>] 1) atTop) :
    Tendsto (fun β => (∑' y, spurLoss β y) - spurHome β (n β)) (𝓝[>] 1)
      (𝓝 (scale*(1-f 1)-netLimit)) := by
  rw [show scale*(1-f 1)-netLimit = (scale-netLimit)-scale*f 1 by ring]
  exact spur_total.sub (spur_home p n q)

end CollatzConjecture.Ceiling.IntegerTreeResidue

namespace CollatzConjecture.Ceiling.IntegerTreeResidue
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors
open PassageCount (fee_numerator)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


theorem spur_escape :
    Tendsto (fun β => ∑' y, spurLoss β y) (𝓝[>] 1) (𝓝 scale) ↔ NoDivergentOrbit := by
  constructor
  · intro h x _
    have c := tendsto_nhds_unique spur_total h
    by_contra v
    linarith only [c,net_pos v]
  intro u
  simpa only [net_zero u,sub_zero] using spur_total

theorem spur_sign (p : DensityList f) (n : ℝ → ℕ)
    (q : Tendsto n (𝓝[>] 1) atTop) (k : 16 ≤ K)
    (h : ∃ᶠ β in 𝓝[>] (1:ℝ), 2*branches K*(scale-spurHome β (n β))^2 ≤ scale^2) :
    targetExcess K f ≤ 0 := by
  apply certified_by_density p k
  have t := (((spur_home p n q).const_sub scale).pow 2).const_mul (2*(branches K:ℝ))
  have a : 2*branches K*(scale-scale*f 1)^2 ≤ scale^2 := by
    by_contra! e
    obtain ⟨_,u,v⟩ := (h.and_eventually (t.eventually (lt_mem_nhds e))).exists
    exact u.not_gt v
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos scale_pos)
  rw [one_mul]
  exact le_trans (le_of_eq (by ring)) a

theorem spur_criterion (n : ℝ → ℕ) (q : Tendsto n (𝓝[>] 1) atTop) :
    Tendsto (fun β => spurHome β (n β)) (𝓝[>] 1) (𝓝 scale) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
  obtain ⟨f,p⟩ := density_list
  constructor
  · intro h
    have a : f 1 = 1 := by
      have g := tendsto_nhds_unique (spur_home p n q) h
      exact mul_left_cancel₀ scale_pos.ne' (g.trans (mul_one scale).symm)
    apply (target_test p).mp
    intro K
    have g : 16 ≤ max K 16 := le_max_right ..
    exact sub_nonpos.mp ((excess_mono_list f (le_max_left K 16)).trans
      (certified_by_density p g (by rw [a];norm_num)))
  intro u
  have a : f 1 = 1 := by
    refine tendsto_nhds_unique (p 1) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with m b
    have g : ∀ i : ℕ, reachesTarget 1 (i+1) := fun i => u _ (by omega)
    simp [predecessorFraction,positiveStartsFraction,g,b.ne']
  simpa only [a,mul_one] using spur_home p n q

end CollatzConjecture.Ceiling.IntegerTreeResidue
