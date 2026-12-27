import Collatz.Community.Ledger.SameDateAgreement
import Collatz.Community.Ledger.FiniteReturnAgreement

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
# First-hit differences for a uniform and a reciprocal start

Builds on FirstHitGaussian and the same-date and finite-return
agreement files. Uses the trit and density modules of jtsonis based
on work of Lech Mazur, and Eric Hou's progression method n-a8a4989b01.

* bay_gap_limit. For any fixed finite odd target set of hitting
  density rho, take two independent starts in [1,2^m] and [0,W)
  with 2^m <= W <= 6*2^m. The fraction in which both hit and the
  second hit time is later by at most floor(delta sqrt(m)) tends
  to rho^2 times the standard normal mass in (0,delta/bayScale].
  Here bayScale is sqrt(2) times the one-hit width at log 2.
* bay_mixed. For the second start in [2^m,3*2^m) with weights 1/y
  the limit picks up exactly log 3, by partial summation.
* bay_derivative and bay_slope_eq. The resulting profile has right
  derivative rho^2 log(3)/(2 sqrt(pi) gullWidth) at zero.

This is a macroscopic limit for actual first-hit gaps. Passing
to one-date agreement on a common ray needs a further argument.
-/

namespace CollatzConjecture.Ceiling.FirstHitDifferences
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

variable {W₀ : ℕ → ℕ} {a₀ b₀ : ℕ → ℝ} {ν₀ : ℕ → ℂ}
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The second cutoff may vary by any factor in [1,6]. -/
def BaySize (W₀ : ℕ → ℕ) := ∀ m : ℕ, 2^m ≤ W₀ m ∧ W₀ m ≤ 6*2^m

lemma bay_top (h : BaySize W₀) : Tendsto W₀ atTop atTop :=
  tendsto_atTop_mono (fun m => (h m).1) gull_infinite

noncomputable def bayHeight (m : ℕ) := Real.log ↑(2^m:ℕ)
noncomputable def bayShift (W₀ : ℕ → ℕ) (m : ℕ) := Real.log (W₀ m)-bayHeight m

lemma bay_height : Tendsto bayHeight atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp gull_infinite)

lemma bay_shift (h : BaySize W₀) (m : ℕ) : |bayShift W₀ m| ≤ 5 := by
  obtain ⟨p,q⟩ := h m
  have v := Real.log_le_log (by positivity : 0 < (↑(2^m:ℕ):ℝ)) (Nat.cast_le.mpr p)
  have f : 0 < W₀ m := lt_of_lt_of_le (by positivity) p
  have t := Real.log_le_log (by positivity : (0:ℝ) < W₀ m) (Nat.cast_le.mpr q)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),Nat.cast_ofNat] at t
  rw [bayShift,bayHeight,abs_of_nonneg (sub_nonneg.mpr v)]
  have l : Real.log 6 ≤ 5 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]
  linarith only [t,l]

lemma bay_zero (h : BaySize W₀) (u : Tendsto a₀ atTop (𝓝 0)) :
    Tendsto (fun m => a₀ m * bayShift W₀ m) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a:=fun m => |a₀ m| * 5) (fun m => ?_) ?_
  · rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (bay_shift h m) (abs_nonneg _)
  simpa only [abs_zero,zero_mul] using u.abs.mul_const 5

lemma bay_wave (h : BaySize W₀) (u : Tendsto a₀ atTop (𝓝 0))
    (v : Tendsto b₀ atTop (𝓝 0)) :
    Tendsto (fun m => harborWave (a₀ m) (b₀ m) (bayShift W₀ m)) atTop (𝓝 1) := by
  have w : Tendsto (fun m => harborRate (b₀ m)) atTop (𝓝 0) := by
    simpa [harborRate] using (v.pow 2).div_const (2*scale)
  have t := (((Complex.continuous_ofReal.tendsto _).comp (bay_zero h u)).mul_const
    Complex.I).sub ((Complex.continuous_ofReal.tendsto _).comp (bay_zero h w))
  simpa only [harborWave,Function.comp_def,Complex.ofReal_mul,Complex.ofReal_zero,
    zero_mul,sub_zero,Complex.exp_zero] using t.cexp

end CollatzConjecture.Ceiling.FirstHitDifferences

namespace CollatzConjecture.Ceiling.FirstHitDifferences
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

variable {W₀ : ℕ → ℕ} {a₀ b₀ : ℕ → ℝ} {ν₀ : ℕ → ℂ}
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

lemma bay_split (ξ θ u v : ℝ) :
    harborWave ξ θ v = harborWave ξ θ u * harborWave ξ θ (v-u) := by
  unfold harborWave
  rw [← Complex.exp_add,Complex.ofReal_sub]
  ring_nf

lemma bay_match (S : Finset ℕ) (α ρ X Y : ℝ) (u : 0 < X) :
    ‖harborAverage (harborTest S α 0 X) Y -
      ((ρ:ℂ)*↑(Real.exp (-(α^2/2)))) *
        harborWave (harborXi α 0 X) (harborTheta α 0 X) (Y-X)‖ =
      harborError (harborAverage (harborMark S (harborXi α 0 X) (harborTheta α 0 X)))
        ρ (harborXi α 0 X) (harborTheta α 0 X) Y := by
  have t := harbor_center α 0 u
  rw [add_zero] at t
  rw [← t,harborError,bay_split _ _ X Y]
  simp only [harborAverage,harbor_test,← sum_mul]
  rw [← div_mul_eq_mul_div]
  rw [show ∀ z a b c : ℂ, z*(a*b)*c=z*(a*c)*b from fun _ _ _ _ => by ring,
    ← sub_mul,norm_mul,harbor_norm,mul_one]

noncomputable def bayPrefix (S : Finset ℕ) (α : ℝ) (m M : ℕ) :=
  (∑ y ∈ range M, harborTest S α 0 (bayHeight m) y)/(M:ℂ)

lemma bay_prefix (h : BaySize W₀) (s : AshSet S)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (α : ℝ) :
    Tendsto (fun m => bayPrefix S α m (W₀ m)) atTop (𝓝 ((ρ:ℂ)*↑(Real.exp (-(α^2/2))))) := by
  let ξ := fun m => harborXi α 0 (bayHeight m)
  let θ := fun m => harborTheta α 0 (bayHeight m)
  let Z := (ρ:ℂ)*↑(Real.exp (-(α^2/2)))
  have v : Tendsto ξ atTop (𝓝 0) := by
    simpa only [ξ,harborXi,Function.comp_def,mul_zero] using
      (harbor_root_limit.comp bay_height).const_mul (α/(Real.log 3/2)+0/harborLeft)
  have w : Tendsto θ atTop (𝓝 0) := by
    simpa only [θ,harborTheta,Function.comp_def,mul_zero] using
      (harbor_root_limit.comp bay_height).const_mul (α+0)
  have e : Tendsto (fun m => Real.log (W₀ m)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (bay_top h))
  have g := (harbor_law s a).limit e v w
  have t := (bay_wave h v w).const_mul Z
  rw [mul_one] at t
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  filter_upwards [bay_height.eventually (eventually_gt_atTop 0),
    g.eventually (gt_mem_nhds (half_pos p)),Metric.tendsto_nhds.mp t _ (half_pos p)] with m b d r
  have i : 0 < W₀ m := lt_of_lt_of_le (by positivity) (h m).1
  have l := bay_match S α ρ (bayHeight m) (Real.log (W₀ m)) b
  rw [harborAverage,Real.exp_log (by positivity),Nat.floor_natCast,
    Complex.ofReal_natCast] at l
  refine (dist_triangle _ (Z*harborWave (ξ m) (θ m) (bayShift W₀ m)) _).trans_lt ?_
  nth_rw 1 [← add_halves ε]
  refine add_lt_add ?_ r
  rw [dist_eq_norm]
  exact l.trans_lt d

end CollatzConjecture.Ceiling.FirstHitDifferences

namespace CollatzConjecture.Ceiling.FirstHitDifferences
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

variable {W₀ : ℕ → ℕ} {a₀ b₀ : ℕ → ℝ} {ν₀ : ℕ → ℂ}
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Hits indexed by a start at y, to match the harmonic sum over
a half-open interval. A zero start never hits an odd target. -/
noncomputable def bayHits (S : Finset ℕ) (M : ℕ) := (range M).filter (AshReach S)

noncomputable def bayPairs (S : Finset ℕ) (m M : ℕ) := (harborHits S (2^m)) ×ˢ (bayHits S M)

noncomputable def bayDensity (S : Finset ℕ) (m M : ℕ) :=
  ((bayPairs S m M).card:ℝ) / (↑(2^m:ℕ)*M)

noncomputable def bayPoint (S : Finset ℕ) (m : ℕ) (z : ℕ × ℕ) :=
  (harborTime (bayHeight m) (cedarTime S z.2)
    - harborTime (bayHeight m) (cedarTime S (z.1+1)))/√2

noncomputable def bayChar (S : Finset ℕ) (m M : ℕ) (t : ℝ) :=
  (∑ z ∈ bayPairs S m M, harborPhase (t * bayPoint S m z))/(↑(2^m:ℕ)*M:ℂ)

lemma bay_product (S : Finset ℕ) (m M : ℕ) (t : ℝ) :
    bayChar S m M t = harborEmpirical S (-(t/√2)) 0 (2^m) * bayPrefix S (t/√2) m M := by
  rw [bayChar,bayPairs,sum_product,harborEmpirical,bayPrefix,div_mul_div_comm,sum_mul_sum]
  congr 1
  simp only [harborHits,bayHits,sum_filter,harborTest]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : AshReach S (x+1)
  · rw [ite_eq_left a]
    refine sum_congr rfl fun y _ => ?_
    by_cases b : AshReach S y
    · simp only [ite_eq_left a,ite_eq_left b,← harbor_add,zero_mul,add_zero,bayPoint,bayHeight]
      congr 1
      ring
    simp [b]
  simp [a]

theorem bay_characteristic (h : BaySize W₀) (s : AshSet S)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (t : ℝ) :
    Tendsto (fun m => bayChar S m (W₀ m) t) atTop
      (𝓝 ((ρ:ℂ)^2 * ↑(Real.exp (-(t^2/2))))) := by
  have b := ((harbor_joint s a (-(t/√2)) 0).comp gull_infinite).mul (bay_prefix h s a (t/√2))
  have v : (t/√2)^2 = t^2/2 := by rw [div_pow,Real.sq_sqrt (by norm_num)]
  rw [add_zero,neg_sq,v,mul_mul_mul_comm,← sq (ρ:ℂ),← Complex.ofReal_mul,← Real.exp_add,
    show -(t^2/2/2)+-(t^2/2/2)=-(t^2/2) by ring] at b
  exact b.congr fun m => (bay_product ..).symm

lemma bay_zero_time (S : Finset ℕ) (m M : ℕ) :
    (bayChar S m M 0).re = bayDensity S m M := by
  have e : bayChar S m M 0 = (bayDensity S m M:ℂ) := by
    simp [bayChar,harborPhase,bayDensity]
  rw [e,Complex.ofReal_re]

lemma bay_density (h : BaySize W₀) (s : AshSet S)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) :
    Tendsto (fun m => bayDensity S m (W₀ m)) atTop (𝓝 (ρ^2)) := by
  have e := bay_characteristic h s a 0
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,neg_zero,Real.exp_zero,
    Complex.ofReal_one,mul_one,← Complex.ofReal_pow] at e
  have b := (Complex.continuous_re.tendsto _).comp e
  rw [Complex.ofReal_re] at b
  exact b.congr fun m => bay_zero_time ..

end CollatzConjecture.Ceiling.FirstHitDifferences

namespace CollatzConjecture.Ceiling.FirstHitDifferences
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

variable {W₀ : ℕ → ℕ} {a₀ b₀ : ℕ → ℝ} {ν₀ : ℕ → ℂ}
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Conditional empirical distribution on a finite sample. An empty
sample may be assigned any probability law, here the atom at zero. -/
noncomputable def bayProb (A : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℝ) : ProbabilityMeasure ℝ :=
  if h : 0 < A.card then
    ⟨(A.card:ℝ≥0∞)⁻¹ • ∑ x ∈ A, Measure.dirac (f x), by
      refine ⟨?_⟩
      rw [smul_apply,sum_apply]
      simp only [measure_univ,sum_const,nsmul_eq_mul,mul_one,smul_eq_mul]
      exact ENNReal.inv_mul_cancel (by positivity) (by simp)⟩
  else ⟨Measure.dirac 0, by infer_instance⟩

lemma bay_char {A : Finset (ℕ × ℕ)} (h : 0 < A.card) (f : ℕ × ℕ → ℝ) (t : ℝ) :
    charFun (bayProb A f : Measure ℝ) t =
      (∑ x ∈ A, harborPhase (t*f x))/(A.card:ℂ) := by
  erw [bayProb,dite_eq_left h,charFun_apply_real]
  change (∫ x : ℝ, Complex.exp (↑t * ↑x * Complex.I)
    ∂((A.card:ℝ≥0∞)⁻¹ • ∑ x ∈ A, Measure.dirac (f x))) = _
  rw [integral_smul_measure,integral_finsetSum_measure (μ:=fun x => Measure.dirac (f x))
    (f:=fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I)) (s:=A)
    (fun _ _ => integrable_dirac (by simp)),
    ENNReal.toReal_inv,ENNReal.toReal_natCast,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast,inv_mul_eq_div]
  simp only [integral_dirac,harborPhase,Complex.ofReal_mul]

lemma bay_cumulative {A : Finset (ℕ × ℕ)} (h : 0 < A.card) (f : ℕ × ℕ → ℝ) (t : ℝ) :
    ((bayProb A f : Measure ℝ) (Set.Iic t)).toReal =
      ((A.filter fun x => f x ≤ t).card:ℝ)/A.card := by
  erw [bayProb,dite_eq_left h]
  change (((A.card:ℝ≥0∞)⁻¹ • ∑ x ∈ A, Measure.dirac (f x)) (Set.Iic t)).toReal = _
  rw [smul_apply,sum_apply]
  have z (x : ℕ × ℕ) : Measure.dirac (f x) (Set.Iic t) =
      if f x ≤ t then (1:ℝ≥0∞) else 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iic]
    simp [Set.indicator]
  simp only [z,sum_boole,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,inv_mul_eq_div]

end CollatzConjecture.Ceiling.FirstHitDifferences

namespace CollatzConjecture.Ceiling.FirstHitDifferences
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

variable {W₀ : ℕ → ℕ} {a₀ b₀ : ℕ → ℝ} {ν₀ : ℕ → ℂ}
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable def bayLaw (S : Finset ℕ) (W₀ : ℕ → ℕ) (m : ℕ) :=
  bayProb (bayPairs S m (W₀ m)) (bayPoint S m)

lemma bay_occupied (h : BaySize W₀) (s : AshSet S)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (p : 0 < ρ) :
    ∀ᶠ m : ℕ in atTop, 0 < (bayPairs S m (W₀ m)).card := by
  filter_upwards [(bay_density h s a).eventually (lt_mem_nhds (by positivity : 0 < ρ^2))]
    with m b
  by_contra! e
  have v : (bayPairs S m (W₀ m)).card = 0 := by omega
  simp [bayDensity,v] at b

lemma bay_ratio (h : BaySize W₀) (g : 0 < (bayPairs S m (W₀ m)).card) (t : ℝ) :
    charFun (bayLaw S W₀ m : Measure ℝ) t =
    bayChar S m (W₀ m) t / (bayDensity S m (W₀ m):ℂ) := by
  have b : 0 < W₀ m := lt_of_lt_of_le (by positivity) (h m).1
  have z : (↑(2^m:ℕ)*(W₀ m):ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by positivity)) (Nat.cast_ne_zero.mpr b.ne')
  rw [bayLaw,bay_char g,bayChar,bayDensity,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_natCast,Complex.ofReal_natCast,div_div_div_cancel_right₀ z]

lemma bay_weak (h : BaySize W₀) (s : AshSet S)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (p : 0 < ρ) :
    Tendsto (bayLaw S W₀) atTop (𝓝 harborNormal) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  have z : ((ρ^2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have v := (bay_characteristic h s a t).div
    ((Complex.continuous_ofReal.tendsto _).comp (bay_density h s a)) z
  rw [← Complex.ofReal_pow,mul_div_cancel_left₀ _ z] at v
  rw [harbor_standard]
  refine v.congr' ?_
  filter_upwards [bay_occupied h s a p] with m d
  exact (bay_ratio h d _).symm

noncomputable def bayCDF (S : Finset ℕ) (m M : ℕ) (t : ℝ) :=
  (((bayPairs S m M).filter (fun z => bayPoint S m z ≤ t)).card:ℝ) /
    (↑(2^m:ℕ)*M)

lemma bay_cdf_pos (h : BaySize W₀) (s : AshSet S)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (p : 0 < ρ) (t : ℝ) :
    Tendsto (fun m => bayCDF S m (W₀ m) t) atTop (𝓝 (ρ^2*harborPhi t)) := by
  have g := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (bay_weak h s a p) (harbor_boundary t)
  have f := (ENNReal.tendsto_toReal (measure_ne_top (harborNormal : Measure ℝ) _)).comp g
  refine ((bay_density h s a).mul f).congr' ?_
  filter_upwards [bay_occupied h s a p] with m d
  simp only [Function.comp_apply,bayLaw,bay_cumulative d,bayCDF,bayDensity]
  have z : ((bayPairs S m (W₀ m)).card:ℝ) ≠ 0 := by positivity
  field_simp

end CollatzConjecture.Ceiling.FirstHitDifferences

namespace CollatzConjecture.Ceiling.FirstHitDifferences
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

variable {W₀ : ℕ → ℕ} {a₀ b₀ : ℕ → ℝ} {ν₀ : ℕ → ℂ}
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Width of the difference of two clocks in units of sqrt(m). -/
noncomputable def bayScale := √2*gullWidth
lemma bay_scale : 0 < bayScale := mul_pos (by positivity) gull_width

lemma bay_time (u : 0 < m) (j : ℕ) :
    harborTime (bayHeight m) j * (gullWidth*√(m:ℝ)) = (j:ℝ)-gullCenter*m := by
  have p := scale_pos
  have a := Real.log_pos (by norm_num : (1:ℝ) < 3)
  have b : 0 < harborRoot (Real.log 2) :=
    Real.sqrt_pos.mpr (div_pos p (Real.log_pos (by norm_num)))
  have e : 0 < √(m:ℝ) := by positivity
  rw [bayHeight,harborTime,gull_root u,Nat.cast_pow,
    Nat.cast_ofNat,Real.log_pow,gullCenter,gullWidth]
  field_simp

lemma bay_point (u : 0 < m) (S : Finset ℕ) (x y : ℕ) :
    bayPoint S m (x,y) * (bayScale*√(m:ℝ)) =
    (cedarTime S y:ℝ) - (cedarTime S (x+1):ℝ) := by
  rw [bayPoint,bayScale,mul_assoc (√2),← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  dsimp only
  rw [sub_mul,bay_time u,bay_time u]
  ring

def BayGap (S : Finset ℕ) (n x y : ℕ) :=
  cedarTime S x < cedarTime S y ∧ cedarTime S y ≤ cedarTime S x+n

lemma bay_gap (u : 0 < m) (S : Finset ℕ) (v : 0 ≤ δ) (x y : ℕ) :
    0 < bayPoint S m (x,y) ∧ bayPoint S m (x,y) ≤ δ/bayScale ↔
      BayGap S (duneSlots m δ) (x+1) y := by
  have p := bay_scale
  have z : 0 < bayScale * √(m:ℝ) := by positivity
  rw [← mul_lt_mul_iff_left₀ z,← mul_le_mul_iff_left₀ z,zero_mul,bay_point u,
    ← mul_assoc,div_mul_cancel₀ _ p.ne',sub_pos,Nat.cast_lt]
  unfold BayGap
  by_cases a : cedarTime S (x+1) < cedarTime S y
  · have b : cedarTime S (x+1) ≤ cedarTime S y := a.le
    rw [← Nat.cast_sub b,← Nat.le_floor_iff (by positivity)]
    unfold duneSlots
    omega
  simp [a]

end CollatzConjecture.Ceiling.FirstHitDifferences

namespace CollatzConjecture.Ceiling.FirstHitDifferences
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

variable {W₀ : ℕ → ℕ} {a₀ b₀ : ℕ → ℝ} {ν₀ : ℕ → ℂ}
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

lemma bay_cdf (h : BaySize W₀) (s : AshSet S)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (t : ℝ) :
    Tendsto (fun m => bayCDF S m (W₀ m) t) atTop (𝓝 (ρ^2*harborPhi t)) := by
  have p : 0 ≤ ρ := ge_of_tendsto' a (fun n => by unfold positiveStartsFraction;positivity)
  rcases p.eq_or_lt with z|z
  · have f := bay_density h s a
    subst ρ
    rw [zero_pow (by decide : 2 ≠ 0)] at f ⊢
    rw [zero_mul]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds f ?_ ?_
    · intro m
      unfold bayCDF
      positivity
    intro m
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)
  exact bay_cdf_pos h s a z t

noncomputable def bayRate (S : Finset ℕ) (m M : ℕ) (δ : ℝ) :=
  (((bayPairs S m M).filter (fun z =>
    BayGap S (duneSlots m δ) (z.1+1) z.2)).card:ℝ) / (↑(2^m:ℕ)*M)

lemma bay_rate (u : 0 < m) (v : 0 ≤ δ) (S : Finset ℕ) (M : ℕ) :
    bayRate S m M δ = bayCDF S m M (δ/bayScale) - bayCDF S m M 0 := by
  let V := fun t => (bayPairs S m M).filter (fun z => bayPoint S m z ≤ t)
  have f : V 0 ⊆ V (δ/bayScale) := by
    intro z h
    obtain ⟨p,q⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨p,q.trans (div_nonneg v bay_scale.le)⟩
  have g : (bayPairs S m M).filter (fun z =>
      BayGap S (duneSlots m δ) (z.1+1) z.2) = V (δ/bayScale) \ V 0 := by
    ext ⟨x,y⟩
    rw [Finset.mem_sdiff]
    simp only [V,mem_filter,← bay_gap u S v,← not_le (a:=bayPoint S m (x,y)) (b:=0)]
    tauto
  rw [bayRate,g,card_sdiff_of_subset f,Nat.cast_sub (card_le_card f),sub_div]
  rfl

noncomputable def bayProfile (δ : ℝ) := harborPhi (δ/bayScale) - harborPhi 0

/-- The factor ρ² retains the unconditional probability of two
hits. The window has open lower endpoint at equal dates. -/
theorem bay_gap_limit (h : BaySize W₀) (s : AshSet S)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (v : 0 ≤ δ) :
    Tendsto (fun m => bayRate S m (W₀ m) δ) atTop (𝓝 (ρ^2*bayProfile δ)) := by
  rw [bayProfile,mul_sub]
  exact ((bay_cdf h s a _).sub (bay_cdf h s a 0)).congr'
    ((eventually_gt_atTop 0).mono (fun m l => (bay_rate l v S (W₀ m)).symm))

end CollatzConjecture.Ceiling.FirstHitDifferences

namespace CollatzConjecture.Ceiling.FirstHitDifferences
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

variable {W₀ : ℕ → ℕ} {a₀ b₀ : ℕ → ℝ} {ν₀ : ℕ → ℂ}
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- A limit for every sequence of bounded height ratios is uniform
over all those integer endpoints. -/
lemma bay_uniform {f : ℕ → ℕ → ℝ}
    (a : ∀ W, BaySize W → Tendsto (fun m => f m (W m)) atTop (𝓝 ρ)) (e : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2^m ≤ n → n ≤ 6*2^m → |f m n-ρ| ≤ ε := by
  have b (m : ℕ) : ∃ n : ℕ, (2^m ≤ n ∧ n ≤ 6*2^m) ∧
      (|f m n-ρ| ≤ ε → ∀ j : ℕ, 2^m ≤ j → j ≤ 6*2^m → |f m j-ρ| ≤ ε) := by
    by_cases h : ∀ j : ℕ, 2^m ≤ j → j ≤ 6*2^m → |f m j-ρ| ≤ ε
    · exact ⟨2^m,⟨le_rfl,by omega⟩,fun _ => h⟩
    push Not at h
    obtain ⟨n,u,v,w⟩ := h
    exact ⟨n,⟨u,v⟩,fun q => (w.not_ge q).elim⟩
  choose W g h using b
  filter_upwards [Metric.tendsto_nhds.mp (a W g) ε e] with m d
  rw [Real.dist_eq] at d
  exact h m d.le

lemma bay_abel {g : ℕ → ℕ → ℝ}
    (a : ∀ W, BaySize W → Tendsto (fun m => Av (g m) (W m)) atTop (𝓝 ρ)) :
    Tendsto (fun m : ℕ => ∑ y ∈ Ico ((2:ℕ)^m) (3*2^m), g m y/(y:ℝ))
      atTop (𝓝 (ρ*Real.log 3)) := by
  have b : Tendsto (fun m : ℕ => (∑ y ∈ Ico ((2:ℕ)^m) (3*2^m), g m y/(y:ℝ)) -
      ρ*∑ y ∈ Ico ((2:ℕ)^m) (3*2^m), 1/(y:ℝ)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    filter_upwards [bay_uniform (f:=fun m => Av (g m)) a (by positivity : 0 < ε/9)] with m h
    rw [Real.dist_eq,sub_zero]
    exact (InvariantDensity.abel ρ (ε/9) (2^m) (2^m) (3*2^m) (by positivity)
      le_rfl (by omega) (by omega) h).trans_lt (by linarith only [e])
  have t := (harmonic_window (by decide : 1 ≤ 1) (by decide : 1 ≤ 3)).comp gull_infinite
  simp only [Function.comp_def,one_mul,Nat.cast_ofNat,Nat.cast_one,Real.log_one,sub_zero] at t
  simpa only [sub_add_cancel,zero_add] using b.add (t.const_mul ρ)

noncomputable def bayRow (m : ℕ) (Q : ℕ → ℕ → Prop) (y : ℕ) :=
  (∑ x ∈ range (2^m), shoalFlag (Q (x+1)) y)/↑(2^m:ℕ)

theorem bay_area {Q : ℕ → ℕ → ℕ → Prop}
    (a : ∀ W, BaySize W → Tendsto (fun m => Av (bayRow m (Q m)) (W m)) atTop (𝓝 ρ)) :
    Tendsto (fun m => duneArea m (Q m)) atTop (𝓝 (ρ*Real.log 3)) :=
  bay_abel (g:=fun m => bayRow m (Q m)) a

end CollatzConjecture.Ceiling.FirstHitDifferences

namespace CollatzConjecture.Ceiling.FirstHitDifferences
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

variable {W₀ : ℕ → ℕ} {a₀ b₀ : ℕ → ℝ} {ν₀ : ℕ → ℂ}
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

def BayTogether (S : Finset ℕ) (n x y : ℕ) :=
  AshReach S x ∧ AshReach S y ∧ BayGap S n x y

lemma bay_row (S : Finset ℕ) (m M : ℕ) (δ : ℝ) :
    Av (bayRow m (BayTogether S (duneSlots m δ))) M = bayRate S m M δ := by
  rw [Av,bayRate,← sum_boole,bayPairs,sum_product]
  unfold bayRow
  rw [← sum_div,div_div]
  congr 1
  rw [sum_comm]
  simp only [harborHits,bayHits,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : AshReach S (x+1)
  · rw [ite_eq_left a]
    refine sum_congr rfl fun y _ => ?_
    by_cases b : AshReach S y
    · by_cases d : BayGap S (duneSlots m δ) (x+1) y <;> simp [shoalFlag,BayTogether,a,b,d]
    simp [shoalFlag,BayTogether,b]
  simp [shoalFlag,BayTogether,a]

/-- Difference of first-hit dates for one uniform and one reciprocal
start, with the original normalization. Only actual hits count. -/
theorem bay_mixed (s : AshSet S)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (v : 0 ≤ δ) :
    Tendsto (fun m => duneArea m (BayTogether S (duneSlots m δ))) atTop
      (𝓝 (ρ^2 * bayProfile δ * Real.log 3)) := by
  apply bay_area (Q:=fun m => BayTogether S (duneSlots m δ))
  intro W h
  exact (bay_gap_limit h s a v).congr fun m => (bay_row ..).symm

end CollatzConjecture.Ceiling.FirstHitDifferences

namespace CollatzConjecture.Ceiling.FirstHitDifferences
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

variable {W₀ : ℕ → ℕ} {a₀ b₀ : ℕ → ℝ} {ν₀ : ℕ → ℂ}
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

lemma bay_normal (h : 0 ≤ X) :
    harborPhi X - harborPhi 0 = ∫ t in (0:ℝ)..X, gaussianPDFReal 0 1 t := by
  let μ := gaussianReal 0 1
  have b : Set.Iic X \ Set.Iic 0 = Set.Ioc 0 X := by
    ext x
    simp [and_comm]
  change μ.real (Set.Iic X)-μ.real (Set.Iic 0) = _
  rw [← measureReal_sdiff (Set.Iic_subset_Iic.mpr h) measurableSet_Iic,b,Measure.real,
    intervalIntegral.integral_of_le h]
  unfold μ
  rw [gaussianReal_apply_eq_integral 0 (by norm_num : (1:ℝ≥0) ≠ 0),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun t _ => gaussianPDFReal_nonneg ..)]

noncomputable def baySlope := gaussianPDFReal 0 1 0 / bayScale

lemma bay_slope_pos : 0 < baySlope :=
  div_pos (gaussianPDFReal_pos 0 1 0 (by norm_num)) bay_scale

lemma bay_slope :
    Tendsto (fun δ => bayProfile δ / δ) (𝓝[>] 0) (𝓝 baySlope) := by
  let F := fun X : ℝ => ∫ t in (0:ℝ)..X, gaussianPDFReal 0 1 t
  have b : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal;fun_prop
  have d : HasDerivAt F (gaussianPDFReal 0 1 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
      (b.stronglyMeasurableAtFilter _ _) b.continuousAt
  have v : HasDerivAt (fun x : ℝ => x/bayScale) (1/bayScale) 0 :=
    (hasDerivAt_id' 0).div_const _
  have g : HasDerivAt (fun x : ℝ => F (x/bayScale)) baySlope 0 := by
    have e : HasDerivAt F (gaussianPDFReal 0 1 0) ((0:ℝ)/bayScale) := by rwa [zero_div]
    have w := e.comp (h:=fun x : ℝ => x/bayScale) 0 v
    simpa only [Function.comp_def,baySlope,mul_one_div] using w
  refine ((hasDerivAt_iff_tendsto_slope.mp g).mono_left (nhdsGT_le_nhdsNE 0)).congr' ?_
  have t : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  filter_upwards [t] with δ p
  rw [slope_def_field,sub_zero,bayProfile,bay_normal (div_nonneg p.le bay_scale.le)]
  simp [F]

end CollatzConjecture.Ceiling.FirstHitDifferences

namespace CollatzConjecture.Ceiling.FirstHitDifferences
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

variable {W₀ : ℕ → ℕ} {a₀ b₀ : ℕ → ℝ} {ν₀ : ℕ → ℂ}
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

lemma bay_profile_nn (p : 0 ≤ δ) : 0 ≤ bayProfile δ := by
  rw [bayProfile,bay_normal (div_nonneg p bay_scale.le),
    intervalIntegral.integral_of_le (div_nonneg p bay_scale.le)]
  exact setIntegral_nonneg measurableSet_Ioc fun t _ => gaussianPDFReal_nonneg ..

lemma bay_profile_le (δ : ℝ) : bayProfile δ ≤ 1 := by
  have b : harborPhi (δ/bayScale) ≤ 1 := by
    unfold harborPhi
    exact (ENNReal.toReal_mono (measure_ne_top (gaussianReal 0 1) Set.univ)
      (measure_mono (Set.subset_univ _))).trans (by simp)
  rw [bayProfile,harbor_half]
  linarith only [b]

noncomputable def bayCoefficient := baySlope * Real.log 3

theorem bay_coefficient_pos : 0 < bayCoefficient :=
  mul_pos bay_slope_pos (Real.log_pos (by norm_num))

lemma bay_derivative (ρ : ℝ) :
    Tendsto (fun δ => (ρ * bayProfile δ * Real.log 3) / δ) (𝓝[>] 0)
      (𝓝 (ρ * bayCoefficient)) := by
  rw [bayCoefficient,← mul_assoc]
  refine ((bay_slope.const_mul ρ).mul_const (Real.log 3)).congr fun δ => ?_
  ring

lemma bay_slope_eq :
    bayCoefficient = Real.log 3 / (2 * √Real.pi * gullWidth) := by
  have p := gull_width
  have q := Real.pi_pos
  rw [bayCoefficient,baySlope,bayScale,gaussianPDFReal,NNReal.coe_one,mul_one,
    sub_zero,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,Real.exp_zero,mul_one,
    Real.sqrt_mul (by norm_num)]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]

end CollatzConjecture.Ceiling.FirstHitDifferences
