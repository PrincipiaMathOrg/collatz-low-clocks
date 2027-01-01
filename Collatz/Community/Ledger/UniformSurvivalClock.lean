import Collatz.Community.Ledger.CentralFirstArrival
import Collatz.Community.Ledger.OrdinarySurvivalLimit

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
# Survival down to 15 at every shortcut deadline

Let V(N,n) count starts from 16 through N staying above 15 through
shortcut date n, divided by N-15. Put u=log N, lambda=log(4/3)/2,
and z(N,n)=(lambda n-u) sqrt(lambda/u) / (log(3)/2).

* gauge_survival. For all N tending to infinity, uniformly over
  every integer n, V(N,n)=1-b_1 Phi(z(N,n))+o(1).
  Here b_1 is the density of eventual visits to 1.
* gauge_right, gauge_left. The limits 1-b_1 and 1 occur exactly at
  the two respective ends z -> +infinity and z -> -infinity.
  The strict inequalities 0<Phi<1 and b_1>0 are important here.
* gauge_zero. Vanishing of V requires BOTH Collatz and z tending
  to +infinity. This rules out every bounded extra number of
  standard deviations even under the conjecture.
* gauge_price, gauge_sign. Subtract the ordinary normal tail
  before dividing by the visible quantile. Uniformly above any
  fixed positive quantile this recovers the missing mass. A
  sample size and deadline may then be selected per target list.

FirstHitGaussian handles fixed quantiles. Compactness in the
quantile coordinate also handles the ends. A visit to [1,15]
costs at most 33 extra shortcut steps to reach 1.
No asserted rate for the o(1) or value for b_1.
-/

namespace CollatzConjecture.Ceiling.UniformSurvivalClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian UnweightedSurvivalTransfer
open CentralFirstArrival (coast_density)
open ComponentContrast (population population_rate)
open FourthLevelFlux (scale scale_pos Settled)
open PrefixScoreComparison (pilot_bottom)
open CertifiedTargetMargin (one_pos prob_le branches)
open StoppingDateMargin (certified_by_density)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma gauge_phi_nonneg (α : ℝ) : 0 ≤ harborPhi α := ENNReal.toReal_nonneg

lemma gauge_phi_le (α : ℝ) : harborPhi α ≤ 1 := by
  unfold harborPhi
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by
    rw [ENNReal.ofReal_one]
    exact MeasureTheory.prob_le_one)

end CollatzConjecture.Ceiling.UniformSurvivalClock

namespace CollatzConjecture.Ceiling.UniformSurvivalClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian UnweightedSurvivalTransfer
open CentralFirstArrival (coast_density)
open ComponentContrast (population population_rate)
open FourthLevelFlux (scale scale_pos Settled)
open PrefixScoreComparison (pilot_bottom)
open CertifiedTargetMargin (one_pos prob_le branches)
open StoppingDateMargin (certified_by_density)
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
open ProbabilityTheory

lemma gauge_cdf : harborPhi = ⇑(cdf (gaussianReal 0 1)) := by
  ext t
  rw [cdf_eq_real]
  rfl

lemma gauge_mono : Monotone harborPhi := by rw [gauge_cdf];exact monotone_cdf _

lemma gauge_top : Tendsto harborPhi atTop (𝓝 1) := by
  rw [gauge_cdf]
  exact tendsto_cdf_atTop _

lemma gauge_bot : Tendsto harborPhi atBot (𝓝 0) := by
  rw [gauge_cdf]
  exact tendsto_cdf_atBot _

lemma gauge_cont : Continuous harborPhi :=
  continuous_iff_continuousAt.mpr fun t => (coast_density t).continuousAt

lemma gauge_between (p : 0 < X) (q : X < 1) : ∃ t, harborPhi t = X := by
  obtain ⟨a,u⟩ := (gauge_bot.eventually (gt_mem_nhds p)).exists
  obtain ⟨b,v⟩ := (gauge_top.eventually (lt_mem_nhds q)).exists
  have t : a ≤ b := le_of_not_gt fun l => (lt_trans u v).not_ge (gauge_mono l.le)
  obtain ⟨z,_,e⟩ := intermediate_value_Icc t gauge_cont.continuousOn ⟨le_of_lt u,le_of_lt v⟩
  exact ⟨z,e⟩

end CollatzConjecture.Ceiling.UniformSurvivalClock

namespace CollatzConjecture.Ceiling.UniformSurvivalClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian UnweightedSurvivalTransfer
open CentralFirstArrival (coast_density)
open ComponentContrast (population population_rate)
open FourthLevelFlux (scale scale_pos Settled)
open PrefixScoreComparison (pilot_bottom)
open CertifiedTargetMargin (one_pos prob_le branches)
open StoppingDateMargin (certified_by_density)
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
/-- Squeeze a moving threshold through its Gaussian quantile.
Only the two endpoint masses and the fixed threshold laws enter. -/
theorem gauge_pin {V : ℝ → ℕ → ℝ} {U : ℕ → ℝ} (p : 0 ≤ ρ)
    (u : Tendsto U atTop (𝓝 ρ))
    (l : ∀ t, Tendsto (V t) atTop (𝓝 (ρ * harborPhi t)))
    (d : ∀ t N, 0 ≤ V t N ∧ V t N ≤ U N)
    (r : ∀ a b, a ≤ b → ∀ N, V a N ≤ V b N)
    {D : ℕ → ℕ} (g : Tendsto D atTop atTop)
    {v : ℕ → ℝ} (c : Tendsto (fun n => harborPhi (v n)) atTop (𝓝 X)) :
    Tendsto (fun n => V (v n) (D n)) atTop (𝓝 (ρ*X)) := by
  have x : 0 ≤ X := ge_of_tendsto' c (fun _ => gauge_phi_nonneg _)
  have y : X ≤ 1 := le_of_tendsto' c (fun _ => gauge_phi_le _)
  apply tendsto_order.mpr
  constructor
  · intro a h
    by_cases q : a < 0
    · exact Eventually.of_forall fun _ => q.trans_le (d ..).1
    have t : 0 < ρ := pos_of_mul_pos_left (lt_of_le_of_lt (le_of_not_gt q) h) x
    obtain ⟨b,i,j⟩ := exists_between ((div_lt_iff₀' t).mpr h)
    obtain ⟨w,e⟩ := gauge_between ((div_nonneg (le_of_not_gt q) p).trans_lt i) (j.trans_le y)
    rw [← e] at i j
    filter_upwards [c.eventually (lt_mem_nhds j),((l w).comp g).eventually
      (lt_mem_nhds ((div_lt_iff₀' t).mp i))] with n a₁ a₂
    exact lt_of_lt_of_le a₂ (r w (v n) (le_of_not_gt fun k =>
      (not_le_of_gt a₁) (gauge_mono k.le)) _)
  intro a h
  by_cases q : ρ < a
  · filter_upwards [(u.comp g).eventually (gt_mem_nhds q)] with n e
    exact lt_of_le_of_lt (d ..).2 e
  have t : 0 < ρ := (mul_nonneg p x).trans_lt h |>.trans_le (le_of_not_gt q)
  obtain ⟨b,i,j⟩ := exists_between ((lt_div_iff₀' t).mpr h)
  obtain ⟨w,e⟩ := gauge_between (x.trans_lt i)
    (j.trans_le ((div_le_iff₀' t).mpr (by rw [mul_one];exact le_of_not_gt q)))
  rw [← e] at i j
  filter_upwards [c.eventually (gt_mem_nhds i),((l w).comp g).eventually
    (gt_mem_nhds ((lt_div_iff₀' t).mp j))] with n a₁ a₂
  exact lt_of_le_of_lt (r (v n) w (le_of_not_gt fun k =>
    (not_le_of_gt a₁) (gauge_mono k.le)) _) a₂

end CollatzConjecture.Ceiling.UniformSurvivalClock

namespace CollatzConjecture.Ceiling.UniformSurvivalClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian UnweightedSurvivalTransfer
open CentralFirstArrival (coast_density)
open ComponentContrast (population population_rate)
open FourthLevelFlux (scale scale_pos Settled)
open PrefixScoreComparison (pilot_bottom)
open CertifiedTargetMargin (one_pos prob_le branches)
open StoppingDateMargin (certified_by_density)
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
theorem gauge_uniform {V : ℝ → ℕ → ℝ} {U : ℕ → ℝ} (p : 0 ≤ ρ)
    (u : Tendsto U atTop (𝓝 ρ))
    (l : ∀ t, Tendsto (V t) atTop (𝓝 (ρ * harborPhi t)))
    (d : ∀ t N, 0 ≤ V t N ∧ V t N ≤ U N)
    (r : ∀ a b, a ≤ b → ∀ N, V a N ≤ V b N) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ t, |V t N - ρ * harborPhi t| ≤ ε := by
  by_contra v
  have b : ∀ m : ℕ, ∃ n ≥ m, ∃ t, ε < |V t n - ρ * harborPhi t| := by
    intro m
    by_contra! h
    exact v (eventually_atTop.mpr ⟨m,h⟩)
  choose n a t h using b
  have i : Tendsto n atTop atTop := tendsto_atTop_mono a tendsto_id
  have z : ∀ m, harborPhi (t m) ∈ Set.Icc (0:ℝ) 1 :=
    fun m => ⟨gauge_phi_nonneg _,gauge_phi_le _⟩
  obtain ⟨x,_,s,f,g⟩ := isCompact_Icc.tendsto_subseq z
  have j := gauge_pin p u l d r (i.comp f.tendsto_atTop) (v:=t ∘ s) g
  have y := (j.sub (g.const_mul ρ)).abs
  rw [sub_self,abs_zero] at y
  obtain ⟨m,w⟩ := (y.eventually (gt_mem_nhds e)).exists
  exact (h (s m)).not_ge (le_of_lt w)

end CollatzConjecture.Ceiling.UniformSurvivalClock

namespace CollatzConjecture.Ceiling.UniformSurvivalClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian UnweightedSurvivalTransfer
open CentralFirstArrival (coast_density)
open ComponentContrast (population population_rate)
open FourthLevelFlux (scale scale_pos Settled)
open PrefixScoreComparison (pilot_bottom)
open CertifiedTargetMargin (one_pos prob_le branches)
open StoppingDateMargin (certified_by_density)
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
lemma gauge_fraction_bounds (S : Finset ℕ) (t : ℝ) (N : ℕ) :
    0 ≤ harborFraction S 1 0 t N ∧
      harborFraction S 1 0 t N ≤ positiveStartsFraction (AshReach S) N := by
  constructor
  · unfold harborFraction
    positivity
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

lemma gauge_fraction_mono (S : Finset ℕ) (a b : ℝ) (p : a ≤ b) (N : ℕ) :
    harborFraction S 1 0 a N ≤ harborFraction S 1 0 b N := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro x h
  obtain ⟨v,j⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨v,j.trans p⟩

theorem gauge_first (s : AshSet S)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ t, |harborFraction S 1 0 t N - ρ * harborPhi t| ≤ ε := by
  have p : 0 ≤ ρ := ge_of_tendsto' a fun n => by unfold positiveStartsFraction;positivity
  exact gauge_uniform p a (harbor_fraction s a (by norm_num : (1:ℝ)+0=1))
    (gauge_fraction_bounds S) (gauge_fraction_mono S) e

end CollatzConjecture.Ceiling.UniformSurvivalClock

namespace CollatzConjecture.Ceiling.UniformSurvivalClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian UnweightedSurvivalTransfer
open CentralFirstArrival (coast_density)
open ComponentContrast (population population_rate)
open FourthLevelFlux (scale scale_pos Settled)
open PrefixScoreComparison (pilot_bottom)
open CertifiedTargetMargin (one_pos prob_le branches)
open StoppingDateMargin (certified_by_density)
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
lemma gauge_shift {δ : ℕ → ℝ} (t : Tendsto δ atTop (𝓝 0)) (p : 0 ≤ ρ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ x, |ρ * harborPhi (x + δ N) - ρ * harborPhi x| ≤ ε := by
  refine gauge_uniform (V:=fun x N => ρ * harborPhi (x+δ N)) (U:=fun _ => ρ)
    p tendsto_const_nhds ?_ ?_ ?_ e
  · intro x
    have d := t.const_add x
    rw [add_zero] at d
    exact (gauge_cont.continuousAt.tendsto.comp d).const_mul ρ
  · intro x N
    exact ⟨mul_nonneg p (gauge_phi_nonneg _),mul_le_of_le_one_right p (gauge_phi_le _)⟩
  intro a b l n
  exact mul_le_mul_of_nonneg_left (gauge_mono (add_le_add_left l _)) p

end CollatzConjecture.Ceiling.UniformSurvivalClock

namespace CollatzConjecture.Ceiling.UniformSurvivalClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian UnweightedSurvivalTransfer
open CentralFirstArrival (coast_density)
open ComponentContrast (population population_rate)
open FourthLevelFlux (scale scale_pos Settled)
open PrefixScoreComparison (pilot_bottom)
open CertifiedTargetMargin (one_pos prob_le branches)
open StoppingDateMargin (certified_by_density)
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
noncomputable def gaugeDate (N i : ℕ) := harborTime (Real.log N) i

lemma gauge_date_iff (p : 1 < N) : gaugeDate N i ≤ gaugeDate N j ↔ i ≤ j := by
  have t := Real.log_pos (by exact_mod_cast p : (1:ℝ) < N)
  have w : 0 < harborRoot (Real.log N) := Real.sqrt_pos.mpr (div_pos scale_pos t)
  have b : 0 < Real.log 3/2 := half_pos (Real.log_pos (by norm_num))
  rw [gaugeDate,gaugeDate,harborTime,harborTime,div_le_div_iff_of_pos_right b,
    mul_le_mul_iff_left₀ w,sub_le_sub_iff_right,mul_le_mul_iff_right₀ scale_pos,Nat.cast_le]

noncomputable def gaugeLag (h N : ℕ) :=
  (scale*h) * harborRoot (Real.log N) / (Real.log 3/2)

lemma gauge_add (N i h : ℕ) : gaugeDate N (i+h) = gaugeDate N i + gaugeLag h N := by
  simp only [gaugeDate,gaugeLag,harborTime,Nat.cast_add]
  ring

lemma gauge_lag (h : ℕ) : Tendsto (gaugeLag h) atTop (𝓝 0) := by
  have t := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have a := ((harbor_root_limit.comp t).const_mul (scale*h)).div_const (Real.log 3/2)
  rw [mul_zero,zero_div] at a
  exact a

def GaugeHit (S : Finset ℕ) (n x : ℕ) := ∃ i ≤ n, T^[i] x ∈ S

lemma gauge_hit (s : Finset ℕ) (n x : ℕ) :
    GaugeHit s n x ↔ AshReach s x ∧ cedarTime s x ≤ n := by
  constructor
  · rintro ⟨i,l,h⟩
    have d : AshReach s x := ⟨i,h⟩
    exact ⟨d,(le_of_not_gt fun t => (cedar_first d).2 i t h).trans l⟩
  rintro ⟨d,h⟩
  exact ⟨_,h,(cedar_first d).1⟩

end CollatzConjecture.Ceiling.UniformSurvivalClock

namespace CollatzConjecture.Ceiling.UniformSurvivalClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian UnweightedSurvivalTransfer
open CentralFirstArrival (coast_density)
open ComponentContrast (population population_rate)
open FourthLevelFlux (scale scale_pos Settled)
open PrefixScoreComparison (pilot_bottom)
open CertifiedTargetMargin (one_pos prob_le branches)
open StoppingDateMargin (certified_by_density)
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
lemma gauge_fraction (p : 1 < N) (S : Finset ℕ) (n : ℕ) :
    positiveStartsFraction (GaugeHit S n) N = harborFraction S 1 0 (gaugeDate N n) N := by
  rw [positiveStartsFraction,harborFraction,harborHits,filter_filter]
  congr 3
  apply filter_congr
  intro x _
  rw [gauge_hit,harborClock,one_mul,zero_mul,add_zero]
  exact and_congr_right fun _ => (gauge_date_iff p).symm

lemma gauge_bottom (p : 0 < x) (h : ¬ BankSafe n x) : GaugeHit {1} (n+33) x := by
  unfold BankSafe at h
  push Not at h
  obtain ⟨i,l,a⟩ := h
  have s : Settled 32 (T^[i] x) := pilot_bottom (shortcutIterate_pos p i) (by omega : T^[i] x < 16)
  unfold Settled at s
  simp only [← Function.iterate_add_apply] at s
  rcases s with b|b
  · exact ⟨32+i,by omega,mem_singleton.mpr b⟩
  exact ⟨32+i+1,by omega,mem_singleton.mpr (by rw [Function.iterate_succ_apply',b];decide)⟩

lemma gauge_block (h : GaugeHit {1} n x) : ¬ BankSafe n x := by
  rintro p
  obtain ⟨i,l,a⟩ := h
  have g := p i l
  rw [mem_singleton.mp a] at g
  omega

end CollatzConjecture.Ceiling.UniformSurvivalClock

namespace CollatzConjecture.Ceiling.UniformSurvivalClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian UnweightedSurvivalTransfer
open CentralFirstArrival (coast_density)
open ComponentContrast (population population_rate)
open FourthLevelFlux (scale scale_pos Settled)
open PrefixScoreComparison (pilot_bottom)
open CertifiedTargetMargin (one_pos prob_le branches)
open StoppingDateMargin (certified_by_density)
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
lemma gauge_sum (q : 0 < N) (P : ℕ → Prop) :
    positiveStartsFraction P N + positiveStartsFraction (fun x => ¬ P x) N = 1 := by
  have v := card_filter_add_card_filter_not (s:=range N) (fun x => P (x+1))
  rw [card_range] at v
  rw [positiveStartsFraction,positiveStartsFraction,← add_div,← Nat.cast_add,
    div_eq_iff (by positivity : (N:ℝ) ≠ 0),one_mul]
  apply congrArg (fun x : ℕ => (x:ℝ))
  refine Eq.trans ?_ v
  exact congrArg₂ Nat.add (congrArg Finset.card (by ext; simp))
    (congrArg Finset.card (by ext; simp))

lemma gauge_le {A B : ℕ → Prop} (d : ∀ x, 0 < x → A x → B x) (N : ℕ) :
    positiveStartsFraction A N ≤ positiveStartsFraction B N := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro x h
  obtain ⟨a,b⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨a,d _ (Nat.succ_pos _) b⟩

lemma gauge_squeeze (q : 1 < N) (n : ℕ) :
    harborFraction {1} 1 0 (gaugeDate N n) N ≤
        1 - positiveStartsFraction (BankSafe n) N ∧
    1 - positiveStartsFraction (BankSafe n) N ≤
        harborFraction {1} 1 0 (gaugeDate N (n+33)) N := by
  have v := gauge_sum (by omega : 0 < N) (BankSafe n)
  rw [← gauge_fraction q,← gauge_fraction q,← v,add_sub_cancel_left]
  exact ⟨gauge_le (fun _ _ => gauge_block) _,gauge_le (fun _ h => gauge_bottom h) _⟩

end CollatzConjecture.Ceiling.UniformSurvivalClock

namespace CollatzConjecture.Ceiling.UniformSurvivalClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian UnweightedSurvivalTransfer
open CentralFirstArrival (coast_density)
open ComponentContrast (population population_rate)
open FourthLevelFlux (scale scale_pos Settled)
open PrefixScoreComparison (pilot_bottom)
open CertifiedTargetMargin (one_pos prob_le branches)
open StoppingDateMargin (certified_by_density)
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
lemma gauge_home (p : DensityList f) :
    Tendsto (positiveStartsFraction (AshReach {1})) atTop (𝓝 (f 1)) := by
  rw [ash_home]
  exact p 1

/-- Uniform in every date, with every positive start in the denominator. -/
theorem gauge_all (p : DensityList f) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      |positiveStartsFraction (BankSafe n) N - (1 - f 1 * harborPhi (gaugeDate N n))| ≤ ε := by
  have v := gauge_home p
  have t : 0 ≤ f 1 := ge_of_tendsto' v fun _ => by unfold positiveStartsFraction;positivity
  filter_upwards [eventually_gt_atTop 1,gauge_first ash_one v (half_pos e),
    gauge_shift (gauge_lag 33) t (half_pos e)] with N l a b
  intro n
  obtain ⟨i,j⟩ := gauge_squeeze l n
  have c := (abs_le.mp (a (gaugeDate N n))).1
  have r := (abs_le.mp (a (gaugeDate N (n+33)))).2
  have s := (abs_le.mp (b (gaugeDate N n))).2
  rw [← gauge_add] at s
  rw [abs_le]
  constructor <;> linarith only [e,i,j,c,r,s]

end CollatzConjecture.Ceiling.UniformSurvivalClock

namespace CollatzConjecture.Ceiling.UniformSurvivalClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian UnweightedSurvivalTransfer
open CentralFirstArrival (coast_density)
open ComponentContrast (population population_rate)
open FourthLevelFlux (scale scale_pos Settled)
open PrefixScoreComparison (pilot_bottom)
open CertifiedTargetMargin (one_pos prob_le branches)
open StoppingDateMargin (certified_by_density)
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
lemma gauge_raw (v : 15 < N) (n : ℕ) :
    |bankRaw N n - positiveStartsFraction (BankSafe n) N| ≤ 15 / (N:ℝ) := by
  let S := (Icc 16 N).filter (BankSafe n)
  have f : population (BankSafe n) N = S := by
    ext x
    simp only [population,S,mem_filter,mem_Icc]
    exact ⟨fun ⟨a,b⟩ => ⟨⟨b 0 (Nat.zero_le _),a.2⟩,b⟩,fun ⟨a,b⟩ => ⟨⟨by omega,a.2⟩,b⟩⟩
  have a : (15:ℝ) < N := by exact_mod_cast v
  have b : 0 < (N:ℝ)-15 := sub_pos.mpr a
  have l : S.card + 15 ≤ N := by
    have q := card_filter_le (Icc 16 N) (BankSafe n)
    rw [Nat.card_Icc] at q
    unfold S
    omega
  have j : (S.card:ℝ) ≤ (N:ℝ)-15 := le_sub_iff_add_le.mpr (by exact_mod_cast l)
  have u : 0 < (N:ℝ) := by linarith only [a]
  rw [← population_rate,f,bankRaw]
  change |(S.card:ℝ)/(N-15) - (S.card:ℝ)/N| ≤ _
  rw [show (S.card:ℝ)/(N-15) - (S.card:ℝ)/N =
    ((S.card:ℝ)/(N-15)) * (15/N) by field_simp;ring,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one b).mpr j)

end CollatzConjecture.Ceiling.UniformSurvivalClock

namespace CollatzConjecture.Ceiling.UniformSurvivalClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian UnweightedSurvivalTransfer
open CentralFirstArrival (coast_density)
open ComponentContrast (population population_rate)
open FourthLevelFlux (scale scale_pos Settled)
open PrefixScoreComparison (pilot_bottom)
open CertifiedTargetMargin (one_pos prob_le branches)
open StoppingDateMargin (certified_by_density)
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
/-- Complete transition at all sample sizes and all shortcut deadlines.
Divide by N-15 as in the community's unweighted experiment. -/
theorem gauge_survival (p : DensityList f) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      |bankRaw N n - (1 - f 1 * harborPhi (gaugeDate N n))| ≤ ε := by
  have g : Tendsto (fun N : ℕ => 15/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 15,gauge_all p (half_pos e),
    g.eventually (gt_mem_nhds (half_pos e))] with N l a r
  intro n
  exact (abs_sub_le _ (positiveStartsFraction (BankSafe n) N) _).trans
    ((add_le_add ((gauge_raw l n).trans (le_of_lt r)) (a n)).trans_eq (add_halves ε))

lemma gauge_error (p : DensityList f) {D n : ℕ → ℕ} (u : Tendsto D atTop atTop) :
    Tendsto (fun i => bankRaw (D i) (n i) - (1 - f 1 * harborPhi (gaugeDate (D i) (n i))))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  filter_upwards [u.eventually (gauge_survival p (half_pos e))] with i h
  rw [Real.dist_eq,sub_zero]
  exact (h _).trans_lt (half_lt_self e)

theorem gauge_quantile (p : DensityList f) {D n : ℕ → ℕ} (u : Tendsto D atTop atTop)
    (b : Tendsto (fun i => harborPhi (gaugeDate (D i) (n i))) atTop (𝓝 X)) :
    Tendsto (fun i => bankRaw (D i) (n i)) atTop (𝓝 (1 - f 1 * X)) := by
  have v := (gauge_error (n:=n) p u).add ((b.const_mul (f 1)).const_sub 1)
  simpa only [zero_add,sub_add_cancel] using v

end CollatzConjecture.Ceiling.UniformSurvivalClock

namespace CollatzConjecture.Ceiling.UniformSurvivalClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian UnweightedSurvivalTransfer
open CentralFirstArrival (coast_density)
open ComponentContrast (population population_rate)
open FourthLevelFlux (scale scale_pos Settled)
open PrefixScoreComparison (pilot_bottom)
open CertifiedTargetMargin (one_pos prob_le branches)
open StoppingDateMargin (certified_by_density)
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
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

lemma gauge_nonzero {s : Set ℝ} (v : MeasureTheory.volume s ≠ 0) : 0 < (gaussianReal 0 1).real s := by
  have t := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:ℝ≥0) ≠ 0)
  exact ENNReal.toReal_pos (fun h => v (t h)) (measure_ne_top _ _)

lemma gauge_strict (a : ℝ) : 0 < harborPhi a ∧ harborPhi a < 1 := by
  have p := gauge_nonzero (s:=Set.Iic a) (by rw [Real.volume_Iic];simp)
  have q := gauge_nonzero (s:=(Set.Iic a)ᶜ) (by rw [Set.compl_Iic,Real.volume_Ioi];simp)
  rw [probReal_compl_eq_one_sub measurableSet_Iic] at q
  exact ⟨p,sub_pos.mp q⟩

lemma gauge_upper {F : ℕ → ℝ} :
    Tendsto (fun n => harborPhi (F n)) atTop (𝓝 1) ↔ Tendsto F atTop atTop := by
  refine ⟨fun h => ?_,fun h => gauge_top.comp h⟩
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [h.eventually (lt_mem_nhds (gauge_strict b).2)] with n r
  exact le_of_not_gt fun t => (not_le_of_gt r) (gauge_mono t.le)

lemma gauge_lower {F : ℕ → ℝ} :
    Tendsto (fun n => harborPhi (F n)) atTop (𝓝 0) ↔ Tendsto F atTop atBot := by
  refine ⟨fun h => ?_,fun h => gauge_bot.comp h⟩
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [h.eventually (gt_mem_nhds (gauge_strict b).1)] with n r
  exact le_of_not_gt fun t => (not_le_of_gt r) (gauge_mono t.le)

end CollatzConjecture.Ceiling.UniformSurvivalClock

namespace CollatzConjecture.Ceiling.UniformSurvivalClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian UnweightedSurvivalTransfer
open CentralFirstArrival (coast_density)
open ComponentContrast (population population_rate)
open FourthLevelFlux (scale scale_pos Settled)
open PrefixScoreComparison (pilot_bottom)
open CertifiedTargetMargin (one_pos prob_le branches)
open StoppingDateMargin (certified_by_density)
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
theorem gauge_iff (p : DensityList f) {D n : ℕ → ℕ} (u : Tendsto D atTop atTop) (X : ℝ) :
    Tendsto (fun i => bankRaw (D i) (n i)) atTop (𝓝 (1 - f 1 * X)) ↔
      Tendsto (fun i => harborPhi (gaugeDate (D i) (n i))) atTop (𝓝 X) := by
  refine ⟨?_,gauge_quantile p u⟩
  intro b
  have t := ((b.sub (gauge_error (n:=n) p u)).const_sub 1).div_const (f 1)
  simpa only [sub_zero,sub_sub_cancel,mul_div_cancel_left₀ _ (one_pos p).ne'] using t

theorem gauge_right (p : DensityList f) {D n : ℕ → ℕ} (u : Tendsto D atTop atTop) :
    Tendsto (fun i => bankRaw (D i) (n i)) atTop (𝓝 (1 - f 1)) ↔
      Tendsto (fun i => gaugeDate (D i) (n i)) atTop atTop := by
  have g := gauge_iff (n:=n) p u 1
  rwa [mul_one,gauge_upper] at g

theorem gauge_left (p : DensityList f) {D n : ℕ → ℕ} (u : Tendsto D atTop atTop) :
    Tendsto (fun i => bankRaw (D i) (n i)) atTop (𝓝 1) ↔
      Tendsto (fun i => gaugeDate (D i) (n i)) atTop atBot := by
  have g := gauge_iff (n:=n) p u 0
  rwa [mul_zero,sub_zero,gauge_lower] at g

end CollatzConjecture.Ceiling.UniformSurvivalClock

namespace CollatzConjecture.Ceiling.UniformSurvivalClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian UnweightedSurvivalTransfer
open CentralFirstArrival (coast_density)
open ComponentContrast (population population_rate)
open FourthLevelFlux (scale scale_pos Settled)
open PrefixScoreComparison (pilot_bottom)
open CertifiedTargetMargin (one_pos prob_le branches)
open StoppingDateMargin (certified_by_density)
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
/-- No bounded number of extra standard deviations can give
even a vanishing survival fraction. The bound is unconditional. -/
theorem gauge_barrier (a : ℝ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, gaugeDate N n ≤ a →
      1 - harborPhi a - ε ≤ bankRaw N n := by
  obtain ⟨f,p⟩ := density_list
  have b : f 1 ≤ 1 := le_of_tendsto' (gauge_home p) fun N => prob_le N _
  filter_upwards [gauge_survival p e] with N h
  intro n v
  have c := (mul_le_of_le_one_left (gauge_phi_nonneg _) b).trans (gauge_mono v)
  linarith only [c,(abs_le.mp (h n)).1]

theorem gauge_needed {D n : ℕ → ℕ} (u : Tendsto D atTop atTop)
    (g : Tendsto (fun i => bankRaw (D i) (n i)) atTop (𝓝 0)) :
    Tendsto (fun i => gaugeDate (D i) (n i)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have e := half_pos (sub_pos.mpr (gauge_strict b).2)
  filter_upwards [u.eventually (gauge_barrier b e),g.eventually (gt_mem_nhds e)] with i v a
  exact le_of_not_gt fun t => (not_le_of_gt a) ((v _ t.le).trans' (by linarith))

theorem gauge_one (p : DensityList f) :
    f 1 = 1 ↔ ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
  have g : Tendsto basinOneFraction atTop (𝓝 (f 1)) := p 1
  have v := harmonic_home g
  rw [← harmonic_exact]
  constructor
  · intro h
    rwa [h,mul_one] at v
  intro w
  exact mul_left_cancel₀ scale_pos.ne' ((tendsto_nhds_unique v w).trans (mul_one _).symm)

/-- Timing and the conjecture are the two necessary conditions.
In particular choosing a larger fixed normal quantile is insufficient. -/
theorem gauge_zero {D n : ℕ → ℕ} (u : Tendsto D atTop atTop) :
    Tendsto (fun i => bankRaw (D i) (n i)) atTop (𝓝 0) ↔
      (∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ∧
        Tendsto (fun i => gaugeDate (D i) (n i)) atTop atTop := by
  obtain ⟨f,p⟩ := density_list
  have h := gauge_right (n:=n) p u
  constructor
  · intro a
    have d := gauge_needed u a
    exact ⟨(gauge_one p).mp (sub_eq_zero.mp (tendsto_nhds_unique (h.mpr d) a)).symm,d⟩
  rintro ⟨v,a⟩
  simpa only [(gauge_one p).mpr v,sub_self] using h.mpr a

end CollatzConjecture.Ceiling.UniformSurvivalClock

namespace CollatzConjecture.Ceiling.UniformSurvivalClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian UnweightedSurvivalTransfer
open CentralFirstArrival (coast_density)
open ComponentContrast (population population_rate)
open FourthLevelFlux (scale scale_pos Settled)
open PrefixScoreComparison (pilot_bottom)
open CertifiedTargetMargin (one_pos prob_le branches)
open StoppingDateMargin (certified_by_density)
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
/-- Subtract normal lateness, then divide by the portion of the
Gaussian visible at this deadline. -/
noncomputable def gaugeMiss (N n : ℕ) :=
  (bankRaw N n - (1 - harborPhi (gaugeDate N n))) / harborPhi (gaugeDate N n)

theorem gauge_price (p : DensityList f) (q : 0 < θ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, θ ≤ harborPhi (gaugeDate N n) →
      |gaugeMiss N n - (1 - f 1)| ≤ ε := by
  filter_upwards [gauge_survival p (mul_pos e q)] with N h
  intro n v
  have b := q.trans_le v
  rw [gaugeMiss,div_sub' b.ne',abs_div,abs_of_pos b,div_le_iff₀ b]
  rw [show bankRaw N n - (1-harborPhi (gaugeDate N n)) -
      harborPhi (gaugeDate N n)*(1-f 1) =
      bankRaw N n - (1 - f 1 * harborPhi (gaugeDate N n)) by ring]
  exact (h n).trans (mul_le_mul_of_nonneg_left v e.le)

theorem gauge_cost (p : DensityList f) {D n : ℕ → ℕ} (u : Tendsto D atTop atTop)
    (q : 0 < θ) (b : ∀ᶠ i in atTop, θ ≤ harborPhi (gaugeDate (D i) (n i))) :
    Tendsto (fun i => gaugeMiss (D i) (n i)) atTop (𝓝 (1 - f 1)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  filter_upwards [b,u.eventually (gauge_price p q (half_pos e))] with i l r
  rw [Real.dist_eq]
  exact (r _ l).trans_lt (half_lt_self e)

end CollatzConjecture.Ceiling.UniformSurvivalClock

namespace CollatzConjecture.Ceiling.UniformSurvivalClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian UnweightedSurvivalTransfer
open CentralFirstArrival (coast_density)
open ComponentContrast (population population_rate)
open FourthLevelFlux (scale scale_pos Settled)
open PrefixScoreComparison (pilot_bottom)
open CertifiedTargetMargin (one_pos prob_le branches)
open StoppingDateMargin (certified_by_density)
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
/-- Allow the deadline and even the sample size to be selected after
looking at the data. A fixed positive visible quantile is required. -/
theorem gauge_sign (p : DensityList f) (k : 16 ≤ K) (q : 0 < θ)
    (w : ∀ L : ℕ, ∃ N ≥ L, ∃ n, θ ≤ harborPhi (gaugeDate N n) ∧
        2 * branches K * gaugeMiss N n ^ 2 ≤ 1) :
    targetExcess K f ≤ 0 := by
  choose D l n b a using w
  have t := gauge_cost (D:=D) (n:=n) p (tendsto_atTop_mono l tendsto_id)
    q (Eventually.of_forall b)
  exact certified_by_density p k (le_of_tendsto'
    ((t.pow 2).const_mul (2 * (branches K:ℝ))) a)

/-- The clock giving vanishing residual can already be chosen at
the center, up to rounding. No vanishing hypothesis is proved. -/
theorem gauge_obstruction (p : DensityList f) {D n : ℕ → ℕ} (u : Tendsto D atTop atTop)
    (q : 0 < θ) (b : ∀ᶠ i in atTop, θ ≤ harborPhi (gaugeDate (D i) (n i))) :
    Tendsto (fun i => gaugeMiss (D i) (n i)) atTop (𝓝 0) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
  have v := gauge_cost p u q b
  rw [← gauge_one p]
  exact ⟨fun h => (sub_eq_zero.mp (tendsto_nhds_unique v h)).symm,
    fun h => by simpa only [h,sub_self] using v⟩

end CollatzConjecture.Ceiling.UniformSurvivalClock
