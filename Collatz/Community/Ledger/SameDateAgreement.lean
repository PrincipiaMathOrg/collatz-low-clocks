import Collatz.Community.Ledger.EndpointVariation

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
# Three regimes of late agreement in a single finite histogram

For the common-orbit and fixed-clock questions. Uses the positive predecessor theorem
based on work of Lech Mazur, the density work of jtsonis,
the Gaussian first-hit law n-89c1319653 and EndpointVariation.
Related to the questions on observation dates by Bradley and
Anton Shakov, and to the pair and merger results in this project.

Take shortcut steps from all starts 1,...,2^m. At date r set
B = sum over y>2 of (# starts ending at y)^2. Write W=B/(2^m)^2.

* gull_cycle_iff. Unscaled W detects the presence of other positive
  shortcut cycles. Without one, W tends to zero uniformly in r>=m.
* gull_lower. A single positive start failing to reach 1 forces
  sqrt(m)*W bounded away from zero uniformly in r>=8m.
* gull_survivors, gull_good. In the absence of other cycles the same
  quantity is bounded by an absolute multiple of the density of
  misses plus o(1), hence tends to zero under Collatz.
* gull_test. Thus near-zero values on ANY subsequence of sample
  sizes at ANY late choices of date would suffice. The upper estimate
  giving such values remains open.
* gull_integer. Equivalently, at r=8m, for every positive integer k
  we need k^2*m*B^2 < 2^(4m) at arbitrarily large m. Only finite
  integer calculations enter this condition.

Reading dates include steps after hitting a cycle. The key distinction
from unrestricted visits is that the entire histogram uses ONE date.
-/

namespace CollatzConjecture.Ceiling.SameDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

lemma gull_odd (u : 0 < x) : ∃ y, Odd y ∧ reachesTarget y x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.even_or_odd x with e|o
    · have l := Nat.even_iff.mp e
      obtain ⟨y,v,n,t⟩ := ih (x/2) (by omega) (by omega)
      exact ⟨y,v,n+1,by rw [Function.iterate_succ_apply,collatzStep,ite_eq_left e];exact t⟩
    exact ⟨x,o,0,rfl⟩

lemma gull_ash (o : Odd y) : AshSet {y} := by
  intro z h
  rwa [mem_singleton.mp h]

lemma gull_target (o : Odd y) (h : reachesTarget y x) : AshReach {y} x := by
  obtain ⟨i,t⟩ := h
  obtain ⟨j,f⟩ := exists_shortcutIterate_eq_oddCollatzIterate (n:=x) (i:=i) (t.symm ▸ o)
  exact ⟨j,mem_singleton.mpr (f.trans t)⟩

/-- A single failure provides a fixed odd target on its own forward
path with a strictly positive limiting fraction of visits. -/
theorem gull_source (u : 0 < x) (q : ¬ReachesOne x) :
    ∃ y, Odd y ∧ ¬ReachesOne y ∧ (∃ i : ℕ, T^[i] x = y) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ Tendsto (positiveStartsFraction (AshReach {y})) atTop (𝓝 ρ) := by
  obtain ⟨b,v,w,a,l⟩ := exists_bad_unit_of_not_reachesOne u q
  obtain ⟨y,o,d⟩ := gull_odd v
  obtain ⟨i,g⟩ := gull_target o (follows a d)
  obtain ⟨ρ,p,_⟩ := harmonic_law (gull_ash o)
  refine ⟨y,o,fun h => l (follows d h),⟨i,mem_singleton.mp g⟩,ρ,?_,p⟩
  obtain ⟨δ,e,M,t⟩ := positiveUnitPredecessorMass_fromMazur b v w
  refine lt_of_lt_of_le e (ge_of_tendsto p ?_)
  filter_upwards [eventually_ge_atTop M] with N h
  exact (t N h).trans (positiveStartsFraction_mono (fun _ z => gull_target o (follows z d)) _)

lemma gull_pos (u : 0 < x) (i : ℕ) : 0 < T^[i] x := by
  have v := lower_clock x i
  by_contra! p
  rw [show T^[i] x = 0 by omega,mul_zero] at v
  omega

lemma gull_away (u : 0 < y) (q : ¬ReachesOne y) (i : ℕ) : 2 < T^[i] y := by
  have v := gull_pos u i
  by_contra! p
  exact q (settled_one (show Settled i y by unfold Settled;omega))

end CollatzConjecture.Ceiling.SameDateAgreement

namespace CollatzConjecture.Ceiling.SameDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

open MeasureTheory ProbabilityTheory

lemma gull_phi : Tendsto harborPhi atBot (𝓝 0) ∧ Tendsto harborPhi atTop (𝓝 1) := by
  have e : harborPhi = ⇑(cdf (gaussianReal 0 1)) := by
    funext t
    rw [cdf_eq_real]
    rfl
  rw [e]
  exact ⟨tendsto_cdf_atBot _,tendsto_cdf_atTop _⟩

noncomputable def gullCenter := Real.log 2 / scale
noncomputable def gullWidth := (Real.log 3/2)/scale/harborRoot (Real.log 2)

lemma gull_center : 0 < gullCenter ∧ gullCenter ≤ 6 := by
  have z := scale_pos
  rw [gullCenter,div_le_iff₀ z]
  exact ⟨div_pos (Real.log_pos (by norm_num)) z,by linarith only [creek_scale,Real.log_two_lt_d9]⟩

lemma gull_width : 0 < gullWidth := by
  have z := scale_pos
  have t := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have f := Real.log_pos (by norm_num : (1:ℝ) < 3)
  unfold gullWidth harborRoot
  positivity

lemma gull_root (u : 0 < m) :
    harborRoot (Real.log ↑(2^m:ℕ)) = harborRoot (Real.log 2)/√(m:ℝ) := by
  have t := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have f : scale/((m:ℝ)*Real.log 2) = scale/Real.log 2/m := by
    field_simp
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,harborRoot,harborRoot,f,
    Real.sqrt_div (div_nonneg scale_pos.le t.le)]

lemma gull_scaled (u : 0 < m) (S : Finset ℕ) (x : ℕ) :
    harborClock S 1 0 (2^m) x * (gullWidth*√(m:ℝ)) =
    (cedarTime S (x+1):ℝ)-gullCenter*m := by
  have p := scale_pos
  have a := Real.log_pos (by norm_num : (1:ℝ) < 3)
  have b : 0 < harborRoot (Real.log 2) :=
    Real.sqrt_pos.mpr (div_pos p (Real.log_pos (by norm_num)))
  have e : 0 < √(m:ℝ) := by positivity
  rw [harborClock,one_mul,zero_mul,add_zero,harborTime,gull_root u,Nat.cast_pow,
    Nat.cast_ofNat,Real.log_pow,gullCenter,gullWidth]
  field_simp

lemma gull_date (u : 0 < m) (p : harborClock S 1 0 (2^m) x ≤ 0) :
    cedarTime S (x+1) ≤ 8*m := by
  have a := mul_nonpos_of_nonpos_of_nonneg p
    (mul_nonneg gull_width.le (Real.sqrt_nonneg (m:ℝ)))
  rw [gull_scaled u] at a
  have z := mul_le_mul_of_nonneg_right gull_center.2 (Nat.cast_nonneg (α:=ℝ) m)
  exact_mod_cast (show (cedarTime S (x+1):ℝ) ≤ 8*m by
    linarith only [a,z,Nat.cast_nonneg (α:=ℝ) m])

end CollatzConjecture.Ceiling.SameDateAgreement

namespace CollatzConjecture.Ceiling.SameDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

noncomputable def gullRead (y : ℕ) (X : ℝ) (N : ℕ) :=
  (harborHits {y} N).filter (fun x => harborClock {y} 1 0 N x ≤ X)

lemma gull_read (y : ℕ) (X : ℝ) (N x : ℕ) :
    x ∈ gullRead y X N ↔ (x < N ∧ AshReach {y} (x+1)) ∧ harborClock {y} 1 0 N x ≤ X := by
  simp only [gullRead,harborHits,mem_filter,mem_range]

noncomputable def gullBand (y : ℕ) (X : ℝ) (m : ℕ) :=
  gullRead y 0 (2^m) \ gullRead y X (2^m)

lemma gull_band (y : ℕ) (X : ℝ) (m x : ℕ) :
    x ∈ gullBand y X m ↔ (x < 2^m ∧ AshReach {y} (x+1)) ∧
      X < harborClock {y} 1 0 (2^m) x ∧ harborClock {y} 1 0 (2^m) x ≤ 0 := by
  rw [gullBand,Finset.mem_sdiff,gull_read,gull_read,← not_le (a:=harborClock {y} 1 0 (2^m) x)]
  tauto

lemma gull_diff (z : X ≤ 0) (y m : ℕ) :
    ((gullBand y X m).card:ℝ) / ↑(2^m:ℕ) =
    harborFraction {y} 1 0 0 (2^m) - harborFraction {y} 1 0 X (2^m) := by
  have v : gullRead y X (2^m) ⊆ gullRead y 0 (2^m) := by
    intro x h
    obtain ⟨p,q⟩ := (gull_read ..).mp h
    exact (gull_read ..).mpr ⟨p,q.trans z⟩
  rw [gullBand,card_sdiff_of_subset v,Nat.cast_sub (card_le_card v),sub_div]
  rfl

lemma gull_infinite : Tendsto (fun m : ℕ => (2:ℕ)^m) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

theorem gull_thick (o : Odd y) (p : 0 < ρ)
    (a : Tendsto (positiveStartsFraction (AshReach {y})) atTop (𝓝 ρ)) :
    ∃ X : ℝ, X < 0 ∧ ∀ᶠ m : ℕ in atTop, ρ/8*2^m ≤ ((gullBand y X m).card:ℝ) := by
  obtain ⟨X,z,e⟩ := ((eventually_lt_atBot (0:ℝ)).and
    (gull_phi.1.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).exists
  have b := harbor_fraction (gull_ash o) a (by norm_num : (1:ℝ)+0=1)
  have f := (b 0).sub (b X)
  rw [harbor_half] at f
  have v : ρ/8 < ρ*(1/2)-ρ*harborPhi X := by
    linarith only [mul_lt_mul_of_pos_left e p,p]
  refine ⟨X,z,?_⟩
  filter_upwards [gull_infinite.eventually (f.eventually (lt_mem_nhds v))] with m h
  have q : ρ/8 < ((gullBand y X m).card:ℝ) / ↑(2^m:ℕ) := by
    rw [gull_diff z.le];exact h
  rw [Nat.cast_pow,Nat.cast_ofNat,lt_div_iff₀ (by positivity)] at q
  exact q.le

end CollatzConjecture.Ceiling.SameDateAgreement

namespace CollatzConjecture.Ceiling.SameDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

noncomputable def gullDates (y : ℕ) (X : ℝ) (m : ℕ) :=
  (gullBand y X m).image (fun x => cedarTime {y} (x+1))

lemma gull_band_range (u : 0 < m) (h : j ∈ gullDates y X m) :
    gullCenter*m+X*(gullWidth*√(m:ℝ)) ≤ j ∧ (j:ℝ) ≤ gullCenter*m := by
  obtain ⟨x,g,rfl⟩ := mem_image.mp h
  obtain ⟨_,v,w⟩ := (gull_band ..).mp g
  have b := mul_nonneg gull_width.le (Real.sqrt_nonneg (m:ℝ))
  have p := mul_le_mul_of_nonneg_right v.le b
  have q := mul_nonpos_of_nonpos_of_nonneg w b
  rw [gull_scaled u] at p q
  constructor <;> linarith only [p,q]

lemma gull_integers (h : ∀ j ∈ A, X ≤ (j:ℝ) ∧ (j:ℝ) ≤ Y) (z : X ≤ Y) :
    (A.card:ℝ) ≤ Y-X+1 := by
  rcases A.eq_empty_or_nonempty with e|e
  · rw [e,card_empty,Nat.cast_zero];linarith only [z]
  have v : A ⊆ Icc (A.min' e) (A.max' e) :=
    fun x b => mem_Icc.mpr ⟨A.min'_le x b,A.le_max' x b⟩
  have t := card_le_card v
  have g : A.min' e ≤ A.max' e := A.min'_le _ (A.max'_mem e)
  rw [Nat.card_Icc] at t
  have r : (A.card:ℝ)+(A.min' e:ℝ) ≤ (A.max' e:ℝ)+1 := by
    exact_mod_cast (show A.card+A.min' e ≤ A.max' e+1 by omega)
  linarith only [r,(h _ (A.min'_mem e)).1,(h _ (A.max'_mem e)).2]

lemma gull_dates (z : X < 0) (u : 0 < m) (y : ℕ) :
    ((gullDates y X m).card:ℝ) ≤ (1-X*gullWidth)*√(m:ℝ) := by
  have h := gull_integers (A:=gullDates y X m) (fun _ g => gull_band_range u g)
    (add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg z.le (mul_nonneg gull_width.le (Real.sqrt_nonneg _))))
  have e : 1 ≤ √(m:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast u)
  linarith only [h,e]

end CollatzConjecture.Ceiling.SameDateAgreement

namespace CollatzConjecture.Ceiling.SameDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

/-- Index starts by 0,...,N-1. Read the actual positive starts 1,...,N. -/
def gullEnd (r x : ℕ) := T^[r] (x+1)

def gullHigh (N r : ℕ) := ((range N).image (gullEnd r)).filter (fun y => 2 < y)

def gullFibre (N r y : ℕ) := ((range N).filter (fun x => gullEnd r x = y)).card

/-- Count ordered pairs with replacement agreeing at one date above 2. -/
def gullSquare (N r : ℕ) := ∑ y ∈ gullHigh N r, (gullFibre N r y)^2

lemma gull_fibre (N r y : ℕ) : (gullFibre N r y:ℝ) = shoalCount (· = y) r N := by
  rw [gullFibre,← sum_boole,shoalCount]
  refine sum_congr rfl fun x _ => ?_
  change (if gullEnd r x = y then (1:ℝ) else 0) = shoalFlag (· = y) (gullEnd r x)
  by_cases g : gullEnd r x = y <;> simp [shoalFlag,g]

lemma gull_square (N r : ℕ) : (gullSquare N r:ℝ) =
    ∑ y ∈ gullHigh N r, (gullFibre N r y:ℝ)^2 := by
  rw [gullSquare,Nat.cast_sum]
  simp only [Nat.cast_pow]

lemma gull_parts {B : Finset ℕ} (h : ∀ x ∈ A, x < N ∧ gullEnd r x ∈ B) :
    (A.card:ℝ) ≤ ∑ y ∈ B, (gullFibre N r y:ℝ) := by
  have v : (A : Set ℕ).MapsTo (gullEnd r) B := fun x g => (h x g).2
  rw [card_eq_sum_card_fiberwise v,Nat.cast_sum]
  refine sum_le_sum fun y _ => Nat.cast_le.mpr (card_le_card ?_)
  intro x e
  obtain ⟨f,b⟩ := mem_filter.mp e
  exact mem_filter.mpr ⟨mem_range.mpr (h x f).1,b⟩

lemma gull_concentration {B : Finset ℕ} (h : ∀ x ∈ A, x < N ∧ 2 < gullEnd r x ∧ gullEnd r x ∈ B) :
    (A.card:ℝ)^2 ≤ (B.card:ℝ)*gullSquare N r := by
  let V := B ∩ gullHigh N r
  have f : V ⊆ gullHigh N r := inter_subset_right
  have v : (V.card:ℝ) ≤ B.card := Nat.cast_le.mpr (card_le_card inter_subset_left)
  have e : ∀ x ∈ A, x < N ∧ gullEnd r x ∈ V := by
    intro x g
    obtain ⟨t,z,d⟩ := h x g
    exact ⟨t,mem_inter.mpr ⟨d,mem_filter.mpr
      ⟨mem_image_of_mem _ (mem_range.mpr t),z⟩⟩⟩
  have w := sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℝ)) (fun y => (gullFibre N r y:ℝ))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at w
  refine (pow_le_pow_left₀ (by positivity) (gull_parts e) 2).trans (w.trans ?_)
  rw [gull_square]
  exact mul_le_mul v (sum_le_sum_of_subset_of_nonneg f (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

end CollatzConjecture.Ceiling.SameDateAgreement

namespace CollatzConjecture.Ceiling.SameDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

lemma gull_push (b : AshReach {y} (x+1)) (h : cedarTime {y} (x+1) ≤ r) :
    gullEnd r x = T^[r-cedarTime {y} (x+1)] y := by
  have v := mem_singleton.mp (cedar_first b).1
  unfold gullEnd
  conv_lhs => rw [← Nat.sub_add_cancel h,Function.iterate_add_apply,v]

lemma gull_in_band (u : 0 < m) (t : 8*m ≤ r) (g : x ∈ gullBand y X m) :
    x < 2^m ∧ gullEnd r x = T^[r-cedarTime {y} (x+1)] y := by
  obtain ⟨⟨a,b⟩,_,d⟩ := (gull_band ..).mp g
  exact ⟨a,gull_push b ((gull_date u d).trans t)⟩

lemma gull_occupy (o : Odd y) (q : ¬ReachesOne y) (u : 0 < m) (t : 8*m ≤ r)
    (X : ℝ) :
    ((gullBand y X m).card:ℝ)^2 ≤ ((gullDates y X m).card:ℝ)*gullSquare (2^m) r := by
  let f := fun j => T^[r-j] y
  have d : 0 < y := by have := Nat.odd_iff.mp o;omega
  have e : ∀ x ∈ gullBand y X m, x < 2^m ∧ 2 < gullEnd r x ∧
      gullEnd r x ∈ (gullDates y X m).image f := by
    intro x h
    obtain ⟨b,v⟩ := gull_in_band u t h
    rw [v]
    exact ⟨b,gull_away d q _,mem_image_of_mem f (mem_image_of_mem _ h)⟩
  exact (gull_concentration e).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) (by positivity))

lemma gull_period (o : Odd y) (q : ¬ReachesOne y) (u : 0 < m) (t : 8*m ≤ r)
    (X : ℝ) (p : Function.IsPeriodicPt T (i+1) y) :
    ((gullBand y X m).card:ℝ)^2 ≤ ((i:ℝ)+1)*gullSquare (2^m) r := by
  let f := fun j => T^[j] y
  have d : 0 < y := by have := Nat.odd_iff.mp o;omega
  have e : ∀ x ∈ gullBand y X m, x < 2^m ∧ 2 < gullEnd r x ∧
      gullEnd r x ∈ (range (i+1)).image f := by
    intro x h
    obtain ⟨b,v⟩ := gull_in_band u t h
    rw [v]
    refine ⟨b,gull_away d q _,mem_image.mpr ⟨_,?_,p.iterate_mod_apply _⟩⟩
    exact mem_range.mpr (Nat.mod_lt _ (by omega))
  have v : (((range (i+1)).image f).card:ℝ) ≤ i+1 := by
    exact_mod_cast (card_image_le.trans_eq (card_range _))
  exact (gull_concentration e).trans (mul_le_mul_of_nonneg_right v (by positivity))

end CollatzConjecture.Ceiling.SameDateAgreement

namespace CollatzConjecture.Ceiling.SameDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

/-- Probability of the event on uniform, independent starts through 2^m. -/
noncomputable def gullAgree (m r : ℕ) := (gullSquare (2^m) r:ℝ) / ((2:ℝ)^m)^2

lemma gull_nn (m r : ℕ) : 0 ≤ gullAgree m r := by
  unfold gullAgree
  positivity

lemma gull_bound {Q : ℝ} (p : 0 < ρ) (c : 0 < C) (v : ρ/8*2^m ≤ (A.card:ℝ))
    (h : (A.card:ℝ)^2 ≤ C*Q*gullSquare (2^m) r) :
    (ρ/8)^2/C ≤ Q*gullAgree m r := by
  rw [gullAgree,← mul_div_assoc,div_le_div_iff₀ c (by positivity)]
  have t := (pow_le_pow_left₀ (by positivity) v 2).trans h
  rw [mul_pow] at t
  exact t.trans_eq (by ring)

/-- If even one start fails, no choice of late reading dates can
make the square negligible on the scale 1/sqrt(m). -/
theorem gull_lower (u : 0 < x) (q : ¬ReachesOne x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ r ≥ 8*m, c ≤ √(m:ℝ)*gullAgree m r := by
  obtain ⟨y,o,l,_,ρ,p,a⟩ := gull_source u q
  obtain ⟨X,z,h⟩ := gull_thick o p a
  have b : 0 < 1-X*gullWidth :=
    sub_pos.mpr ((mul_neg_of_neg_of_pos z gull_width).trans zero_lt_one)
  refine ⟨(ρ/8)^2/(1-X*gullWidth),by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with m v d
  intro r t
  exact gull_bound p b v ((gull_occupy o l d t X).trans
    (mul_le_mul_of_nonneg_right (gull_dates z d y) (by positivity)))

/-- A second positive cycle would even force unscaled agreement. -/
theorem gull_cycle (u : 0 < x) (q : ¬ReachesOne x) (w : T^[i+1] x = x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ r ≥ 8*m, c ≤ gullAgree m r := by
  obtain ⟨y,o,l,⟨j,rfl⟩,ρ,p,a⟩ := gull_source u q
  obtain ⟨X,_,h⟩ := gull_thick o p a
  have f : Function.IsPeriodicPt T (i+1) x := w
  refine ⟨(ρ/8)^2/((i:ℝ)+1),by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with m v d
  intro r t
  rw [← one_mul (gullAgree m r)]
  exact gull_bound p (by positivity) v
    (by rw [mul_one];exact gull_period o l d t X (f.apply_iterate j))

end CollatzConjecture.Ceiling.SameDateAgreement

namespace CollatzConjecture.Ceiling.SameDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

/-- No further positive cycles for the shortcut map. -/
def GullSimple : Prop := ∀ y, 2 < y → ∀ i : ℕ, T^[i+1] y ≠ y

lemma gull_return (v : 2 < y) (w : T^[i+1] y = y) : ¬ReachesOne y := by
  intro p
  have f : Function.IsPeriodicPt T (i+1) y := w
  obtain ⟨A,b⟩ := eventually_atTop.mp (settled_eventually y)
  have e := (b (A*(i+1)) (by rw [Nat.mul_add,Nat.mul_one];omega)).mpr p
  have t := f.iterate_mod_apply (A*(i+1))
  rw [Nat.mul_mod_left,Function.iterate_zero_apply] at t
  unfold Settled at e
  omega

lemma gull_simple (p : ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) :
    GullSimple := fun y v _ w => gull_return v w (p y (by omega))

lemma gull_late (X : ℝ) : ∀ᶠ m : ℕ in atTop, ∀ x ∈ gullRead 1 X (2^m),
    cedarTime {1} (x+1) ≤ 8*m := by
  have z : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [z.eventually (eventually_ge_atTop (X*gullWidth)),eventually_gt_atTop 0]
    with m b u
  intro x h
  have e := mul_le_mul_of_nonneg_right ((gull_read ..).mp h).2
    (mul_nonneg gull_width.le (Real.sqrt_nonneg (m:ℝ)))
  rw [gull_scaled u,← mul_assoc] at e
  have g := mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg (m:ℝ))
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at g
  have a := mul_le_mul_of_nonneg_right gull_center.2 (Nat.cast_nonneg (α:=ℝ) m)
  exact_mod_cast (show (cedarTime {1} (x+1):ℝ) ≤ 8*m by
    linarith only [e,g,a,Nat.cast_nonneg (α:=ℝ) m])

lemma gull_read_home (t : ∀ x ∈ gullRead 1 X N, cedarTime {1} (x+1) ≤ r)
    (h : x ∈ gullRead 1 X N) : x < N ∧ gullEnd r x ≤ 2 := by
  obtain ⟨⟨b,v⟩,_⟩ := (gull_read ..).mp h
  have a : Settled r (x+1) := by
    have e := t x h
    clear t
    induction r,e using Nat.le_induction with
    | base => exact Or.inl (mem_singleton.mp (cedar_first v).1)
    | succ _ _ ih => exact settled_next ih
  unfold Settled at a
  exact ⟨b,by unfold gullEnd;omega⟩

end CollatzConjecture.Ceiling.SameDateAgreement

namespace CollatzConjecture.Ceiling.SameDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

lemma gull_budget (h : ∀ x ∈ A, x < N ∧ gullEnd r x ≤ 2) :
    (∑ y ∈ gullHigh N r, (gullFibre N r y:ℝ)) ≤ (N:ℝ)-A.card := by
  let V := (range N).filter (fun x => gullEnd r x ∈ gullHigh N r)
  have f : V ∪ A ⊆ range N := by
    intro x g
    rcases mem_union.mp g with e|e
    · exact (mem_filter.mp e).1
    exact mem_range.mpr (h x e).1
  have v : Disjoint V A := by
    refine disjoint_left.mpr fun x g e => ?_
    have a := (mem_filter.mp (mem_filter.mp g).2).2
    exact a.not_ge (h x e).2
  have u := card_le_card f
  rw [card_union_of_disjoint v,card_range] at u
  rw [le_sub_iff_add_le,← Nat.cast_sum]
  exact_mod_cast (show (∑ y ∈ gullHigh N r, gullFibre N r y)+A.card ≤ N by
    unfold gullFibre
    rw [sum_card_fiberwise_eq_card_filter]
    exact u)

def GullCap (C : ℝ) (m r : ℕ) :=
  ∀ y, 2 < y → √(m:ℝ)*gullFibre (2^m) r y ≤ C*2^m

lemma gull_cap (h : GullSimple) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ r ≥ m, GullCap C m r := by
  obtain ⟨C,c,b⟩ := shoal_atoms
  refine ⟨C,c,?_⟩
  filter_upwards [b] with m g
  intro r t y u
  rw [gull_fibre]
  exact g r t _ (shoal_single (h y u))

lemma gull_upper_peak (a : GullCap C m r) :
    √(m:ℝ)*gullSquare (2^m) r ≤ C*2^m*∑ y ∈ gullHigh (2^m) r, (gullFibre (2^m) r y:ℝ) := by
  rw [gull_square,mul_sum,mul_sum]
  refine sum_le_sum fun y h => ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (a y (mem_filter.mp h).2) (by positivity)

lemma gull_upper (c : 0 < C) (a : GullCap C m r)
    (h : ∀ x ∈ A, x < 2^m ∧ gullEnd r x ≤ 2) :
    √(m:ℝ)*gullAgree m r ≤ C*(1-(A.card:ℝ)/2^m) := by
  have f := gull_budget h
  rw [Nat.cast_pow,Nat.cast_ofNat] at f
  rw [gullAgree,← mul_div_assoc,div_le_iff₀ (by positivity)]
  refine ((gull_upper_peak a).trans (mul_le_mul_of_nonneg_left f (by positivity))).trans_eq ?_
  field_simp

end CollatzConjecture.Ceiling.SameDateAgreement

namespace CollatzConjecture.Ceiling.SameDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

lemma gull_home_limit (a : Tendsto basinOneFraction atTop (𝓝 ρ)) (X : ℝ) :
    Tendsto (fun m : ℕ => ((gullRead 1 X (2^m)).card:ℝ)/2^m)
      atTop (𝓝 (ρ*harborPhi X)) := by
  refine ((harbor_home a X).comp gull_infinite).congr fun m => ?_
  rw [Function.comp_apply,harborFraction,Nat.cast_pow,Nat.cast_ofNat]
  rfl

/-- Under absence of other cycles, the rescaled square has a uniform
upper bound proportional to the density of misses, up to o(1). -/
theorem gull_survivors (h : GullSimple) (a : Tendsto basinOneFraction atTop (𝓝 ρ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      ∀ r ≥ 8*m, √(m:ℝ)*gullAgree m r < C*(1-ρ)+ε := by
  obtain ⟨C,c,b⟩ := gull_cap h
  refine ⟨C,c,?_⟩
  intro ε e
  have f := ((gull_phi.2.const_mul ρ).const_sub 1).const_mul C
  rw [mul_one] at f
  obtain ⟨X,z⟩ := (f.eventually (gt_mem_nhds (lt_add_of_pos_right _ e))).exists
  have v := ((gull_home_limit a X).const_sub 1).const_mul C
  filter_upwards [b,gull_late X,v.eventually (gt_mem_nhds z)] with m j g t
  intro r l
  exact lt_of_le_of_lt (gull_upper c (j r (by omega))
    (A:=gullRead 1 X (2^m)) (fun _ b => gull_read_home (fun x u => (g x u).trans l) b)) t

theorem gull_good (p : ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      ∀ r ≥ 8*m, √(m:ℝ)*gullAgree m r < ε := by
  obtain ⟨ρ,a,_⟩ := harmonic_law ash_one
  rw [ash_home] at a
  have b : ρ = 1 := (pond_laws a).2.mpr p
  obtain ⟨C,_,w⟩ := gull_survivors (gull_simple p) a
  simpa only [b,sub_self,mul_zero,zero_add] using w

end CollatzConjecture.Ceiling.SameDateAgreement

namespace CollatzConjecture.Ceiling.SameDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

/-- The probability without the square-root factor detects extra
cycles, even if some orbits escape. -/
theorem gull_cycle_iff :
    ((∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ m ≥ A, ∃ r ≥ 8*m, gullAgree m r < ε) ↔
      GullSimple) ∧
    (GullSimple → ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      ∀ r ≥ m, gullAgree m r < ε) := by
  have b : GullSimple → ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      ∀ r ≥ m, gullAgree m r < ε := by
    intro h ε e
    obtain ⟨C,c,t⟩ := gull_cap h
    have z : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [t,z.eventually (eventually_gt_atTop (C/ε))] with m d v
    intro r j
    have a := gull_upper c (d r j) (A:=∅) (by simp)
    rw [card_empty,Nat.cast_zero,zero_div,sub_zero,mul_one] at a
    exact lt_of_mul_lt_mul_left (a.trans_lt ((div_lt_iff₀ e).mp v)) (Real.sqrt_nonneg _)
  refine ⟨⟨?_,?_⟩,b⟩
  · intro h y d i w
    obtain ⟨c,p,t⟩ := gull_cycle (by omega : 0 < y) (gull_return d w) w
    obtain ⟨A,z⟩ := eventually_atTop.mp t
    obtain ⟨m,u,r,v,e⟩ := h c p A
    exact e.not_ge (z m u r v)
  intro h ε e A
  obtain ⟨m,u,t⟩ := ((eventually_ge_atTop A).and (b h ε e)).exists
  exact ⟨m,u,8*m,le_rfl,t _ (by omega)⟩

noncomputable def gullScore (m : ℕ) := √(m:ℝ)*gullAgree m (8*m)

/-- An arbitrarily small rescaled square along unbounded sample
sizes would settle Collatz. The reading dates can be chosen freely
beyond 8m. This smallness is open. -/
theorem gull_test :
    ((∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ m ≥ A, ∃ r ≥ 8*m, √(m:ℝ)*gullAgree m r < ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ∧
    (Tendsto gullScore atTop (𝓝 0) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) := by
  have a : (∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ m ≥ A, ∃ r ≥ 8*m, √(m:ℝ)*gullAgree m r < ε) →
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
    intro h x u
    by_contra q
    obtain ⟨c,p,t⟩ := gull_lower u q
    obtain ⟨A,z⟩ := eventually_atTop.mp t
    obtain ⟨m,v,r,w,e⟩ := h c p A
    exact e.not_ge (z m v r w)
  have b : (∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) →
      Tendsto gullScore atTop (𝓝 0) := by
    intro p
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    filter_upwards [gull_good p ε e] with m h
    rw [Real.dist_eq,sub_zero,gullScore,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (gull_nn ..))]
    exact h _ le_rfl
  have f : Tendsto gullScore atTop (𝓝 0) → ∀ ε : ℝ, 0 < ε → ∀ A : ℕ,
      ∃ m ≥ A, ∃ r ≥ 8*m, √(m:ℝ)*gullAgree m r < ε := by
    intro t ε e A
    obtain ⟨m,v,h⟩ := ((eventually_ge_atTop A).and (t.eventually (gt_mem_nhds e))).exists
    exact ⟨m,v,8*m,le_rfl,h⟩
  exact ⟨⟨a,f ∘ b⟩,⟨a ∘ f,b⟩⟩

end CollatzConjecture.Ceiling.SameDateAgreement

namespace CollatzConjecture.Ceiling.SameDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation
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

/-- A completely finite comparison using only integers, for any
precision k, at one specified date. -/
def gullBelow (k m : ℕ) :=
  k^2*m*(gullSquare (2^m) (8*m))^2 < (2^m)^4

lemma gull_compare (w : 0 < k) (m : ℕ) :
    gullBelow k m ↔ gullScore m < 1/k := by
  let Q : ℝ := (gullSquare (2^m) (8*m):ℝ)
  have f : 0 ≤ Q := by unfold Q;positivity
  have v : (0:ℝ) < k := by positivity
  have e : gullScore m = √(m:ℝ)*Q/((2:ℝ)^m)^2 := by rw [gullScore,gullAgree,mul_div_assoc]
  rw [e,div_lt_div_iff₀ (by positivity) v,one_mul]
  rw [← sq_lt_sq₀ (by positivity : 0 ≤ √(m:ℝ)*Q*k) (by positivity)]
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),← pow_mul,
    mul_comm ((m:ℝ)*Q^2),← mul_assoc]
  unfold Q
  unfold gullBelow
  norm_cast

/-- Only one same-date square on a finite sample appears per comparison.
No density, first-hit event or hypothetical orbit occurs in the test. -/
theorem gull_integer :
    (∀ k : ℕ, 0 < k → ∀ A : ℕ, ∃ m ≥ A, gullBelow k m) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
  constructor
  · intro h
    apply gull_test.1.mp
    intro ε e A
    obtain ⟨k,v⟩ := exists_nat_gt (1/ε)
    have z : 0 < k := by exact_mod_cast (show (0:ℝ) < k from lt_trans (by positivity) v)
    obtain ⟨m,t,d⟩ := h k z A
    have a : (1:ℝ)/k < ε := by
      rw [div_lt_iff₀ (by positivity),mul_comm]
      exact (div_lt_iff₀ e).mp v
    exact ⟨m,t,8*m,le_rfl,lt_trans ((gull_compare z m).mp d) a⟩
  intro p k w A
  obtain ⟨m,u,t⟩ := ((eventually_ge_atTop A).and
    ((gull_test.2.mpr p).eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/k)))).exists
  exact ⟨m,u,(gull_compare w m).mpr t⟩

end CollatzConjecture.Ceiling.SameDateAgreement
