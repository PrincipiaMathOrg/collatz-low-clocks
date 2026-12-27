import Collatz.Community.Ledger.TwoDateAgreement
import Collatz.Community.Ledger.PhaseVariation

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
# Any two late dates separated by more than the square-root scale

Lean proof of Matthew Hart's 8m and 9m mixed agreement comparison
in the companion to n-5c339fad7b, and the same conclusion for
all gaps growing faster than sqrt(m). Builds on TwoDateAgreement,
CommonRayCoefficient, and the community trit and density modules
by jtsonis based on work of Lech Mazur.

* bight_flat. For an endpoint test f with f <= f after p steps for
  some fixed positive p, the one-date change tends to zero on every
  reciprocal subinterval of a factor-three window, uniformly as both
  date and log-scale grow. A one-sided use of irrationality suffices.
* bight_acceleration and bight_point. The small subinterval averages
  yield a second difference o(1/sqrt(m)) on the full window. Thus
  the positive mass lost by any fixed periodic endpoint at a later
  date is o(1/sqrt(m)), uniformly in all later dates.
* bight_upper. The short-cycle contribution is negligible. There is
  no divisibility hypothesis on the gap and no assumed period bound.
* haven_cross. The retained cross term at the separated dates is
  negligible. Use the tightness of the difference of two actual
  hitting times on a finite set of common representatives.
* haven_limit. For r >= 8m and d/sqrt(m) tending to infinity, average
  the positive drop in reciprocal mass from r to r+d on the uniform
  endpoints at r. The same coefficient as in CommonRayCoefficient
  follows with no per-point return check.
* haven_score and haven_test. Specialize to r = 8m and r+d = 9m.

This identifies the escape term. Its vanishing remains open.
-/

namespace CollatzConjecture.Ceiling.UnrestrictedDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient TwoDateAgreement
open PhaseVariation (forward_gap)
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

/-- Eventual comparison for any sufficiently late date and high log cutoff.
The two can be chosen independently. The interval width may vary. -/
def BightMove (f : ℕ → ℝ) (Z : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ r ≥ A, ∀ X : ℝ, A ≤ X → ∀ Y : ℝ,
    0 ≤ Y → Y ≤ shoreWidth → shoalWindow f Y r X ≤ shoalWindow f Y r (X+Z)+ε

lemma bight_zero (f : ℕ → ℝ) : BightMove f 0 := by
  intro ε e
  exact ⟨0,fun _ _ _ _ _ _ _ => by rw [add_zero];exact le_add_of_nonneg_right e.le⟩

lemma bight_add (a : BightMove f Z) (b : BightMove f W) : BightMove f (Z+W) := by
  intro ε h
  obtain ⟨i,u⟩ := a (ε/2) (by positivity)
  obtain ⟨j,v⟩ := b (ε/2) (by positivity)
  obtain ⟨n,l⟩ := exists_nat_gt ((j:ℝ)-Z)
  refine ⟨max i (max j n),?_⟩
  intro r t X p Y e g
  simp only [Nat.cast_max,max_le_iff] at t p
  have q := u r t.1 X p.1 Y e g
  have z := v r t.2.1 (X+Z) (by linarith only [l,p.2.2]) Y e g
  rw [← add_assoc X]
  linarith only [q,z]

lemma bight_mul (a : BightMove f Z) (n : ℕ) : BightMove f (n*Z) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul];exact bight_zero _
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact bight_add ih a

end CollatzConjecture.Ceiling.UnrestrictedDateAgreement

namespace CollatzConjecture.Ceiling.UnrestrictedDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient TwoDateAgreement
open PhaseVariation (forward_gap)
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

lemma bight_edge (b : ∀ i, |f i| ≤ 1) (e : 0 < ε) (p : 1/ε ≤ X)
    (u : 0 ≤ Z) (v : Z ≤ Real.log (1+ε)) (r : ℕ) :
    |shoalWindow f Z r X| ≤ 2*ε := by
  have a : 0 < strandCut X := strand_cut_pos X
  have l := shoal_le (show X ≤ X+Z by linarith only [u])
  have t : Real.exp Z ≤ 1+ε := (Real.exp_le_exp.mpr v).trans_eq
    (Real.exp_log (by positivity))
  have g : (strandCut (X+Z):ℝ) ≤ strandCut X*(1+ε)+1 := by
    refine (strand_ceil _).2.le.trans ?_
    rw [Real.exp_add]
    gcongr
    exact (strand_ceil X).1
  have q : 1 ≤ strandCut X*ε :=
    (div_le_iff₀ e).mp (p.trans (by linarith only [Real.add_one_le_exp X,(strand_ceil X).1]))
  refine (shoal_size (f:=shoalRead f r) (fun _ => b _) a l).trans ?_
  rw [div_le_iff₀ (by positivity),Nat.cast_sub l]
  linarith only [g,q]

lemma bight_small (b : ∀ i, |f i| ≤ 1) (e : 0 < ε) (p : 1/ε ≤ X)
    (u : 0 ≤ Z) (v : Z ≤ Real.log (1+ε)) (r : ℕ) (l : 0 ≤ Y) :
    |shoalWindow f Y r (X+Z)-shoalWindow f Y r X| ≤ 4*ε := by
  have h : shoalWindow f Y r (X+Z)-shoalWindow f Y r X =
      shoalWindow f Z r (X+Y)-shoalWindow f Z r X := by
    unfold shoalWindow
    rw [show X+Z+Y=X+Y+Z by ring]
    exact shoal_four _ (shoal_le (by linarith)) (shoal_le (by linarith))
      (shoal_le (by linarith)) (shoal_le (by linarith))
  rw [h]
  exact (abs_sub ..).trans ((add_le_add (bight_edge b e (by linarith only [p,l] : 1/ε ≤ X+Y)
    u v r) (bight_edge b e p u v r)).trans_eq (by ring))

end CollatzConjecture.Ceiling.UnrestrictedDateAgreement

namespace CollatzConjecture.Ceiling.UnrestrictedDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient TwoDateAgreement
open PhaseVariation (forward_gap)
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

lemma bight_seed (p : 0 < n) (e : 0 < ε) (a : BightMove f shoreWidth)
    (b : BightMove f (-((n:ℝ)*harborLeft))) :
    ∃ Z : ℝ, 0 < Z ∧ Z < ε ∧ BightMove f Z := by
  obtain ⟨i,j,_,v,w⟩ := forward_gap (show 0 < ε/(n:ℝ) by positivity)
  have g : 0 < (n:ℝ) := by exact_mod_cast p
  refine ⟨(n:ℝ)*((j:ℝ)*Real.log 3-i*Real.log 2),mul_pos g v,?_,?_⟩
  · rw [mul_comm]
    exact (lt_div_iff₀ g).mp w
  rw [show (n:ℝ)*((j:ℝ)*Real.log 3-i*Real.log 2) =
      (↑(n*j):ℝ)*shoreWidth + (i:ℝ)*(-((n:ℝ)*harborLeft)) by
    unfold shoreWidth harborLeft;push_cast;ring]
  exact bight_add (bight_mul a _) (bight_mul b _)

/-- It suffices to have the two one-sided shifts log 3 and -p log 2.
Use a small positive shift from the community irrationality argument. -/
theorem bight_dense (p : 0 < n) (l : ∀ i, |f i| ≤ 1) (a : BightMove f shoreWidth)
    (b : BightMove f (-((n:ℝ)*harborLeft))) (w : 0 ≤ W) : BightMove f W := by
  intro ε e
  have g : 0 < ε/8 := by positivity
  obtain ⟨Z,u,v,t⟩ := bight_seed p (Real.log_pos (by linarith only [g] : 1 < 1+ε/8)) a b
  let j := ⌊W/Z⌋₊
  let D := (j:ℝ)*Z
  have d : 0 ≤ D := by unfold D;positivity
  have q : D ≤ W := (le_div_iff₀ u).mp (Nat.floor_le (by positivity))
  have y : W-D ≤ Real.log (1+ε/8) := by
    have r := (div_lt_iff₀ u).mp (Nat.lt_floor_add_one (W/Z))
    unfold D j
    linarith only [v,r]
  obtain ⟨i,h⟩ := bight_mul t j (ε/2) (by positivity)
  obtain ⟨k,s⟩ := exists_nat_gt (1/(ε/8))
  refine ⟨max i k,?_⟩
  intro r z X x Y c m
  rw [Nat.cast_max,max_le_iff] at x
  have o := bight_small l g (by linarith only [s,d,x.2] : 1/(ε/8) ≤ X+D)
    (sub_nonneg.mpr q) y r c
  rw [show X+D+(W-D)=X+W by ring] at o
  have h₁ : shoalWindow f Y r X ≤ shoalWindow f Y r (X+D)+ε/2 :=
    h r (by omega) X x.1 Y c m
  linarith only [h₁,(abs_le.mp o).1]

end CollatzConjecture.Ceiling.UnrestrictedDateAgreement

namespace CollatzConjecture.Ceiling.UnrestrictedDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient TwoDateAgreement
open PhaseVariation (forward_gap)
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

lemma bight_rate (g : 0 < ε) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C/√(k:ℝ) ≤ ε :=
  (show Tendsto (fun k : ℕ => C/√(k:ℝ)) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).eventually (ge_mem_nhds g)

lemma bight_width (b : ∀ i, |f i| ≤ 1) (e : 0 < ε) :
    ∃ A : ℕ, ∀ r ≥ A, ∀ X : ℝ, A ≤ X → ∀ Y : ℝ, 0 ≤ Y → Y ≤ shoreWidth →
    |shoalWindow f Y r (X+shoreWidth)-shoalWindow f Y r X| ≤ ε := by
  obtain ⟨D,C,d,c,a⟩ := shoal_step
  obtain ⟨k,w,h⟩ := ((eventually_ge_atTop D).and (bight_rate e (4+2*C))).exists
  have v : 0 < k := by omega
  refine ⟨6*k,?_⟩
  intro r t X p Y i j
  rw [Nat.cast_mul,Nat.cast_ofNat] at p
  apply le_trans _ h
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact shoal_smooth a c.le b i j w (by omega) p v

lemma bight_trit (b : ∀ i, |f i| ≤ 1) : BightMove f shoreWidth := by
  intro ε e
  obtain ⟨A,h⟩ := bight_width b e
  refine ⟨A, fun r t X p Y u v => ?_⟩
  linarith only [(abs_le.mp (h r t X p Y u v)).1]

lemma bight_rule (b : ∀ i, |f i| ≤ 1) (e : 0 < ε) :
    ∃ A : ℕ, ∀ r ≥ A, ∀ X : ℝ, A ≤ X → ∀ Y : ℝ, 0 ≤ Y → Y ≤ shoreWidth →
    |shoalWindow f Y (r+1) X-shoalWindow f Y r (X-harborLeft)| ≤ ε := by
  obtain ⟨D,C,d,c,a⟩ := shoal_step
  have l : Tendsto (fun k : ℕ => C/(k:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  obtain ⟨k,w,h⟩ := ((eventually_ge_atTop D).and
    (l.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)))).exists
  obtain ⟨B,z⟩ := bight_width b e
  refine ⟨5*k+B+1,?_⟩
  intro r t X p Y i j
  push_cast at p
  have u := z r (by omega) (X-harborLeft) (by linarith only [p,shore_const.2.1,Nat.cast_nonneg (α:=ℝ) k]) Y i j
  rw [show X-harborLeft+shoreWidth=X+harborRight by
    linarith only [shore_const.2.2.2.2.2.2.1]] at u
  have v := a k r w (by omega) X Y (by linarith only [p,Nat.cast_nonneg (α:=ℝ) B]) i j f b
  rw [abs_le] at u v ⊢
  constructor <;> linarith only [v.1,v.2,u.1,u.2,h]

end CollatzConjecture.Ceiling.UnrestrictedDateAgreement

namespace CollatzConjecture.Ceiling.UnrestrictedDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient TwoDateAgreement
open PhaseVariation (forward_gap)
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

lemma bight_many (b : ∀ i, |f i| ≤ 1) (n : ℕ) (e : 0 < ε) :
    ∃ A : ℕ, ∀ r ≥ A, ∀ X : ℝ, A ≤ X → ∀ Y : ℝ, 0 ≤ Y → Y ≤ shoreWidth →
    |shoalWindow f Y (r+n) X-shoalWindow f Y r (X-n*harborLeft)| ≤ ε := by
  induction n generalizing ε with
  | zero => exact ⟨0,fun _ _ _ _ _ _ _ => by simpa using e.le⟩
  | succ n ih =>
    obtain ⟨i,u⟩ := ih (show 0 < ε/2 by positivity)
    obtain ⟨j,w⟩ := bight_rule b (show 0 < ε/2 by positivity)
    refine ⟨max (i+1) j,?_⟩
    intro r t X p Y g v
    rw [Nat.cast_max,Nat.cast_succ,max_le_iff] at p
    have d := u r (by omega) (X-harborLeft)
      (by linarith only [p.1,shore_const.2.1]) Y g v
    have a := w (r+n) (by omega) X p.2 Y g v
    rw [Nat.cast_succ,← Nat.add_assoc,show X-(n+1)*harborLeft = X-harborLeft-n*harborLeft by ring]
    exact (abs_sub_le _ _ _).trans ((add_le_add a d).trans_eq (by ring))

def BightPeriod (f : ℕ → ℝ) (n : ℕ) := ∀ i, f i ≤ f (T^[n] i)

lemma bight_rise (d : BightPeriod f n) (r : ℕ) (X Y : ℝ) :
    shoalWindow f Y r X ≤ shoalWindow f Y (r+n) X := by
  unfold shoalWindow shoalBand shoalRead
  refine sum_le_sum fun x _ => ?_
  rw [add_comm r n,Function.iterate_add_apply]
  exact div_le_div_of_nonneg_right (d _) (Nat.cast_nonneg _)

lemma bight_back (b : ∀ i, |f i| ≤ 1) (d : BightPeriod f n) :
    BightMove f (-((n:ℝ)*harborLeft)) := by
  intro ε e
  obtain ⟨A,u⟩ := bight_many b n e
  refine ⟨A,fun r t X p Y g v => ?_⟩
  rw [← sub_eq_add_neg]
  linarith only [(abs_le.mp (u r t X p Y g v)).2,bight_rise d r X Y]

end CollatzConjecture.Ceiling.UnrestrictedDateAgreement

namespace CollatzConjecture.Ceiling.UnrestrictedDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient TwoDateAgreement
open PhaseVariation (forward_gap)
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

/-- The first time difference is uniformly small on every subinterval
of the factor-three window, including widths depending on the date. -/
theorem bight_flat (b : ∀ i, |f i| ≤ 1) (p : 0 < n) (d : BightPeriod f n) (e : 0 < ε) :
    ∃ A : ℕ, ∀ r ≥ A, ∀ X : ℝ, A ≤ X → ∀ Y : ℝ, 0 ≤ Y → Y ≤ shoreWidth →
    |shoalWindow f Y (r+1) X-shoalWindow f Y r X| ≤ ε := by
  have q : 0 < ε/3 := by positivity
  have t {W : ℝ} (a : 0 ≤ W) := bight_dense p b (bight_trit b) (bight_back b d) a
  obtain ⟨i,u⟩ := t shore_const.1.le _ q
  obtain ⟨j,v⟩ := t shore_const.2.2.1.le _ q
  obtain ⟨l,w⟩ := bight_width b q
  obtain ⟨k,g⟩ := bight_rule b q
  refine ⟨max (max i j) (max l k)+1,?_⟩
  intro r a X h Y m z
  simp only [Nat.cast_succ,Nat.cast_max] at h
  have y : max (max (i:ℝ) j) (max (l:ℝ) k) ≤ X-harborLeft := by
    linarith only [h,shore_const.2.1]
  simp only [max_le_iff] at y
  have o := u r (by omega) _ y.1.1 Y m z
  rw [sub_add_cancel] at o
  have s := v r (by omega) X (by linarith only [y.1.2,shore_const.1]) Y m z
  have f₁ := w r (by omega) _ y.2.1 Y m z
  rw [show X-harborLeft+shoreWidth=X+harborRight by
    linarith only [shore_const.2.2.2.2.2.2.1]] at f₁
  have f₂ := g r (by omega) X (by linarith only [y.2.2,shore_const.1]) Y m z
  rw [abs_le] at f₁ f₂ ⊢
  constructor <;> linarith only [f₁.2,f₂.1,f₂.2,s,o,e]

noncomputable def bightDiff (f : ℕ → ℝ) (i : ℕ) := f (T i)-f i

lemma bight_diff (f : ℕ → ℝ) (r : ℕ) (X Y : ℝ) :
    shoalWindow (bightDiff f) Y r X =
      shoalWindow f Y (r+1) X-shoalWindow f Y r X := by
  simp only [bightDiff,shoalWindow,shoalBand,shoalRead,Function.iterate_succ_apply',
    sub_div,sum_sub_distrib]

lemma bight_flag (P : ℕ → Prop) (i : ℕ) : |bightDiff (shoalFlag P) i| ≤ 1 := by
  obtain ⟨a,b⟩ := shoal_flag P (T i)
  obtain ⟨c,d⟩ := shoal_flag P i
  rw [bightDiff,abs_le]
  constructor <;> linarith only [a,b,c,d]

end CollatzConjecture.Ceiling.UnrestrictedDateAgreement

namespace CollatzConjecture.Ceiling.UnrestrictedDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient TwoDateAgreement
open PhaseVariation (forward_gap)
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

lemma bight_scaled (g : 0 < k) : √(k:ℝ)*(C/k) = C/√(k:ℝ) := by
  rw [eq_div_iff (by positivity),mul_right_comm,Real.mul_self_sqrt (Nat.cast_nonneg _),
    mul_div_cancel₀ _ (by positivity)]

lemma bight_smooth (a : ShoalRule D C)
    (b : ∀ i, |f i| ≤ 1) (u : 0 ≤ Y) (v : Y ≤ shoreWidth)
    (d : D ≤ k) (l : 2*k ≤ r) (p : 6*k ≤ X) (h : 0 < k) (e : 0 < ε)
    (w : ∀ x : ℝ, X-k ≤ x → |shoalWindow f Y (r-k) x| ≤ ε) :
    √(k:ℝ)*|shoalMass f r (X+Y)-shoalMass f r X| ≤ 2*ε+2*(C/√(k:ℝ)) := by
  rw [shoal_exchange _ _ _ u]
  have t := shoal_stage a b u v d (show k ≤ r-k by omega) p h
  have y := shoal_stage a b u v d (show k ≤ r-k by omega)
    (by linarith only [p,shore_const.2.2.2.2.1] : 6*k ≤ X+shoreWidth) h
  rw [Nat.sub_add_cancel (by omega)] at t y
  have g := shore_smooth (Real.sqrt_nonneg (k:ℝ))
    (by rw [Real.sq_sqrt (by positivity)];linarith : √(k:ℝ)^2 ≤ (k:ℝ)+1)
    e.le (X:=X) (D₀:=shoalWindow f Y (r-k)) (fun x z _ => w x z)
  rw [shoreDelta] at g
  have q (i j m n : ℝ) : |i-j| ≤ |i-m|+|m-n|+|j-n| := by
    have o := abs_sub_le i n j
    rw [abs_sub_comm n j] at o
    linarith only [o,abs_sub_le i m n]
  let F := shoreWalk k (shoalWindow f Y (r-k))
  have s := q (shoalWindow f Y r (X+shoreWidth)) (shoalWindow f Y r X) (F (X+shoreWidth)) (F X)
  unfold F at s
  have z := mul_le_mul_of_nonneg_left (s.trans (add_le_add (add_le_add y le_rfl) t))
    (Real.sqrt_nonneg (k:ℝ))
  rw [mul_add,mul_add,bight_scaled h] at z
  linarith only [z,g]

end CollatzConjecture.Ceiling.UnrestrictedDateAgreement

namespace CollatzConjecture.Ceiling.UnrestrictedDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient TwoDateAgreement
open PhaseVariation (forward_gap)
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

/-- Small short-window averages of the difference improve the scale
of the next time difference on the whole factor-three interval. -/
lemma bight_acceleration (b : ∀ i, |f i| ≤ 1) (p : 0 < n) (d : BightPeriod f n)
    (w : ∀ i, |bightDiff f i| ≤ 1) (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ r ≥ 2*k, ∀ X : ℝ, 7*k ≤ X →
      √(k:ℝ)*|shoalMass (bightDiff f) (r+1) X-shoalMass (bightDiff f) r X| ≤ ε := by
  obtain ⟨D,C,u,c,a⟩ := shoal_step
  have t : 0 < ε/5 := by positivity
  obtain ⟨A,z⟩ := bight_flat b p d t
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop D,bight_rate t C] with k i j y
  intro r l X g
  have h : 0 < k := by omega
  have m : (1:ℝ) ≤ k := by exact_mod_cast h
  have q : (A:ℝ) ≤ k := by exact_mod_cast i
  have F (Y Z : ℝ) (s : 0 ≤ Y) (v : Y ≤ shoreWidth) (o : 6*k ≤ Z) :
      √(k:ℝ)*|shoalMass (bightDiff f) r (Z+Y)-shoalMass (bightDiff f) r Z| ≤ 4*(ε/5) := by
    refine (bight_smooth a w s v j l o h t ?_).trans (by linarith only [y])
    intro x h'
    rw [bight_diff]
    exact z _ (by omega) _ (by linarith only [q,m,o,h']) _ s v
  obtain ⟨g₁,g₂,g₃,g₄,g₅,_⟩ := shore_const
  have left₁ := F _ (X-harborLeft) g₁.le (g₂.trans g₅) (by linarith only [m,g,g₂])
  have right₂ := F _ X g₃.le (g₄.trans g₅) (by linarith only [m,g])
  rw [sub_add_cancel,abs_sub_comm] at left₁
  refine (shoal_join (Real.sqrt_nonneg _) ?_ left₁ right₂).trans
    (by linarith only [y] : C/√(k:ℝ)+4*(ε/5) ≤ ε)
  have f₁ := a k r j (by omega) X _ (by linarith only [m,g]) (by linarith only [g₅])
    (le_refl shoreWidth) _ w
  refine (mul_le_mul_of_nonneg_left f₁ (Real.sqrt_nonneg _)).trans ?_
  rw [← bight_scaled h]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left c.le (by positivity)
    (by nlinarith only [m])) (Real.sqrt_nonneg _)

end CollatzConjecture.Ceiling.UnrestrictedDateAgreement

namespace CollatzConjecture.Ceiling.UnrestrictedDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient TwoDateAgreement
open PhaseVariation (forward_gap)
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

lemma bight_curve (v : ∀ i, f (i+1+1)-f (i+1) ≤ f (i+1)-f i+ε) (j : ℕ) :
    f (j+1)-f j ≤ f 1-f 0+j*ε := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ]
    linarith only [v j,ih]

lemma bight_fall (p : 0 < n) (e : 0 < ε) (u : f 0 ≤ f n)
    (v : ∀ i, f (i+1+1)-f (i+1) ≤ f (i+1)-f i+ε) :
    f 0-f 1 ≤ n*ε := by
  have b : ∑ i ∈ range n, (f (i+1)-f i) ≤
      ∑ _i ∈ range n, (f 1-f 0+n*ε) :=
    sum_le_sum fun i a => (bight_curve v i).trans
      (by gcongr;exact (mem_range.mp a).le)
  rw [sum_range_sub,sum_const,nsmul_eq_mul,card_range] at b
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by exact_mod_cast p)
  linarith only [u,b]

lemma bight_minimum (p : 0 < n) (e : 0 < ε) (u : ∀ i, f i ≤ f (i+n))
    (v : ∀ i, f (i+1+1)-f (i+1) ≤ f (i+1)-f i+ε) (j : ℕ) :
    f 0-f j ≤ (n:ℝ)^2*ε := by
  have a (k : ℕ) : f k - f (k+1) ≤ n*ε :=
    bight_fall (f:=fun i => f (k+i)) p e (by simpa using u k) (fun i => by
      simpa only [← Nat.add_assoc] using v (k+i))
  have b (i : ℕ) : f 0-f i ≤ i*(n*ε) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith only [ih,a i]
  have c (i l : ℕ) : f i ≤ f (i+n*l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact ih.trans (u _)
  have z := c (j%n) (j/n)
  rw [Nat.mod_add_div] at z
  exact (sub_le_sub_left z _).trans ((b _).trans
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt j p).le :
      (↑(j%n):ℝ) ≤ n) (by positivity)).trans_eq (by ring)))

end CollatzConjecture.Ceiling.UnrestrictedDateAgreement

namespace CollatzConjecture.Ceiling.UnrestrictedDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient TwoDateAgreement
open PhaseVariation (forward_gap)
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

/-- The probability convention is reciprocal and unnormalized. Each
periodic endpoint has a uniformly negligible positive loss to any later date. -/
theorem bight_lower (b : ∀ i, |f i| ≤ 1) (p : 0 < n) (d : BightPeriod f n)
    (w : ∀ i, |bightDiff f i| ≤ 1) (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ r ≥ 2*k, ∀ X : ℝ, 7*k ≤ X → ∀ j : ℕ,
      √(k:ℝ)*(shoalMass f r X-shoalMass f (r+j) X) ≤ ε := by
  have t : 0 < ε/(n:ℝ)^2 := by positivity
  filter_upwards [bight_acceleration b p d w t] with k a
  intro r l X g j
  let c (i : ℕ) := √(k:ℝ)*shoalMass f (r+i) X
  have z (i : ℕ) : c i ≤ c (i+n) := by
    unfold c
    rw [← Nat.add_assoc]
    exact mul_le_mul_of_nonneg_left (bight_rise d _ _ _) (Real.sqrt_nonneg _)
  have q (i : ℕ) : c (i+1+1)-c (i+1) ≤ c (i+1)-c i+ε/(n:ℝ)^2 := by
    have v := a (r+i) (by omega) _ g
    simp only [shoalMass,bight_diff] at v
    unfold c shoalMass
    simp only [← Nat.add_assoc]
    rw [← abs_of_nonneg (Real.sqrt_nonneg _),← abs_mul,abs_le] at v
    linarith only [v.2]
  have h := bight_minimum p t z q j
  rw [mul_div_cancel₀ _ (by positivity)] at h
  rw [mul_sub]
  exact h

lemma bight_point (p : 0 < n) (d : Function.IsPeriodicPt T n y) (e : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ r ≥ m, ∀ j, √(m:ℝ)*pierDrop m r (r+j) y ≤ ε := by
  have b : BightPeriod (shoalFlag (· = y)) n := by
    intro x
    by_cases v : x = y
    · subst x
      rw [show T^[n] y=y from d]
    rw [shoalFlag,ite_eq_right v]
    exact (shoal_flag ..).1
  obtain ⟨A,h⟩ := eventually_atTop.1
    (bight_lower (shoal_unit _) p b (bight_flag _) (show 0 < ε/36 by positivity))
  filter_upwards [eventually_ge_atTop (15*(A+1))] with m u
  intro r t j
  let k := m/15
  have g : 15*(k:ℝ) ≤ m := by exact_mod_cast (show 15*k ≤ m by unfold k;omega)
  have f : (m:ℝ) ≤ 36*(k:ℝ) := by exact_mod_cast (show m ≤ 36*k by unfold k;omega)
  have g₁ : 7*(k:ℝ) ≤ Real.log ↑(2^m:ℕ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    linarith only [g,mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ Real.log 2 by linarith only [Real.log_two_gt_d9])
      (Nat.cast_nonneg m),Nat.cast_nonneg (α:=ℝ) k]
  have z : √(m:ℝ) ≤ 36*√(k:ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [f,Nat.cast_nonneg (α:=ℝ) k]
  have v := h k (by unfold k;omega) r (by unfold k;omega) _ g₁ j
  have nn : 0 ≤ pierDrop m r (r+j) y := le_max_right ..
  refine (mul_le_mul_of_nonneg_right z nn).trans ?_
  rw [mul_assoc,pierDrop,pierMass,pierMass,mul_max_of_nonneg _ _ (Real.sqrt_nonneg _),mul_zero]
  have w := max_le v (show (0:ℝ) ≤ ε/36 by positivity)
  linarith only [w]

end CollatzConjecture.Ceiling.UnrestrictedDateAgreement

namespace CollatzConjecture.Ceiling.UnrestrictedDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient TwoDateAgreement
open PhaseVariation (forward_gap)
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

/-- If y is periodic and belongs to the component of a, it belongs
to the forward orbit of a. -/
lemma bight_forward (g : StationaryShell.InComponent a y)
    (v : Function.IsPeriodicPt T (i+1) y) : ∃ k, T^[k] a = y := by
  obtain ⟨j,k,e⟩ := g
  change T^[j] y = T^[k] a at e
  refine ⟨j*i+k,?_⟩
  rw [Function.iterate_add_apply,← e,← Function.iterate_add_apply,← Nat.mul_succ]
  exact v.const_mul j

lemma bight_periodic (y : ℕ) (e : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ r ≥ m, ∀ j, ¬ DuneFar m y →
      √(m:ℝ)*pierDrop m r (r+j) y ≤ ε := by
  by_cases v : ∃ i : ℕ, Function.IsPeriodicPt T (i+1) y
  · obtain ⟨i,u⟩ := v
    filter_upwards [bight_point (by omega : 0 < i+1) u e] with m w
    exact fun r a j _ => w r a j
  refine Eventually.of_forall fun m r _ _ g => ?_
  unfold DuneFar at g
  push Not at g
  obtain ⟨i,_,h⟩ := g
  exact (v ⟨i,h⟩).elim

lemma bight_fixed (e : 0 < ε) (a : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ y, StationaryShell.InComponent a y →
      ¬DuneFar m y → ∀ r ≥ m, ∀ j, √(m:ℝ)*pierDrop m r (r+j) y ≤ ε := by
  obtain ⟨K,b⟩ : ∃ K, ∀ y, StationaryShell.InComponent a y →
      ∀ i : ℕ, Function.IsPeriodicPt T (i+1) y → y ∈ range K := by
    by_cases h : Bounded a
    · obtain ⟨M,u⟩ := (hasBoundedOrbit_iff_shortcutBound a).mp h
      refine ⟨M+1,?_⟩
      intro y g i v
      obtain ⟨k,w⟩ := bight_forward g v
      rw [← w]
      exact mem_range.mpr (Nat.lt_succ_iff.mpr (u k))
    refine ⟨0,?_⟩
    intro y g i v
    obtain ⟨k,w⟩ := bight_forward g v
    exact (h ((fjord_bound (fjord_step a k)).mpr (by rw [w];exact fjord_recur v))).elim
  have t := (eventually_all_finset (range K)).mpr (fun y _ => bight_periodic y e)
  filter_upwards [t] with m u
  intro y g v r p j
  apply u y _ r p j v
  unfold DuneFar at v
  push Not at v
  obtain ⟨i,_,h⟩ := v
  exact b _ g i h

end CollatzConjecture.Ceiling.UnrestrictedDateAgreement

namespace CollatzConjecture.Ceiling.UnrestrictedDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient TwoDateAgreement
open PhaseVariation (forward_gap)
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

lemma bight_high (e : 0 < ε) (H : ℕ) :
    ∀ᶠ m in atTop, ∀ r ≥ m, ∀ j x, ¬ DuneFar m (T^[r] x) →
      ¬HighComponent H x → √(m:ℝ)*pierDrop m r (r+j) (T^[r] x) ≤ ε := by
  have a := (eventually_all_finset (range H)).mpr (fun b _ => bight_fixed e b)
  filter_upwards [a] with m u
  intro r t j x h l
  unfold HighComponent at l
  push Not at l
  obtain ⟨b,_,g,z⟩ := l
  have f : StationaryShell.InComponent b (T^[r] x) := by
    obtain ⟨p,q,w⟩ := g
    change T^[p] x = T^[q] b at w
    refine ⟨p,r+q,?_⟩
    change T^[p] (T^[r] x) = T^[r+q] b
    rw [← Function.iterate_add_apply,add_comm p r,Function.iterate_add_apply,w,
      Function.iterate_add_apply]
  exact u b (mem_range.mpr z) _ f h r t j

lemma bight_bound (b : 0 < B) (e : 0 < ε) (d : ∀ y, √(m:ℝ)*pierDrop m r s y ≤ B)
    (a : ∀ x, ¬ DuneFar m (T^[r] x) → ¬HighComponent H x →
      √(m:ℝ)*pierDrop m r s (T^[r] x) ≤ ε) :
    pierReading m r s ≤ √(m:ℝ)*dunePair m r r +
      B*positiveStartsFraction (HighComponent H) (2^m) + ε := by
  have t : ε = (∑ _x ∈ range (2^m), ε)/(↑(2^m:ℕ):ℝ) := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]
  conv_rhs => rhs; rw [t]
  rw [pierReading,pier_mean,pierMean,pierMean,positiveStartsFraction,
    ← sum_boole,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  unfold pierCut
  split
  · have g (y : ℕ) : pierDrop m r s y ≤ pierMass m r y :=
      max_le (sub_le_self _ (pier_positive m s y)) (pier_positive m r y)
    refine le_add_of_le_of_nonneg ?_ e.le
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (g _) (Real.sqrt_nonneg _))
      (by split <;> positivity)
  rename_i h
  rw [mul_zero,zero_add]
  by_cases v : HighComponent H (x+1)
  · rw [ite_eq_left v,mul_one]
    exact le_add_of_le_of_nonneg (d _) e.le
  rw [ite_eq_right v,mul_zero,zero_add]
  exact a _ h v

end CollatzConjecture.Ceiling.UnrestrictedDateAgreement

namespace CollatzConjecture.Ceiling.UnrestrictedDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient TwoDateAgreement
open PhaseVariation (forward_gap)
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

/-- The extra contribution of short cycles is negligible for *every*
later reading, without any divisibility restriction on the time difference. -/
theorem bight_upper (e : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ r ≥ m, ∀ s ≥ r, pierReading m r s ≤
      √(m:ℝ)*dunePair m r r+ε := by
  obtain ⟨B,h,b⟩ := pier_uniform
  have v : 0 < ε/2 := by positivity
  obtain ⟨H,z⟩ := pier_small (show 0 < ε/2/B by positivity)
  filter_upwards [b,bight_high v H] with m c g
  intro r l s q
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le q
  refine (bight_bound h v (c _ l _ (Nat.le_add_right _ _)) (g r l j)).trans ?_
  have t := (lt_div_iff₀ h).mp (z (2^m) (by positivity))
  linarith only [t]

end CollatzConjecture.Ceiling.UnrestrictedDateAgreement

namespace CollatzConjecture.Ceiling.UnrestrictedDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient TwoDateAgreement
open PhaseVariation (forward_gap)
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

/-- Only the upper tail of the hit-date difference is needed. -/
def HavenLate (S : Finset ℕ) (n x y : ℕ) :=
  AshReach S x ∧ AshReach S y ∧ cedarTime S x+n ≤ cedarTime S y

lemma haven_row (S : Finset ℕ) (n m M : ℕ) :
    Av (bayRow m (HavenLate S n)) M =
      (((bayPairs S m M).filter (fun z =>
        cedarTime S (z.1+1)+n ≤ cedarTime S z.2)).card:ℝ) / (↑(2^m:ℕ)*M) := by
  rw [Av,← sum_boole,bayPairs,sum_product]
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
    · simp [shoalFlag,HavenLate,a,b]
    simp [shoalFlag,HavenLate,b]
  simp [shoalFlag,HavenLate,a]

lemma haven_tail (S : Finset ℕ) (u : 0 < m) (q : X * (bayScale * √(m:ℝ)) < n)
    (M : ℕ) : Av (bayRow m (HavenLate S n)) M ≤ bayDensity S m M-bayCDF S m M X := by
  rw [haven_row,bayDensity,bayCDF,le_sub_iff_add_le,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let A := bayPairs S m M
  let B := A.filter (fun z => cedarTime S (z.1+1)+n ≤ cedarTime S z.2)
  let D := A.filter (fun z => bayPoint S m z ≤ X)
  have f : Disjoint B D := by
    refine disjoint_left.mpr ?_
    rintro ⟨x,y⟩ h g
    have a := (mem_filter.mp h).2
    have b := mul_le_mul_of_nonneg_right (mem_filter.mp g).2
      (mul_nonneg bay_scale.le (Real.sqrt_nonneg (m:ℝ)))
    rw [bay_point u] at b
    have z : (cedarTime S (x+1):ℝ)+n ≤ cedarTime S y := by exact_mod_cast a
    linarith only [q,b,z]
  have z : B ∪ D ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  have e := card_le_card z
  rw [card_union_of_disjoint f] at e
  exact_mod_cast e

end CollatzConjecture.Ceiling.UnrestrictedDateAgreement

namespace CollatzConjecture.Ceiling.UnrestrictedDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient TwoDateAgreement
open PhaseVariation (forward_gap)
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

/-- The gap dominates the natural square-root width of the first hitting time. -/
def HavenGap (d : ℕ → ℕ) :=
  ∀ C : ℝ, ∀ᶠ m : ℕ in atTop, C * √(m:ℝ) < d m

variable {d : ℕ → ℕ}

lemma haven_example : HavenGap (fun m => m) := by
  intro C
  have t := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [t.eventually (eventually_gt_atTop C),eventually_gt_atTop 0] with m h p
  have b := mul_lt_mul_of_pos_right (show C < √(m:ℝ) from h)
    (show 0 < √(m:ℝ) by positivity)
  rwa [Real.mul_self_sqrt (Nat.cast_nonneg _)] at b

theorem haven_late (g : HavenGap d) (o : Odd p) :
    Tendsto (fun m => duneArea m (HavenLate {p} (d m))) atTop (𝓝 0) := by
  rw [← zero_mul (Real.log 3)]
  refine bay_area (Q:=fun m => HavenLate {p} (d m)) ?_
  intro W h
  refine Metric.tendsto_nhds.mpr fun ε u => ?_
  have t := (gull_phi.2.const_mul (fjordWeight p ^ 2)).const_sub (fjordWeight p ^ 2)
  rw [mul_one,sub_self] at t
  obtain ⟨X,z⟩ := (t.eventually (gt_mem_nhds u)).exists
  have a := (bay_density h (gull_ash o) (fjord_limit o)).sub
    (bay_cdf h (gull_ash o) (fjord_limit o) X)
  filter_upwards [a.eventually (gt_mem_nhds z),g (X*bayScale),eventually_gt_atTop 0] with m v q l
  rw [mul_assoc] at q
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by rw [haven_row];positivity)]
  exact (haven_tail _ l q _).trans_lt v

end CollatzConjecture.Ceiling.UnrestrictedDateAgreement

namespace CollatzConjecture.Ceiling.UnrestrictedDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient TwoDateAgreement
open PhaseVariation (forward_gap)
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

def HavenTail (M n x y : ℕ) := ∃ p ∈ fjordList M, HavenLate {p} n x y

lemma haven_mixed (M n m : ℕ) :
    duneArea m (HavenTail M n) =
      ∑ p ∈ fjordList M, duneArea m (HavenLate {p} n) := by
  refine fjord_mixed (fjordList M) (fun p => HavenLate {p} n) ?_ m
  intro x y p u q v a b
  exact fjord_only u v ((fjord_visit (fjord_member u).1).mp a.1)
    ((fjord_visit (fjord_member v).1).mp b.1)

theorem haven_combined {d : ℕ → ℕ} (g : HavenGap d) (M : ℕ) :
    Tendsto (fun m => duneArea m (HavenTail M (d m))) atTop (𝓝 0) := by
  have v := tendsto_finsetSum (f:=fun p m => duneArea m (HavenLate {p} (d m)))
    (fjordList M) (fun p h => haven_late g (fjord_member h).1)
  simp only [sum_const_zero] at v
  exact v.congr fun m => (haven_mixed ..).symm

lemma haven_union {U P₁ P₂ : ℕ → ℕ → Prop}
    (h : ∀ x y, U x y → ¬P₁ x y → P₂ x y) (m : ℕ) :
    |duneArea m U| ≤ duneArea m P₁ + duneArea m P₂ := by
  unfold duneArea
  rw [← sum_add_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ => ?_)
  rw [← add_div,← add_div,abs_div,abs_div,abs_of_nonneg (Nat.cast_nonneg y : (0:ℝ) ≤ y),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (2^m:ℕ)),← sum_add_distrib]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
    (by positivity)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ => ?_)
  by_cases a : P₁ (x+1) y
  · exact (shoal_unit ..).trans (by rw [shoalFlag,ite_eq_left a]
                                    exact le_add_of_nonneg_right (shoal_flag ..).1)
  by_cases b : U (x+1) y
  · simp [shoalFlag,a,b,h _ _ b a]
  simpa [shoalFlag,a,b] using (shoal_flag (P₂ (x+1)) y).1

end CollatzConjecture.Ceiling.UnrestrictedDateAgreement

namespace CollatzConjecture.Ceiling.UnrestrictedDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient TwoDateAgreement
open PhaseVariation (forward_gap)
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

lemma haven_separate (a : 8*m ≤ r) (v : FjordReady (fjordList M) m)
    (h : DuneFar m (T^[r] x)) (e : T^[r] x = T^[r+n+i] y) (b : ¬FjordWaste M m x y) :
    HavenTail M n x y := by
  have i₀ : ¬FjordSlow M m x := fun t => b (Or.inr (Or.inl t))
  have j : ¬FjordSlow M m y := fun t => b (Or.inr (Or.inr t))
  have g : ∃ p ∈ fjordList M, p ∈ Common x y := by
    by_contra! w
    exact b (Or.inl ⟨⟨_,fjord_step x r,e.symm ▸ fjord_step y (r+n+i)⟩,w⟩)
  obtain ⟨p,u,t,l⟩ := g
  have z := (fjord_visit (fjord_member u).1).mpr t
  have k := (fjord_visit (fjord_member u).1).mpr l
  have f := fjord_fast a u i₀ z
  have c := fjord_fast (le_refl (8*m)) u j k
  have q := fjord_live v u z f h
  rw [fjord_position z f,fjord_position k (by omega : cedarTime {p} y ≤ r+n+i)] at e
  have := fjord_injective q e
  exact ⟨p,u,z,k,by omega⟩

lemma haven_band (a : 8*m ≤ r) (v : FjordReady (fjordList M) m) (n : ℕ)
    (l : duneSlots m δ ≤ m) :
    |duneBand m r (r+n) δ| ≤ duneArea m (FjordWaste M m)+duneArea m (HavenTail M n) := by
  rw [dune_area l]
  refine haven_union ?_ _
  exact fun _ _ ⟨h,_,_,e⟩ b => haven_separate a v h e b

variable {R d : ℕ → ℕ}

lemma haven_band_limit (a : ∀ᶠ m in atTop, 8*m ≤ R m) (g : HavenGap d) (l : 0 < δ) :
    Tendsto (fun m => duneBand m (R m) (R m+d m) δ) atTop (𝓝 0) := by
  obtain ⟨μ,h⟩ := common_law
  refine Metric.tendsto_nhds.mpr fun ε u => ?_
  have p : 0 < ε/65 := by positivity
  obtain ⟨M,_,b⟩ := fjord_approx h p
  filter_upwards [a,fjord_ready M,dune_slots _ l.le,fjord_cost p b,
    (haven_combined g M).eventually (gt_mem_nhds p)] with m t v q z y
  rw [Real.dist_eq,sub_zero]
  exact (haven_band t v _ q).trans_lt (by linarith only [z,y])

theorem haven_cross (a : ∀ᶠ m in atTop, 8*m ≤ R m) (g : HavenGap d) :
    Tendsto (fun m : ℕ => √(m:ℝ)*dunePair m (R m) (R m+d m)) atTop (𝓝 0) := by
  refine dune_transfer (F:=fun _ => 0) ?_ (fun _ q => haven_band_limit a g q) ?_
  · filter_upwards [a] with m t
    omega
  simpa only [zero_div] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] 0) (𝓝 0))

end CollatzConjecture.Ceiling.UnrestrictedDateAgreement

namespace CollatzConjecture.Ceiling.UnrestrictedDateAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences CommonRayCoefficient TwoDateAgreement
open PhaseVariation (forward_gap)
open HighComponentPower (HighComponent high_uniform)
open ComponentContrast (population_rate)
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

variable {R d : ℕ → ℕ} {μ : (Set ℕ → Prop) → ℝ}

/-- The no-return-test version of the mixed agreement law for
*every* lag growing faster than the square root of the exponent. -/
theorem haven_limit (h : CommonLaw μ) (a : ∀ᶠ m in atTop, 8*m ≤ R m) (g : HavenGap d) :
    Tendsto (fun m => pierReading m (R m) (R m+d m)) atTop
      (𝓝 (μ Set.Infinite * bayCoefficient)) := by
  have v := fjord_limit_mass h a
  have l := v.sub (haven_cross a g)
  rw [sub_zero] at l
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have p : 0 < ε/2 := by positivity
  filter_upwards [a,bight_upper p,(Metric.tendsto_nhds.mp v) _ p,
    (Metric.tendsto_nhds.mp l) _ p] with m t q x y
  have b := q (R m) (by omega) (R m+d m) (by omega)
  simp only [Real.dist_eq,abs_lt] at x y ⊢
  constructor <;> linarith only [pier_lower m (R m) (R m+d m),b,x.2,y.1,e]

/-- The two dates of Matthew Hart's companion to n-5c339fad7b. -/
noncomputable def havenScore (m : ℕ) := pierReading m (8*m) (9*m)

theorem haven_score (h : CommonLaw μ) :
    Tendsto havenScore atTop (𝓝 (μ Set.Infinite *
      (Real.log 3 / (2 * √Real.pi * gullWidth)))) := by
  rw [← bay_slope_eq]
  have v := haven_limit (R:=fun m => 8*m) h (Eventually.of_forall fun _ => le_rfl) haven_example
  exact v.congr fun m => by unfold havenScore;rw [show 8*m+m=9*m by omega]

theorem haven_test : Tendsto havenScore atTop (𝓝 0) ↔ NoDivergentOrbit := by
  obtain ⟨μ,h⟩ := common_law
  have a := haven_score h
  rw [← bay_slope_eq] at a
  rw [← h.infinite_zero]
  constructor
  · intro l
    exact (mul_eq_zero.mp (tendsto_nhds_unique a l)).resolve_right bay_coefficient_pos.ne'
  intro l
  rw [l,zero_mul] at a
  exact a

end CollatzConjecture.Ceiling.UnrestrictedDateAgreement
