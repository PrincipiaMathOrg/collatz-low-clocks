import Collatz.Community.Ledger.PositiveFluxSampler
import Collatz.Community.Ledger.RelativeCommonOrbit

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
# A uniform rate for the entire vector of local parent balances

Based on the project's CommonLaw, CommonOrbitPower, the uniform
comparison in RelativeCommonOrbit and the positive distribution
from PositiveFluxSampler. Thanks to Eric Hou, Sven Ullrich,
jtsonis and Lech Mazur for key inputs.

Use the ordinary map F and write C(x,y) for the entire common set.
For t large and L >= 2^(401t), draw from the finite probability
distribution sprayAtom L t. Let b(z) be the unrestricted visiting
density and p(z) the probability of visiting z in this sample.
Put B(b,z)=b(z)^2-sum_{F(u)=z} b(u)^2.

* foam_law. For every fixed positive integer a, the law of C on
  two independent draws differs on every event from CommonLaw by
  O_a(t^(-a)). The two base lengths can vary independently.
* foam_total. Sum over ALL z of |B(p,z)-B(b,z)| is O_a(t^(-a)).
  The series is absolutely convergent. Use the same distribution
  on the two arms when forming the squares.
* foam_magnet. The local visit inequality is approximated to
  O_a(t^(-a)) simultaneously at every target cutoff, even changing
  arbitrarily fast with t.

The key is to measure a whole finite signed sum with two events.
On one common set, the net charge over any finite set is an integer
between -1 and 1. Split a list according to the sign of the error,
then take the limit over finite lists. There is no factor depending
on the height of the list or on its cardinality.

Only the distribution of starts is finite. Full forward orbits
enter the events. No unconditional sign or effective onset is claimed.
-/

namespace CollatzConjecture.Ceiling.ParentBalanceRate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeCommonOrbit PositiveFluxSampler
open CertifiedTargetMargin (prob_le)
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
noncomputable def foamRead (L t : ℕ) (P : ℕ → Prop) :=
  sprayMean L t (fun x => flag (P x))

lemma foam_stable (R y : ℕ) : facetStable (R+1) (landingFailsOrLiesOnOrbit R y) := by
  intro x p
  have f : firstOddLanding R (T x) = firstOddLanding R x := by
    cases z : firstOddLanding R (T x) with
    | some k => exact ((mist_above p).mp z).symm
    | none =>
      cases w : firstOddLanding R x with
      | none => rfl
      | some k =>
        have v := (mist_above p).mpr w
        rw [z] at v
        contradiction
  simp only [landingFailsOrLiesOnOrbit,f]

lemma foam_mean_le (p : facetMean P ρ) : ρ ≤ 1 :=
  le_of_tendsto' (show Tendsto (positiveStartsFraction P) atTop (𝓝 ρ) from p)
    (fun n => prob_le n P)

lemma foam_stable_read (a : ℕ) (v : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ L ≥ 2^(401*t),
      ∀ P : ℕ → Prop, facetStable (2^(400*t)) P → ∀ ρ, facetMean P ρ →
        |foamRead L t P - ρ| ≤ B/(t:ℝ)^a := by
  obtain ⟨B,h,w⟩ := spray_stable a v
  refine ⟨B,h,?_⟩
  filter_upwards [w] with t b L q P s ρ f
  have u : 16^t ≤ L := by
    rw [show (16:ℕ) = 2^4 by decide,← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans q
  have r : 2^t*2^(400*t) ≤ L := by rw [← pow_add,show t+400*t=401*t by omega];exact q
  exact b _ _ u r _ (delta_flag P) (skerry_stable s) _ f.nn (foam_mean_le f) (skerry_mean f)

end CollatzConjecture.Ceiling.ParentBalanceRate

namespace CollatzConjecture.Ceiling.ParentBalanceRate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeCommonOrbit PositiveFluxSampler
open CertifiedTargetMargin (prob_le)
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
lemma foam_uniform (H : ℕ) (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ P : ℕ → Prop, facetStable H P → ∀ ρ, facetMean P ρ →
      |positiveStartsFraction P N - ρ| ≤ ε := by
  obtain ⟨D,C,d,_,b⟩ := breeze_law 1 (half_pos e)
  obtain ⟨n,h⟩ := exists_nat_gt (C/(ε/2))
  let t := D+H+n
  have t₀ : 0 < t := by unfold t;omega
  have f : H ≤ 2^(3*t) := (show H ≤ 3*t by unfold t;omega).trans Nat.lt_two_pow_self.le
  have q : C/(t:ℝ) ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (half_pos e)).mp
      (h.le.trans (Nat.cast_le.mpr (by unfold t;omega : n ≤ t)))
  filter_upwards [eventually_ge_atTop (2^(6*t))] with N g P s ρ v
  refine (b t N H (by unfold t;omega) g f P s ρ v).trans ?_
  rw [pow_one]
  linarith only [q,mul_le_of_le_one_right (half_pos e).le (foam_mean_le v)]

lemma foam_compare (a : ℕ) (v : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ L ≥ 2^(401*t), ∀ P : ℕ → Prop, facetStable (2^(400*t)) P →
        |foamRead L t P - positiveStartsFraction P N| ≤ B/(t:ℝ)^a := by
  obtain ⟨B,h,w⟩ := foam_stable_read a v
  refine ⟨B+1,by positivity,?_⟩
  filter_upwards [w,eventually_gt_atTop 0] with t b p
  filter_upwards [foam_uniform (2^(400*t)) (by positivity : 0 < 1/(t:ℝ)^a)] with N f L q P s
  obtain ⟨ρ,c⟩ := facet_mean s
  rw [add_div]
  refine (abs_sub_le _ ρ _).trans (add_le_add (b L q P s _ c) ?_)
  rw [abs_sub_comm]
  exact f P s ρ c

end CollatzConjecture.Ceiling.ParentBalanceRate

namespace CollatzConjecture.Ceiling.ParentBalanceRate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeCommonOrbit PositiveFluxSampler
open CertifiedTargetMargin (prob_le)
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
lemma foam_error {Q E : ℕ → Prop} (f : ∀ x, ¬E x → (P x ↔ Q x)) (L t : ℕ) :
    |foamRead L t P-foamRead L t Q| ≤ foamRead L t E := by
  have v (P Q : ℕ → Prop) (g : ∀ x, ¬E x → (P x ↔ Q x)) :
      foamRead L t P-foamRead L t Q ≤ foamRead L t E := by
    rw [foamRead,foamRead,← spray_minus,foamRead]
    apply spray_order
    intro x
    by_cases b : E x
    · have h := (flag_bounds (P x)).2
      have j := (flag_bounds (Q x)).1
      rw [show flag (E x) = 1 by simp [flag,b]]
      linarith only [h,j]
    rw [propext (g _ b),sub_self]
    exact (flag_bounds _).1
  rw [abs_le]
  exact ⟨by linarith only [v Q P (fun x z => (f x z).symm)],v P Q f⟩

noncomputable def foamRow (L t y : ℕ) (Q : Set ℕ → Prop) :=
  foamRead L t (fun x => Q (Common x y))

lemma foam_link {R : ℕ} (y : ℕ) (Q : Set ℕ → Prop)
    (b : ∀ P : ℕ → Prop, facetStable (R+1) P →
      |foamRead L t P - positiveStartsFraction P N| ≤ C)
    (g : positiveStartsFraction (landingFailsOrLiesOnOrbit R y) N ≤ X) :
    |foamRow L t y Q - mistRow N y Q| ≤ 2*C+2*X := by
  let E := landingFailsOrLiesOnOrbit R y
  let A := MistTrim R y Q
  have d := b _ (foam_stable R y)
  have f := b _ (mist_stable R y Q)
  have i := foam_error (P:=fun x => Q (Common x y)) (Q:=A) (E:=E)
    (fun _ z => mist_trim Q z) L t
  have j := mist_error (P:=fun x => Q (Common x y)) (Q:=A) (E:=E)
    (fun _ z => mist_trim Q z) N
  rw [foamRow,mistRow]
  refine (abs_sub_le _ (foamRead L t A) _).trans
    ((add_le_add i ((abs_sub_le _ (positiveStartsFraction A N) _).trans
      (add_le_add f ((abs_sub_comm ..).le.trans j)))).trans ?_)
  unfold E
  linarith only [g,(abs_le.mp d).2]

end CollatzConjecture.Ceiling.ParentBalanceRate

namespace CollatzConjecture.Ceiling.ParentBalanceRate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeCommonOrbit PositiveFluxSampler
open CertifiedTargetMargin (prob_le)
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
/-- The probability of any event on the intersection with any one
reference orbit is estimated to every fixed inverse power. -/
theorem foam_cross (a : ℕ) (v : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ L ≥ 2^(401*t), ∀ y : ℕ, ∀ Q : Set ℕ → Prop,
        |foamRow L t y Q - mistRow N y Q| ≤ B/(t:ℝ)^a := by
  obtain ⟨B,h,w⟩ := foam_compare a v
  obtain ⟨A,p,b⟩ := orbit_landing_power
  obtain ⟨C,c,d⟩ := gulf_exp a 1 (by decide)
  refine ⟨2*B+2*(A*C),by positivity,?_⟩
  filter_upwards [w,eventually_ge_atTop 64] with t f l
  filter_upwards [f,eventually_ge_atTop (2^(400*t))] with N e z L m y Q
  have t₀ : 0 < t := by omega
  have n₀ : 0 < N := lt_of_lt_of_le (by positivity) z
  have g : positiveStartsFraction (landingFailsOrLiesOnOrbit (2^(400*t)-1) y) N ≤
      A/2^(5*t) := by
    rw [← population_rate,div_le_div_iff₀ (by positivity) (by positivity)]
    exact b _ l _ z _
  have j := e L m
  have u : 0 < (2:ℕ)^(400*t) := by positivity
  have r : 2^(400*t)-1+1 = 2^(400*t) := Nat.sub_add_cancel u
  rw [← r] at j
  refine (foam_link y Q j g).trans ?_
  have k := mul_le_mul_of_nonneg_left ((gulf_one t₀ (5*t)).trans (d t _ t₀ (by omega))) p.le
  rw [← mul_div_assoc,mul_one] at k
  rw [add_div,mul_div_assoc,mul_div_assoc,mul_div_assoc A]
  linarith only [k]

end CollatzConjecture.Ceiling.ParentBalanceRate

namespace CollatzConjecture.Ceiling.ParentBalanceRate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeCommonOrbit PositiveFluxSampler
open CertifiedTargetMargin (prob_le)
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
/-- The probability of a full common-set label, from two independent
positive samples. The two base lengths need not agree. -/
noncomputable def foamPair (L M t : ℕ) (Q : Set ℕ → Prop) :=
  sprayMean M t (fun y => foamRow L t y Q)

lemma foam_reverse (M t N : ℕ) (Q : Set ℕ → Prop) :
    sprayMean M t (fun y => mistRow N y Q) =
      (∑ i ∈ range N, foamRow M t (i+1) Q)/(N:ℝ) := by
  let f (i y : ℕ) := flag (Q (Common y (i+1)))
  have e (y : ℕ) : mistRow N y Q = (∑ i ∈ range N, f i y)/(N:ℝ) := by
    simp only [mistRow,positiveStartsFraction,← sum_boole,f,flag]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [mist_symm]
  simp only [e]
  exact spray_sum M t f N

lemma foam_mix {Q : Set ℕ → Prop} (p : 0 < M) (q : 0 < N)
    (u : ∀ y, |foamRow L t y Q - mistRow N y Q| ≤ C)
    (v : ∀ y, |foamRow M t y Q - mistRow N y Q| ≤ C) :
    |foamPair L M t Q - observation N Q| ≤ 2*C := by
  have f := spray_average p t u
  rw [foam_reverse] at f
  rw [foamPair,← mist_diag,mistRect]
  refine (abs_sub_le _ _ _).trans ((add_le_add f ?_).trans (show C+C ≤ 2*C by linarith))
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)),
    div_le_iff₀ (by positivity)]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (s:=range N) fun i _ => v (i+1)).trans_eq
    (by rw [sum_const,nsmul_eq_mul,card_range,mul_comm]))

variable {μ : (Set ℕ → Prop) → ℝ}

/-- Uniform additive accuracy to any inverse power, on the full law,
using finite positive distributions of starts. -/
theorem foam_law (v : CommonLaw μ) (a : ℕ) (p : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ L M, 2^(401*t) ≤ L → 2^(401*t) ≤ M →
      ∀ Q : Set ℕ → Prop, |foamPair L M t Q - μ Q| ≤ B/(t:ℝ)^a := by
  obtain ⟨B,h,b⟩ := foam_cross a p
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [b] with t u L M l m Q
  have q : 0 < M := lt_of_lt_of_le (by positivity) m
  rw [mul_div_assoc]
  apply le_of_tendsto (((v.at_event Q).const_sub (foamPair L M t Q)).abs)
  filter_upwards [eventually_gt_atTop 0,u] with N n e
  exact foam_mix q n (fun y => e L l y Q) (fun y => e M m y Q)

end CollatzConjecture.Ceiling.ParentBalanceRate

namespace CollatzConjecture.Ceiling.ParentBalanceRate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeCommonOrbit PositiveFluxSampler
open CertifiedTargetMargin (prob_le)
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
/-- A whole finite set of signed parent charges can be read by just
two events. The estimate has no dependence on the height or size of S. -/
noncomputable def foamCut (S : Finset ℕ) (s : Set ℕ) := ∑ z ∈ S, delta s z

def FoamUp (S : Finset ℕ) (s : Set ℕ) := 0 < foamCut S s
def FoamDown (S : Finset ℕ) (s : Set ℕ) := foamCut S s < 0

lemma foam_integer (S : Finset ℕ) (s : Set ℕ) : ∃ d : ℤ, foamCut S s = (d:ℝ) := by
  let c (z : ℕ) : ℤ := (if z ∈ s then 1 else 0) - (feeders s z).card
  refine ⟨∑ z ∈ S, c z,?_⟩
  rw [foamCut,Int.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [delta_card]
  by_cases h : z ∈ s <;> simp [c,flag,h]

lemma foam_signs (S : Finset ℕ) (x y : ℕ) :
    foamCut S (Common x y) = flag (FoamUp S (Common x y)) - flag (FoamDown S (Common x y)) := by
  obtain ⟨d,w⟩ := foam_integer S (Common x y)
  have f : -1 ≤ foamCut S (Common x y) ∧ foamCut S (Common x y) ≤ 1 := delta_cut _ _ _
  rw [w] at f
  have t : -1 ≤ d ∧ d ≤ 1 := by exact_mod_cast f
  unfold FoamUp FoamDown
  rw [w]
  rcases (by omega : d = -1 ∨ d = 0 ∨ d = 1) with rfl|rfl|rfl <;> norm_num [flag]

lemma foam_cut_mean (S : Finset ℕ) (N : ℕ) :
    (∑ z ∈ S, targetBalance (densitiesAt N) z) = observation N (FoamUp S) -
      observation N (FoamDown S) := by
  have w : mean N (foamCut S) =
      mean N (fun s => flag (FoamUp S s) - flag (FoamDown S s)) := by
    exact congrArg (fun r : ℝ => r / (N:ℝ)^2) (sum_congr rfl fun _ _ => foam_signs ..)
  unfold foamCut at w
  rw [mean_sum N S (fun z s => delta s z),mean_sub,
    mean_event N (FoamUp S),mean_event N (FoamDown S)] at w
  simpa only [mean_delta] using w

end CollatzConjecture.Ceiling.ParentBalanceRate

namespace CollatzConjecture.Ceiling.ParentBalanceRate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeCommonOrbit PositiveFluxSampler
open CertifiedTargetMargin (prob_le)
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
noncomputable def foamVisits (L t z : ℕ) :=
  foamRead L t (reachesTarget z)

noncomputable def foamTest (L t : ℕ) (g : Set ℕ → ℝ) :=
  sprayMean L t (fun y => sprayMean L t (fun x => g (Common x y)))

lemma foam_indicator (L t : ℕ) (Q : Set ℕ → Prop) :
    foamTest L t (fun s => flag (Q s)) = foamPair L L t Q := rfl

lemma foam_sub (L t : ℕ) (g h : Set ℕ → ℝ) :
    foamTest L t (fun s => g s-h s) = foamTest L t g - foamTest L t h := by
  simp only [foamTest,spray_minus]

lemma foam_sum (L t : ℕ) (S : Finset ℕ) (g : ℕ → Set ℕ → ℝ) :
    foamTest L t (fun s => ∑ z ∈ S, g z s) = ∑ z ∈ S, foamTest L t (g z) := by
  have v (y : ℕ) := spray_sum_all L t (fun z x => g z (Common x y)) S
  unfold foamTest
  simp only [v]
  exact spray_sum_all L t (fun z y => sprayMean L t (fun x => g z (Common x y))) S

lemma foam_square (L t z : ℕ) :
    foamTest L t (fun s => flag (z ∈ s)) = foamVisits L t z ^ 2 := by
  let f (x : ℕ) := flag (reachesTarget z x)
  have w (y x : ℕ) : flag (z ∈ Common x y) = f y * f x := by
    change flag (reachesTarget z x ∧ reachesTarget z y) = _
    by_cases h : reachesTarget z y <;> simp [h,f,flag]
  have e (y : ℕ) : sprayMean L t (fun x => flag (z ∈ Common x y)) =
      sprayMean L t f * f y := by
    simp only [w,spray_scale]
    exact mul_comm ..
  rw [foamTest]
  simp only [e]
  rw [spray_scale,sq]
  rfl

lemma foam_parent (L t z : ℕ) :
    foamTest L t (fun s => delta s z) = targetBalance (foamVisits L t) z := by
  unfold delta
  rw [foam_sub,foam_square,foam_sum L t _ (fun u s => flag (u ∈ s))]
  simp only [foam_square,targetBalance]

lemma foam_score (L t : ℕ) (S : Finset ℕ) :
    (∑ z ∈ S, targetBalance (foamVisits L t) z) =
       foamPair L L t (FoamUp S)-foamPair L L t (FoamDown S) := by
  have w : foamTest L t (foamCut S) =
      foamTest L t (fun s => flag (FoamUp S s)-flag (FoamDown S s)) := by
    simp only [foamTest,foam_signs]
  unfold foamCut at w
  rw [foam_sum L t S (fun z s => delta s z),foam_sub,foam_indicator,foam_indicator] at w
  simpa only [foam_parent] using w

end CollatzConjecture.Ceiling.ParentBalanceRate

namespace CollatzConjecture.Ceiling.ParentBalanceRate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeCommonOrbit PositiveFluxSampler
open CertifiedTargetMargin (prob_le)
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
variable {μ : (Set ℕ → Prop) → ℝ}

lemma foam_true (b : DensityList f) (p : CommonLaw μ) (S : Finset ℕ) :
    (∑ z ∈ S, targetBalance f z) = μ (FoamUp S)-μ (FoamDown S) := by
  apply tendsto_nhds_unique _ ((p.at_event _).sub (p.at_event _))
  exact (tendsto_finsetSum (f:=fun z N => targetBalance (densitiesAt N) z)
    S (fun z _ => balance_limit b z)).congr (fun N => foam_cut_mean S N)

lemma foam_range (b : DensityList f) (p : CommonLaw μ) (S : Finset ℕ)
    (q : ∀ Q : Set ℕ → Prop, |foamPair L L t Q-μ Q| ≤ C) :
    |∑ z ∈ S, (targetBalance (foamVisits L t) z-targetBalance f z)| ≤ 2*C := by
  rw [sum_sub_distrib,foam_score,foam_true b p,abs_le]
  have h := abs_le.mp (q (FoamUp S))
  have g := abs_le.mp (q (FoamDown S))
  constructor <;> linarith only [h.1,h.2,g.1,g.2]

lemma foam_partition (f : ℕ → ℝ) (q : ∀ S : Finset ℕ, |∑ z ∈ S, f z| ≤ C)
    (S : Finset ℕ) : ∑ z ∈ S, |f z| ≤ 2*C := by
  let P (z : ℕ) := 0 ≤ f z
  rw [← sum_filter_add_sum_filter_not S P]
  have p := (abs_le.mp (q (S.filter P))).2
  have n := (abs_le.mp (q (S.filter (fun z => ¬P z)))).1
  rw [sum_congr rfl (fun z (h : z ∈ S.filter P) => abs_of_nonneg
      (show 0 ≤ f z from (mem_filter.mp h).2)),
    sum_congr rfl (fun z (h : z ∈ S.filter (fun i => ¬P i)) => abs_of_neg
      (lt_of_not_ge (show ¬ 0 ≤ f z from (mem_filter.mp h).2))),
    sum_neg_distrib]
  linarith only [p,n]

/-- Every finite list is controlled at once. There is no factor
depending on its size, the largest target or a height limit. -/
theorem foam_lists (b : DensityList f) (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ L ≥ 2^(401*t), ∀ S : Finset ℕ,
      (∑ z ∈ S, |targetBalance (foamVisits L t) z-targetBalance f z|) ≤ B/(t:ℝ)^a := by
  obtain ⟨μ,p⟩ := common_law
  obtain ⟨B,h,v⟩ := foam_law p a u
  refine ⟨4*B,by positivity,?_⟩
  filter_upwards [v] with t q L l S
  rw [mul_div_assoc]
  exact (foam_partition _ (fun S => foam_range b p S (q L L l l)) S).trans_eq (by ring)

end CollatzConjecture.Ceiling.ParentBalanceRate

namespace CollatzConjecture.Ceiling.ParentBalanceRate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeCommonOrbit PositiveFluxSampler
open CertifiedTargetMargin (prob_le)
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
/-- Total absolute error in the whole infinite vector of local signed balances. -/
theorem foam_total (b : DensityList f) (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ L ≥ 2^(401*t),
      Summable (fun z => |targetBalance (foamVisits L t) z-targetBalance f z|) ∧
      (∑' z : ℕ, |targetBalance (foamVisits L t) z-targetBalance f z|) ≤ B/(t:ℝ)^a := by
  obtain ⟨B,h,v⟩ := foam_lists b a u
  refine ⟨B,h,?_⟩
  filter_upwards [v] with t q L l
  have s := summable_of_sum_le (f:=fun z => |targetBalance (foamVisits L t) z-targetBalance f z|)
    (fun z => abs_nonneg _) (q L l)
  exact ⟨s,le_of_tendsto' s.hasSum (q L l)⟩

variable {μ : (Set ℕ → Prop) → ℝ}

lemma foam_true_visit (b : DensityList f) (p : CommonLaw μ) (z : ℕ) :
    f z ^ 2 = μ (fun s => z ∈ s) := by
  apply tendsto_nhds_unique _ (event_limit p (fun s => z ∈ s))
  exact ((b z).pow 2).congr (fun N => (mean_visit N z).symm)

theorem foam_visits (b : DensityList f) (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ L ≥ 2^(401*t), ∀ z : ℕ,
      |foamVisits L t z ^ 2-f z ^ 2| ≤ B/(t:ℝ)^a := by
  obtain ⟨μ,p⟩ := common_law
  obtain ⟨B,h,v⟩ := foam_law p a u
  refine ⟨B,h,?_⟩
  filter_upwards [v] with t q L l z
  rw [← foam_square,foam_true_visit b p,foam_indicator L t (fun s => z ∈ s)]
  exact q L L l l _

end CollatzConjecture.Ceiling.ParentBalanceRate

namespace CollatzConjecture.Ceiling.ParentBalanceRate
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeCommonOrbit PositiveFluxSampler
open CertifiedTargetMargin (prob_le)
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
lemma foam_transport (S : Finset ℕ) (f g : ℕ → ℝ)
    (v : (∑ z ∈ S, |f z-g z|) ≤ C) :
    |(∑ z ∈ S, |f z|)-(∑ z ∈ S, |g z|)| ≤ C := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans
    ((sum_le_sum (fun z _ => abs_abs_sub_abs_le (f z) (g z))).trans v)

/-- The actual target inequality, at every cutoff simultaneously,
from one finite positive distribution of starts. Full paths are used. -/
theorem foam_magnet (b : DensityList f) (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ L ≥ 2^(401*t), ∀ K : ℕ,
      |targetExcess K (foamVisits L t)-targetExcess K f| ≤ B/(t:ℝ)^a := by
  obtain ⟨B,h,v⟩ := foam_lists b a u
  obtain ⟨C,p,w⟩ := foam_visits b a u
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [v,w] with t q z L l K
  let S := (range (K+1)).erase 4
  have g := foam_transport S (targetBalance (foamVisits L t)) (targetBalance f) (q L l S)
  have r := z L l 8
  unfold targetExcess
  unfold S at g
  rw [add_div,abs_le]
  constructor <;> linarith only [(abs_le.mp g).1,(abs_le.mp g).2,(abs_le.mp r).1,(abs_le.mp r).2]

end CollatzConjecture.Ceiling.ParentBalanceRate
