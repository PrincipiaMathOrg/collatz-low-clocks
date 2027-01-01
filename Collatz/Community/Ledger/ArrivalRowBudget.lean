import Collatz.Community.Ledger.ExplicitArrivalMargin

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
# Robust upper bound for observed first-arrival histograms

For the positive stop atoms kappa from ExplicitArrivalMargin, a finite
list of nonnegative weights f is usable as soon as the lost mass
sum (f_i-kappa_i)_+ is at most E. New mass can only help.

Let G be the f-mass seeing 8, D=lambda-G, B=max(D,0), and Q the total
observed high first-arrival credit. Let R_i be the row sum of that
credit against f. Define r_i = R_i + (B+D+min(E,G))*[i sees 8].

* eddy_first and eddy_explicit. For every choice of threshold C>=0,
  lambda^2 T_K <= 2 B^2 - Q + 2(C E + sum f_i (r_i-C)_+).
  The second version uses the explicit date and price. All quantities
  on the right can be found from the histograms and single paths
  (eddy_path). No pair enumeration is required.
* eddy_optimal. For any linear loss the best threshold is zero or an
  observed value. The resulting price equals the maximum loss over
  deletions of mass <=E, attainable by filling the upper tail first.
  This sharpness only concerns the linear charge, not the quadratic
  inequality or the realizability of the deletions by a stop law.

Thanks to the common orbit and local visit groups and the authors of
the positive stop and trit supply estimates used in ExplicitArrivalMargin.
No new numerical interval or return estimate is asserted.
-/

namespace CollatzConjecture.Ceiling.ArrivalRowBudget
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveStopLaw StoppingDateMargin CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit ExplicitArrivalMargin
open FourthLevelFlux (ledgerC scale scale_pos lower_clock)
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

/-- Only lost mass can destroy an observed credit. -/
noncomputable def eddyLoss (f w : ℕ → ℝ) (i : ℕ) := max (f i-w i) 0

lemma eddy_nn (f w : ℕ → ℝ) (i : ℕ) : 0 ≤ eddyLoss f w i := le_max_right ..

lemma eddy_small (p : ∀ i, 0 ≤ f i) (t : ∀ i, 0 ≤ w i) (i : ℕ) :
    eddyLoss f w i ≤ f i :=
  max_le (sub_le_self _ (t i)) (p i)

lemma eddy_budget (h : (∑ i ∈ range M, |w i-f i|) ≤ ε) :
    lagoonTotal M (eddyLoss f w) ≤ ε := by
  refine le_trans (sum_le_sum fun i _ => ?_) h
  rw [abs_sub_comm]
  exact max_le (le_abs_self _) (abs_nonneg _)

/-- The credit at risk per unit removed from one row. -/
noncomputable def eddyRow (M : ℕ) (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (x : ℕ) :=
  ∑ y ∈ range M, g x y * f y

lemma eddy_product (p : ∀ i, 0 ≤ f i) (t : ∀ i, 0 ≤ w i) (x y : ℕ) :
    f x*f y-w x*w y ≤ eddyLoss f w x * f y + eddyLoss f w y * f x := by
  let d := eddyLoss f w
  have a (i : ℕ) : f i-d i ≤ w i := by
    have := le_max_left (f i-w i) (0:ℝ)
    exact sub_le_comm.mp this
  have b (i : ℕ) : 0 ≤ f i - d i := sub_nonneg.mpr (eddy_small p t i)
  have v := mul_le_mul (a x) (a y) (b y) (t x)
  have q : 0 ≤ d x*d y := mul_nonneg (eddy_nn ..) (eddy_nn ..)
  change f x*f y-w x*w y ≤ d x*f y + d y*f x
  linarith only [v,q]

end CollatzConjecture.Ceiling.ArrivalRowBudget

namespace CollatzConjecture.Ceiling.ArrivalRowBudget
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveStopLaw StoppingDateMargin CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit ExplicitArrivalMargin
open FourthLevelFlux (ledgerC scale scale_pos lower_clock)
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

lemma eddy_arms (M : ℕ) (f w : ℕ → ℝ)
    (s : ∀ x y, g x y = g y x) :
    (∑ x ∈ range M, ∑ y ∈ range M, g x y*(w x*f y + w y*f x)) =
      2 * ∑ x ∈ range M, w x * eddyRow M f g x := by
  have a : (∑ x ∈ range M, ∑ y ∈ range M, g x y*(w x*f y)) =
      ∑ x ∈ range M, w x * eddyRow M f g x := by
    refine sum_congr rfl fun x _ => ?_
    rw [eddyRow,mul_sum]
    exact sum_congr rfl fun y _ => mul_left_comm ..
  have b : (∑ x ∈ range M, ∑ y ∈ range M, g x y*(w y*f x)) =
      ∑ x ∈ range M, w x * eddyRow M f g x := by
    rw [sum_comm,← a]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => congrArg (· * (w x*f y)) (s y x)
  simp only [mul_add,sum_add_distrib,a,b,two_mul]

lemma eddy_pair (M : ℕ) (p : ∀ i, 0 ≤ f i) (t : ∀ i, 0 ≤ w i)
    (u : ∀ x y, 0 ≤ g x y) (s : ∀ x y, g x y = g y x) :
    lagoonPair M f g-lagoonPair M w g ≤
      2*∑ x ∈ range M, eddyLoss f w x*eddyRow M f g x := by
  rw [← eddy_arms M f (eddyLoss f w) s,lagoonPair,lagoonPair,← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (eddy_product p t x y) (u x y)

end CollatzConjecture.Ceiling.ArrivalRowBudget

namespace CollatzConjecture.Ceiling.ArrivalRowBudget
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveStopLaw StoppingDateMargin CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit ExplicitArrivalMargin
open FourthLevelFlux (ledgerC scale scale_pos lower_clock)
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

/-- Weighted upper tail of the row sums. Any nonnegative price C
    may be selected after measuring all of the rows. -/
noncomputable def eddyCap (M : ℕ) (f w : ℕ → ℝ) (C ε : ℝ) :=
  C*ε + ∑ x ∈ range M, f x*max (w x-C) 0

lemma eddy_point {a d v : ℝ} (p : 0 ≤ d) (t : d ≤ a) (C : ℝ) :
    d*v ≤ d*C+a*max (v-C) 0 := by
  have b := mul_le_mul_of_nonneg_left (le_max_left (v-C) (0:ℝ)) p
  have c := mul_le_mul_of_nonneg_right t (le_max_right (v-C) (0:ℝ))
  linarith only [b,c]

lemma eddy_cap (p : ∀ i, 0 ≤ f i) (t : ∀ i, 0 ≤ w i)
    (e : lagoonTotal M (eddyLoss f w) ≤ ε) (c : 0 ≤ C) (h : ℕ → ℝ) :
    (∑ x ∈ range M, eddyLoss f w x*h x) ≤ eddyCap M f h C ε := by
  refine le_trans (sum_le_sum fun x _ => eddy_point (v:=h x)
    (eddy_nn ..) (eddy_small p t x) C) ?_
  rw [sum_add_distrib,← sum_mul,eddyCap,mul_comm C]
  exact add_le_add (mul_le_mul_of_nonneg_right e c) le_rfl

lemma eddy_no_cost (M : ℕ) (f w : ℕ → ℝ) (C ε : ℝ)
    (p : ∀ x < M, w x ≤ C) : eddyCap M f w C ε = C*ε := by
  unfold eddyCap
  rw [sum_eq_zero,add_zero]
  intro x h
  rw [max_eq_right (sub_nonpos.mpr (p x (mem_range.mp h))),mul_zero]

end CollatzConjecture.Ceiling.ArrivalRowBudget

namespace CollatzConjecture.Ceiling.ArrivalRowBudget
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveStopLaw StoppingDateMargin CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit ExplicitArrivalMargin
open FourthLevelFlux (ledgerC scale scale_pos lower_clock)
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

lemma eddy_missing (M : ℕ) (f w : ℕ → ℝ) (P : ℕ → Prop) :
    lagoonRead M f P-lagoonRead M w P ≤ lagoonRead M (eddyLoss f w) P := by
  rw [lagoonRead,lagoonRead,← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_max_left ..) (flag_bounds _).1

lemma eddy_mark (p : ∀ i, 0 ≤ f i) (t : ∀ i, 0 ≤ w i)
    (e : lagoonTotal M (eddyLoss f w) ≤ ε) (P : ℕ → Prop) :
    lagoonRead M (eddyLoss f w) P ≤ min ε (lagoonRead M f P) := by
  refine le_min ((lagoon_part M (eddy_nn f w) P).trans e) ?_
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (eddy_small p t x) (flag_bounds _).1

lemma eddy_chord {u d t e : ℝ} (a : 0 ≤ u) (r : 0 ≤ t) (b : u ≤ d+t) (h : t ≤ e) :
    u^2 ≤ (max d 0)^2 + (max d 0 + (d+e))*t := by
  have v := pow_le_pow_left₀ a b 2
  rcases le_total 0 d with q|q
  · rw [max_eq_left q]
    nlinarith only [v,mul_le_mul_of_nonneg_right h r]
  rw [max_eq_right q]
  have z : 0 ≤ d+t := a.trans b
  have g : d+t ≤ t := add_le_of_nonpos_left q
  have f₁ := mul_le_mul (show d+t ≤ d+e by linarith only [h]) g z
    (by linarith only [z,h] : 0 ≤ d+e)
  nlinarith only [f₁,v]

end CollatzConjecture.Ceiling.ArrivalRowBudget

namespace CollatzConjecture.Ceiling.ArrivalRowBudget
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveStopLaw StoppingDateMargin CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit ExplicitArrivalMargin
open FourthLevelFlux (ledgerC scale scale_pos lower_clock)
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

noncomputable def eddySlope (G ε : ℝ) :=
  max (scale-G) 0 + (scale-G+min ε G)

noncomputable def eddyRisk (M n : ℕ) (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ) :=
  eddyRow M f g x + eddySlope (lagoonRead M f (PearlHit n)) ε * flag (PearlHit n x)

lemma eddy_risk (M n : ℕ) (f w : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (ε : ℝ) :
    (∑ x ∈ range M, w x*eddyRisk M n f g ε x) =
     (∑ x ∈ range M, w x*eddyRow M f g x) +
       eddySlope (lagoonRead M f (PearlHit n)) ε * lagoonRead M w (PearlHit n) := by
  simp only [eddyRisk,mul_add,sum_add_distrib,lagoonRead,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun x _ => ?_)
  ring

lemma eddy_residual (m : M ≤ N) (n : ℕ) (p : ∀ i, 0 ≤ f i) (t : ∀ i, 0 ≤ w i)
    (e : lagoonTotal M (eddyLoss f w) ≤ ε) (b : lagoonTotal N w ≤ scale) :
    (lagoonTotal N w-lagoonRead N w (PearlHit n))^2 ≤
      (max (scale-lagoonRead M f (PearlHit n)) 0)^2 +
      eddySlope (lagoonRead M f (PearlHit n)) ε * lagoonRead M (eddyLoss f w) (PearlHit n) := by
  refine eddy_chord (sub_nonneg.mpr (lagoon_part N t _)) ?_ ?_ (eddy_mark p t e _)
  · exact sum_nonneg fun x _ => mul_nonneg (flag_bounds _).1 (eddy_nn ..)
  linarith only [b,lagoon_left m t (PearlHit n),eddy_missing M f w (PearlHit n)]

end CollatzConjecture.Ceiling.ArrivalRowBudget

namespace CollatzConjecture.Ceiling.ArrivalRowBudget
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveStopLaw StoppingDateMargin CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit ExplicitArrivalMargin
open FourthLevelFlux (ledgerC scale scale_pos lower_clock)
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

/-- For every price C the only mass charged is the weighted upper
    tail of the row risks plus C times the deletion budget. -/
noncomputable def eddyBill (M n : ℕ) (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (C ε : ℝ) :=
  2*(max (scale-lagoonRead M f (PearlHit n)) 0)^2 - lagoonPair M f g +
    2*eddyCap M f (eddyRisk M n f g ε) C ε

lemma eddy_perturb (k : 4 ≤ K) (m : M ≤ N) (n : ℕ)
    (t : ∀ i, 0 ≤ w i) (a : ∀ i ≤ 4, w i=0)
    (b : lagoonTotal N w ≤ scale) (p : ∀ i, 0 ≤ f i)
    (e : lagoonTotal M (eddyLoss f w) ≤ ε) (c : 0 ≤ C)
    (u : ∀ x y, 0 ≤ g x y) (s : ∀ x y, g x y = g y x)
    (h : ∀ x y, 4 < x → 4 < y →
      pearlScore K (Common x y) ≤ 2*((1-flag (PearlHit n x))*(1-flag (PearlHit n y))) - g x y) :
    targetExcess K (lagoonVisits N w) ≤ eddyBill M n f g C ε := by
  have v := eddy_cap p t e c (eddyRisk M n f g ε)
  rw [eddy_risk] at v
  unfold eddyBill
  linarith only [v,eddy_pair M p t u s,eddy_residual m n p t e b,lagoon_more m t u,
    lagoon_deterministic k N n t a h]

theorem eddy_bound (p : DensityList f) (k : 4 ≤ K) (h : 2*K ≤ R) (n : ℕ)
    (a : ∀ i, 0 ≤ w i)
    (e : lagoonTotal M (eddyLoss w (deltaAtom (delta_region R))) ≤ ε)
    (c : 0 ≤ C) (b : ∀ x y, 0 ≤ g x y) (s : ∀ x y, g x y = g y x)
    (q : ∀ x y, 4 < x → 4 < y →
      pearlScore K (Common x y) ≤ 2*((1-flag (PearlHit n x))*(1-flag (PearlHit n y))) - g x y) :
    scale^2 * targetExcess K f ≤ eddyBill M n w g C ε := by
  have z : 8 ≤ R := by omega
  refine le_of_tendsto (lagoon_limit p h z) ?_
  filter_upwards [eventually_ge_atTop M] with N i
  exact eddy_perturb k i n (delta_atom_nn (delta_region R))
    (fun _ m => lagoon_off (by omega)) (lagoon_total R N) a e c b s q

end CollatzConjecture.Ceiling.ArrivalRowBudget

namespace CollatzConjecture.Ceiling.ArrivalRowBudget
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveStopLaw StoppingDateMargin CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit ExplicitArrivalMargin
open FourthLevelFlux (ledgerC scale scale_pos lower_clock)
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

noncomputable def eddyCount (S : Finset ℕ) (n x y : ℕ) : ℝ :=
  ((S.filter (ConchSeen n x y)).card:ℝ)

lemma eddy_count (S : Finset ℕ) (n x y : ℕ) :
    eddyCount S n x y = ∑ z ∈ S, flag (ConchSeen n x y z) := by
  simp [eddyCount,flag,sum_boole]

lemma eddy_symm (S : Finset ℕ) (n x y : ℕ) :
    eddyCount S n x y = eddyCount S n y x := by
  rw [eddy_count,eddy_count]
  refine sum_congr rfl fun z _ => ?_
  rw [conch_count,conch_count,mul_comm]
  exact congrArg (_ - ·) (sum_congr rfl fun _ _ => mul_comm ..)

/-- The row sums need no pair enumeration. Use the same first-visit
    and first-incoming histograms as in the total credit. -/
noncomputable def eddyPath (M n : ℕ) (f : ℕ → ℝ) (S : Finset ℕ) (x : ℕ) :=
  ∑ z ∈ S, (flag (ConchHit n z x)*lagoonRead M f (ConchHit n z) -
     ∑ y ∈ parents (2*z) z, flag (ConchVia n z y x)*lagoonRead M f (ConchVia n z y))

lemma eddy_path (M n : ℕ) (f : ℕ → ℝ) (S : Finset ℕ) (x : ℕ) :
    eddyRow M f (eddyCount S n) x = eddyPath M n f S x := by
  simp only [eddyRow,eddy_count,conch_count,sum_mul,sub_mul,eddyPath,lagoonRead,mul_sum,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_sub_distrib,sum_comm (s:=range M) (t:=parents (2*z) z)]

end CollatzConjecture.Ceiling.ArrivalRowBudget

namespace CollatzConjecture.Ceiling.ArrivalRowBudget
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveStopLaw StoppingDateMargin CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit ExplicitArrivalMargin
open FourthLevelFlux (ledgerC scale scale_pos lower_clock)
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

noncomputable def eddyIndex (M n : ℕ) (f : ℕ → ℝ) (S : Finset ℕ) (ε : ℝ) (x : ℕ) :=
  eddyPath M n f S x + eddySlope (lagoonRead M f (PearlHit n)) ε * flag (PearlHit n x)

/-- A finite certificate with a one-sided deletion budget. It is
    enough to price the measured rows above a chosen threshold.
    Even the threshold can be picked after the histograms are known. -/
theorem eddy_first (p : DensityList f) (k : 4 ≤ K) (h : 2*K ≤ R) (n : ℕ)
    (a : ∀ i, 0 ≤ w i)
    (e : lagoonTotal M (eddyLoss w (deltaAtom (delta_region R))) ≤ ε)
    (S : Finset ℕ) (s : ∀ z ∈ S, K < z) (c : 0 ≤ C) :
    scale^2 * targetExcess K f ≤
      2*(max (scale-lagoonRead M w (PearlHit n)) 0)^2 - (∑ z ∈ S, lagoonQ M n w z) +
        2*eddyCap M w (eddyIndex M n w S ε) C ε := by
  have b := eddy_bound p k h n a e c (g:=eddyCount S n) (fun _ _ => by
    unfold eddyCount; positivity) (eddy_symm S n) (fun _ _ i j => conch_cost i j n K S s)
  have v : eddyRisk M n w (eddyCount S n) ε = eddyIndex M n w S ε := by
    funext x
    rw [eddyRisk,eddyIndex,eddy_path]
  have z : lagoonPair M w (eddyCount S n) = ∑ z ∈ S, lagoonQ M n w z := lagoon_qsum M n w S
  rw [eddyBill,v,z] at b
  exact b

theorem eddy_explicit (p : DensityList f) (k : 4 ≤ K) (h : 2*K ≤ R) (l : R < 3^(150*j))
    (u : 1 ≤ j) (v : 45300*j ≤ r) (M n : ℕ) (S : Finset ℕ) (s : ∀ z ∈ S, K < z)
    (c : 0 ≤ C) :
    let w := lagoonWeight R r M
    let E := jettyPrice ledgerC j
    scale^2 * targetExcess K f ≤
      2*(max (scale-lagoonRead M w (PearlHit n)) 0)^2 - (∑ z ∈ S, lagoonQ M n w z) +
        2*eddyCap M w (eddyIndex M n w S E) C E :=
  eddy_first p k h n (lagoon_nn R r M) (eddy_budget (lagoon_explicit u l v M)) S s c

end CollatzConjecture.Ceiling.ArrivalRowBudget

namespace CollatzConjecture.Ceiling.ArrivalRowBudget
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveStopLaw StoppingDateMargin CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit ExplicitArrivalMargin
open FourthLevelFlux (ledgerC scale scale_pos lower_clock)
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

/-- Sharp allocation for the linear loss. The optimizing cutoff is
    either zero or one of the recorded values. -/
noncomputable def eddyAbove (M : ℕ) (f w : ℕ → ℝ) (C : ℝ) :=
  ∑ i ∈ range M, if C < w i then f i else 0

noncomputable def eddyAt (M : ℕ) (f w : ℕ → ℝ) (C : ℝ) :=
  ∑ i ∈ range M, if w i = C then f i else 0

lemma eddy_cut (M : ℕ) (f w : ℕ → ℝ) (e : 0 ≤ ε) :
    ∃ C : ℝ, 0 ≤ C ∧ (C=0 ∨ ∃ i < M, C=w i) ∧ eddyAbove M f w C ≤ ε ∧
      (C=0 ∨ ε ≤ eddyAbove M f w C + eddyAt M f w C) := by
  let S := (range M).filter fun i => 0 < w i ∧
    ε ≤ eddyAbove M f w (w i) + eddyAt M f w (w i)
  have pick : ∃ C : ℝ, 0 ≤ C ∧ (C=0 ∨ ∃ i < M, C=w i) ∧
      (C=0 ∨ ε ≤ eddyAbove M f w C + eddyAt M f w C) ∧
      ∀ i ∈ S, w i ≤ C := by
    by_cases h : S.Nonempty
    · obtain ⟨i,a,b⟩ := S.exists_max_image w h
      obtain ⟨m,p,t⟩ := mem_filter.mp a
      exact ⟨w i,p.le,Or.inr ⟨i,mem_range.mp m,rfl⟩,Or.inr t,b⟩
    exact ⟨0,le_rfl,Or.inl rfl,Or.inl rfl,fun i a => (h ⟨i,a⟩).elim⟩
  obtain ⟨c,p,q,b,m⟩ := pick
  refine ⟨c,p,q,?_,b⟩
  by_contra! h
  let A := (range M).filter fun i => c < w i
  have a : A.Nonempty := by
    by_contra g
    have d : eddyAbove M f w c = 0 := by
      exact sum_eq_zero fun i t => ite_eq_right fun l => g ⟨i,mem_filter.mpr ⟨t,l⟩⟩
    exact (h.trans_le d.le).not_ge e
  obtain ⟨x,hx,u⟩ := A.exists_min_image w a
  obtain ⟨v,j⟩ := mem_filter.mp hx
  have l : eddyAbove M f w c = eddyAbove M f w (w x) + eddyAt M f w (w x) := by
    unfold eddyAbove eddyAt
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i ti => ?_
    by_cases g : c < w i
    · rcases (u i (mem_filter.mpr ⟨ti,g⟩)).eq_or_lt with r|r
      · rw [ite_eq_left g,ite_eq_right (not_lt_of_ge r.ge),ite_eq_left r.symm,zero_add]
      rw [ite_eq_left g,ite_eq_left r,ite_eq_right r.ne',add_zero]
    have r := (le_of_not_gt g).trans_lt j
    rw [ite_eq_right g,ite_eq_right r.not_gt,ite_eq_right r.ne,add_zero]
  exact j.not_ge (m x (mem_filter.mpr ⟨v,p.trans_lt j,h.le.trans l.le⟩))

end CollatzConjecture.Ceiling.ArrivalRowBudget

namespace CollatzConjecture.Ceiling.ArrivalRowBudget
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveStopLaw StoppingDateMargin CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit ExplicitArrivalMargin
open FourthLevelFlux (ledgerC scale scale_pos lower_clock)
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

lemma eddy_fraction {a b : ℝ} (h : a ≤ ε) (v : 0 ≤ b) (t : C=0 ∨ ε ≤ a+b) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ a+r*b ≤ ε ∧ (a+r*b)*C = C*ε := by
  rcases t with e|e
  · exact ⟨0,le_rfl,zero_le_one,by simpa using h, by simp [e]⟩
  rcases v.eq_or_lt with l|l
  · have u : a=ε := by linarith
    exact ⟨0,le_rfl,zero_le_one,by simpa using h, by simp [u,mul_comm]⟩
  refine ⟨(ε-a)/b,div_nonneg (sub_nonneg.mpr h) v,(div_le_iff₀ l).mpr ?_,?_,?_⟩
  · linarith
  · rw [div_mul_cancel₀ _ l.ne']
    linarith
  rw [div_mul_cancel₀ _ l.ne']
  ring

noncomputable def eddyFill (f w : ℕ → ℝ) (C ρ : ℝ) (x : ℕ) :=
  (if C < w x then f x else 0) + ρ * (if w x = C then f x else 0)

lemma eddy_feasible (p : ∀ i, 0 ≤ f i) (w : ℕ → ℝ) (C : ℝ)
    (a : 0 ≤ ρ) (b : ρ ≤ 1) (x : ℕ) :
    0 ≤ eddyFill f w C ρ x ∧ eddyFill f w C ρ x ≤ f x := by
  unfold eddyFill
  rcases lt_trichotomy C (w x) with h|h|h
  · simp [h,h.ne',p]
  · rw [ite_eq_right (not_lt_of_ge h.ge),ite_eq_left h.symm,zero_add]
    exact ⟨mul_nonneg a (p x),mul_le_of_le_one_left (p x) b⟩
  simp [h.not_gt,h.ne,p]

lemma eddy_fill (f w : ℕ → ℝ) (C ρ : ℝ) (x : ℕ) :
    eddyFill f w C ρ x*w x = eddyFill f w C ρ x*C + f x*max (w x-C) 0 := by
  rcases lt_trichotomy C (w x) with h|h|h
  · rw [max_eq_left (sub_nonneg.mpr h.le)]
    simp only [eddyFill,ite_eq_left h,ite_eq_right h.ne',mul_zero,add_zero]
    ring
  · simp [h]
  rw [max_eq_right (sub_nonpos.mpr h.le)]
  simp [eddyFill,h.not_gt,h.ne]

end CollatzConjecture.Ceiling.ArrivalRowBudget

namespace CollatzConjecture.Ceiling.ArrivalRowBudget
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveStopLaw StoppingDateMargin CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit ExplicitArrivalMargin
open FourthLevelFlux (ledgerC scale scale_pos lower_clock)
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

lemma eddy_major (M : ℕ) (f w d : ℕ → ℝ) (c : 0 ≤ C)
    (b : ∀ i, 0 ≤ d i ∧ d i ≤ f i) (e : lagoonTotal M d ≤ ε) :
    (∑ x ∈ range M, d x*w x) ≤ eddyCap M f w C ε := by
  refine le_trans (sum_le_sum fun x _ => eddy_point (v:=w x) (b x).1 (b x).2 C) ?_
  rw [sum_add_distrib,← sum_mul,eddyCap,mul_comm C]
  exact add_le_add (mul_le_mul_of_nonneg_right e c) le_rfl

/-- Exact optimum for the linear budget. This is not a sharpness
    statement about the original quadratic pair expression. -/
theorem eddy_optimal (M : ℕ) (p : ∀ i, 0 ≤ f i) (w : ℕ → ℝ) (e : 0 ≤ ε) :
    ∃ C : ℝ, 0 ≤ C ∧ (C=0 ∨ ∃ i < M, C=w i) ∧
      (∀ B : ℝ, 0 ≤ B → eddyCap M f w C ε ≤ eddyCap M f w B ε) ∧
      IsGreatest {v : ℝ | ∃ d : ℕ → ℝ, (∀ i, 0 ≤ d i ∧ d i ≤ f i) ∧
         lagoonTotal M d ≤ ε ∧ (∑ i ∈ range M, d i*w i)=v} (eddyCap M f w C ε) := by
  obtain ⟨C,c,k,h,t⟩ := eddy_cut M f w e
  have v : 0 ≤ eddyAt M f w C :=
    sum_nonneg fun i _ => by split <;> first | exact p i | exact le_rfl
  obtain ⟨r,a,b,j,g⟩ := eddy_fraction h v t
  let d := eddyFill f w C r
  have q : ∀ i, 0 ≤ d i ∧ d i ≤ f i := eddy_feasible p w C a b
  have z : lagoonTotal M d = eddyAbove M f w C + r*eddyAt M f w C := by
    simp only [lagoonTotal,d,eddyFill,sum_add_distrib,← mul_sum,eddyAbove,eddyAt]
  have u : lagoonTotal M d ≤ ε := z.le.trans j
  have l : (∑ i ∈ range M, d i*w i) = eddyCap M f w C ε := by
    unfold d
    simp only [eddy_fill,sum_add_distrib,← sum_mul,eddyCap]
    rw [show (∑ i ∈ range M, eddyFill f w C r i) = _ from z,g]
  refine ⟨C,c,k,fun B m => l.ge.trans (eddy_major M f w d m q u),⟨d,q,u,l⟩,?_⟩
  rintro _ ⟨x,y,z',rfl⟩
  exact eddy_major M f w x c y z'

end CollatzConjecture.Ceiling.ArrivalRowBudget
