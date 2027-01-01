import Collatz.Community.Ledger.FiniteVisitProducts
import Collatz.Community.Ledger.ObservedParentClock
import Collatz.Community.Ledger.UniformSurvivalClock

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
# Endpoint against prefix, with the two roles swapped

The equal-size central formulas of n-f56d871910. Use ordinary steps and
positive starts through N. At the last date t with 4^t <= 3^t*N^3, mark
the ordered pair x,y when the endpoint of x is outside {1,2,4} and is
among the visits of y through t. The clocks include the initial sites.

* halland_union_limit and halland_mutual_limit. At any two admissible
  Gaussian clocks the union of the two marks detects the nonhome part.
  A mutual mark with both successors also seen on the opposite prefixes
  isolates common foreign cycles. This includes bare agreements.
* halland_no_ties. The observed synchronous ties on infinite common
  paths are negligible at each fixed Gaussian clock. Split off a last
  interval in Gaussian probability, with n+1 equal shares in the lower
  part and one more above. The rectangle estimate improves the price
  from 1/(n+1) to 1/(n+2), without a local limit or a rate in N.
* halland_both_limit and halland_arrow_limit. At equal clocks both
  successor lookups may be dropped, and the two directions have equal
  weight.
* halland_split_limits and halland_two_steps. At the center, eight
  times the probability of the specified direction only tends to the
  infinite common-set probability. Four times the probability of both
  marks tends to the common foreign cycle probability. Their vanishing
  criteria are NoDivergentOrbit and NoNontrivialCycle respectively.
* halland_single_test. Eight times the frequency of one direction
  without consulting its reverse tends to zero iff all positive starts
  reach one.

No vanishing asserted. Uses the community common orbit law and the
first-arrival and observed-prefix results of CommonSetClockLaw and
ObservedParentClock. Unequal boxes and spectral statements are separate.
-/

namespace CollatzConjecture.Ceiling.EndpointPrefixSwap
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower FirstHitGaussian CommonSetClockLaw ObservedParentClock FiniteVisitProducts
open CertifiedTargetMargin (normal_vertex)
open UniformSurvivalClock
open CentralFirstArrival (coast_density)
open RayAccounting hiding event_nonneg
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

/-- A terminal outside the three home vertices. -/
def HallandOut (z : ℕ) := z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4

def HallandSeen (t x z : ℕ) := ∃ i ≤ t, collatzStep^[i] x = z

def HallandArrow (t s x y : ℕ) :=
  HallandOut (collatzStep^[t] x) ∧ HallandSeen s y (collatzStep^[t] x)

def HallandAny (t s x y : ℕ) :=
  HallandArrow t s x y ∨ HallandArrow s t y x

/-- Also look up the next site in the opposite prefix. This removes
synchronous transient ties without a first-meeting or return search. -/
def HallandMutual (t s x y : ℕ) :=
  HallandArrow t s x y ∧ HallandArrow s t y x ∧
  HallandSeen s y (collatzStep^[t+1] x) ∧ HallandSeen t x (collatzStep^[s+1] y)

lemma halland_close (a : ¬HallandOut z) : ¬HallandOut (collatzStep z) := by
  simp only [HallandOut, not_and,not_not] at a
  rcases eq_or_ne z 1 with rfl|b
  · unfold HallandOut; decide
  rcases eq_or_ne z 2 with rfl|c
  · unfold HallandOut; decide
  rw [a b c]
  unfold HallandOut; decide

lemma halland_home (h : ¬HallandOut z) (i : ℕ) : ¬HallandOut (collatzStep^[i] z) := by
  induction i with
  | zero => exact h
  | succ i e => rw [Function.iterate_succ_apply']; exact halland_close e

lemma halland_one (h : ¬HallandOut z) : One z := by
  simp only [HallandOut, not_and,not_not] at h
  rcases eq_or_ne z 1 with rfl|b
  · exact ⟨0,rfl⟩
  rcases eq_or_ne z 2 with rfl|c
  · exact ⟨1,by decide⟩
  rw [h b c]
  exact ⟨2,by decide⟩

lemma halland_before (r : HallandSeen t x z) :
    reachesTarget (collatzStep^[t] x) z := by
  obtain ⟨i,p,rfl⟩ := r
  exact ⟨t-i,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel p]⟩

lemma halland_no_one (h : HallandOut (collatzStep^[t] x)) : ¬ HallandSeen t x 1 := by
  intro b
  obtain ⟨i,r⟩ := halland_before b
  exact halland_home (by unfold HallandOut; decide : ¬ HallandOut 1) i (r.symm ▸ h)

end CollatzConjecture.Ceiling.EndpointPrefixSwap

namespace CollatzConjecture.Ceiling.EndpointPrefixSwap
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower FirstHitGaussian CommonSetClockLaw ObservedParentClock FiniteVisitProducts
open CertifiedTargetMargin (normal_vertex)
open UniformSurvivalClock
open CentralFirstArrival (coast_density)
open RayAccounting hiding event_nonneg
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

lemma halland_cyclic (h : HallandMutual t s x y) :
    Cyclic (collatzStep^[t] x) := by
  obtain ⟨i,r⟩ := follows (halland_before h.2.2.1) (halland_before h.2.1.2)
  refine ⟨i+1,by omega,?_⟩
  rw [Function.iterate_succ_apply]
  rw [Function.iterate_succ_apply' collatzStep t] at r
  exact r

lemma halland_foreign (h : HallandMutual t s x y) : FiniteAway (Common x y) := by
  obtain ⟨i,_,e⟩ := h.1.2
  have c := halland_cyclic h
  refine common_away.mpr ⟨common_nonempty.mp ⟨_,⟨t,rfl⟩,i,e⟩,
    (bounded_stable.iter x t).mpr c.bounded,?_⟩
  intro o
  have b := normal_vertex c ((one_stable.iter x t).mp o)
  obtain ⟨l,r,g⟩ := h.1.1
  exact b.elim l (fun a => a.elim r g)

def HallandAway (S : Set ℕ) := S.Nonempty ∧ 1 ∉ S

def HallandClosed (S : Set ℕ) := FiniteAway S ∧ Set.MapsTo collatzStep S S

lemma halland_send {S : Set ℕ} (a : Set.MapsTo collatzStep S S)
    (b : z ∈ S) (c : reachesTarget u z) : u ∈ S := by
  obtain ⟨i,rfl⟩ := c
  exact a.iterate i b

lemma halland_no_home {S : Set ℕ} (a : HallandClosed S) (b : z ∈ S) : HallandOut z := by
  by_contra v
  exact a.1.2.2 (halland_send a.2 b (halland_one v))

lemma halland_away_infinite (a : (Common x y).Infinite) : HallandAway (Common x y) := by
  refine ⟨a.nonempty,fun d => ?_⟩
  obtain ⟨i,r⟩ := d.1
  have h : Cyclic 1 := ⟨3,by decide,by decide⟩
  exact (common_infinite.mp a).2 ((bounded_stable.iter x i).mpr (r.symm ▸ h.bounded))

lemma halland_away : DialEvent HallandAway := by
  refine ⟨fun h => h.1.ne_empty rfl,?_⟩
  intro N α β x y p u
  exact iff_of_true ⟨u,fun b => (halland_away_infinite p).2 (dial_sub _ _ _ _ _ b)⟩
    (halland_away_infinite p)

end CollatzConjecture.Ceiling.EndpointPrefixSwap

namespace CollatzConjecture.Ceiling.EndpointPrefixSwap
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower FirstHitGaussian CommonSetClockLaw ObservedParentClock FiniteVisitProducts
open CertifiedTargetMargin (normal_vertex)
open UniformSurvivalClock
open CentralFirstArrival (coast_density)
open RayAccounting hiding event_nonneg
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

lemma halland_closed : DialEvent HallandClosed := by
  refine ⟨fun h => h.1.1.ne_empty rfl,?_⟩
  intro N α β x y p _
  refine iff_of_false ?_ (fun h => p h.1.2.1)
  intro h
  obtain ⟨z,d⟩ := h.1.1
  obtain ⟨B,b⟩ := h.1.2.1.bddAbove
  obtain ⟨i,rfl⟩ := (show reachesTarget z x from (dial_sub N α β x y d).1)
  apply (common_infinite.mp p).2
  exact (bounded_stable.iter x i).mpr ⟨B,fun j => b (h.2.iterate j d)⟩

def HallandClock (N : ℕ) (α : ℝ) (t : ℕ) :=
  ∀ x z, NoonBy N α z x ↔ HallandSeen t x z

lemma halland_core (p : HallandClock N α t) (q : HallandClock N β s)
    (h : HallandArrow t s x y) : collatzStep^[t] x ∈ dialCore N α β x y :=
  ⟨(p _ _).mpr ⟨t,le_rfl,rfl⟩,(q _ _).mpr h.2⟩

lemma halland_upper (p : HallandClock N α t) (q : HallandClock N β s)
    (h : HallandAny t s x y) : HallandAway (dialCore N α β x y) := by
  rcases h with d|d
  · exact ⟨⟨_,halland_core p q d⟩,fun b => halland_no_one d.1 ((p _ _).mp b.1)⟩
  have b := halland_core q p d
  exact ⟨⟨_,b.2,b.1⟩,fun g => halland_no_one d.1 ((q _ _).mp g.2)⟩

lemma halland_short (a : HallandSeen t x z) (b : HallandSeen s y z)
    (h : ¬One x) (g : ¬One y) : HallandAny t s x y := by
  obtain ⟨i,d,k⟩ := a
  obtain ⟨j,e,l⟩ := b
  rcases le_total (t-i) (s-j) with u|u
  · refine Or.inl ⟨of_not_not (fun v => h ((one_stable.iter x t).mpr (halland_one v))),t-i+j,by omega,?_⟩
    rw [Function.iterate_add_apply,l,← k,← Function.iterate_add_apply,Nat.sub_add_cancel d]
  refine Or.inr ⟨of_not_not (fun v => g ((one_stable.iter y s).mpr (halland_one v))),s-j+i,by omega,?_⟩
  rw [Function.iterate_add_apply,k,← l,← Function.iterate_add_apply,Nat.sub_add_cancel e]

lemma halland_lower (p : HallandClock N α t) (q : HallandClock N β s)
    (h : NoonMeet N α β x y) (a : HallandAway (Common x y)) : HallandAny t s x y := by
  obtain ⟨z,b,d⟩ := h
  have j := same_one (common_nonempty.mp a.1)
  exact halland_short ((p _ _).mp b) ((q _ _).mp d)
    (fun g => a.2 ⟨g,j.mp g⟩) (fun g => a.2 ⟨j.mpr g,g⟩)

end CollatzConjecture.Ceiling.EndpointPrefixSwap

namespace CollatzConjecture.Ceiling.EndpointPrefixSwap
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower FirstHitGaussian CommonSetClockLaw ObservedParentClock FiniteVisitProducts
open CertifiedTargetMargin (normal_vertex)
open UniformSurvivalClock
open CentralFirstArrival (coast_density)
open RayAccounting hiding event_nonneg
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

lemma halland_covers (p : HallandClock N α t) (q : HallandClock N β s)
    (a : HallandClosed (dialCore N α β x y)) : HallandMutual t s x y := by
  obtain ⟨z,d⟩ := a.1.1
  have b := halland_send a.2 d (halland_before ((p _ _).mp d.1))
  have c := halland_send a.2 d (halland_before ((q _ _).mp d.2))
  refine ⟨⟨halland_no_home a b,(q _ _).mp b.2⟩,⟨halland_no_home a c,(p _ _).mp c.1⟩,?_,?_⟩
  · rw [Function.iterate_succ_apply']
    exact (q _ _).mp (a.2 b).2
  rw [Function.iterate_succ_apply']
  exact (p _ _).mp (a.2 c).1

lemma halland_any_bounds (p : HallandClock N α t) (q : HallandClock N β s) :
    noonMass α β HallandAway N ≤ pairFraction (HallandAny t s) N ∧
    pairFraction (HallandAny t s) N ≤ dialMass α β HallandAway N := by
  exact ⟨noon_pairs (fun _ _ d => halland_lower p q d.1 d.2) _,
    noon_pairs (fun _ _ => halland_upper p q) _⟩

lemma halland_both_bounds (p : HallandClock N α t) (q : HallandClock N β s) :
    dialMass α β HallandClosed N ≤ pairFraction (HallandMutual t s) N ∧
    pairFraction (HallandMutual t s) N ≤ noonMass α β FiniteAway N := by
  exact ⟨noon_pairs (fun _ _ => halland_covers p q) _,
    noon_pairs (fun _ _ h => ⟨⟨_,halland_core p q h.1⟩,halland_foreign h⟩) _⟩

variable {μ : (Set ℕ → Prop) → ℝ}

lemma halland_closed_mass (h : CommonLaw μ) : μ HallandClosed = μ FiniteAway := by
  apply tendsto_nhds_unique (event_limit h HallandClosed)
  refine (event_limit h FiniteAway).congr fun N => ?_
  unfold mean
  congr 1
  refine sum_congr rfl fun p _ => ?_
  simp only [HallandClosed,and_iff_left common_step]

lemma halland_split (x y : ℕ) :
    flag (HallandAway (Common x y)) =
      flag (Common x y).Infinite + flag (FiniteAway (Common x y)) := by
  by_cases a : (Common x y).Finite
  · rw [flag_no (show ¬(Common x y).Infinite from fun v => v a),zero_add]
    simp only [HallandAway,FiniteAway,a,and_iff_right]
  have b : (Common x y).Infinite := a
  rw [flag_yes (halland_away_infinite b),flag_yes b,flag_no (fun p => b p.2.1),add_zero]

end CollatzConjecture.Ceiling.EndpointPrefixSwap

namespace CollatzConjecture.Ceiling.EndpointPrefixSwap
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower FirstHitGaussian CommonSetClockLaw ObservedParentClock FiniteVisitProducts
open CertifiedTargetMargin (normal_vertex)
open UniformSurvivalClock
open CentralFirstArrival (coast_density)
open RayAccounting hiding event_nonneg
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

variable {μ : (Set ℕ → Prop) → ℝ} {a b : ℕ → ℕ}

theorem halland_mass (h : CommonLaw μ) :
    μ HallandAway = μ Set.Infinite + μ FiniteAway := by
  apply tendsto_nhds_unique (event_limit h HallandAway)
  refine ((event_limit h Set.Infinite).add (event_limit h FiniteAway)).congr fun N => ?_
  rw [← mean_add]
  unfold mean
  congr 1
  refine sum_congr rfl fun p _ => ?_
  exact (halland_split _ _).symm

theorem halland_zero (h : CommonLaw μ) :
    μ HallandAway = 0 ↔ ∀ n : ℕ, 0 < n → ∃ j, collatzStep^[j] n = 1 := by
  rw [halland_mass h,add_eq_zero_iff_of_nonneg (event_nonneg h _) (event_nonneg h _),
    h.infinite_zero,h.away_zero]
  exact ⟨fun p => collatz_of_open_steps p.2 p.1,fun p => (open_steps_of_collatz p).symm⟩

/-- Count at least one endpoint mark. This includes bare foreign cycles. -/
theorem halland_union_limit (h : CommonLaw μ)
    (u : ∀ᶠ N in atTop, HallandClock N α (a N))
    (v : ∀ᶠ N in atTop, HallandClock N β (b N)) :
    Tendsto (fun N => pairFraction (HallandAny (a N) (b N)) N)
      atTop (𝓝 (harborPhi α * harborPhi β * (μ Set.Infinite + μ FiniteAway))) := by
  rw [← halland_mass h]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (noon_factor h α β halland_away.1) (dial_limit h α β halland_away) ?_ ?_
  · filter_upwards [u,v] with N p q using (halland_any_bounds p q).1
  filter_upwards [u,v] with N p q using (halland_any_bounds p q).2

/-- The extra successor lookup removes the simultaneous transient case. -/
theorem halland_mutual_limit (h : CommonLaw μ)
    (u : ∀ᶠ N in atTop, HallandClock N α (a N))
    (v : ∀ᶠ N in atTop, HallandClock N β (b N)) :
    Tendsto (fun N => pairFraction (HallandMutual (a N) (b N)) N)
      atTop (𝓝 (harborPhi α * harborPhi β * μ FiniteAway)) := by
  have g := dial_limit h α β halland_closed
  rw [halland_closed_mass h] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' g
    (noon_factor h α β (Q:=FiniteAway) (fun d => d.1.ne_empty rfl)) ?_ ?_
  · filter_upwards [u,v] with N p q using (halland_both_bounds p q).1
  filter_upwards [u,v] with N p q using (halland_both_bounds p q).2

end CollatzConjecture.Ceiling.EndpointPrefixSwap

namespace CollatzConjecture.Ceiling.EndpointPrefixSwap
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower FirstHitGaussian CommonSetClockLaw ObservedParentClock FiniteVisitProducts
open CertifiedTargetMargin (normal_vertex)
open UniformSurvivalClock
open CentralFirstArrival (coast_density)
open RayAccounting hiding event_nonneg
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

/-- Last ordinary date with 4^t ≤ 3^t*N^3, for N>1. -/
def hallandCenter (N : ℕ) :=
  Nat.findGreatest (fun i => 4^i ≤ 3^i*N^3) (9*(Nat.log 2 N + 1))

lemma halland_center (p : 1 < N) : HallandClock N 0 (hallandCenter N) := by
  intro x z
  constructor
  · rintro ⟨i,r,b⟩
    have d := (jaconette_center p i).mp b
    exact ⟨i,Nat.le_findGreatest (P:=fun j => 4^j ≤ 3^j*N^3)
      (n:=9*(Nat.log 2 N + 1)) (jaconette_last d).le d,r⟩
  rintro ⟨i,b,r⟩
  have t : (4:ℕ)^0 ≤ 3^0*N^3 := by
    simp only [pow_zero,one_mul]
    exact Nat.one_le_pow _ _ (by omega)
  have w : (4:ℕ)^hallandCenter N ≤ 3^hallandCenter N*N^3 :=
    Nat.findGreatest_spec (P:=fun j => 4^j ≤ 3^j*N^3)
      (n:=9*(Nat.log 2 N + 1)) (Nat.zero_le _) t
  exact ⟨i,r,((noon_mono N) b).trans ((jaconette_center p _).mpr w)⟩

lemma halland_eventually : ∀ᶠ N in atTop, HallandClock N 0 (hallandCenter N) :=
  (eventually_gt_atTop 1).mono fun _ d => halland_center d

noncomputable def hallandTotal (N : ℕ) :=
  4 * pairFraction (HallandAny (hallandCenter N) (hallandCenter N)) N

noncomputable def hallandForeign (N : ℕ) :=
  4 * pairFraction (HallandMutual (hallandCenter N) (hallandCenter N)) N

variable {μ : (Set ℕ → Prop) → ℝ}

theorem halland_total (h : CommonLaw μ) :
    Tendsto hallandTotal atTop (𝓝 (μ Set.Infinite + μ FiniteAway)) := by
  have a := (halland_union_limit h halland_eventually halland_eventually).const_mul 4
  rw [harbor_half,← mul_assoc,show (4:ℝ)*(1/2*(1/2))=1 by norm_num,one_mul] at a
  exact a

theorem halland_foreign_limit (h : CommonLaw μ) :
    Tendsto hallandForeign atTop (𝓝 (μ FiniteAway)) := by
  have a := (halland_mutual_limit h halland_eventually halland_eventually).const_mul 4
  rw [harbor_half,← mul_assoc,show (4:ℝ)*(1/2*(1/2))=1 by norm_num,one_mul] at a
  exact a

theorem halland_test : Tendsto hallandTotal atTop (𝓝 0) ↔
    ∀ n : ℕ, 0 < n → ∃ j, collatzStep^[j] n = 1 := by
  obtain ⟨μ,h⟩ := common_law
  rw [← halland_zero h,halland_mass h]
  exact ⟨fun a => tendsto_nhds_unique (halland_total h) a,fun a => by rw [← a]; exact halland_total h⟩

end CollatzConjecture.Ceiling.EndpointPrefixSwap

namespace CollatzConjecture.Ceiling.EndpointPrefixSwap
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower FirstHitGaussian CommonSetClockLaw ObservedParentClock FiniteVisitProducts
open CertifiedTargetMargin (normal_vertex)
open UniformSurvivalClock
open CentralFirstArrival (coast_density)
open RayAccounting hiding event_nonneg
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

/-- Some synchronous agreement at an arbitrary date, not necessarily
in the observed window. -/
def HallandSync (x y : ℕ) := ∃ i, collatzStep^[i] x = collatzStep^[i] y

lemma halland_parallel (a : (Common x y).Infinite) (d : HallandSync x y)
    (u : collatzStep^[i] x = collatzStep^[j] y) : i = j := by
  obtain ⟨k,v⟩ := d
  have b : collatzStep^[k+i] x = collatzStep^[k+j] x := by
    rw [Function.iterate_add_apply,u,← Function.iterate_add_apply,add_comm k j,
      Function.iterate_add_apply,Function.iterate_add_apply,v]
  rcases lt_trichotomy i j with l|l|l
  · exact (clock_strict ordinary_clock (both_escape a).1 (by omega : k+i < k+j) b).elim
  · exact l
  exact (clock_strict ordinary_clock (both_escape a).1 (by omega : k+j < k+i) b.symm).elim

lemma halland_corner (a : (Common x y).Infinite)
    (b : NoonMeet N α β x y) (d : NoonMeet N β α x y) :
    NoonMeet N β β x y := by
  obtain ⟨z,u,v⟩ := b
  obtain ⟨w,i,j⟩ := d
  rcases ordered_hits (noon_reach u) (noon_reach i) with r|r
  · exact ⟨z,dial_earlier (both_escape a).1 (noon_reach u) r i,v⟩
  exact ⟨w,i,dial_earlier (both_escape a).2 (noon_reach j) r v⟩

lemma halland_diag (a : (Common x y).Infinite) (d : HallandSync x y)
    (b : NoonMeet N α β x y ∨ NoonMeet N β α x y) :
    NoonMeet N β β x y := by
  rcases b with ⟨z,⟨i,u,_⟩,j,v,t⟩|⟨z,⟨i,u,t⟩,j,v,_⟩
  · obtain rfl := halland_parallel a d (u.trans v.symm)
    exact ⟨z,⟨i,u,t⟩,i,v,t⟩
  obtain rfl := halland_parallel a d (u.trans v.symm)
  exact ⟨z,⟨i,u,t⟩,i,v,t⟩

lemma halland_mono (a : α ≤ X) (b : β ≤ Y) (u : NoonMeet N α β x y) :
    NoonMeet N X Y x y := by
  obtain ⟨z,⟨i,r,v⟩,j,g,q⟩ := u
  exact ⟨z,⟨i,r,v.trans a⟩,j,g,q.trans b⟩

end CollatzConjecture.Ceiling.EndpointPrefixSwap

namespace CollatzConjecture.Ceiling.EndpointPrefixSwap
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower FirstHitGaussian CommonSetClockLaw ObservedParentClock FiniteVisitProducts
open CertifiedTargetMargin (normal_vertex)
open UniformSurvivalClock
open CentralFirstArrival (coast_density)
open RayAccounting hiding event_nonneg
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

def HallandTied (N : ℕ) (α : ℝ) (x y : ℕ) :=
  NoonMeet N α α x y ∧ (Common x y).Infinite ∧ HallandSync x y

noncomputable def hallandTie (α : ℝ) (N : ℕ) := pairFraction (HallandTied N α) N

lemma halland_flag {A B C D Q : Prop} (l : B → A) (r : C → A)
    (b : B → C → D) (q : Q → B ∨ C → D) :
    flag (A ∧ Q) + flag B + flag C ≤ flag (D ∧ Q) + flag A + flag D := by
  by_cases a : Q
  · rw [and_iff_left a,and_iff_left a]
    by_cases v : D
    · rw [flag_yes v]
      linarith only [(flag_bounds B).2,(flag_bounds C).2]
    have s : ¬B := fun g => v (q a (Or.inl g))
    have t : ¬C := fun g => v (q a (Or.inr g))
    rw [flag_no s,flag_no t,flag_no v]; simp
  simp only [a,and_false,flag_no (not_false),zero_add]
  by_cases u : B
  · rw [flag_yes u,flag_yes (l u)]
    by_cases v : C
    · rw [flag_yes v,flag_yes (b u v)]
    rw [flag_no v]
    gcongr
    exact (flag_bounds D).1
  rw [flag_no u,zero_add]
  by_cases v : C
  · rw [flag_yes v,flag_yes (r v)]
    exact le_add_of_nonneg_right (flag_bounds D).1
  rw [flag_no v]
  exact add_nonneg (flag_bounds A).1 (flag_bounds D).1

lemma halland_rectangle (a : β ≤ α) (N : ℕ) :
    hallandTie α N + noonMass α β Set.Infinite N + noonMass β α Set.Infinite N ≤
      hallandTie β N + noonMass α α Set.Infinite N + noonMass β β Set.Infinite N := by
  simp only [hallandTie,noonMass,noon_square,← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sum_le_sum
  rintro ⟨x,y⟩ _
  simp only [HallandTied,← and_assoc]
  refine halland_flag (fun b => ⟨halland_mono le_rfl a b.1,b.2⟩)
    (fun c => ⟨halland_mono a le_rfl c.1,c.2⟩)
    (fun b c => ⟨halland_corner b.2 b.1 c.1,b.2⟩) ?_
  rintro q (b|c)
  · exact ⟨halland_diag b.2 q (Or.inl b.1),b.2⟩
  exact ⟨halland_diag c.2 q (Or.inr c.1),c.2⟩

end CollatzConjecture.Ceiling.EndpointPrefixSwap

namespace CollatzConjecture.Ceiling.EndpointPrefixSwap
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower FirstHitGaussian CommonSetClockLaw ObservedParentClock FiniteVisitProducts
open CertifiedTargetMargin (normal_vertex)
open UniformSurvivalClock
open CentralFirstArrival (coast_density)
open RayAccounting hiding event_nonneg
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

lemma halland_choose (α : ℝ) (n : ℕ) :
    ∃ β ≤ α, harborPhi β = harborPhi α * (n+1:ℝ) / (n+2:ℝ) := by
  let v := harborPhi α * (n+1:ℝ) / (n+2:ℝ)
  have f := (gauge_strict α).1
  have b : 0 < v := by unfold v; positivity
  obtain ⟨a,u,r⟩ := ((eventually_le_atBot α).and (gauge_bot.eventually (gt_mem_nhds b))).exists
  have c : Continuous harborPhi := continuous_iff_continuousAt.mpr
    fun t => (coast_density t).continuousAt
  have d : v ≤ harborPhi α := by
    unfold v
    rw [div_le_iff₀ (by positivity)]
    gcongr; linarith
  obtain ⟨β,j,h⟩ := intermediate_value_Icc u c.continuousOn
    (show v ∈ Set.Icc (harborPhi a) (harborPhi α) from ⟨le_of_lt r,d⟩)
  exact ⟨β,j.2,h⟩

lemma halland_band (p : CommonLaw μ) (α β : ℝ) (a : β ≤ α) (e : 0 < ε) :
    ∀ᶠ N in atTop, hallandTie α N < hallandTie β N +
      (harborPhi α - harborPhi β)^2 * μ Set.Infinite + ε := by
  have r (u v : ℝ) := noon_factor p u v (Q:=Set.Infinite)
    (fun h => h Set.finite_empty)
  have d := (((r α α).add (r β β)).sub (r α β)).sub (r β α)
  rw [show harborPhi α * harborPhi α * μ Set.Infinite +
      harborPhi β * harborPhi β * μ Set.Infinite -
      harborPhi α * harborPhi β * μ Set.Infinite -
      harborPhi β * harborPhi α * μ Set.Infinite =
      (harborPhi α - harborPhi β)^2 * μ Set.Infinite by ring] at d
  filter_upwards [d.eventually (gt_mem_nhds (lt_add_of_pos_right _ e))] with N u
  change noonMass α α Set.Infinite N + noonMass β β Set.Infinite N -
    noonMass α β Set.Infinite N - noonMass β α Set.Infinite N < _ at u
  linarith only [u,halland_rectangle a N]

lemma halland_reprice (x d : ℝ) (n : ℕ) :
    (x*(n+1:ℝ)/(n+2:ℝ))^2*d/(n+1:ℝ) +
    (x-x*(n+1:ℝ)/(n+2:ℝ))^2*d = x^2*d/(n+2:ℝ) := by
  field_simp
  ring

end CollatzConjecture.Ceiling.EndpointPrefixSwap

namespace CollatzConjecture.Ceiling.EndpointPrefixSwap
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower FirstHitGaussian CommonSetClockLaw ObservedParentClock FiniteVisitProducts
open CertifiedTargetMargin (normal_vertex)
open UniformSurvivalClock
open CentralFirstArrival (coast_density)
open RayAccounting hiding event_nonneg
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

lemma halland_price (p : CommonLaw μ) (n : ℕ) (α : ℝ) (e : 0 < ε) :
    ∀ᶠ N in atTop, hallandTie α N < (harborPhi α)^2*μ Set.Infinite/(n+1:ℝ)+ε := by
  induction n generalizing α ε with
  | zero =>
    have h := noon_factor p α α (Q:=Set.Infinite) (fun d => d Set.finite_empty)
    filter_upwards [h.eventually (gt_mem_nhds (lt_add_of_pos_right _ e))] with N u
    have d : hallandTie α N ≤ noonMass α α Set.Infinite N :=
      noon_pairs (fun _ _ b => ⟨b.1,b.2.1⟩) N
    simpa only [Nat.cast_zero,zero_add,div_one,pow_two] using d.trans_lt u
  | succ n ih =>
    obtain ⟨β,a,r⟩ := halland_choose α n
    filter_upwards [ih β (half_pos e),halland_band p α β a (half_pos e)] with N b c
    have h : (harborPhi β)^2*μ Set.Infinite/(n+1:ℝ) +
        (harborPhi α - harborPhi β)^2*μ Set.Infinite =
        (harborPhi α)^2*μ Set.Infinite/(n+2:ℝ) := by
      rw [r]
      exact halland_reprice _ _ _
    rw [Nat.cast_succ,show (n:ℝ)+1+1 = n+2 by ring,← h]
    linarith only [b,c]

/-- At every fixed Gaussian clock, an observed meeting on an infinite
common path has asymptotically no synchronous ties. -/
theorem halland_no_ties (α : ℝ) : Tendsto (hallandTie α) atTop (𝓝 0) := by
  obtain ⟨μ,p⟩ := common_law
  rw [tendsto_order]
  constructor
  · intro l b
    filter_upwards with N
    rw [hallandTie,noon_square]
    exact b.trans_le (div_nonneg (sum_nonneg fun _ _ => (flag_bounds _).1) (sq_nonneg _))
  intro ε e
  obtain ⟨n,d⟩ := exists_nat_gt ((harborPhi α)^2 * μ Set.Infinite/(ε/2))
  have a : (harborPhi α)^2 * μ Set.Infinite/(n+1:ℝ) < ε/2 := by
    rw [div_lt_iff₀ (by positivity),mul_comm (ε/2),← div_lt_iff₀ (half_pos e)]
    exact d.trans (lt_add_of_pos_right _ zero_lt_one)
  filter_upwards [halland_price p n α (half_pos e)] with N b
  linarith only [b,a]

end CollatzConjecture.Ceiling.EndpointPrefixSwap

namespace CollatzConjecture.Ceiling.EndpointPrefixSwap
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower FirstHitGaussian CommonSetClockLaw ObservedParentClock FiniteVisitProducts
open CertifiedTargetMargin (normal_vertex)
open UniformSurvivalClock
open CentralFirstArrival (coast_density)
open RayAccounting hiding event_nonneg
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

def HallandBoth (t x y : ℕ) := HallandArrow t t x y ∧ HallandArrow t t y x

lemma halland_synch (a : (Common x y).Infinite) (u : HallandBoth t x y) :
    HallandSync x y := by
  obtain ⟨i,d,k⟩ := u.1.2
  obtain ⟨j,e,l⟩ := u.2.2
  rcases d.eq_or_lt with rfl|b
  · exact ⟨i,k.symm⟩
  have v : collatzStep^[t-i+t] x = collatzStep^[j] x := by
    rw [Function.iterate_add_apply,← k,← Function.iterate_add_apply,Nat.sub_add_cancel d,l]
  exact (clock_strict ordinary_clock (both_escape a).1
    (by omega : j < t-i+t) v.symm).elim

lemma halland_swap_cost (p : HallandClock N α t) (x y : ℕ) :
    flag (HallandBoth t x y) + flag (NoonMeet N α α x y ∧ (Common x y).Infinite) ≤
      flag (HallandAny t t x y) + flag (HallandTied N α x y) := by
  by_cases a : NoonMeet N α α x y ∧ (Common x y).Infinite
  · have g := halland_lower p p a.1 (halland_away_infinite a.2)
    rw [flag_yes a,flag_yes g,add_comm]
    by_cases b : HallandBoth t x y
    · rw [flag_yes b,flag_yes (show HallandTied N α x y from ⟨a.1,a.2,halland_synch a.2 b⟩)]
    rw [flag_no b]
    exact add_le_add le_rfl (flag_bounds _).1
  rw [flag_no a,add_zero]
  by_cases b : HallandBoth t x y
  · rw [flag_yes b,flag_yes (show HallandAny t t x y from Or.inl b.1)]
    exact le_add_of_nonneg_right (flag_bounds _).1
  rw [flag_no b]
  exact add_nonneg (flag_bounds _).1 (flag_bounds _).1

lemma halland_transfer (p : HallandClock N α t) :
    pairFraction (HallandBoth t) N ≤ pairFraction (HallandAny t t) N +
      hallandTie α N - noonMass α α Set.Infinite N := by
  rw [le_sub_iff_add_le]
  simp only [hallandTie,noonMass,noon_square,← add_div,← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun j _ => halland_swap_cost p j.1 j.2))
    (sq_nonneg _)

end CollatzConjecture.Ceiling.EndpointPrefixSwap

namespace CollatzConjecture.Ceiling.EndpointPrefixSwap
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower FirstHitGaussian CommonSetClockLaw ObservedParentClock FiniteVisitProducts
open CertifiedTargetMargin (normal_vertex)
open UniformSurvivalClock
open CentralFirstArrival (coast_density)
open RayAccounting hiding event_nonneg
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

variable {μ : (Set ℕ → Prop) → ℝ} {a : ℕ → ℕ}

theorem halland_both_limit (h : CommonLaw μ)
    (u : ∀ᶠ N in atTop, HallandClock N α (a N)) :
    Tendsto (fun N => pairFraction (HallandBoth (a N)) N)
      atTop (𝓝 (harborPhi α * harborPhi α * μ FiniteAway)) := by
  have b := ((halland_union_limit h u u).add (halland_no_ties α)).sub
    (noon_factor h α α (Q:=Set.Infinite) (fun d => d Set.finite_empty))
  rw [add_zero,mul_add,add_sub_cancel_left] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (halland_mutual_limit h u u) b ?_ ?_
  · filter_upwards with N
    exact noon_pairs (fun _ _ d => ⟨d.1,d.2.1⟩) N
  exact u.mono fun _ p => halland_transfer p

lemma halland_transpose (P : ℕ → ℕ → Prop) (N : ℕ) :
    pairFraction (fun x y => P y x) N = pairFraction P N := by
  rw [noon_square,noon_square,square,sum_product,sum_product,sum_comm]

lemma halland_swap (t N : ℕ) :
    pairFraction (HallandAny t t) N + pairFraction (HallandBoth t) N =
      2 * pairFraction (HallandArrow t t) N := by
  rw [two_mul,← halland_transpose (HallandArrow t t) N]
  have r := halland_transpose (HallandArrow t t) N
  nth_rw 2 [r]
  simp only [noon_square,← add_div,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases b : HallandArrow t t j.1 j.2 <;> by_cases c : HallandArrow t t j.2 j.1 <;>
    simp [HallandAny,HallandBoth,flag,b,c]

theorem halland_arrow_limit (h : CommonLaw μ)
    (u : ∀ᶠ N in atTop, HallandClock N α (a N)) :
    Tendsto (fun N => pairFraction (HallandArrow (a N) (a N)) N)
      atTop (𝓝 (harborPhi α * harborPhi α * (μ Set.Infinite / 2 + μ FiniteAway))) := by
  have b := ((halland_union_limit h u u).add (halland_both_limit h u)).div_const 2
  rw [show (harborPhi α * harborPhi α * (μ Set.Infinite + μ FiniteAway) +
    harborPhi α * harborPhi α * μ FiniteAway)/2 =
    harborPhi α * harborPhi α * (μ Set.Infinite / 2 + μ FiniteAway) by ring] at b
  refine b.congr fun N => ?_
  rw [halland_swap,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end CollatzConjecture.Ceiling.EndpointPrefixSwap

namespace CollatzConjecture.Ceiling.EndpointPrefixSwap
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower FirstHitGaussian CommonSetClockLaw ObservedParentClock FiniteVisitProducts
open CertifiedTargetMargin (normal_vertex)
open UniformSurvivalClock
open CentralFirstArrival (coast_density)
open RayAccounting hiding event_nonneg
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

def HallandOnly (t x y : ℕ) :=
  HallandArrow t t x y ∧ ¬ HallandArrow t t y x

lemma halland_only (t N : ℕ) :
    pairFraction (HallandOnly t) N =
      pairFraction (HallandArrow t t) N - pairFraction (HallandBoth t) N := by
  simp only [noon_square,← sub_div,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases b : HallandArrow t t j.1 j.2 <;> by_cases c : HallandArrow t t j.2 j.1 <;>
    simp [HallandOnly,HallandBoth,flag,b,c]

noncomputable def hallandEscape (N : ℕ) :=
  8 * pairFraction (HallandOnly (hallandCenter N)) N

noncomputable def hallandCycles (N : ℕ) :=
  4 * pairFraction (HallandBoth (hallandCenter N)) N

noncomputable def hallandIncidence (N : ℕ) :=
  8 * pairFraction (HallandArrow (hallandCenter N) (hallandCenter N)) N

variable {μ : (Set ℕ → Prop) → ℝ}

theorem halland_split_limits (h : CommonLaw μ) :
    Tendsto hallandEscape atTop (𝓝 (μ Set.Infinite)) ∧
    Tendsto hallandCycles atTop (𝓝 (μ FiniteAway)) ∧
    Tendsto hallandIncidence atTop (𝓝 (μ Set.Infinite + 2 * μ FiniteAway)) := by
  have b := halland_both_limit h halland_eventually
  have a := halland_arrow_limit h halland_eventually
  rw [harbor_half] at a b
  refine ⟨?_,?_,?_⟩
  · have d := (a.sub b).const_mul 8
    rw [show (8:ℝ)*(1/2*(1/2)*(μ Set.Infinite/2+μ FiniteAway)-1/2*(1/2)*μ FiniteAway) =
      μ Set.Infinite by ring] at d
    exact d.congr fun N => by rw [hallandEscape,halland_only]
  · have d := b.const_mul 4
    rw [show (4:ℝ)*(1/2*(1/2)*μ FiniteAway)=μ FiniteAway by ring] at d
    exact d
  have d := a.const_mul 8
  rw [show (8:ℝ)*(1/2*(1/2)*(μ Set.Infinite/2+μ FiniteAway)) =
    μ Set.Infinite+2*μ FiniteAway by ring] at d
  exact d

theorem halland_two_steps :
    (Tendsto hallandEscape atTop (𝓝 0) ↔ NoDivergentOrbit) ∧
    (Tendsto hallandCycles atTop (𝓝 0) ↔ NoNontrivialCycle) := by
  obtain ⟨μ,h⟩ := common_law
  obtain ⟨a,b,_⟩ := halland_split_limits h
  rw [← h.infinite_zero,← h.away_zero]
  exact ⟨⟨fun d => tendsto_nhds_unique a d,fun d => d ▸ a⟩,
    ⟨fun d => tendsto_nhds_unique b d,fun d => d ▸ b⟩⟩

theorem halland_single_test :
    Tendsto hallandIncidence atTop (𝓝 0) ↔
      ∀ n : ℕ, 0 < n → ∃ j, collatzStep^[j] n = 1 := by
  obtain ⟨μ,h⟩ := common_law
  have a := (halland_split_limits h).2.2
  rw [← halland_zero h,halland_mass h]
  have r : μ Set.Infinite + 2 * μ FiniteAway = 0 ↔
      μ Set.Infinite + μ FiniteAway = 0 := by
    constructor <;> intro t <;> linarith only [t,event_nonneg h Set.Infinite,event_nonneg h FiniteAway]
  rw [← r]
  exact ⟨fun d => tendsto_nhds_unique a d,fun d => d ▸ a⟩

end CollatzConjecture.Ceiling.EndpointPrefixSwap
