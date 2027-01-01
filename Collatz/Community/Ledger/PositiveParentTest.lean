import Collatz.Community.Ledger.ObservedMeetingCredit
import Collatz.Community.Ledger.InwardBalance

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
# The positive part of the parent balance detects BOTH obstructions

For Ryan Sandford in response to n-48b895ba3e on CertifiedPrefixBalance.
Changing the original pairwise ceiling to 1 would rule out all other
cycles (opal_sharp). Instead count the head of the common set, once.

For the ordinary step F and all-start visiting densities b, let
    A_K(b) = sum_{z<=K} max(b_z^2 - sum_{F(w)=z} b_w^2, 0) - b_8^2.

* opal_limit, opal_test. A_K increases to mu(I)+mu(J). I is an
  infinite common set, J a common nonempty stem into a foreign cycle.
  Nonpositivity for all K is equivalent to the full conjecture.
* opal_finite, opal_bracket. For the finite law of PositiveFluxSampler,
  the full visit probabilities p, unresolved mass u by date n, visited
  masses g of those already reaching 8, and observed high meeting
  probability H as in ObservedMeetingCredit, K>=4 and L>=2,
    T_K(g) - (1-(1-u)^2) <= A_K(p) <= u^2-H <= T_K(g)+u^2.
  The high meeting date and date to check for 8 may also differ.
* opal_magnet, opal_budget. Uniform approximation to A_K(b) with
  error O_a(t^(-a)) for L>=2^(401t), all K, all ordinary deadlines.
* opal_criterion, opal_iff. The unit cost gives a sufficient cofinal
  test, in particular with a single ordinary first-landing histogram.

This uses CommonOrbitPower, InwardBalance, the community first-landing
and density work of jtsonis based on work by Lech Mazur, and the
positive sample, parent, prefix and meeting comparisons. The needed
inequality at cofinal cutoffs remains open.
-/

namespace CollatzConjecture.Ceiling.PositiveParentTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit
open CertifiedTargetMargin (at_eight)
open InwardBalance (other_door door_unique main_door)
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

/-- In response to Ryan Sandford's check of CertifiedPrefixBalance.
A single off-cycle entrance can support both signs at different sites. -/
theorem opal_double (g : ¬NoNontrivialCycle) :
    ∃ x : ℕ, 4 < x ∧ 8 ∉ Common x x ∧
      ∀ᶠ K : ℕ in atTop, pearlScore K (Common x x) = 2 := by
  obtain ⟨m,_,p,_,o,_,c,_⟩ := two_cycle_odds g
  let x := entrance m
  have a : 4 < x := by unfold x entrance; omega
  have d : x ≠ 8 := by unfold x entrance; omega
  have r : OtherFork (Common x x) :=
    other_door.mpr ⟨x,⟨⟨0,rfl⟩,⟨0,rfl⟩⟩,c.door o,d⟩
  refine ⟨x,a,r.2,?_⟩
  filter_upwards [score_eventual x x] with K h
  rw [pearlScore,h,points,flag_no (mt infinite_injective r.1),flag_yes r.1,flag_no r.2]
  norm_num

lemma opal_no_extra (p : NoNontrivialCycle) (u : 0 < x)
    (h : OtherFork (Common x y)) : False := by
  obtain ⟨a,r,d,l⟩ := other_door.mp h
  have o : ¬One a := by
    intro w
    rcases path_eight w with t|t
    · exact d.1 ((show Cyclic 1 from ⟨3,by decide,by decide⟩).forward t)
    exact l (door_unique d main_door ⟨0,rfl⟩ t)
  have f : Bounded a :=
    (ancestor_bounded (show reachesTarget (collatzStep a) a from ⟨1,rfl⟩)).mpr d.2.bounded
  exact no_other_iff.mpr p x u ⟨(ancestor_bounded r.1).mpr f,
    mt (same_one (same_ancestor r.1)).mp o⟩

/-- Uniformly reducing the old pointwise ceiling to one is equivalent
    to the no-other-cycle assertion. -/
theorem opal_sharp :
    (∀ x y K : ℕ, 4 < x → 4 < y → 4 ≤ K → pearlScore K (Common x y) ≤ 1) ↔
      NoNontrivialCycle := by
  constructor
  · intro h
    by_contra v
    obtain ⟨x,a,_,r⟩ := opal_double v
    obtain ⟨K,f,u⟩ := (r.and (eventually_ge_atTop 4)).exists
    linarith only [f,h x x K a a u]
  intro p x y K a _ _
  have f : ¬OtherFork (Common x y) := opal_no_extra p (by omega)
  have g := score_bound K x y
  rw [score_split,flag_no f] at g
  unfold pearlScore
  linarith only [g,(flag_bounds (Common x y).Infinite).2]

end CollatzConjecture.Ceiling.PositiveParentTest

namespace CollatzConjecture.Ceiling.PositiveParentTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit
open CertifiedTargetMargin (at_eight)
open InwardBalance (other_door door_unique main_door)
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

/-- Charge only the positive part of the parent balance. Still
subtract the whole known entrance, once. -/
noncomputable def opalList (K : ℕ) (f : ℕ → ℝ) :=
  (∑ z ∈ range (K+1), max (targetBalance f z) 0) - f 8 ^ 2

noncomputable def opalScore (K : ℕ) (s : Set ℕ) :=
  gain K s - flag (8 ∈ s)

lemma opal_gain (K : ℕ) (s : Set ℕ) :
    gain K s = ∑ z ∈ range (K+1), max (delta s z) 0 := by
  rw [gain,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  split
  · exact (max_eq_left (by linarith)).symm
  exact (max_eq_right (by linarith)).symm

lemma opal_split (x : ℝ) : max x 0 = (1/2)*(|x| - -x) := by
  rcases le_total x 0 with h|h
  · rw [max_eq_right h,abs_of_nonpos h]; ring
  rw [max_eq_left h,abs_of_nonneg h]; ring

lemma opal_mean (K N : ℕ) :
    mean N (opalScore K) = opalList K (densitiesAt N) := by
  unfold opalScore opalList
  rw [mean_sub,mean_visit,funext (opal_gain K)]
  simp only [opal_split,sub_neg_eq_add]
  rw [mean_sum N _ (fun z s => (1/2)*(|delta s z| + delta s z))]
  simp only [mean_scale,mean_add,mean_absolute,mean_delta]

lemma opal_pair (K L t : ℕ) (P : ℕ → Prop) :
    pearlTest L t P (opalScore K) = opalList K (pearlVisits L t P) := by
  unfold opalScore opalList
  rw [pearl_difference,pearl_square,funext (opal_gain K)]
  simp only [opal_split]
  rw [pearl_series L t P _ (fun z s => (1/2)*(|delta s z| - -delta s z))]
  simp only [pearl_multiple,pearl_difference,pearl_absolute,pearl_neg,pearl_parent]

lemma opal_mono (f : ℕ → ℝ) : Monotone (fun K => opalList K f) :=
  fun _ _ h => sub_le_sub (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ h)) (fun _ _ _ => le_max_right ..)) le_rfl

end CollatzConjecture.Ceiling.PositiveParentTest

namespace CollatzConjecture.Ceiling.PositiveParentTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit
open CertifiedTargetMargin (at_eight)
open InwardBalance (other_door door_unique main_door)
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

noncomputable def opalTotal (s : Set ℕ) := flag s.Infinite + flag (OtherFork s)

lemma opal_gaps (K x y : ℕ) :
    0 ≤ opalTotal (Common x y) - opalScore K (Common x y) ∧
    opalTotal (Common x y) - opalScore K (Common x y) ≤
      points (Common x y) - headSum K (Common x y) := by
  have e : flag (¬NoFork (Common x y)) =
      flag (OtherFork (Common x y)) + flag (8 ∈ Common x y) := by
    have d := score_split x y
    unfold points at d
    linarith only [d]
  have g : gain K (Common x y) ≤ flag (Common x y).Infinite +
      flag (¬NoFork (Common x y)) := by
    by_cases v : NoFork (Common x y)
    · rw [flag_no (not_not.mpr v),add_zero]
      by_cases f : (Common x y).Infinite
      · rw [flag_yes f]; exact (gain_bounds K x y).2
      have u := finite_empty_score (Set.not_infinite.mp f) v K
      rw [headSum_eq,loss_zero v] at u
      rw [flag_no f]
      linarith only [u]
    rw [flag_yes v]
    exact (gain_bounds K x y).2.trans (le_add_of_nonneg_left (flag_bounds _).1)
  have f : loss K (Common x y) ≤ flag (¬NoFork (Common x y)) := by
    by_cases v : NoFork (Common x y)
    · rw [loss_zero v,flag_no (not_not.mpr v)]
    rw [flag_yes v]
    exact (loss_bounds K x y).2
  rw [points,headSum_eq,opalTotal,opalScore]
  constructor <;> linarith only [e,g,f]

lemma opal_read (p : DensityList f) (K : ℕ) :
    Tendsto (fun N => opalList K (densitiesAt N)) atTop (𝓝 (opalList K f)) := by
  exact (tendsto_finsetSum (f:=fun z N => max (targetBalance (densitiesAt N) z) 0)
    (a:=fun z => max (targetBalance f z) 0) (range (K+1)) fun z _ =>
      (balance_limit p z).max tendsto_const_nhds).sub ((p 8).pow 2)

end CollatzConjecture.Ceiling.PositiveParentTest

namespace CollatzConjecture.Ceiling.PositiveParentTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit
open CertifiedTargetMargin (at_eight)
open InwardBalance (other_door door_unique main_door)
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

noncomputable def opalValue (μ : (Set ℕ → Prop) → ℝ) :=
  μ Set.Infinite + μ OtherFork

lemma opal_compare (p : DensityList f) (h : CommonLaw μ) (k : 4 ≤ K) :
    0 ≤ opalValue μ - opalList K f ∧
    opalValue μ - opalList K f ≤ obstruction μ - targetExcess K f := by
  have e : Tendsto (fun N => mean N (fun s => opalTotal s - opalScore K s))
      atTop (𝓝 (opalValue μ - opalList K f)) := by
    refine (((event_limit h Set.Infinite).add (event_limit h OtherFork)).sub
      (opal_read p K)).congr ?_
    intro N
    unfold opalTotal
    rw [mean_sub,mean_add,opal_mean]
  constructor
  · refine ge_of_tendsto e ?_
    filter_upwards with N
    exact div_nonneg (sum_nonneg fun _ _ => (opal_gaps ..).1) (sq_nonneg _)
  exact le_of_tendsto_of_tendsto' e (difference_limit p h k)
    (fun N => mean_mono (fun _ _ => (opal_gaps ..).2) N)

/-- One common head, whether the shared stem is infinite or goes to an
    extra cycle. A bare cycle has no head. -/
theorem opal_limit (p : DensityList f) (h : CommonLaw μ) :
    Tendsto (fun K => opalList K f) atTop (𝓝 (opalValue μ)) := by
  have g : Tendsto (fun K => opalValue μ - (obstruction μ - targetExcess K f))
      atTop (𝓝 (opalValue μ)) := by
    simpa only [sub_self,sub_zero] using
      (tendsto_const_nhds (x:=opalValue μ)).sub
        ((tendsto_const_nhds (x:=obstruction μ)).sub (excess_limit p h))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' g tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with K k
    linarith only [(opal_compare p h k).2]
  filter_upwards [eventually_ge_atTop 4] with K k
  exact sub_nonneg.mp (opal_compare p h k).1

theorem opal_test (p : DensityList f) :
    (∀ K : ℕ, opalList K f ≤ 0) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
  obtain ⟨μ,h⟩ := common_law
  rw [← obstruction_zero_iff h]
  have i := event_nonneg h Set.Infinite
  have j := event_nonneg h OtherFork
  constructor
  · intro l
    have e := le_of_tendsto (opal_limit p h) (Eventually.of_forall l)
    unfold opalValue at e
    unfold obstruction
    linarith only [e,i,j]
  intro l K
  have e := (opal_compare p h (le_max_left 4 K)).1
  unfold opalValue at e
  unfold obstruction at l
  exact (opal_mono f (le_max_right 4 K)).trans (by linarith only [e,l,j])

end CollatzConjecture.Ceiling.PositiveParentTest

namespace CollatzConjecture.Ceiling.PositiveParentTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit
open CertifiedTargetMargin (at_eight)
open InwardBalance (other_door door_unique main_door)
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

lemma opal_exclude (p : CoralMeet K n x y) : gain K (Common x y) = 0 := by
  refine sum_eq_zero fun z r => ?_
  obtain ⟨a,b⟩ := mem_filter.mp r
  exact (b.not_ge (coral_excludes p (Nat.le_of_lt_succ (mem_range.mp a)))).elim

lemma opal_upper (u : 4 < x) (v : 4 < y) (K n : ℕ)
    (p : ∀ i, P i → One i) :
    opalScore K (Common x y) ≤
      (1-flag (P x))*(1-flag (P y)) - flag (CoralMeet K n x y) := by
  have g : gain K (Common x y) ≤ 1 - flag (CoralMeet K n x y) := by
    by_cases b : CoralMeet K n x y
    · rw [flag_yes b,opal_exclude b,sub_self]
    rw [flag_no b,sub_zero]
    exact (gain_bounds K x y).2
  unfold opalScore
  by_cases a : P x ∨ P y
  · have z : (1-flag (P x))*(1-flag (P y)) = 0 := by
      rcases a with b|b <;> simp only [flag_yes b,sub_self,zero_mul,mul_zero]
    rw [z]
    by_cases r : (Common x y).Nonempty
    · have h := same_one (common_nonempty.mp r)
      have m := (a.imp (p x) (p y)).elim id h.mpr
      have e : 8 ∈ Common x y := ⟨at_eight u m,at_eight v (h.mp m)⟩
      rw [flag_yes e]
      linarith only [g]
    have e (z : ℕ) : z ∉ Common x y := fun q => r ⟨_,q⟩
    rw [flag_no (mt coral_common r),flag_no (e 8),opal_gain]
    simp only [fun z => delta_absent (e z),max_self,sum_const_zero,le_refl]
  obtain ⟨a,b⟩ := not_or.mp a
  rw [flag_no a,flag_no b,sub_zero,one_mul]
  exact (sub_le_self _ (flag_bounds _).1).trans g

/-- Count a meeting once. The date at which we see the meeting can
    differ from the date through which we look for a visit to 8. -/
theorem opal_finite (l : 2 ≤ L) (K t n m : ℕ) :
    opalList K (foamVisits L t) ≤
      (1-foamRead L t (PearlHit m))^2-coralCredit L t n K := by
  have g : 1-foamRead L t (PearlHit m) = sprayMean L t (fun x => 1-flag (PearlHit m x)) := by
    rw [spray_minus,spray_one (by omega : 0 < L),foamRead]
  rw [← pearl_full,← opal_pair,pearlTest,g,sq,← pearl_product,coralCredit,← pearl_sub]
  simp only [flag_yes True.intro,one_mul]
  exact pearl_order L t fun x y hx hy =>
    opal_upper (by omega) (by omega) K n (pearl_known m)

end CollatzConjecture.Ceiling.PositiveParentTest

namespace CollatzConjecture.Ceiling.PositiveParentTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit
open CertifiedTargetMargin (at_eight)
open InwardBalance (other_door door_unique main_door)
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

lemma opal_abs (x y : ℝ) : |max x 0-max y 0| ≤ |x-y| := by
  rw [opal_split,opal_split y,abs_le]
  have b := abs_le.mp (abs_abs_sub_abs_le x y)
  constructor <;> linarith only [b.1,b.2,(abs_le.mp (le_refl |x-y|)).1,
    (abs_le.mp (le_refl |x-y|)).2]

theorem opal_magnet (p : DensityList f) (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ L ≥ 2^(401*t), ∀ K : ℕ,
      |opalList K (foamVisits L t)-opalList K f| ≤ B/(t:ℝ)^a := by
  obtain ⟨B,h,v⟩ := foam_lists p a u
  obtain ⟨C,j,w⟩ := foam_visits p a u
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [v,w] with t q z L l K
  have g : |(∑ y ∈ range (K+1), max (targetBalance (foamVisits L t) y) 0) -
      ∑ y ∈ range (K+1), max (targetBalance f y) 0| ≤ B/(t:ℝ)^a := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    exact (sum_le_sum (fun y _ => opal_abs ..)).trans (q L l _)
  have r := z L l 8
  unfold opalList
  rw [add_div,abs_le]
  constructor <;> linarith only [(abs_le.mp g).1,(abs_le.mp g).2,(abs_le.mp r).1,(abs_le.mp r).2]

end CollatzConjecture.Ceiling.PositiveParentTest

namespace CollatzConjecture.Ceiling.PositiveParentTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit
open CertifiedTargetMargin (at_eight)
open InwardBalance (other_door door_unique main_door)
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

theorem opal_budget (p : DensityList f) (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ L ≥ 2^(401*t), ∀ K n m : ℕ,
      opalList K f ≤ (1-foamRead L t (PearlHit m))^2-coralCredit L t n K+B/(t:ℝ)^a := by
  obtain ⟨B,h,v⟩ := opal_magnet p a u
  refine ⟨B,h,?_⟩
  filter_upwards [v,eventually_ge_atTop 1] with t w q L l K n m
  have g : 2 ≤ L := le_trans (Nat.le_self_pow (by omega : 401*t ≠ 0) 2) l
  linarith only [opal_finite g K t n m,(abs_le.mp (w L l K)).1]

/-- Saving only ONE copy of the unresolved square at a sequence of
    growing cutoffs suffices. Even an additive error tending to zero
    is allowed. -/
theorem opal_criterion (h : ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ t ≥ A, ∃ L ≥ 2^(401*t),
    ∃ K ≥ A, ∃ n m : ℕ, (1-foamRead L t (PearlHit m))^2 ≤ coralCredit L t n K+ε) :
    ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
  obtain ⟨b,p⟩ := density_list
  rw [← opal_test p]
  intro J
  by_contra! hJ
  obtain ⟨B,_,w⟩ := opal_budget p 1 (by decide)
  have e : Tendsto (fun t : ℕ => B/(t:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N,r⟩ := eventually_atTop.1 (w.and (e.eventually (gt_mem_nhds (half_pos hJ))))
  obtain ⟨t,a,L,l,K,k,n,m,g⟩ := h _ (half_pos hJ) (max J N)
  obtain ⟨i,u⟩ := r t (by omega)
  have v := i L l K n m
  rw [pow_one] at v
  have b₀ : opalList J b ≤ opalList K b := opal_mono b (by omega : J ≤ K)
  change B/(t:ℝ) < opalList J b / 2 at u
  linarith only [v,g,b₀,u]

/-- One observed odd-landing histogram with the improved price. -/
theorem opal_iff :
    (∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ↔
    ∀ A : ℕ, ∃ t ≥ A, ∃ L ≥ 2^(401*t), ∃ K ≥ A, K < 4*L ∧ ∃ R : ℕ, K ≤ 3*R+3 ∧ ∃ n : ℕ,
      (1-foamRead L t (PearlHit n))^2 ≤ ∑ a ∈ range (R+1), coralBins L t n R a ^ 2 := by
  constructor
  · intro h A
    let L : ℕ := max 2 (max (2^(401*A)) (A+1))
    have l : 2 ≤ L := by unfold L;omega
    obtain ⟨n,v⟩ := (pearl_settled l A h).exists
    refine ⟨A,le_rfl,L,by unfold L;omega,A,le_rfl,by unfold L;omega,A,by omega,n,?_⟩
    rw [v,sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg fun _ _ => sq_nonneg _
  intro h
  refine opal_criterion fun ε e A => ?_
  obtain ⟨t,p,L,l,K,k,u,R,r,n,b⟩ := h A
  exact ⟨t,p,L,l,K,k,n,n,(b.trans (coral_histogram r u t n _)).trans
    (le_add_of_nonneg_right e.le)⟩

end CollatzConjecture.Ceiling.PositiveParentTest

namespace CollatzConjecture.Ceiling.PositiveParentTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit
open CertifiedTargetMargin (at_eight)
open InwardBalance (other_door door_unique main_door)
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

lemma opal_home (k : 4 ≤ K) (h : 8 ∈ Common x y) :
    opalScore K (Common x y) = pearlScore K (Common x y) := by
  have v : 1 ≤ loss K (Common x y) := by
    have r := delta_four x y
    rw [flag_yes h] at r
    rw [loss,← sum_neg_distrib]
    refine le_trans (by rw [r,neg_neg] : 1 ≤ -delta (Common x y) 4)
      (single_le_sum (f:=fun i => -delta (Common x y) i)
      (fun _ q => neg_nonneg.mpr (mem_filter.mp q).2.le)
      (mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [r];norm_num⟩))
  rw [opalScore,pearlScore,flag_yes h,headSum_eq]
  linarith only [v,(loss_bounds K x y).2]

lemma opal_low_pair (k : 4 ≤ K) (n x y : ℕ) :
    flag (PearlHit n x)*flag (PearlHit n y)-flag True*flag True ≤
      flag True*flag True*opalScore K (Common x y) -
      flag (PearlHit n x)*flag (PearlHit n y)*pearlScore K (Common x y) := by
  have v : -1 ≤ opalScore K (Common x y) := by
    unfold opalScore
    linarith only [(gain_bounds K x y).1,(flag_bounds (8 ∈ Common x y)).2]
  rw [flag_yes True.intro]
  by_cases a : PearlHit n x
  · by_cases b : PearlHit n y
    · have h : 8 ∈ Common x y := by
        obtain ⟨i,_,u⟩ := a
        obtain ⟨j,_,w⟩ := b
        exact ⟨⟨i,u⟩,j,w⟩
      rw [flag_yes a,flag_yes b,opal_home k h]
      linarith
    rw [flag_no b]
    linarith only [v]
  rw [flag_no a]
  linarith only [v]

theorem opal_bracket (k : 4 ≤ K) (l : 2 ≤ L) (t n : ℕ) :
    pearlLo L t n K ≤ opalList K (foamVisits L t) ∧
    opalList K (foamVisits L t) ≤ targetExcess K (pearlPrefix L t n) +
      (1-foamRead L t (PearlHit n))^2 := by
  have h : foamRead L t (PearlHit n) ^ 2 - foamRead L t (fun _ => True) ^ 2 ≤
      opalList K (foamVisits L t) - targetExcess K (pearlPrefix L t n) := by
    rw [pearl_prefix,← pearl_full,← opal_pair,← pearl_score k,foamRead,foamRead,sq,sq,
      ← pearl_product,← pearl_product,← pearl_sub,pearlTest,pearlTest,← pearl_sub]
    exact pearl_order L t fun x y _ _ => opal_low_pair k n x y
  have e : foamRead L t (fun _ => True) = 1 := by
    simpa only [foamRead,flag_yes True.intro] using spray_one (by omega : 0 < L) t
  rw [e] at h
  constructor
  · unfold pearlLo
    linarith only [h]
  linarith only [opal_finite l K t n n,coral_credit k L t n]

end CollatzConjecture.Ceiling.PositiveParentTest
