import Collatz.Community.Ledger.ObservedMeetingCredit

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
# First arrivals count high meetings, including both possible entries on a cycle

Use the positive probability law of PositiveFluxSampler at length L,
depth t. Write v_z for mass visiting z through ordinary date n and
e_{w,z} for mass whose first visit to z by n is via w. A visit at
date zero uses no incoming edge. Put
    Q_n(z) = v_z^2 - sum_{F(w)=z} e_{w,z}^2.
Write u for mass with no visit to 8 by n, p_z for the full visit
probabilities and b_z for the community natural densities.

* conch_identity. Q_n(z) is exactly the probability that both arms
  visit z by n and it is the first common vertex in the order of at
  least one arm. It increases with n. Its sum is at most two.
* conch_finite. T_K(p) <= 2u^2 - sum_{z in S} Q_n(z) for every finite
  S above K, K>=4 and L>=2. Using the full observed high list improves
  the earlier ObservedMeetingCredit bound, see conch_bound.
* conch_magnet. For T_K(b) the same upper bound holds to O_a(t^(-a)),
  for a positive integer a, t sufficiently large, L>=2^(401t).
  Uniform over all cutoffs, dates and lists.
* conch_two_dates. A simpler lower credit is the positive part of
  v_z(n)^2 minus sum_{F(w)=z} v_w(n-1)^2 for n>=1. This is exact at
  each transient target, see conch_step_eq.

A pair can have two distinct first common vertices only if the
intersection is a cycle with no shared stem. In that case the full
charge vanishes. The proof uses CommonOrbitPower and the project's
elementary cyclic injectivity. No cofinal sign is claimed.
-/

namespace CollatzConjecture.Ceiling.FirstArrivalCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit
open CertifiedTargetMargin (at_eight)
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

/-- First common vertex in the order of the first arm. -/
def ConchPort (x y z : ℕ) :=
  z ∈ Common x y ∧ ∀ i < visitDate x z, ¬reachesTarget (collatzStep^[i] x) y

/-- Count a vertex once if it is first on at least one of the arms. -/
def ConchGate (x y z : ℕ) := ConchPort x y z ∨ ConchPort y x z

lemma conch_common (p : ConchGate x y z) : z ∈ Common x y := by
  rcases p with q|q
  · exact q.1
  exact ⟨q.1.2,q.1.1⟩

lemma conch_min (h : collatzStep^[i] x = z) : visitDate x z ≤ i := by
  have v : ∃ t, collatzStep^[t] x = z := ⟨i,h⟩
  rw [visitDate,dite_eq_left v]
  exact Nat.find_min' v h

lemma conch_le (p : ConchPort x y z) (q : u ∈ Common x y) :
    visitDate x z ≤ visitDate x u := by
  by_contra! h
  exact p.2 _ h (by rw [visitDate_eq q.1]; exact q.2)

lemma conch_unique (p : ConchPort x y z) (q : ConchPort x y u) : z = u := by
  have h := le_antisymm (conch_le p q.1) (conch_le q p.1)
  exact (visitDate_eq p.1.1).symm.trans
    ((congrArg (fun i => collatzStep^[i] x) h).trans (visitDate_eq q.1.1))

lemma conch_follows (p : ConchPort x y z) (q : u ∈ Common x y) :
    collatzStep^[visitDate x u - visitDate x z] z = u := by
  refine (congrArg (collatzStep^[visitDate x u - visitDate x z]) (visitDate_eq p.1.1).symm).trans ?_
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel (conch_le p q)]
  exact visitDate_eq q.1

end CollatzConjecture.Ceiling.FirstArrivalCredit

namespace CollatzConjecture.Ceiling.FirstArrivalCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit
open CertifiedTargetMargin (at_eight)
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

lemma conch_reverse (x y : ℕ) : Common y x = Common x y := by
  ext a
  exact and_comm

lemma conch_double (p : ConchPort x y z) (q : ConchPort y x u) (d : z ≠ u) :
    NoFork (Common x y) := by
  have v : u ∈ Common x y := ⟨q.1.2,q.1.1⟩
  have w : z ∈ Common y x := ⟨p.1.2,p.1.1⟩
  have g : visitDate x z < visitDate x u := by
    refine lt_of_le_of_ne (conch_le p v) (fun h => d ?_)
    exact (visitDate_eq p.1.1).symm.trans
      ((congrArg (fun i => collatzStep^[i] x) h).trans (visitDate_eq v.1))
  have a : Cyclic z := by
    refine ⟨visitDate y z - visitDate y u + (visitDate x u - visitDate x z),by omega,?_⟩
    rw [Function.iterate_add_apply,conch_follows p v,conch_follows q w]
  exact fun _ h _ j => (a.forward ⟨_,conch_follows p h⟩).injective (a.forward ⟨_,conch_follows p j⟩)

lemma conch_one (h : ¬NoFork (Common x y)) (p : ConchGate x y z) (q : ConchGate x y u) :
    z = u := by
  rcases p with p|p <;> rcases q with q|q
  · exact conch_unique p q
  · exact Classical.byContradiction fun d => h (conch_double p q d)
  · exact Classical.byContradiction fun d => h (conch_double q p (Ne.symm d))
  exact conch_unique p q

def ConchSeen (n x y z : ℕ) :=
  ConchGate x y z ∧ visitDate x z ≤ n ∧ visitDate y z ≤ n

lemma conch_sharp (h : ¬NoFork (Common x y)) (n : ℕ) (S : Finset ℕ) :
    (S.filter (ConchSeen n x y)).card ≤ 1 :=
  card_le_one.mpr fun _ p _ q => conch_one h (mem_filter.mp p).2.1 (mem_filter.mp q).2.1

lemma conch_two (x y n : ℕ) (S : Finset ℕ) :
    (S.filter (ConchSeen n x y)).card ≤ 2 := by
  have u (a b : ℕ) : (S.filter (ConchPort a b)).card ≤ 1 :=
    card_le_one.mpr fun _ p _ q => conch_unique (mem_filter.mp p).2 (mem_filter.mp q).2
  have s : S.filter (ConchSeen n x y) ⊆ S.filter (ConchPort x y) ∪ S.filter (ConchPort y x) := by
    intro z p
    obtain ⟨a,b,_⟩ := mem_filter.mp p
    exact mem_union.mpr (b.imp (fun q => mem_filter.mpr ⟨a,q⟩) (fun q => mem_filter.mpr ⟨a,q⟩))
  exact (card_le_card s).trans ((card_union_le ..).trans (Nat.add_le_add (u x y) (u y x)))

end CollatzConjecture.Ceiling.FirstArrivalCredit

namespace CollatzConjecture.Ceiling.FirstArrivalCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit
open CertifiedTargetMargin (at_eight)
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

lemma conch_meeting (p : ConchSeen n x y z) (h : K < z) : CoralMeet K n x y := by
  obtain ⟨g,i,j⟩ := p
  have v := conch_common g
  have a := visitDate_eq v.1
  have b := visitDate_eq v.2
  refine ⟨_,mem_range.mpr (Nat.lt_succ_of_le i),_,mem_range.mpr (Nat.lt_succ_of_le j),
    a.trans b.symm,h.trans_eq a.symm,?_⟩
  intro r q s w e
  rcases g with g|g
  · exact (g.2 r (mem_range.mp q) ⟨s,e.symm⟩).elim
  exact (g.2 s (mem_range.mp w) ⟨r,e⟩).elim

lemma conch_cost (u : 4 < x) (v : 4 < y) (n K : ℕ) (S : Finset ℕ)
    (s : ∀ z ∈ S, K < z) :
    pearlScore K (Common x y) ≤ 2*((1-flag (PearlHit n x))*(1-flag (PearlHit n y))) -
      ((S.filter (ConchSeen n x y)).card:ℝ) := by
  have r := coral_upper u v K n
  by_cases b : (S.filter (ConchSeen n x y)).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp b,card_empty,Nat.cast_zero]
    exact r.trans (sub_le_sub_left (flag_bounds _).1 _)
  obtain ⟨z,p⟩ := b
  obtain ⟨d,a⟩ := mem_filter.mp p
  have e := conch_meeting a (s _ d)
  rw [flag_yes e] at r
  by_cases f : NoFork (Common x y)
  case neg =>
    exact r.trans (sub_le_sub_left (by exact_mod_cast conch_sharp f n S) _)
  have w : ¬One x := by
    intro b
    have q := (same_one (common_nonempty.mp (coral_common e))).mp b
    exact eight_forces_fork (show 8 ∈ Common x y from ⟨at_eight u b,at_eight v q⟩) f
  have q : ¬One y := mt (same_one (common_nonempty.mp (coral_common e))).mpr w
  have c : headSum K (Common x y) = 0 := by
    refine sum_eq_zero fun z r => ?_
    have h := coral_excludes e (Nat.le_of_lt_succ (mem_range.mp r))
    rw [le_antisymm h (delta_injective f z),abs_zero]
  have t : ((S.filter (ConchSeen n x y)).card:ℝ) ≤ 2 := by exact_mod_cast conch_two x y n S
  rw [flag_no (mt (pearl_known n x) w),flag_no (mt (pearl_known n y) q),pearlScore,c]
  linarith only [t,(flag_bounds (8 ∈ Common x y)).1]

end CollatzConjecture.Ceiling.FirstArrivalCredit

namespace CollatzConjecture.Ceiling.FirstArrivalCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit
open CertifiedTargetMargin (at_eight)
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

/-- The immediate predecessor at the first arrival. No parent is
    assigned to a start located at the target. -/
def ConchEdge (x z u : ℕ) :=
  ∃ i : ℕ, visitDate x z = i+1 ∧ collatzStep^[i] x = u

lemma conch_edge_unique (a : ConchEdge x z u) (b : ConchEdge x z v) : u=v := by
  obtain ⟨i,p,rfl⟩ := a
  obtain ⟨j,q,rfl⟩ := b
  rw [show i=j by omega]

lemma conch_step (p : reachesTarget z x) (a : ConchEdge x z u) : collatzStep u = z := by
  obtain ⟨i,e,rfl⟩ := a
  rw [← Function.iterate_succ_apply' collatzStep,Nat.succ_eq_add_one,← e]
  exact visitDate_eq p

lemma conch_prior (p : z ∈ Common x y) (a : ¬ConchPort x y z) :
    ∃ u ∈ Common x y, ConchEdge x z u := by
  have h : ¬∀ i < visitDate x z, ¬reachesTarget (collatzStep^[i] x) y :=
    fun e => a ⟨p,e⟩
  push Not at h
  obtain ⟨i,t,e⟩ := h
  let j := visitDate x z - 1
  have d : i ≤ j := by unfold j;omega
  have f : reachesTarget (collatzStep^[j] x) y :=
    follows e ⟨j-i,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel d]⟩
  exact ⟨_,⟨⟨j,rfl⟩,f⟩,j,by unfold j;omega,rfl⟩

lemma conch_later (p : reachesTarget z x) (q : reachesTarget u x) (v : collatzStep u = z)
    (n : ¬ConchEdge x z u) : Cyclic u := by
  have d : visitDate x z ≤ visitDate x u + 1 := conch_min (by
    rw [Function.iterate_succ_apply',visitDate_eq q,v])
  have e : visitDate x z ≠ visitDate x u + 1 := fun h => n ⟨_,h,visitDate_eq q⟩
  have b : visitDate x z ≤ visitDate x u := by omega
  refine ⟨visitDate x u - visitDate x z + 1,Nat.succ_pos _,?_⟩
  rw [Function.iterate_succ_apply,v]
  refine (congrArg (collatzStep^[visitDate x u - visitDate x z]) (visitDate_eq p).symm).trans ?_
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel b]
  exact visitDate_eq q

end CollatzConjecture.Ceiling.FirstArrivalCredit

namespace CollatzConjecture.Ceiling.FirstArrivalCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit
open CertifiedTargetMargin (at_eight)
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

lemma conch_missing (p : z ∈ Common x y) (a : ¬ConchGate x y z) :
    ∃ u, ConchEdge x z u ∧ ConchEdge y z u := by
  obtain ⟨u,h,i⟩ := conch_prior p (mt Or.inl a)
  obtain ⟨v,q,j⟩ := conch_prior (show z ∈ Common y x from ⟨p.2,p.1⟩) (mt Or.inr a)
  have f := conch_step p.1 i
  have g := conch_step p.2 j
  by_cases d : u=v
  · exact ⟨u,i,d.symm ▸ j⟩
  have b := conch_later p.2 h.2 f (fun w => d (conch_edge_unique w j))
  have c := conch_later p.1 q.2 g (fun w => d (conch_edge_unique i w))
  exact (d (b.injective c (f.trans g.symm))).elim

lemma conch_denied (p : ConchPort x y z) (a : ConchEdge x z u) (b : ConchEdge y z u) :
    False := by
  obtain ⟨i,h,rfl⟩ := a
  obtain ⟨j,_,e⟩ := b
  exact p.2 i (by omega) ⟨j,e⟩

/-- Bounded observations. To evaluate them one only has to record
    the first visit by date n and its incoming edge, if any. -/
def ConchHit (n z x : ℕ) := reachesTarget z x ∧ visitDate x z ≤ n

def ConchVia (n z u x : ℕ) := ConchHit n z x ∧ ConchEdge x z u

lemma conch_bounded (n z x : ℕ) :
    ConchHit n z x ↔ ∃ i ∈ range (n+1), collatzStep^[i] x=z := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨_,mem_range.mpr (Nat.lt_succ_of_le b),visitDate_eq a⟩
  rintro ⟨i,p,h⟩
  exact ⟨⟨i,h⟩,(conch_min h).trans (Nat.le_of_lt_succ (mem_range.mp p))⟩

lemma conch_match (a : ConchVia n z u x) (b : ConchVia n z u y) :
    ¬ConchSeen n x y z := by
  rintro ⟨h,_⟩
  rcases h with p|p
  · exact conch_denied p a.2 b.2
  exact conch_denied p b.2 a.2

end CollatzConjecture.Ceiling.FirstArrivalCredit

namespace CollatzConjecture.Ceiling.FirstArrivalCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit
open CertifiedTargetMargin (at_eight)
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

lemma conch_count (n x y z : ℕ) :
    flag (ConchSeen n x y z) =
      flag (ConchHit n z x)*flag (ConchHit n z y) -
      ∑ u ∈ parents (2*z) z, flag (ConchVia n z u x)*flag (ConchVia n z u y) := by
  by_cases b : ∃ u, ConchVia n z u x ∧ ConchVia n z u y
  · obtain ⟨u,h,i⟩ := b
    have d := parent_mem (conch_step h.1.1 h.2)
    rw [flag_no (conch_match h i),sum_eq_single_of_mem u d,flag_yes h,flag_yes i,
      flag_yes h.1,flag_yes i.1,sub_self]
    intro j _ q
    rw [flag_no (show ¬ConchVia n z j x from fun a => q (conch_edge_unique a.2 h.2)),zero_mul]
  have z₀ (u : ℕ) (_ : u ∈ parents (2*z) z) :
      flag (ConchVia n z u x)*flag (ConchVia n z u y) = 0 := by
    by_cases q : ConchVia n z u x
    · rw [flag_no (show ¬ConchVia n z u y from fun e => b ⟨_,q,e⟩),mul_zero]
    rw [flag_no q,zero_mul]
  rw [sum_eq_zero z₀,sub_zero]
  have a : ConchSeen n x y z ↔ ConchHit n z x ∧ ConchHit n z y := by
    constructor
    · rintro ⟨r,s,t⟩
      exact ⟨⟨(conch_common r).1,s⟩,(conch_common r).2,t⟩
    rintro ⟨r,s⟩
    refine ⟨?_,r.2,s.2⟩
    by_contra v
    obtain ⟨u,h,g⟩ := conch_missing (show z ∈ Common x y from ⟨r.1,s.1⟩) v
    exact b ⟨u,⟨r,h⟩,s,g⟩
  rw [a]
  by_cases h : ConchHit n z x <;> simp [h,flag]

noncomputable def conchMass (L t n z : ℕ) :=
  foamRead L t (ConchHit n z)^2 -
    ∑ u ∈ parents (2*z) z, foamRead L t (ConchVia n z u)^2

/-- A difference of first-visit squares counts distinct first common
    vertices, including both possible entries on a shared cycle. -/
theorem conch_identity (L t n z : ℕ) :
    conchMass L t n z = pearlPair L t (fun x y => flag (ConchSeen n x y z)) := by
  simp only [conch_count]
  rw [pearl_sub,pearl_product,pearl_sum L t _
    (fun u x y => flag (ConchVia n z u x)*flag (ConchVia n z u y))]
  simp only [conchMass,foamRead,pearl_product,sq]

lemma conch_nonneg (L t n z : ℕ) : 0 ≤ conchMass L t n z := by
  rw [conch_identity,← pearl_zero L t]
  exact pearl_order L t fun _ _ _ _ => (flag_bounds _).1

end CollatzConjecture.Ceiling.FirstArrivalCredit

namespace CollatzConjecture.Ceiling.FirstArrivalCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit
open CertifiedTargetMargin (at_eight)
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

lemma conch_monotone (h : n ≤ m) (L t z : ℕ) :
    conchMass L t n z ≤ conchMass L t m z := by
  rw [conch_identity,conch_identity]
  refine pearl_order L t fun x y _ _ => ?_
  by_cases p : ConchSeen n x y z
  · have q : ConchSeen m x y z := ⟨p.1,p.2.1.trans h,p.2.2.trans h⟩
    rw [flag_yes p,flag_yes q]
  rw [flag_no p]
  exact (flag_bounds _).1

lemma conch_sum (L t n : ℕ) (S : Finset ℕ) :
    (∑ z ∈ S, conchMass L t n z) =
    pearlPair L t (fun x y => ((S.filter (ConchSeen n x y)).card:ℝ)) := by
  have v (x y : ℕ) : ((S.filter (ConchSeen n x y)).card:ℝ) =
      ∑ z ∈ S, flag (ConchSeen n x y z) := by simp [flag,sum_boole]
  simp only [v]
  rw [pearl_sum L t S (fun z x y => flag (ConchSeen n x y z))]
  exact sum_congr rfl fun z _ => conch_identity L t n z

theorem conch_cap (l : 0 < L) (t n : ℕ) (S : Finset ℕ) :
    (∑ z ∈ S, conchMass L t n z) ≤ 2 := by
  have v : pearlPair L t (fun _ _ => 2) = 2 := by simp only [pearlPair,spray_const l]
  rw [conch_sum,← v]
  exact pearl_order L t fun x y _ _ => by exact_mod_cast conch_two x y n S

/-- Subtract the entire observed high entrance count from the
    quadratic uncertainty. Any finite list of high targets is allowed. -/
theorem conch_finite (k : 4 ≤ K) (l : 2 ≤ L) (t n : ℕ)
    (S : Finset ℕ) (s : ∀ z ∈ S, K < z) :
    targetExcess K (foamVisits L t) ≤
      2*(1-foamRead L t (PearlHit n))^2 - ∑ z ∈ S, conchMass L t n z := by
  have g : 1-foamRead L t (PearlHit n) = sprayMean L t (fun x => 1-flag (PearlHit n x)) := by
    rw [spray_minus,spray_one (by omega : 0 < L),foamRead]
  rw [← pearl_full,← pearl_score k,pearlTest,g,sq,← pearl_product,
    ← pearl_scale,conch_sum,← pearl_sub]
  simp only [flag_yes True.intro,one_mul]
  exact pearl_order L t fun x y hx hy =>
    conch_cost (by omega) (by omega) n K S s

theorem conch_magnet (p : DensityList f) (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ L ≥ 2^(401*t), ∀ K ≥ 4, ∀ n : ℕ,
      ∀ S : Finset ℕ, (∀ z ∈ S, K < z) →
      targetExcess K f ≤ 2*(1-foamRead L t (PearlHit n))^2 -
        (∑ z ∈ S, conchMass L t n z) + B/(t:ℝ)^a := by
  obtain ⟨B,h,v⟩ := foam_magnet p a u
  refine ⟨B,h,?_⟩
  filter_upwards [v,eventually_ge_atTop 1] with t w q L l K k n S s
  have g : 2 ≤ L := le_trans (Nat.le_self_pow (by omega : 401*t ≠ 0) 2) l
  linarith only [conch_finite k g t n S s,(abs_le.mp (w L l K)).1]

end CollatzConjecture.Ceiling.FirstArrivalCredit

namespace CollatzConjecture.Ceiling.FirstArrivalCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit
open CertifiedTargetMargin (at_eight)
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

lemma conch_first (p : CoralMeet K n x y) :
    ∃ z, K < z ∧ ConchSeen n x y z := by
  obtain ⟨i,u,j,v,e,h,g⟩ := p
  let Q (a : ℕ) := ∃ b ≤ j, collatzStep^[a] x = collatzStep^[b] y
  have q : ∃ a, Q a := ⟨i,j,le_rfl,e⟩
  let a := Nat.find q
  have d : a ≤ i := Nat.find_min' q ⟨j,le_rfl,e⟩
  obtain ⟨b,w,t⟩ := show Q a from Nat.find_spec q
  let z := collatzStep^[a] x
  have m : z ∈ Common x y := ⟨⟨a,rfl⟩,b,t.symm⟩
  have r : K < z := by
    rcases d.eq_or_lt with c|c
    · simpa only [z,c] using h
    rcases w.eq_or_lt with l|l
    · rw [l] at t
      exact h.trans_eq (e.trans t.symm)
    exact g a (mem_range.mpr c) b (mem_range.mpr l) t
  have ix : visitDate x z ≤ a := conch_min rfl
  have iy : visitDate y z ≤ b := conch_min t.symm
  refine ⟨z,r,?_,ix.trans (d.trans (Nat.le_of_lt_succ (mem_range.mp u))),
    iy.trans (w.trans (Nat.le_of_lt_succ (mem_range.mp v)))⟩
  by_contra f
  obtain ⟨s,⟨l,c,t₁⟩,⟨r,d₁,t₂⟩⟩ := conch_missing m f
  have l₀ : l < a := by omega
  exact Nat.find_min q l₀ ⟨r,by omega,t₁.trans t₂.symm⟩

lemma conch_order (L t : ℕ) {g h : ℕ → ℕ → ℝ}
    (p : ∀ x y, x ∈ Ico (4*L) (sprayStop L t) → y ∈ Ico (4*L) (sprayStop L t) → g x y ≤ h x y) :
    pearlPair L t g ≤ pearlPair L t h := by
  unfold pearlPair
  rw [spray_atoms,spray_atoms L t (fun y => sprayMean L t (fun x => h x y))]
  refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (spray_atom_nn L t y)
  rw [spray_atoms,spray_atoms L t (fun x => h x y)]
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (p x y hx hy) (spray_atom_nn L t x)

/-- All observed high meetings are counted. The upper endpoint can
    be any bound on the observed common values. -/
theorem conch_covers (L t n K : ℕ) (S : Finset ℕ)
    (w : ∀ x y, x ∈ Ico (4*L) (sprayStop L t) → y ∈ Ico (4*L) (sprayStop L t) →
       ∀ z, K < z → ConchSeen n x y z → z ∈ S) :
    coralCredit L t n K ≤ ∑ z ∈ S, conchMass L t n z := by
  rw [conch_sum]
  refine conch_order L t fun x y u v => ?_
  by_cases p : CoralMeet K n x y
  · obtain ⟨z,r,a⟩ := conch_first p
    have d : (S.filter (ConchSeen n x y)).Nonempty :=
      ⟨z,mem_filter.mpr ⟨w x y u v z r a,a⟩⟩
    rw [flag_yes p]
    exact_mod_cast (show 1 ≤ (S.filter (ConchSeen n x y)).card from card_pos.mpr d)
  rw [flag_no p]
  exact Nat.cast_nonneg _

end CollatzConjecture.Ceiling.FirstArrivalCredit

namespace CollatzConjecture.Ceiling.FirstArrivalCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit
open CertifiedTargetMargin (at_eight)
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

/-- Only list vertices that can contribute to the finite high sum. -/
noncomputable def conchList (L t n K : ℕ) :=
  ((Ico (4*L) (sprayStop L t)).biUnion fun x =>
    (range (n+1)).image (fun i => collatzStep^[i] x)).filter (K < ·)

lemma conch_list (L t n K : ℕ) :
    coralCredit L t n K ≤ ∑ z ∈ conchList L t n K, conchMass L t n z := by
  refine conch_covers L t n K _ fun x y h _ z r p => ?_
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,h,mem_image.mpr
    ⟨visitDate x z,mem_range.mpr (Nat.lt_succ_of_le p.2.1),visitDate_eq (conch_common p.1).1⟩⟩,r⟩

lemma conch_bound (k : 4 ≤ K) (l : 2 ≤ L) (n t : ℕ) :
    targetExcess K (foamVisits L t) ≤
      2*(1-foamRead L t (PearlHit n))^2 -
      (∑ z ∈ conchList L t n K, conchMass L t n z) ∧
    2*(1-foamRead L t (PearlHit n))^2 -
      (∑ z ∈ conchList L t n K, conchMass L t n z) ≤ coralBill L t n K :=
  ⟨conch_finite k l t n _ (fun _ q => (mem_filter.mp q).2),sub_le_sub_left (conch_list ..) _⟩

lemma conch_previous (p : ConchVia (n+1) z u x) : ConchHit n u x := by
  obtain ⟨⟨_,h⟩,i,a,b⟩ := p
  exact (conch_bounded n u x).mpr ⟨i,mem_range.mpr (by omega),b⟩

lemma conch_via (p : collatzStep u=z) (b : ¬Cyclic z) (q : ConchHit n u x) :
    ConchVia (n+1) z u x := by
  have v : collatzStep^[visitDate x u + 1] x=z := by
    rw [Function.iterate_succ_apply',visitDate_eq q.1,p]
  have h : reachesTarget z x := ⟨_,v⟩
  refine ⟨⟨h,(conch_min v).trans (Nat.succ_le_succ q.2)⟩,?_⟩
  by_contra e
  exact b ((conch_later h q.1 p e).forward ⟨1,p⟩)

end CollatzConjecture.Ceiling.FirstArrivalCredit

namespace CollatzConjecture.Ceiling.FirstArrivalCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit
open CertifiedTargetMargin (at_eight)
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

/-- Simpler two-date reading. It uses no arrival edges and is
    exact whenever the target is transient. -/
noncomputable def conchStep (L t n z : ℕ) :=
  max 0 (foamRead L t (ConchHit (n+1) z)^2 -
    ∑ u ∈ parents (2*z) z, foamRead L t (ConchHit n u)^2)

lemma conch_event {Q : ℕ → Prop} (d : ∀ i, P i → Q i) (L t : ℕ) :
    foamRead L t P ^ 2 ≤ foamRead L t Q ^ 2 := by
  have v : 0 ≤ foamRead L t P := by
    have z : sprayMean L t (fun _ => 0) = 0 := by rw [sprayMean,spray_zero,zero_div]
    rw [← z]
    exact spray_order (fun _ => (flag_bounds _).1) L t
  refine pow_le_pow_left₀ v (spray_order ?_ L t) 2
  intro i
  by_cases a : P i
  · rw [flag_yes a,flag_yes (d i a)]
  rw [flag_no a]
  exact (flag_bounds _).1

lemma conch_step_le (L t n z : ℕ) :
    conchStep L t n z ≤ conchMass L t (n+1) z := by
  refine max_le (conch_nonneg ..) (sub_le_sub le_rfl ?_)
  exact sum_le_sum fun u _ => conch_event (fun _ h => conch_previous h) L t

lemma conch_step_eq (h : ¬Cyclic z) (L t n : ℕ) :
    conchStep L t n z = conchMass L t (n+1) z := by
  refine le_antisymm (conch_step_le ..) (le_max_of_le_right (sub_le_sub le_rfl ?_))
  refine sum_le_sum fun u p => conch_event ?_ L t
  exact fun _ a => conch_via (mem_filter.mp p).2 h a

theorem conch_two_dates (k : 4 ≤ K) (l : 2 ≤ L) (t n : ℕ)
    (S : Finset ℕ) (s : ∀ z ∈ S, K < z) :
    targetExcess K (foamVisits L t) ≤
      2*(1-foamRead L t (PearlHit (n+1)))^2 - ∑ z ∈ S, conchStep L t n z :=
  (conch_finite k l t (n+1) S s).trans
    (sub_le_sub_left (sum_le_sum (fun z _ => conch_step_le L t n z)) _)

end CollatzConjecture.Ceiling.FirstArrivalCredit
