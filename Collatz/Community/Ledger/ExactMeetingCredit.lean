import Collatz.Community.Ledger.PositiveParentTest
import Collatz.Community.Ledger.FirstArrivalCredit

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
# Exact high meeting probability, correcting double counts with one-arm data

Let Q(z) be first-arrival mass squared less the incoming edge squares
as in FirstArrivalCredit. On a single input, let m(z,u) be the mass
on which both z and u have appeared by ordinary date n, z strictly
first among the two, and the edge into z has no predecessor on the
n-step path from u. Date-zero visits have no incoming edge.

* amber_exact. On the active list S of observed vertices above K,
  ObservedMeetingCredit's probability is exactly
      sum_{z in S} Q(z) - sum_{z,u in S} m(z,u) m(u,z).
  There is no factor 1/2. This is the ordered correction.
* amber_period and amber_clean. A nonzero correction row requires a
  positive return to z within 2n steps. At any date no global test of
  cyclicity is needed. The corrected sum is at least half the raw sum.
* amber_magnet and amber_iff give the unit-cost criterion from
  PositiveParentTest with one-arm data. The sign is open.

Thanks to Ryan Sandford for the check of CertifiedPrefixBalance
and to the first-arrival, density and shared-orbit contributors.
-/

namespace CollatzConjecture.Ceiling.ExactMeetingCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit PositiveParentTest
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

/-- A one-arm observation only. The first arrival at z precedes
    the first at u. The edge into z is absent or not on the
    n-step prefix from u. -/
def AmberArm (n z u x : ℕ) :=
  ConchHit n z x ∧ ConchHit n u x ∧ visitDate x z < visitDate x u ∧
  ∀ w, ConchEdge x z w → ¬ConchHit n w u

def AmberPort (n x y z : ℕ) :=
  ConchPort x y z ∧ visitDate x z ≤ n ∧ visitDate y z ≤ n

lemma amber_forward (p : AmberPort n x y z) (q : AmberPort n y x u) (d : z ≠ u) :
    AmberArm n z u x := by
  have v : u ∈ Common x y := ⟨q.1.1.2,q.1.1.1⟩
  have g : visitDate x z < visitDate x u := by
    refine lt_of_le_of_ne (conch_le p.1 v) (fun h => d ?_)
    exact (visitDate_eq p.1.1.1).symm.trans
      ((congrArg (fun i => collatzStep^[i] x) h).trans (visitDate_eq v.1))
  refine ⟨⟨p.1.1.1,p.2.1⟩,⟨v.1,q.2.2⟩,g,?_⟩
  rintro w ⟨i,f,rfl⟩ a
  exact p.1.2 i (by omega) (follows q.1.1.1 a.1)

lemma amber_after (p : AmberArm n z u x) (q : ConchEdge x u v) :
    ConchHit n v z := by
  obtain ⟨⟨h,_⟩,⟨_,b⟩,e,_⟩ := p
  obtain ⟨j,s,rfl⟩ := q
  exact (conch_bounded ..).mpr ⟨j-visitDate x z,mem_range.mpr (by omega),by
    refine (congrArg (fun w => collatzStep^[j-visitDate x z] w) (visitDate_eq h).symm).trans ?_
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]⟩

lemma amber_seen (p : AmberArm n z u x) (q : AmberArm n u z y) :
    AmberPort n x y z := by
  have m : z ∈ Common x y := ⟨p.1.1,q.2.1.1⟩
  refine ⟨?_,p.1.2,q.2.1.2⟩
  have d : ConchGate x y z := by
    by_contra v
    obtain ⟨w,r,s⟩ := conch_missing m v
    exact p.2.2.2 w r (amber_after q s)
  rcases d with d|d
  · exact d
  exact (q.2.2.1.not_ge (conch_le d ⟨q.1.1,p.2.1.1⟩)).elim

lemma amber_two :
    (AmberArm n z u x ∧ AmberArm n u z y) ↔
      (AmberPort n x y z ∧ AmberPort n y x u ∧ z ≠ u) := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨amber_seen a b,amber_seen b a,fun h => a.2.2.1.ne (congrArg (visitDate x) h)⟩
  rintro ⟨a,b,d⟩
  exact ⟨amber_forward a b d,amber_forward b a d.symm⟩

end CollatzConjecture.Ceiling.ExactMeetingCredit

namespace CollatzConjecture.Ceiling.ExactMeetingCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit PositiveParentTest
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

lemma amber_union {B : Finset ℕ} (a : A.card ≤ 1) (b : B.card ≤ 1) :
    flag (A ∪ B).Nonempty = (A.card:ℝ) + B.card - (A.card:ℝ)*B.card := by
  rcases A.eq_empty_or_nonempty with u|u <;> rcases B.eq_empty_or_nonempty with v|v
  · simp [u,v,flag]
  · have d : B.card = 1 := le_antisymm b (card_pos.mpr v)
    simp [u,d,flag_yes v]
  · have c : A.card = 1 := le_antisymm a (card_pos.mpr u)
    simp [v,c,flag_yes u]
  have c : A.card = 1 := le_antisymm a (card_pos.mpr u)
  have d : B.card = 1 := le_antisymm b (card_pos.mpr v)
  have f : (A ∪ B).Nonempty := u.mono subset_union_left
  rw [flag_yes f,c,d]
  norm_num

lemma amber_inter (A B : Finset ℕ) :
    (∑ z ∈ A, ∑ u ∈ B, flag (z ≠ u)) =
      (A.card:ℝ)*B.card - (A ∩ B).card := by
  have v (z u : ℕ) : flag (z ≠ u) = 1 - flag (z = u) := by
    by_cases h : z = u <;> simp [flag,h]
  have e : (∑ z ∈ A, ∑ u ∈ B, flag (z = u)) = ((A ∩ B).card:ℝ) := by
    have d (z : ℕ) : (∑ u ∈ B, flag (z = u)) = flag (z ∈ B) := by
      by_cases h : z ∈ B
      · rw [sum_eq_single_of_mem z h (fun u _ e => flag_no (Ne.symm e)),
          flag_yes (rfl : z = z),flag_yes h]
      rw [flag_no h]
      exact sum_eq_zero fun u f => flag_no (fun p => h (p.symm ▸ f))
    simp_rw [d]
    have s : A.filter (fun z => z ∈ B) = A ∩ B := by ext; simp
    calc
      _ = ∑ z ∈ A, if z ∈ B then (1:ℝ) else 0 := by
        refine sum_congr rfl fun z _ => ?_
        by_cases f : z ∈ B <;> simp [flag,f]
      _ = _ := by rw [sum_boole (fun z => z ∈ B) A,s]
  simp_rw [v,sum_sub_distrib]
  rw [e]
  simp

lemma amber_difference {B : Finset ℕ} (a : A.card ≤ 1) (b : B.card ≤ 1) :
    ((A ∪ B).card:ℝ) - (∑ z ∈ A, ∑ u ∈ B, flag (z ≠ u)) =
      flag (A ∪ B).Nonempty := by
  rw [amber_union a b,amber_inter]
  have t := congrArg (fun n : ℕ => (n:ℝ)) (card_union_add_card_inter A B)
  push_cast at t
  linarith only [t]

end CollatzConjecture.Ceiling.ExactMeetingCredit

namespace CollatzConjecture.Ceiling.ExactMeetingCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit PositiveParentTest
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

lemma amber_seen_iff :
    ConchSeen n x y z ↔ AmberPort n x y z ∨ AmberPort n y x z := by
  unfold ConchSeen ConchGate AmberPort
  tauto

lemma amber_product (x y n z u : ℕ) :
    flag (AmberArm n z u x) * flag (AmberArm n u z y) =
      if AmberPort n x y z then (if AmberPort n y x u then flag (z ≠ u) else 0) else 0 := by
  have v (P Q : Prop) : flag P*flag Q = flag (P ∧ Q) := by
    by_cases h : P <;> simp [h,flag]
  rw [v,amber_two]
  by_cases a : AmberPort n x y z
  · by_cases b : AmberPort n y x u <;> simp [a,b,flag]
  simp [a,flag]

lemma amber_gate (n x y : ℕ) (S : Finset ℕ) :
    ((S.filter (ConchSeen n x y)).card:ℝ) -
      (∑ z ∈ S, ∑ u ∈ S, flag (AmberArm n z u x)*flag (AmberArm n u z y)) =
      flag (S.filter (ConchSeen n x y)).Nonempty := by
  let G (x y : ℕ) := S.filter (AmberPort n x y)
  have f (x y : ℕ) : (G x y).card ≤ 1 :=
    card_le_one.mpr fun _ a _ b =>
      conch_unique (mem_filter.mp a).2.1 (mem_filter.mp b).2.1
  have h : S.filter (ConchSeen n x y) = (G x y) ∪ (G y x) := by
    ext z
    simp only [mem_filter,G,mem_union,amber_seen_iff]
    tauto
  have e : (∑ z ∈ S, ∑ u ∈ S, flag (AmberArm n z u x)*flag (AmberArm n u z y)) =
      ∑ z ∈ G x y, ∑ u ∈ G y x, flag (z ≠ u) := by
    unfold G
    rw [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases a : AmberPort n x y z
    · simp only [a,amber_product,ite_true,sum_filter]
    simp only [a,amber_product,ite_false,sum_const_zero]
  rw [h,e]
  exact amber_difference (f x y) (f y x)

end CollatzConjecture.Ceiling.ExactMeetingCredit

namespace CollatzConjecture.Ceiling.ExactMeetingCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit PositiveParentTest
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

noncomputable def amberMass (L t n z u : ℕ) :=
  foamRead L t (AmberArm n z u)

noncomputable def amberCredit (L t n : ℕ) (S : Finset ℕ) :=
  (∑ z ∈ S, conchMass L t n z) -
    ∑ z ∈ S, ∑ u ∈ S, amberMass L t n z u * amberMass L t n u z

theorem amber_identity (L t n : ℕ) (S : Finset ℕ) :
    amberCredit L t n S = pearlPair L t (fun x y =>
      flag (S.filter (ConchSeen n x y)).Nonempty) := by
  simp_rw [← amber_gate,pearl_sub]
  rw [← conch_sum,amberCredit,pearl_sum L t S
    (fun z x y => ∑ u ∈ S, flag (AmberArm n z u x)*flag (AmberArm n u z y))]
  have e (z : ℕ) :
      pearlPair L t (fun x y => ∑ u ∈ S,
        flag (AmberArm n z u x)*flag (AmberArm n u z y)) =
      ∑ u ∈ S, amberMass L t n z u * amberMass L t n u z := by
    rw [pearl_sum L t S (fun u x y => flag (AmberArm n z u x)*flag (AmberArm n u z y))]
    exact sum_congr rfl fun u _ => pearl_product L t _ _
  rw [sum_congr rfl (fun z _ => e z)]

lemma amber_lower (L t n K : ℕ) (S : Finset ℕ) (p : ∀ z ∈ S, K < z) :
    amberCredit L t n S ≤ coralCredit L t n K := by
  rw [amber_identity,coralCredit]
  refine pearl_order L t fun x y _ _ => ?_
  by_cases g : (S.filter (ConchSeen n x y)).Nonempty
  · obtain ⟨z,e⟩ := g
    obtain ⟨u,v⟩ := mem_filter.mp e
    rw [flag_yes (conch_meeting v (p z u))]
    exact (flag_bounds _).2
  rw [flag_no g]
  exact (flag_bounds _).1

theorem amber_exact (L t n K : ℕ) :
    amberCredit L t n (conchList L t n K) = coralCredit L t n K := by
  refine le_antisymm (amber_lower L t n K _ (fun _ q => (mem_filter.mp q).2)) ?_
  rw [amber_identity,coralCredit]
  refine conch_order L t fun x y h _ => ?_
  by_cases p : CoralMeet K n x y
  · obtain ⟨z,r,a⟩ := conch_first p
    have d : z ∈ conchList L t n K :=
      mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,h,mem_image.mpr
        ⟨visitDate x z,mem_range.mpr (Nat.lt_succ_of_le a.2.1),
          visitDate_eq (conch_common a.1).1⟩⟩,r⟩
    rw [flag_yes p,flag_yes (show ((conchList L t n K).filter (ConchSeen n x y)).Nonempty
        from ⟨z,mem_filter.mpr ⟨d,a⟩⟩)]
  rw [flag_no p]
  exact (flag_bounds _).1

end CollatzConjecture.Ceiling.ExactMeetingCredit

namespace CollatzConjecture.Ceiling.ExactMeetingCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit PositiveParentTest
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

def AmberLoop (n z : ℕ) :=
  ∃ i ∈ Icc 1 (2*n), collatzStep^[i] z = z

lemma amber_lag (p : AmberArm n z u x) :
    ∃ i ∈ Icc 1 n, collatzStep^[i] z = u := by
  obtain ⟨⟨a,_⟩,⟨b,v⟩,e,_⟩ := p
  refine ⟨visitDate x u - visitDate x z,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  refine (congrArg (collatzStep^[visitDate x u - visitDate x z])
    (visitDate_eq a).symm).trans ?_
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel e.le,visitDate_eq b]

lemma amber_period (p : AmberArm n z u x) (q : AmberArm n u z y) :
    AmberLoop n z := by
  obtain ⟨i,a,r⟩ := amber_lag p
  obtain ⟨j,b,g⟩ := amber_lag q
  obtain ⟨l,m⟩ := mem_Icc.mp a
  obtain ⟨w,h⟩ := mem_Icc.mp b
  exact ⟨j+i,mem_Icc.mpr ⟨by omega,by omega⟩,by rw [Function.iterate_add_apply,r,g]⟩

lemma amber_zero (p : ¬AmberLoop n z) (L t u : ℕ) :
    amberMass L t n z u * amberMass L t n u z = 0 := by
  unfold amberMass foamRead
  rw [← pearl_product,← pearl_zero L t]
  have e : (fun x y => flag (AmberArm n z u x) * flag (AmberArm n u z y)) =
      (fun _ _ => (0:ℝ)) := by
    funext x y
    by_cases h : AmberArm n z u x
    · have a : ¬AmberArm n u z y := fun v => p (amber_period h v)
      rw [flag_no a,mul_zero]
    rw [flag_no h,zero_mul]
  rw [e]

/-- At every site without a short return the entire correction
    row vanishes. No global exclusion of extra cycles is needed. -/
theorem amber_clean (S : Finset ℕ) (g : ∀ z ∈ S, ¬AmberLoop n z) (L t : ℕ) :
    amberCredit L t n S = ∑ z ∈ S, conchMass L t n z := by
  unfold amberCredit
  rw [sum_eq_zero (s:=S) (f:=fun z => ∑ u ∈ S,
    amberMass L t n z u*amberMass L t n u z)
    (fun z h => sum_eq_zero fun u _ => amber_zero (g z h) L t u),sub_zero]

end CollatzConjecture.Ceiling.ExactMeetingCredit

namespace CollatzConjecture.Ceiling.ExactMeetingCredit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit PositiveParentTest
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

lemma amber_bounds (L t n : ℕ) (S : Finset ℕ) :
    (∑ z ∈ S, conchMass L t n z)/2 ≤ amberCredit L t n S ∧
      amberCredit L t n S ≤ ∑ z ∈ S, conchMass L t n z := by
  rw [amber_identity,conch_sum,div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm _ (2:ℝ),
    ← pearl_scale]
  constructor
  · refine pearl_order L t fun x y _ _ => ?_
    by_cases h : (S.filter (ConchSeen n x y)).Nonempty
    · rw [flag_yes h,mul_one]
      exact_mod_cast conch_two x y n S
    rw [flag_no h,mul_zero,not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
  refine pearl_order L t fun x y _ _ => ?_
  by_cases h : (S.filter (ConchSeen n x y)).Nonempty
  · rw [flag_yes h]
    exact_mod_cast (show 1 ≤ (S.filter (ConchSeen n x y)).card from card_pos.mpr h)
  rw [flag_no h]
  exact Nat.cast_nonneg _

theorem amber_magnet (p : DensityList f) (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ L ≥ 2^(401*t), ∀ K n m : ℕ,
    ∀ S : Finset ℕ, (∀ z ∈ S, K < z) →
      opalList K f ≤ (1-foamRead L t (PearlHit m))^2 -
        amberCredit L t n S + B/(t:ℝ)^a := by
  obtain ⟨B,h,v⟩ := opal_budget p a u
  refine ⟨B,h,?_⟩
  filter_upwards [v] with t w L l K n m S s
  exact (w L l K n m).trans
    (add_le_add (sub_le_sub_left (amber_lower L t n K S s) _) le_rfl)

/-- A finite family of one-arm histograms with no tail tests.
    The existence of cofinal successes is still open. -/
theorem amber_iff :
    (∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ↔
    ∀ A : ℕ, ∃ t ≥ A, ∃ L ≥ 2^(401*t), ∃ K ≥ A, ∃ n : ℕ,
      (1-foamRead L t (PearlHit n))^2 ≤
        amberCredit L t n (conchList L t n K) := by
  constructor
  · intro h A
    let L : ℕ := max 2 (2^(401*A))
    have l : 2 ≤ L := le_max_left ..
    obtain ⟨n,v⟩ := (pearl_settled l A h).exists
    refine ⟨A,le_rfl,L,le_max_right ..,A,le_rfl,n,?_⟩
    rw [v,sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact (div_nonneg (sum_nonneg (fun z _ => conch_nonneg ..)) (by norm_num)).trans
      (amber_bounds ..).1
  intro h
  refine opal_criterion fun ε e A => ?_
  obtain ⟨t,p,L,l,K,k,n,b⟩ := h A
  rw [amber_exact] at b
  exact ⟨t,p,L,l,K,k,n,n,b.trans (le_add_of_nonneg_right e.le)⟩

end CollatzConjecture.Ceiling.ExactMeetingCredit
