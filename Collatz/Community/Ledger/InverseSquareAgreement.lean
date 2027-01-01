import Collatz.Community.Ledger.JointOffsetEnergy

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
# Linear cost of the inverse-square tests in common-set agreement

For the paper proof n-4da731b197. The inverse-square mass of
escaping odd starts is at most 934*C^2 times the probability of
an infinite common set. The mass in foreign basins is at most
934*C^2 times the probability of a common fork with 8 absent.

* denim_floor applies the uniform first-odd-landing theorem to a
  finite set of odd units whose paths pass through one target.
* denim_cover prices ANY finite set of transient odd units by the
  probability that two paths share a transient point in one of
  their futures. A shared point may have a different date on each
  path. Apply the rank estimate within each transient class. The
  non-overlap is in denim_exclude and denim_partition.
* denim_options handles periodic inputs and multiples of three by
  comparing x, 4x+1 and 16x+5 on the ordinary graph.
* denim_escape, denim_foreign and denim_agreement compare both
  limits of the joint offset square to the two terms in the
  agreement obstruction. The constant C is from denim_floor.
* denim_single needs only one missing odd start. denim_fees bounds
  the sum of the squares of all permanent noncentral caller fees.

Builds on SharedOrbitTails, CommonOrbitTests, the community
first-landing estimates, JointOffsetEnergy and PositiveParentLower.
This is a lower bound for agreement. Its vanishing remains open.
-/

namespace CollatzConjecture.Ceiling.InverseSquareAgreement
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower UniformLandingFloor ComponentContrast PositiveParentTest PositiveParentLower CallerMinimumCharge BulkComponentLaw PermanentComponentFees FeeAgreementBounds JointOffsetEnergy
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → Prop}

/-- Two paths share at least one vertex before any cycle. -/
def DenimJoint (x y : ℕ) :=
  ∃ z, ¬Cyclic z ∧ reachesTarget z x ∧ reachesTarget z y

/-- An event of the common set, localized to the futures of S. -/
def DenimRegion (S : Finset ℕ) (s : Set ℕ) :=
  ∃ x ∈ S, ∃ z ∈ s, ¬Cyclic z ∧ reachesTarget z x

lemma denim_witness (l : ¬Cyclic x) (h : ∀ y ∈ S, DenimJoint x y) :
    ∃ z, ¬Cyclic z ∧ reachesTarget z x ∧ ∀ y ∈ S, reachesTarget z y := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x,l,⟨0,rfl⟩,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨u,b,c,d⟩ := h a (mem_insert_self ..)
    obtain ⟨v,e,g,w⟩ := ih (fun y p => h y (mem_insert_of_mem p))
    rcases ordered_hits c g with t|t
    · refine ⟨v,e,g,fun y j => ?_⟩
      rcases mem_insert.mp j with rfl|s
      · exact follows d t
      exact w y s
    refine ⟨u,b,c,fun y j => ?_⟩
    rcases mem_insert.mp j with rfl|s
    · exact d
    exact follows (w y s) t

lemma denim_exclude (n : ¬Cyclic z) (u : reachesTarget z x)
    (b : ∀ y ∈ S, ¬DenimJoint x y) (m : z ∈ Common i j) :
    ¬DenimRegion S (Common i j) := by
  rintro ⟨y,h,a,r,l,t⟩
  apply b y h
  rcases ordered_hits m.1 r.1 with f|f
  · exact ⟨a,l,follows u f,t⟩
  exact ⟨z,n,u,follows t f⟩

lemma denim_stable (p : Stable P) (r : reachesTarget z x) : P x ↔ P z := by
  obtain ⟨i,rfl⟩ := r
  exact p.iter x i

end CollatzConjecture.Ceiling.InverseSquareAgreement

namespace CollatzConjecture.Ceiling.InverseSquareAgreement
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower UniformLandingFloor ComponentContrast PositiveParentTest PositiveParentLower CallerMinimumCharge BulkComponentLaw PermanentComponentFees FeeAgreementBounds JointOffsetEnergy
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → Prop}

lemma denim_partition (p : DensityList f) (h : CommonLaw μ)
    (b : S ⊆ A) (v : x ∈ A) (n : ¬Cyclic z) (u : reachesTarget z x)
    (e : ∀ y ∈ S, ¬DenimJoint x y) :
    f z ^ 2 + μ (DenimRegion S) ≤ μ (DenimRegion A) := by
  refine le_of_tendsto_of_tendsto' (((p z).pow 2).add (event_limit h (DenimRegion S)))
    (event_limit h (DenimRegion A)) (fun N => ?_)
  change densitiesAt N z ^ 2 + _ ≤ _
  rw [← mean_visit,← mean_add]
  refine mean_mono (fun i j => ?_) N
  by_cases a : z ∈ Common i j
  · have g : DenimRegion A (Common i j) := ⟨x,v,z,a,n,u⟩
    rw [flag_yes a,flag_no (denim_exclude n u e a),flag_yes g,add_zero]
  rw [flag_no a,zero_add]
  by_cases w : DenimRegion S (Common i j)
  · obtain ⟨y,k,t⟩ := w
    have r : DenimRegion A (Common i j) := ⟨y,b k,t⟩
    rw [flag_yes r]
    exact (flag_bounds _).2
  rw [flag_no w]
  exact (flag_bounds _).1

lemma denim_localize (h : CommonLaw μ) (p : Stable P)
    (b : ∀ x ∈ S, P x)
    (q : LimeCharge P (fun s => flag (Q s))) :
    μ (DenimRegion S) ≤ μ Q := by
  refine le_of_tendsto_of_tendsto' (event_limit h _) (event_limit h _)
    (fun N => mean_mono (fun i j => ?_) N)
  by_cases a : DenimRegion S (Common i j)
  · rw [flag_yes a]
    obtain ⟨x,t,z,w,n,u⟩ := a
    have d := (denim_stable p u).mp (b x t)
    exact q.2 i j z ((denim_stable p w.1).mpr d) ((denim_stable p w.2).mpr d) n w
  rw [flag_no a]
  exact (flag_bounds _).1

end CollatzConjecture.Ceiling.InverseSquareAgreement

namespace CollatzConjecture.Ceiling.InverseSquareAgreement
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower UniformLandingFloor ComponentContrast PositiveParentTest PositiveParentLower CallerMinimumCharge BulkComponentLaw PermanentComponentFees FeeAgreementBounds JointOffsetEnergy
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

/-- The non-invariant version needed for an arbitrary visit target. -/
lemma denim_union (r : ∀ a ∈ S, reachesTarget z a) (R N : ℕ) :
    (∑ a ∈ S, positiveStartsFraction (fun x => firstOddLanding R x = some a) N) ≤
      positiveStartsFraction (reachesTarget z) N := by
  simp_rw [← population_rate,population,← sum_boole]
  rw [← sum_div,sum_comm]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  by_cases e : ∃ a ∈ S, firstOddLanding R x = some a
  · obtain ⟨a,t,q⟩ := e
    obtain ⟨i,u,-⟩ := cell_iff.mp q
    have j := follows (show reachesTarget a x from ⟨i,u⟩) (r a t)
    rw [sum_eq_single_of_mem a t,ite_eq_left q,ite_eq_left j]
    intro b _ v
    exact ite_eq_right (fun g => v (Option.some.inj (g.symm.trans q)))
  refine le_trans (b:=(0:ℝ)) (le_of_eq (sum_eq_zero fun a l => ?_)) (ite_nonneg zero_le_one le_rfl)
  exact ite_eq_right fun q => e ⟨a,l,q⟩

def DenimFloor (C : ℝ) :=
  ∀ f, DensityList f → ∀ z R (S : Finset ℕ),
  (∀ a ∈ S, Odd a ∧ ¬3 ∣ a ∧ a ≤ R ∧ reachesTarget z a) →
  (S.card:ℝ) ≤ C*R*f z

theorem denim_floor : ∃ C : ℝ, 0 < C ∧ DenimFloor C := by
  obtain ⟨C,w,h,t⟩ := uniform_cells
  refine ⟨C,h,fun f p z R S u => ?_⟩
  have b : ∑ a ∈ S, w R a ≤ f z :=
    le_of_tendsto_of_tendsto' (tendsto_finsetSum
      (f:=fun a => positiveStartsFraction (fun x => firstOddLanding R x = some a))
      _ (fun a _ => (t R a).1)) (p z) (denim_union (fun a l => (u a l).2.2.2) R)
  have f₁ (a : ℕ) (g : a ∈ S) : 1 ≤ C*R*w R a := by
    obtain ⟨o,q,v,-⟩ := u a g
    exact (t R a).2.2 o q v
  have j := sum_le_sum f₁
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at j
  exact j.trans (mul_le_mul_of_nonneg_left b (by positivity))

end CollatzConjecture.Ceiling.InverseSquareAgreement

namespace CollatzConjecture.Ceiling.InverseSquareAgreement
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower UniformLandingFloor ComponentContrast PositiveParentTest PositiveParentLower CallerMinimumCharge BulkComponentLaw PermanentComponentFees FeeAgreementBounds JointOffsetEnergy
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

noncomputable def denimRank (S : Finset ℕ) (x : ℕ) := (S.filter (· ≤ x)).card

lemma denim_pos (h : x ∈ S) : 0 < denimRank S x :=
  card_pos.mpr ⟨x,mem_filter.mpr ⟨h,le_rfl⟩⟩

lemma denim_incr (h : y ∈ S) (l : x < y) : denimRank S x < denimRank S y := by
  refine card_lt_card ⟨?_,?_⟩
  · intro z b
    obtain ⟨p,v⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨p,v.trans l.le⟩
  intro t
  exact l.not_ge (mem_filter.mp (t (mem_filter.mpr ⟨h,le_rfl⟩))).2

lemma denim_rank_sum (S : Finset ℕ) :
    ∑ x ∈ S, 1/(denimRank S x:ℝ)^2 ≤ 2 := by
  have u : Set.InjOn (denimRank S) S := by
    intro x h y k l
    rcases lt_trichotomy x y with t|t|t
    · exact ((denim_incr k t).ne l).elim
    · exact t
    exact ((denim_incr h t).ne l.symm).elim
  have r : ∀ j ∈ S.image (denimRank S), (1:ℝ) ≤ j := by
    intro j h
    obtain ⟨x,a,rfl⟩ := mem_image.mp h
    exact_mod_cast denim_pos a
  have w := kiwi_tail (by norm_num : (0:ℝ) < 1) r
  rwa [sum_image u,div_one] at w

lemma denim_point (a : x ∈ S) (b : (denimRank S x:ℝ) ≤ X*x) (d : 0 < x) :
    1/(x:ℝ)^2 ≤ X^2*(1/(denimRank S x:ℝ)^2) := by
  have u := denim_pos a
  have t := pow_le_pow_left₀ (Nat.cast_nonneg _) b 2
  rw [mul_pow] at t
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact t

lemma denim_one (g : DenimFloor C) (p : DensityList f)
    (u : ∀ x ∈ S, Odd x ∧ ¬3 ∣ x) (v : ∀ x ∈ S, reachesTarget z x) :
    ∑ x ∈ S, 1/(x:ℝ)^2 ≤ 2*C^2*f z^2 := by
  have l (x : ℕ) : (denimRank S x:ℝ) ≤ C*f z*x := by
    rw [mul_right_comm]
    refine g f p z x _ (fun y k => ?_)
    obtain ⟨b,t⟩ := mem_filter.mp k
    exact ⟨(u y b).1,(u y b).2,t,v y b⟩
  refine (sum_le_sum (g:=fun x : ℕ => (C*f z)^2*(1/(denimRank S x:ℝ)^2))
    (fun x h => denim_point h (l x) (u x h).1.pos)).trans ?_
  rw [← mul_sum,mul_assoc 2,← mul_pow,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (denim_rank_sum S) (sq_nonneg _)

end CollatzConjecture.Ceiling.InverseSquareAgreement

namespace CollatzConjecture.Ceiling.InverseSquareAgreement
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower UniformLandingFloor ComponentContrast PositiveParentTest PositiveParentLower CallerMinimumCharge BulkComponentLaw PermanentComponentFees FeeAgreementBounds JointOffsetEnergy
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → Prop}

def DenimUnit (x : ℕ) := Odd x ∧ ¬3 ∣ x ∧ ¬Cyclic x

/-- Different transient futures are priced separately, even inside
one basin of a nontrivial cycle. The sampling cutoff can vary within
a single future, since the common target stays fixed. -/
theorem denim_cover (g : DenimFloor C) (h : CommonLaw μ) (S : Finset ℕ)
    (u : ∀ x ∈ S, DenimUnit x) :
    ∑ x ∈ S, 1/(x:ℝ)^2 ≤ 2*C^2*μ (DenimRegion S) := by
  obtain ⟨f,p⟩ := density_list
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨x,b⟩
    · rw [sum_empty]
      exact mul_nonneg (by positivity) (event_nonneg h _)
    let L := S.filter (DenimJoint x)
    let R := S.filter (fun y => ¬DenimJoint x y)
    have l := (u x b).2.2
    have d : R ⊂ S := filter_ssubset.mpr ⟨x,b,not_not.mpr ⟨x,l,⟨0,rfl⟩,⟨0,rfl⟩⟩⟩
    have q := ih R d (fun y j => u y (d.1 j))
    obtain ⟨z,n,t,v⟩ := denim_witness (S:=L) l (fun y j => (mem_filter.mp j).2)
    have w : ∀ y ∈ L, Odd y ∧ ¬3 ∣ y := by
      intro y a
      obtain ⟨o,m,-⟩ := u y (mem_filter.mp a).1
      exact ⟨o,m⟩
    have c := denim_one g p w v
    have e := denim_partition p h d.1 b n t (fun y j => (mem_filter.mp j).2)
    rw [← sum_filter_add_sum_filter_not S (DenimJoint x)]
    refine (add_le_add c q).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left e (by positivity)

theorem denim_units (g : DenimFloor C) (h : CommonLaw μ) (p : Stable P)
    (q : LimeCharge P (fun s => flag (Q s))) (S : Finset ℕ)
    (u : ∀ x ∈ S, DenimUnit x ∧ P x) :
    ∑ x ∈ S, 1/(x:ℝ)^2 ≤ 2*C^2*μ Q := by
  refine (denim_cover g h S (fun x t => (u x t).1)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (denim_localize h p (fun x t => (u x t).2) q) (by positivity)

end CollatzConjecture.Ceiling.InverseSquareAgreement

namespace CollatzConjecture.Ceiling.InverseSquareAgreement
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower UniformLandingFloor ComponentContrast PositiveParentTest PositiveParentLower CallerMinimumCharge BulkComponentLaw PermanentComponentFees FeeAgreementBounds JointOffsetEnergy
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

lemma denim_double (x : ℕ) : collatzStep (2*x) = x := by
  rw [collatzStep,ite_eq_left (even_two_mul x)]
  omega

lemma denim_raised (x : ℕ) : reachesTarget (entrance x) (4*x+1) := by
  have v : collatzStep (4*x+1) = 2*entrance x := by
    have t : ¬ Even (4*x+1) := by rw [Nat.even_iff];omega
    rw [collatzStep,ite_eq_right t,entrance]
    omega
  exact ⟨2,show collatzStep (collatzStep (4*x+1)) = _ by rw [v,denim_double]⟩

lemma denim_twice (x : ℕ) : reachesTarget (entrance x) (16*x+5) := by
  rw [show 16*x+5 = 4*(4*x+1)+1 by omega]
  apply follows (denim_raised (4*x+1))
  have b : entrance (4*x+1) = 2*(2*entrance x) := by unfold entrance;omega
  rw [b]
  exact ⟨2,show collatzStep (collatzStep (2*(2*entrance x))) = _ by
    rw [denim_double,denim_double]⟩

lemma denim_options (o : Odd x) :
    DenimUnit x ∨ DenimUnit (4*x+1) ∨ DenimUnit (16*x+5) := by
  have p : Odd (4*x+1) := by rw [Nat.odd_iff];omega
  have r : Odd (16*x+5) := by rw [Nat.odd_iff];omega
  by_cases a : Cyclic x
  · have l := (a.door o).1
    have n : ¬Cyclic (4*x+1) := fun c => l (c.forward (denim_raised x))
    have m : ¬Cyclic (16*x+5) := fun c => l (c.forward (denim_twice x))
    by_cases b : 3 ∣ 4*x+1
    · exact Or.inr (Or.inr ⟨r,by omega,m⟩)
    exact Or.inr (Or.inl ⟨p,b,n⟩)
  by_cases v : 3 ∣ x
  · by_cases s : Cyclic (4*x+1)
    · have u := denim_raised (4*x+1)
      rw [show 4*(4*x+1)+1 = 16*x+5 by omega] at u
      exact Or.inr (Or.inr ⟨r,by omega,fun c => (s.door p).1 (c.forward u)⟩)
    exact Or.inr (Or.inl ⟨p,by omega,s⟩)
  exact Or.inl ⟨o,v,a⟩

lemma denim_lift (p : Stable P) (o : Odd x) (t : P x)
    (w : reachesTarget (entrance x) y) : P y := by
  refine (denim_stable p w).mpr ((p _).mpr ?_)
  rw [entrance_step o]
  exact (p x).mp t

end CollatzConjecture.Ceiling.InverseSquareAgreement

namespace CollatzConjecture.Ceiling.InverseSquareAgreement
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower UniformLandingFloor ComponentContrast PositiveParentTest PositiveParentLower CallerMinimumCharge BulkComponentLaw PermanentComponentFees FeeAgreementBounds JointOffsetEnergy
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → Prop}

noncomputable def denimCost (P : ℕ → Prop) (x : ℕ) :=
  if DenimUnit x ∧ P x then 1/(x:ℝ)^2 else 0

lemma denim_nn (P : ℕ → Prop) (x : ℕ) : 0 ≤ denimCost P x := by
  unfold denimCost
  split <;> positivity

lemma denim_cost (l : 0 < x) (t : DenimUnit y) (p : P y) (q : y ≤ k*x) :
    1/(x:ℝ)^2 ≤ (k:ℝ)^2 * denimCost P y := by
  have b : (y:ℝ) ≤ k*x := by exact_mod_cast q
  have a := t.1.pos
  have v := pow_le_pow_left₀ (Nat.cast_nonneg _) b 2
  rw [mul_pow] at v
  rw [denimCost,ite_eq_left (And.intro t p),← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact v

lemma denim_three (p : Stable P) (o : Odd x) (a : P x) :
    1/(x:ℝ)^2 ≤ denimCost P x + 25*denimCost P (4*x+1) +
      441*denimCost P (16*x+5) := by
  have l := o.pos
  have q := denim_nn P x
  have d := denim_nn P (4*x+1)
  have e := denim_nn P (16*x+5)
  rcases denim_options o with t|t|t
  · rw [denimCost,ite_eq_left (And.intro t a)]
    linarith only [d,e]
  · have g := denim_cost (k:=5) l t (denim_lift p o a (denim_raised x)) (by omega)
    norm_num only [Nat.cast_ofNat] at g
    linarith only [g,q,e]
  have g := denim_cost (k:=21) l t (denim_lift p o a (denim_twice x)) (by omega)
  norm_num only [Nat.cast_ofNat] at g
  linarith only [g,q,d]

lemma denim_image (g : DenimFloor C) (h : CommonLaw μ) (p : Stable P)
    (q : LimeCharge P (fun s => flag (Q s))) (S : Finset ℕ)
    (r : ℕ → ℕ) (u : Function.Injective r) :
    ∑ x ∈ S, denimCost P (r x) ≤ 2*C^2*μ Q := by
  rw [← sum_image (f:=denimCost P) (u.injOn)]
  simp only [denimCost,← sum_filter]
  exact denim_units g h p q _ (fun x k => (mem_filter.mp k).2)

end CollatzConjecture.Ceiling.InverseSquareAgreement

namespace CollatzConjecture.Ceiling.InverseSquareAgreement
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower UniformLandingFloor ComponentContrast PositiveParentTest PositiveParentLower CallerMinimumCharge BulkComponentLaw PermanentComponentFees FeeAgreementBounds JointOffsetEnergy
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → Prop}

lemma denim_list (g : DenimFloor C) (h : CommonLaw μ) (p : Stable P)
    (q : LimeCharge P (fun s => flag (Q s))) (S : Finset ℕ)
    (u : ∀ x ∈ S, Odd x ∧ P x) :
    ∑ x ∈ S, 1/(x:ℝ)^2 ≤ 934*C^2*μ Q := by
  have t := sum_le_sum (s:=S) (fun x k => denim_three p (u x k).1 (u x k).2)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at t
  have a := denim_image g h p q S (fun x => x) (fun _ _ b => b)
  have b := denim_image g h p q S (fun x => 4*x+1) (fun _ _ b => by dsimp only at b;omega)
  have d := denim_image g h p q S (fun x => 16*x+5) (fun _ _ b => by dsimp only at b;omega)
  linarith only [a,b,d,t]

lemma denim_total (g : DenimFloor C) (h : CommonLaw μ) (p : Stable P)
    (q : LimeCharge P (fun s => flag (Q s))) (v : Summable F)
    (r : ∀ x, 0 < F x → Odd x ∧ P x) (w : ∀ x : ℕ, F x ≤ 1/(x:ℝ)^2) :
    (∑' x, F x) ≤ 934*C^2*μ Q := by
  refine le_of_tendsto v.hasSum ?_
  filter_upwards with S
  rw [← sum_filter_add_sum_filter_not S (fun x => 0 < F x)]
  refine (add_le_of_le_of_nonpos ?_ (sum_nonpos fun x a => not_lt.mp (mem_filter.mp a).2))
  refine (sum_le_sum (fun x _ => w x)).trans ?_
  exact denim_list g h p q _ (fun x a => r x (mem_filter.mp a).2)

end CollatzConjecture.Ceiling.InverseSquareAgreement

namespace CollatzConjecture.Ceiling.InverseSquareAgreement
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower UniformLandingFloor ComponentContrast PositiveParentTest PositiveParentLower CallerMinimumCharge BulkComponentLaw PermanentComponentFees FeeAgreementBounds JointOffsetEnergy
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → Prop}

lemma denim_positive (v : 0 < kumquatAll x) : KumquatBad x := by
  by_contra g
  rw [kumquatAll,ite_eq_right g] at v
  exact v.false

theorem denim_escape (g : DenimFloor C) (h : CommonLaw μ) :
    (∑' x, kumquatEscape x) ≤ 934*C^2*μ Set.Infinite := by
  refine denim_total g h open_stable lime_escape kumquat_esc_sum ?_
    (fun x => (kumquat_esc x).2.trans (kumquat_nn x).2)
  intro x v
  have t := denim_positive (v.trans_le (kumquat_esc x).2)
  refine ⟨t.1,fun b => ?_⟩
  rw [kumquatEscape,ite_eq_left b] at v
  exact v.false

theorem denim_foreign (g : DenimFloor C) (h : CommonLaw μ) :
    (∑' x, kumquatCycle x) ≤ 934*C^2*μ OtherFork := by
  refine denim_total g h other_stable lime_other kumquat_cyc_sum ?_
    (fun x => (kumquat_cyc x).2.trans (kumquat_nn x).2)
  intro x v
  have t := denim_positive (v.trans_le (kumquat_cyc x).2)
  refine ⟨t.1,?_,t.2⟩
  by_contra b
  rw [kumquatCycle,ite_eq_right b] at v
  exact v.false

theorem denim_all (g : DenimFloor C) (h : CommonLaw μ) :
    (∑' x, kumquatAll x) ≤ 934*C^2*opalValue μ := by
  change (∑' x, kumquatAll x) ≤ 934*C^2*(μ Set.Infinite + μ OtherFork)
  rw [mul_add]
  linarith only [denim_escape g h,denim_foreign g h,kumquat_jump]

theorem denim_agreement (g : DenimFloor C) (h : CommonLaw μ) :
    (∑' x, kumquatAll x) ≤ 934*C^2*obstruction μ := by
  refine (denim_all g h).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change μ Set.Infinite + μ OtherFork ≤ μ Set.Infinite + 2 * μ OtherFork
  linarith only [event_nonneg h OtherFork]

theorem denim_single (g : DenimFloor C) (h : CommonLaw μ) (b : KumquatBad x) :
    1/(x:ℝ)^2 ≤ 934*C^2*obstruction μ := by
  have r := kumquat_all_sum.le_tsum x (fun y _ => (kumquat_nn y).1)
  rw [kumquatAll,ite_eq_left b] at r
  exact r.trans (denim_agreement g h)

end CollatzConjecture.Ceiling.InverseSquareAgreement

namespace CollatzConjecture.Ceiling.InverseSquareAgreement
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower UniformLandingFloor ComponentContrast PositiveParentTest PositiveParentLower CallerMinimumCharge BulkComponentLaw PermanentComponentFees FeeAgreementBounds JointOffsetEnergy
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → Prop}

lemma denim_minimum (b : 1 < a) (r : ridgeRoot a = a) : KumquatBad a := by
  refine ⟨?_,fun u => ?_⟩
  · rcases Nat.even_or_odd a with e|o
    · have l := ridge_le (same_ancestor (show reachesTarget (collatzStep a) a from ⟨1,rfl⟩))
      rw [r,collatzStep,ite_eq_left e] at l
      omega
    exact o
  have t := (chicory_central a).mpr u
  omega

lemma denim_fee (a : ℕ) : caperFee a ^ 2 ≤ 16*kumquatAll a := by
  rw [caperFee]
  split
  next p =>
    rw [kumquatAll,ite_eq_left (denim_minimum p.1 p.2),cardamomFee,div_pow,
      ← mul_div_assoc,mul_one,show (4:ℝ)^2 = 16 by norm_num]
    have l : 0 < a := by have := p.1;omega
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2)
  rw [zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (by positivity) (kumquat_nn a).1

theorem denim_fee_sum : Summable (fun a => caperFee a ^ 2) :=
  (kumquat_all_sum.mul_left 16).of_nonneg_of_le (fun _ => sq_nonneg _) denim_fee

theorem denim_fees (g : DenimFloor C) (h : CommonLaw μ) :
    (∑' a, caperFee a ^ 2) ≤ 16*(934*C^2*obstruction μ) := by
  refine (denim_fee_sum.tsum_le_tsum denim_fee (kumquat_all_sum.mul_left 16)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (denim_agreement g h) (by norm_num)

end CollatzConjecture.Ceiling.InverseSquareAgreement
