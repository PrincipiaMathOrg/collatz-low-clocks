import Collatz.Community.Ledger.CappedParentBalance
import Collatz.Community.Ledger.ClippedComponentMass
import Collatz.Community.Ledger.AdjacentGenerationBalance
import Collatz.Community.Ledger.CommonSetClockLaw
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
# Two parent bins recover the full balance in sum norm

Part one of n-ef0c40605b. Allow arbitrary nonnegative tables indexed
by sample size and ordinary vertex. Require at most the true finite
visit frequency at each transient site, a fixed common scaling of
all limiting transient frequencies, and eventual overflow above one
at each positive-mass periodic site. No uniformity in either limit.

At a fork, read the two parents. Multiply the bins and double if
both are at most one. Otherwise use minus the smaller square.
At a single parent use zero. A negative result certifies an actual
lap entrance, already at finite sample size.

* chantilly_norm. The errors against the scaled parent balance
  are absolutely summable with total tending to zero. The same
  threshold works for all finite subsets, even chosen from the data.
  Transient tails use tightness of the entire common set. Periodic
  tails use component tightness and disjoint entrance gates.
* chantilly_limit. Omit site 4, sum the absolute values and subtract
  the bin square at 8. For any diverging cutoff the limit is
  rho^2 times the infinite common-path mass plus twice the similarly
  scaled mass of a shared stem into a foreign cycle.
* chantilly_test. If rho is nonzero, arbitrarily late readings
  arbitrarily close to or below zero are equivalent to Collatz.

The one-sided estimate is still needed. This is the deterministic
part of the argument for the central time histogram with repeats.
-/

namespace CollatzConjecture.Ceiling.ParentBinBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux CappedParentBalance ClippedComponentMass AdjacentGenerationBalance CommonSetClockLaw BulkComponentLaw RayAccounting ParentBalanceReserve
open CommonOrbitPower hiding flag_yes flag_no flag_bounds
open InwardBalance (main_door)
open SparseNonperiodicCover (vale_return)
open Fork FirstExitPredecessors
open Frontier hiding flag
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

/-- A fixed list of component minima can only account for bounded lap sites. -/
lemma chantilly_root (x : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∀ z, Cyclic z → Same x z → z ≤ K := by
  by_cases h : Bounded x
  · obtain ⟨B,h⟩ := h
    filter_upwards [eventually_ge_atTop B] with K k
    intro z c q
    obtain ⟨i,j,r⟩ := Same.iff_paths.mp q
    have d := vale_return c j
    rw [← r] at d
    obtain ⟨l,rfl⟩ := follows (x:=x) ⟨i,rfl⟩ d
    exact (h l).trans k
  filter_upwards with K
  intro z c q
  obtain ⟨i,j,r⟩ := Same.iff_paths.mp q
  exact False.elim <| h <| (bounded_stable.iter x i).mpr <| r.symm ▸
    (bounded_stable.iter z j).mp c.bounded

lemma chantilly_roots (R : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∀ x z, ridgeRoot x ∈ range R → Cyclic z →
      reachesTarget z x → z ≤ K := by
  have a : ∀ᶠ K : ℕ in atTop, ∀ y ∈ range R, ∀ z, Cyclic z → Same y z → z ≤ K :=
    (Finset.eventually_all _).mpr fun y _ => chantilly_root y
  filter_upwards [a] with K k
  intro x z r c h
  exact k _ r _ c ((ridge_true x).symm.trans (same_ancestor h))

lemma chantilly_raw (N z : ℕ) :
    densitiesAt N z = total N (reachesTarget z) / N := (total_norm ..).symm

lemma chantilly_raw_nn (N z : ℕ) : 0 ≤ densitiesAt N z := by
  rw [chantilly_raw]
  exact div_nonneg (sum_nonneg (fun _ _ => (flag_bounds _).1)) (by positivity)

lemma chantilly_raw_one (N z : ℕ) : densitiesAt N z ≤ 1 := by
  rw [chantilly_raw]
  rcases Nat.eq_zero_or_pos N with rfl|a
  · simp
  rw [div_le_iff₀ (by exact_mod_cast a : (0:ℝ) < N),one_mul]
  calc
    _ ≤ ∑ _x ∈ Icc 1 N, (1:ℝ) := sum_le_sum fun _ _ => (flag_bounds _).2
    _ = _ := by simp

end CollatzConjecture.Ceiling.ParentBinBalance

namespace CollatzConjecture.Ceiling.ParentBinBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux CappedParentBalance ClippedComponentMass AdjacentGenerationBalance CommonSetClockLaw BulkComponentLaw RayAccounting ParentBalanceReserve
open CommonOrbitPower hiding flag_yes flag_no flag_bounds
open InwardBalance (main_door)
open SparseNonperiodicCover (vale_return)
open Fork FirstExitPredecessors
open Frontier hiding flag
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

lemma chantilly_pack (r : ∀ x z, ridgeRoot x ∈ range R → Cyclic z →
      reachesTarget z x → z ≤ K) (s : ∀ a ∈ S, Door a ∧ K < collatzStep a) (n : 0 < N) :
    (∑ a ∈ S, densitiesAt N a) + positiveStartsFraction
        (fun x => ridgeRoot x ∈ range R) N ≤ 1 := by
  simp only [chantilly_raw,← total_norm]
  rw [← sum_div,← add_div,div_le_iff₀ (by exact_mod_cast n : (0:ℝ) < N),one_mul]
  unfold total
  rw [sum_comm,← sum_add_distrib]
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans (by simp)
  intro x _
  by_cases e : ∃ a ∈ S, reachesTarget a x
  · obtain ⟨a,m,t⟩ := e
    have d : ridgeRoot x ∉ range R :=
      fun l => (s a m).2.not_ge (r x _ l (s a m).1.2 (follows t ⟨1,rfl⟩))
    rw [sum_eq_single_of_mem a m,flag_yes t,flag_no d,add_zero]
    intro b u h
    exact flag_no fun w => h (door_unique (s b u).1 (s a m).1 w t)
  rw [sum_eq_zero fun a m => flag_no fun h => e ⟨a,m,h⟩,zero_add]
  exact (flag_bounds _).2

/-- Uniform in every finite selection of large destinations. -/
theorem chantilly_fee_tail (e : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ z ∈ S, K < z) → ∑ z ∈ S, loomFee (densitiesAt N) z ≤ ε := by
  obtain ⟨R,l⟩ := ridge_head (half_pos e)
  have f : 1-ε < ∑ a ∈ range R, ridgeMass a := by linarith
  filter_upwards [chantilly_roots R] with K k
  filter_upwards [eventually_gt_atTop 0,(coriander_roots (range R)).eventually
    (lt_mem_nhds f)] with N n g
  intro S s
  have h : (↑S : Set ℕ).PairwiseDisjoint loomDoors := by
    intro i _ j _ d
    exact disjoint_left.mpr fun x r t =>
      d ((loom_par.mp (mem_filter.mp r).1).symm.trans (loom_par.mp (mem_filter.mp t).1))
  have ds : ∀ a ∈ S.biUnion loomDoors, Door a ∧ K < collatzStep a := by
    intro a m
    obtain ⟨u,i,t⟩ := mem_biUnion.mp m
    rw [loom_par.mp (mem_filter.mp t).1]
    exact ⟨(mem_filter.mp t).2,s u i⟩
  unfold loomFee
  rw [← sum_biUnion h]
  change 1-ε < positiveStartsFraction (fun x => ridgeRoot x ∈ range R) N at g
  linarith only [g,chantilly_pack k ds n]

end CollatzConjecture.Ceiling.ParentBinBalance

namespace CollatzConjecture.Ceiling.ParentBinBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux CappedParentBalance ClippedComponentMass AdjacentGenerationBalance CommonSetClockLaw BulkComponentLaw RayAccounting ParentBalanceReserve
open CommonOrbitPower hiding flag_yes flag_no flag_bounds
open InwardBalance (main_door)
open SparseNonperiodicCover (vale_return)
open Fork FirstExitPredecessors
open Frontier hiding flag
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

lemma chantilly_defect (s : ∀ z ∈ S, K < z) (N : ℕ) :
    ∑ z ∈ S, |targetBalance (densitiesAt N) z| ≤ mean N (difference K) := by
  let L := S.sup id
  have a : ∑ z ∈ range (K+1), |targetBalance (densitiesAt N) z| +
      (∑ z ∈ S, |targetBalance (densitiesAt N) z|) ≤
      ∑ z ∈ range (max K L + 1), |targetBalance (densitiesAt N) z| := by
    have d : Disjoint (range (K+1)) S :=
      disjoint_left.mpr fun z u v => by have := mem_range.mp u; have := s z v; omega
    rw [← sum_union d]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
    intro z h
    rw [mem_range]
    rcases mem_union.mp h with k|k
    · have := mem_range.mp k
      omega
    have l : z ≤ L := Finset.le_sup (f:=id) k
    omega
  rw [← mean_full_head,← mean_full_head] at a
  unfold difference
  rw [mean_sub]
  have v := mean_mono (f:=headSum (max K L)) (g:=points) (score_bound _) N
  linarith only [a,v]

theorem chantilly_defect_tail (p : DensityList f) (w : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ z ∈ S, K < z) → ∑ z ∈ S, |targetBalance (densitiesAt N) z| ≤ ε := by
  filter_upwards [eventually_ge_atTop 4,(excess_limit p w).eventually
    (lt_mem_nhds (show obstruction μ - ε < obstruction μ by linarith))] with K k h
  change obstruction μ - ε < targetExcess K f at h
  have g : obstruction μ - targetExcess K f < ε := by linarith only [h]
  filter_upwards [(difference_limit p w k).eventually (gt_mem_nhds g)] with N n
  exact fun _ s => (chantilly_defect s N).trans (le_of_lt n)

end CollatzConjecture.Ceiling.ParentBinBalance

namespace CollatzConjecture.Ceiling.ParentBinBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux CappedParentBalance ClippedComponentMass AdjacentGenerationBalance CommonSetClockLaw BulkComponentLaw RayAccounting ParentBalanceReserve
open CommonOrbitPower hiding flag_yes flag_no flag_bounds
open InwardBalance (main_door)
open SparseNonperiodicCover (vale_return)
open Fork FirstExitPredecessors
open Frontier hiding flag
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

/-- Only bins belonging to parents are read. A bin above one
must have received a repeated visit on a single arm. -/
noncomputable def chantillyBin (F : ℕ → ℝ) (z : ℕ) :=
  if ∀ u ∈ parents (2*z) z, F u ≤ 1 then
    (∑ u ∈ parents (2*z) z, F u)^2 - ∑ u ∈ parents (2*z) z, F u ^ 2
  else -(∑ u ∈ parents (2*z) z, if F u ≤ 1 then F u ^ 2 else 0)

structure ChantillyRow (N : ℕ) (F : ℕ → ℝ) : Prop where
  nn : ∀ u, 0 ≤ F u
  transient : ∀ u, ¬Cyclic u → F u ≤ densitiesAt N u

lemma ChantillyRow.low (r : ChantillyRow N F) (v : ¬Cyclic u) : F u ≤ 1 :=
  (r.transient u v).trans (chantilly_raw_one _ _)

lemma chantilly_single (F : ℕ → ℝ) (p : parents (2*z) z = {u}) :
    chantillyBin F z = 0 := by
  by_cases a : F u ≤ 1 <;> simp [chantillyBin,p,a]

theorem chantilly_cross (p : parents (2*z) z = {x,y}) (d : x ≠ y)
    (u : F x ≤ 1) (v : F y ≤ 1) :
    chantillyBin F z = 2*F x*F y := by
  have t : ∀ a ∈ parents (2*z) z, F a ≤ 1 := by simp [p,u,v]
  rw [chantillyBin,ite_eq_left t,p,sum_pair d,sum_pair d]
  ring

theorem chantilly_heavy (p : parents (2*z) z = {x,y}) (d : x ≠ y)
    (r : ChantillyRow N F) (u : 1 < F x) :
    Cyclic x ∧ Door y ∧ chantillyBin F z = -(F y)^2 := by
  have m : x ∈ parents (2*z) z := by rw [p]; simp
  have n : y ∈ parents (2*z) z := by rw [p]; simp
  have c : Cyclic x := by_contra fun a => u.not_ge (r.low a)
  have f : ¬Cyclic y := fun h =>
    d (c.injective h ((loom_par.mp m).trans (loom_par.mp n).symm))
  refine ⟨c,⟨f,by rw [loom_par.mp n]; exact c.forward ⟨1,loom_par.mp m⟩⟩,?_⟩
  rw [chantillyBin,ite_eq_right (fun v => u.not_ge (v x m)),p,sum_pair d,
    ite_eq_right u.not_ge,ite_eq_left (r.low f),zero_add]

end CollatzConjecture.Ceiling.ParentBinBalance

namespace CollatzConjecture.Ceiling.ParentBinBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux CappedParentBalance ClippedComponentMass AdjacentGenerationBalance CommonSetClockLaw BulkComponentLaw RayAccounting ParentBalanceReserve
open CommonOrbitPower hiding flag_yes flag_no flag_bounds
open InwardBalance (main_door)
open SparseNonperiodicCover (vale_return)
open Fork FirstExitPredecessors
open Frontier hiding flag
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

lemma chantilly_visit (N : ℕ) (v : ¬Cyclic z) (d : x ≠ y)
    (u : collatzStep x = z) (t : collatzStep y = z) :
    densitiesAt N x + densitiesAt N y ≤ densitiesAt N z := by
  rw [chantilly_raw,chantilly_raw,chantilly_raw,← add_div]
  unfold total
  rw [← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun a _ => ?_) (by positivity)
  by_cases r : reachesTarget x a
  · have s : ¬ reachesTarget y a := visit_exclusive v d u t r
    rw [flag_no s,add_zero,flag_yes r,flag_yes (follows r ⟨1,u⟩)]
  rw [flag_no r,zero_add]
  by_cases s : reachesTarget y a
  · rw [flag_yes s,flag_yes (follows s ⟨1,t⟩)]
  rw [flag_no s]
  exact (flag_bounds _).1

lemma chantilly_transient (r : ChantillyRow N F) (v : ¬Cyclic z) :
    |chantillyBin F z| ≤ |targetBalance (densitiesAt N) z| := by
  rcases loom_options z with p|⟨x,d,p⟩
  · rw [chantilly_single F p,abs_zero]
    exact abs_nonneg _
  have g : collatzStep x = z := loom_par.mp (by rw [p]; simp)
  have t : collatzStep (2*z) = z := by simp [collatzStep]
  have h : ¬Cyclic x := fun c => v (c.forward ⟨1,g⟩)
  have l : ¬Cyclic (2*z) := fun c => v (c.forward ⟨1,t⟩)
  rw [chantilly_cross p d (r.low h) (r.low l),abs_of_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (r.nn _)) (r.nn _))]
  refine le_trans ?_ (le_abs_self _)
  rw [targetBalance,p,sum_pair d]
  have a := chantilly_visit N v d g t
  have b := pow_le_pow_left₀ (add_nonneg (chantilly_raw_nn N _) (chantilly_raw_nn N _)) a 2
  have c := mul_le_mul (r.transient x h) (r.transient (2*z) l) (r.nn _) (chantilly_raw_nn ..)
  linarith only [b,c]

lemma chantilly_order (v : Cyclic z) (p : parents (2*z) z = {x,y}) (d : x ≠ y) :
    ∃ a b, parents (2*z) z = {a,b} ∧ a ≠ b ∧ Cyclic a ∧ ¬Cyclic b ∧
      collatzStep a = z ∧ collatzStep b = z := by
  obtain ⟨i,m,e,_⟩ := loom_cycle v
  have u : collatzStep x = z := loom_par.mp (by rw [p];simp)
  have t : collatzStep y = z := loom_par.mp (by rw [p];simp)
  rw [p,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl
  · exact ⟨_,_,p,d,e,fun c => d (e.injective c (u.trans t.symm)),u,t⟩
  rw [show ({x,i} : Finset ℕ) = {i,x} by ext; simp [or_comm]] at p
  exact ⟨_,_,p,d.symm,e,fun c => d (c.injective e (u.trans t.symm)),t,u⟩

end CollatzConjecture.Ceiling.ParentBinBalance

namespace CollatzConjecture.Ceiling.ParentBinBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux CappedParentBalance ClippedComponentMass AdjacentGenerationBalance CommonSetClockLaw BulkComponentLaw RayAccounting ParentBalanceReserve
open CommonOrbitPower hiding flag_yes flag_no flag_bounds
open InwardBalance (main_door)
open SparseNonperiodicCover (vale_return)
open Fork FirstExitPredecessors
open Frontier hiding flag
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

lemma chantilly_small (r : ChantillyRow N F) (p : parents (2*z) z = {x,y}) (d : x ≠ y)
    (v : ¬Cyclic y) :
    |chantillyBin F z| ≤ 2*F y := by
  rcases le_or_gt (F x) 1 with h|h
  · rw [chantilly_cross p d h (r.low v),abs_of_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (r.nn _)) (r.nn _))]
    exact mul_le_mul_of_nonneg_right (by linarith only [h] : 2*F x ≤ 2) (r.nn y)
  rw [(chantilly_heavy p d r h).2.2,abs_neg,abs_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_right ((r.low v).trans (by norm_num)) (r.nn _)

lemma chantilly_cyclic (r : ChantillyRow N F) (c : Cyclic z) :
    |chantillyBin F z| ≤ 2 * loomFee (densitiesAt N) z := by
  rcases loom_options z with p|⟨x,d,p⟩
  · rw [chantilly_single F p,abs_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => chantilly_raw_nn ..)
  obtain ⟨i,u,v,t,_,g,_,q⟩ := chantilly_order c p d
  refine (chantilly_small r v t g).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have m : u ∈ loomDoors z :=
    mem_filter.mpr ⟨loom_par.mpr q,g,by rw [q]; exact c⟩
  exact (r.transient u g).trans
    (single_le_sum (f:=densitiesAt N) (fun _ _ => chantilly_raw_nn ..) m)

/-- The empirical majorant needs no time cutoff. -/
theorem chantilly_majorant (r : ChantillyRow N F) (z : ℕ) :
    |chantillyBin F z| ≤ |targetBalance (densitiesAt N) z| +
      2 * loomFee (densitiesAt N) z := by
  by_cases c : Cyclic z
  · exact le_add_of_nonneg_of_le (abs_nonneg _) (chantilly_cyclic r c)
  exact le_add_of_le_of_nonneg (chantilly_transient r c)
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => chantilly_raw_nn ..))

end CollatzConjecture.Ceiling.ParentBinBalance

namespace CollatzConjecture.Ceiling.ParentBinBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux CappedParentBalance ClippedComponentMass AdjacentGenerationBalance CommonSetClockLaw BulkComponentLaw RayAccounting ParentBalanceReserve
open CommonOrbitPower hiding flag_yes flag_no flag_bounds
open InwardBalance (main_door)
open SparseNonperiodicCover (vale_return)
open Fork FirstExitPredecessors
open Frontier hiding flag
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

/-- Only one-point limits off laps and a one-sided test on fixed
positive-mass lap sites. No speed of convergence in either condition. -/
structure ChantillyTable (f : ℕ → ℝ) (ρ : ℝ) (g : ℕ → ℕ → ℝ) : Prop where
  row : ∀ N, ChantillyRow N (g N)
  fixed : ∀ u, ¬Cyclic u → Tendsto (fun N => g N u) atTop (𝓝 (ρ * f u))
  lap : ∀ u, Cyclic u → 0 < f u → ∀ᶠ N in atTop, 1 < g N u

lemma chantilly_free (p : DensityList f) (h : ChantillyTable f ρ g) (v : ¬Cyclic z) :
    Tendsto (fun N => chantillyBin (g N) z) atTop (𝓝 (ρ^2 * targetBalance f z)) := by
  let S := parents (2*z) z
  have b : ∀ a ∈ S, ¬Cyclic a :=
    fun a m c => v (c.forward ⟨1,loom_par.mp m⟩)
  have e := tendsto_finsetSum (f:=fun a N => g N a)
    (a:=fun a => ρ*f a) S fun a m => h.fixed a (b a m)
  have l := tendsto_finsetSum (f:=fun a N => g N a ^ 2)
    (a:=fun a => (ρ*f a)^2) S fun a m => (h.fixed a (b a m)).pow 2
  have a := (e.pow 2).sub l
  simp only [← mul_sum,mul_pow] at a
  rw [← mul_sub] at a
  rw [targetBalance,weft_equal p v]
  refine a.congr fun N => ?_
  rw [chantillyBin,ite_eq_left (fun u m => (h.row N).low (b u m))]

lemma chantilly_lap_point (p : DensityList f) (h : ChantillyTable f ρ g)
    (v : Cyclic x) (t : ¬Cyclic y) (a : collatzStep x = z) (u : collatzStep y = z)
    (e : parents (2*z) z = {x,y}) (d : x ≠ y) :
    Tendsto (fun N => chantillyBin (g N) z) atTop (𝓝 (ρ^2 * targetBalance f z)) := by
  have l : ρ^2 * targetBalance f z = -(ρ*f y)^2 := by
    rw [targetBalance,e,sum_pair d,loom_cycle_eq p v a]
    ring
  rw [l]
  rcases (visit_nonneg p x).eq_or_lt with q|q
  · have j := visit_along p (x:=y) (y:=z) ⟨1,u⟩
    rw [loom_cycle_eq p v a,← q] at j
    have r := j.antisymm (visit_nonneg p _)
    have h₀ := (h.fixed y t).const_mul 2
    simp only [r,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,neg_zero] at h₀ ⊢
    refine squeeze_zero_norm (a:=fun N => 2*g N y) ?_ h₀
    exact fun N => by rw [Real.norm_eq_abs]; exact chantilly_small (h.row N) e d t
  refine ((h.fixed y t).pow 2).neg.congr' ?_
  filter_upwards [h.lap x v q] with N n
  exact (chantilly_heavy e d (h.row N) n).2.2.symm

theorem chantilly_point (p : DensityList f) (h : ChantillyTable f ρ g) (z : ℕ) :
    Tendsto (fun N => chantillyBin (g N) z) atTop (𝓝 (ρ^2 * targetBalance f z)) := by
  by_cases c : Cyclic z
  · rcases loom_options z with a|⟨x,d,a⟩
    · obtain ⟨i,m,e,_⟩ := loom_cycle c
      rw [a,mem_singleton] at m
      have u := loom_cycle_eq p e (loom_par.mp (by rw [a,mem_singleton]; exact m : i ∈ _))
      subst i
      simp only [targetBalance,a,sum_singleton,u,sub_self,mul_zero,chantilly_single _ a]
      exact tendsto_const_nhds
    obtain ⟨i,u,v,t,q,g₀,r,s⟩ := chantilly_order c a d
    exact chantilly_lap_point p h q g₀ r s v t
  exact chantilly_free p h c

end CollatzConjecture.Ceiling.ParentBinBalance

namespace CollatzConjecture.Ceiling.ParentBinBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux CappedParentBalance ClippedComponentMass AdjacentGenerationBalance CommonSetClockLaw BulkComponentLaw RayAccounting ParentBalanceReserve
open CommonOrbitPower hiding flag_yes flag_no flag_bounds
open InwardBalance (main_door)
open SparseNonperiodicCover (vale_return)
open Fork FirstExitPredecessors
open Frontier hiding flag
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

theorem chantilly_tight (p : DensityList f) (w : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ F, ChantillyRow N F → ∀ S : Finset ℕ,
      (∀ z ∈ S, K < z) → ∑ z ∈ S, |chantillyBin F z| ≤ ε := by
  have a : 0 < ε/3 := by positivity
  filter_upwards [chantilly_defect_tail p w a,chantilly_fee_tail a] with K t u
  filter_upwards [t,u] with N i j
  intro F r S s
  refine (sum_le_sum (s:=S) fun z _ => chantilly_majorant r z).trans ?_
  rw [sum_add_distrib,← mul_sum]
  linarith only [i S s,j S s]

/-- Every finite set of coordinates, even one selected from the data. -/
theorem chantilly_norm (p : DensityList f) (h : ChantillyTable f ρ g) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ S : Finset ℕ,
      ∑ z ∈ S, |chantillyBin (g N) z - ρ^2 * targetBalance f z| ≤ ε := by
  obtain ⟨μ,w⟩ := common_law
  have a : 0 < ε/3 := by positivity
  obtain ⟨K,t⟩ := (chantilly_tight p w a).exists
  have c : Tendsto (fun N => ∑ z ∈ range (K+1),
        |chantillyBin (g N) z - ρ^2 * targetBalance f z|) atTop (𝓝 0) := by
    have r := tendsto_finsetSum (f:=fun z N => |chantillyBin (g N) z -
      ρ^2 * targetBalance f z|) (a:=fun _ => 0) (range (K+1))
      (fun z _ => by
        have j := ((chantilly_point p h z).sub_const (ρ^2 * targetBalance f z)).abs
        rw [sub_self,abs_zero] at j
        exact j)
    simpa only [sum_const_zero] using r
  filter_upwards [t,c.eventually (gt_mem_nhds a)] with N n b
  intro S
  let A := S.filter (fun z => K < z)
  have l : ∀ z ∈ A, K < z := fun _ m => (mem_filter.mp m).2
  have d : ∑ z ∈ A, |ρ^2 * targetBalance f z| ≤ ε/3 :=
    le_of_tendsto (tendsto_finsetSum (f:=fun z n => |chantillyBin (g n) z|) (a:=fun z => |ρ^2 * targetBalance f z|) A
      (fun z _ => (chantilly_point p h z).abs)) (t.mono fun m v => v _ (h.row m) A l)
  have q : ∑ z ∈ A, |chantillyBin (g N) z - ρ^2 * targetBalance f z| ≤ ε/3 + ε/3 := by
    refine (sum_le_sum (fun z _ => abs_sub (chantillyBin (g N) z)
      (ρ^2 * targetBalance f z))).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (n _ (h.row N) A l) d
  rw [← sum_filter_add_sum_filter_not S (fun z => K < z)]
  have g₁ : S.filter (fun z => ¬ K < z) ⊆ range (K+1) := by
    intro z m
    have u := (mem_filter.mp m).2
    exact mem_range.mpr (by omega)
  refine (add_le_add q ((sum_le_sum_of_subset_of_nonneg g₁
    (fun _ _ _ => abs_nonneg _)).trans (le_of_lt b))).trans ?_
  linarith only

end CollatzConjecture.Ceiling.ParentBinBalance

namespace CollatzConjecture.Ceiling.ParentBinBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux CappedParentBalance ClippedComponentMass AdjacentGenerationBalance CommonSetClockLaw BulkComponentLaw RayAccounting ParentBalanceReserve
open CommonOrbitPower hiding flag_yes flag_no flag_bounds
open InwardBalance (main_door)
open SparseNonperiodicCover (vale_return)
open Fork FirstExitPredecessors
open Frontier hiding flag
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

variable {μ : (Set ℕ → Prop) → ℝ} {M₀ : ℕ → ℕ}

noncomputable def chantillyScore (K : ℕ) (F : ℕ → ℝ) :=
  (∑ z ∈ (range (K+1)).erase 4, |chantillyBin F z|) - F 8 ^ 2

theorem chantilly_uniform (p : DensityList f) (h : ChantillyTable f ρ g) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ K, |chantillyScore K (g N) - ρ^2 * targetExcess K f| ≤ ε := by
  have v := (h.fixed 8 main_door.1).pow 2
  rw [mul_pow] at v
  filter_upwards [chantilly_norm p h (half_pos e),
    (Metric.tendsto_nhds.mp v) _ (half_pos e)] with N n d
  intro K
  rw [Real.dist_eq] at d
  let S := (range (K+1)).erase 4
  have a : |(∑ z ∈ S, |chantillyBin (g N) z|) - ρ^2 * (∑ z ∈ S, |targetBalance f z|)| ≤ ε/2 := by
    rw [mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (n S))
    intro z _
    conv_lhs => rw [← abs_of_nonneg (sq_nonneg ρ),← abs_mul]
    exact abs_abs_sub_abs_le (chantillyBin (g N) z) (ρ^2 * targetBalance f z)
  rw [chantillyScore,targetExcess,mul_sub,sub_sub_sub_comm]
  apply le_trans (abs_sub _ _)
  exact (add_le_add a d.le).trans_eq (add_halves ε)

/-- The window and the vertex cutoff can go to infinity at unrelated speeds. -/
theorem chantilly_limit (p : DensityList f) (w : CommonLaw μ) (h : ChantillyTable f ρ g)
    (l : Tendsto M₀ atTop atTop) :
    Tendsto (fun N => chantillyScore (M₀ N) (g N)) atTop (𝓝 (ρ^2 * obstruction μ)) := by
  have v := ((excess_limit p w).comp l).const_mul (ρ^2)
  rw [Metric.tendsto_nhds]
  intro ε e
  filter_upwards [chantilly_uniform p h (half_pos e),
    (Metric.tendsto_nhds.mp v) _ (half_pos e)] with n a b
  rw [Real.dist_eq] at b ⊢
  exact (abs_sub_le _ (ρ^2 * targetExcess (M₀ n) f) _).trans_lt
    ((add_lt_add_of_le_of_lt (a _) b).trans_eq (add_halves ε))

theorem chantilly_test (p : DensityList f) (h : ChantillyTable f ρ g)
    (c : ρ ≠ 0) (l : Tendsto M₀ atTop atTop) :
    (∀ ε : ℝ, 0 < ε → ∀ N, ∃ n ≥ N, chantillyScore (M₀ n) (g n) < ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  obtain ⟨μ,w⟩ := common_law
  have t := chantilly_limit p w h l
  rw [← obstruction_zero_iff w]
  constructor
  · intro r
    by_contra v
    have d := lt_of_le_of_ne (obstruction_nonneg w) (Ne.symm v)
    have a : 0 < ρ^2 * obstruction μ := mul_pos (sq_pos_of_ne_zero c) d
    obtain ⟨N,b⟩ := eventually_atTop.1 (t.eventually
      (lt_mem_nhds (show ρ^2 * obstruction μ/2 < ρ^2 * obstruction μ by linarith)))
    obtain ⟨n,k,h₁⟩ := r _ (half_pos a) N
    exact (not_lt.mpr (b n k).le) h₁
  intro v ε e N
  rw [v,mul_zero] at t
  exact ((eventually_ge_atTop N).and (t.eventually (gt_mem_nhds e))).exists

end CollatzConjecture.Ceiling.ParentBinBalance
