import Collatz.Community.Ledger.MovingOddLevels
import Collatz.Community.Ledger.BulkComponentLaw
import Collatz.Community.Ledger.SparseNonperiodicCover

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
# Summing over eventual components at a moving threshold

Use the distribution of true component minima from BulkComponentLaw,
the list from SparseNonperiodicCover and the increasing visit densities
from MovingOddLevels. Let p_a = ridgeMass a and Q=2^(20*j).

* coriander_mass. On every unbounded orbit, dahliaMass f x is
  exactly p_(ridgeRoot x). For any fixed depth of the sparse
  list, once the path is sufficiently far along, every member of
  that list with the same component minimum has joined the path.
* coriander_weak, coriander_sqrt. Uniformly in j and the finite
  set of component minima, each of the following sums is O(2^(19*j)):
  sum min(Q p_a,1), and sum min(Q p_a,sqrt(Q p_a)).
  The first uses at most 2^(19*j) components on the sparse list,
  with the rest of total mass at most C/2^j. For the second,
  changing j to j+1 multiplies each large term by just 2^10.
  The first sum pays for small terms and 2^10 is below 2^19.

The component bounds include cycles and unbounded paths. No claim
that only one component exists.
-/

namespace CollatzConjecture.Ceiling.ClippedComponentMass
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux MovingOddLevels BulkComponentLaw SparseNonperiodicCover RayAccounting MaximalOccupation SquareRootClock CommonOrbitTwentieth ComponentContrast DiagonalVisibility OddTableSquare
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

open Erdos1135.Tao Erdos1135.ND.PositiveDensity



lemma coriander_density (a : ℕ) :
    Tendsto (positiveStartsFraction (fun x => ridgeRoot x = a)) atTop (𝓝 (ridgeMass a)) := by
  let P := fun x => ridgeRoot x = a
  have p : ClosedUnderSteps P := (ridge_stable a).short
  obtain ⟨d,w⟩ := p.density
  have r : Calm P :=
    late_shift (fun _ => (flag_bounds _).1) (fun _ => (flag_bounds _).2) 0
      (fun x _ => congrArg flag (propext (p x).symm))
  have g : d = ridgeMass a := tendsto_nhds_unique (calm_density r w).2.2 (ridge_density a).2.2
  rwa [← g]

lemma coriander_roots (A : Finset ℕ) :
    Tendsto (positiveStartsFraction (fun x => ridgeRoot x ∈ A)) atTop
      (𝓝 (∑ a ∈ A, ridgeMass a)) := by
  refine (tendsto_finsetSum
    (f:=fun a => positiveStartsFraction (fun x => ridgeRoot x = a))
    A (fun a _ => coriander_density a)).congr fun N => ?_
  simp only [← population_rate, population]
  simp only [← sum_boole]
  rw [← sum_div,sum_comm]
  congr 1
  refine sum_congr rfl ?_
  intro x _
  by_cases q : ridgeRoot x ∈ A
  · rw [sum_eq_single_of_mem _ q,ite_eq_left q,ite_eq_left rfl]
    intro b _ h
    exact ite_eq_right (Ne.symm h)
  rw [ite_eq_right q]
  refine sum_eq_zero ?_
  intro b v
  exact ite_eq_right (show ridgeRoot x ≠ b from fun l => q (l.symm ▸ v))

end CollatzConjecture.Ceiling.ClippedComponentMass

namespace CollatzConjecture.Ceiling.ClippedComponentMass
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux MovingOddLevels BulkComponentLaw SparseNonperiodicCover RayAccounting MaximalOccupation SquareRootClock CommonOrbitTwentieth ComponentContrast DiagonalVisibility OddTableSquare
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

open Erdos1135.Tao Erdos1135.ND.PositiveDensity



def CorianderList (B : ℝ) (j : ℕ) (S : Finset ℕ) :=
  S.card ≤ 2^(19*j) ∧ ∀ᶠ N : ℕ in atTop,
    positiveStartsFraction (fun x => ¬∃ a ∈ S, reachesTarget a x) N ≤ B/2^j

theorem coriander_cover : ∃ B : ℝ, 0 < B ∧
    ∀ j : ℕ, ∃ S : Finset ℕ, CorianderList B j S := by
  obtain ⟨B,h,v⟩ := vale_list
  obtain ⟨m,r⟩ := eventually_atTop.mp v
  refine ⟨max B (2^m),by positivity,?_⟩
  intro j
  by_cases u : m ≤ j
  · obtain ⟨S,t,_,g⟩ := r j u
    refine ⟨S,by exact_mod_cast t,?_⟩
    filter_upwards [eventually_ge_atTop (cragH j)] with N l
    exact (g N l).trans (div_le_div_of_nonneg_right (le_max_left ..) (by positivity))
  refine ⟨∅,by simp,Eventually.of_forall fun N => (prob_le N _).trans ?_⟩
  rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^j),one_mul]
  exact le_max_of_le_right (pow_le_pow_right₀ (by norm_num) (le_of_not_ge u))

lemma coriander_tail (w : CorianderList C j S) (v : Disjoint A (S.image ridgeRoot)) :
    ∑ a ∈ A, ridgeMass a ≤ C/2^j := by
  refine le_of_tendsto (coriander_roots A) ?_
  filter_upwards [w.2] with N g
  refine le_trans ?_ g
  rw [← total_norm,← total_norm]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro x _
  by_cases l : ridgeRoot x ∈ A
  · have m : ¬∃ a ∈ S, reachesTarget a x := by
      rintro ⟨y,q,h⟩
      exact disjoint_left.mp v l (mem_image.mpr ⟨y,q,(ridge_same (same_ancestor h)).symm⟩)
    rw [flag_yes m]
    exact (flag_bounds _).2
  rw [flag_no l]
  exact (flag_bounds _).1

end CollatzConjecture.Ceiling.ClippedComponentMass

namespace CollatzConjecture.Ceiling.ClippedComponentMass
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux MovingOddLevels BulkComponentLaw SparseNonperiodicCover RayAccounting MaximalOccupation SquareRootClock CommonOrbitTwentieth ComponentContrast DiagonalVisibility OddTableSquare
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

open Erdos1135.Tao Erdos1135.ND.PositiveDensity



lemma coriander_clip (w : CorianderList C j S) (A : Finset ℕ) {Q : ℝ} (p : 0 ≤ Q) :
    ∑ a ∈ A, min (Q*ridgeMass a) 1 ≤ (2:ℝ)^(19*j)+Q*(C/2^j) := by
  let G := S.image ridgeRoot
  let F := A.filter (· ∈ G)
  have f : F ⊆ G := fun _ h => (mem_filter.mp h).2
  have v : Disjoint (A.filter (· ∉ G)) G :=
    disjoint_left.mpr fun _ h => (mem_filter.mp h).2
  rw [← sum_filter_add_sum_filter_not A (· ∈ G)]
  refine add_le_add ?_ ?_
  · have g := ((card_le_card f).trans card_image_le).trans w.1
    refine le_trans (sum_le_sum (fun a (_ : a ∈ F) => min_le_right (Q*ridgeMass a) 1)) ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast g
  · have h := mul_le_mul_of_nonneg_left (coriander_tail w v) p
    rw [mul_sum] at h
    exact le_trans (sum_le_sum fun _ _ => min_le_left _ _) h

theorem coriander_weak : ∃ B : ℝ, 0 < B ∧ ∀ (j : ℕ) (A : Finset ℕ),
    ∑ a ∈ A, min ((2:ℝ)^(20*j)*ridgeMass a) 1 ≤ B*2^(19*j) := by
  obtain ⟨C,p,b⟩ := coriander_cover
  refine ⟨1+C,by positivity,?_⟩
  intro j A
  obtain ⟨S,h⟩ := b j
  refine (coriander_clip h A (show (0:ℝ) ≤ 2^(20*j) by positivity)).trans_eq ?_
  rw [show 20*j=19*j+j by omega,pow_add]
  field_simp

end CollatzConjecture.Ceiling.ClippedComponentMass

namespace CollatzConjecture.Ceiling.ClippedComponentMass
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux MovingOddLevels BulkComponentLaw SparseNonperiodicCover RayAccounting MaximalOccupation SquareRootClock CommonOrbitTwentieth ComponentContrast DiagonalVisibility OddTableSquare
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

open Erdos1135.Tao Erdos1135.ND.PositiveDensity



noncomputable def corianderRoot (z : ℝ) := min z (Real.sqrt z)

lemma coriander_step (z : ℝ) (p : 0 ≤ z) :
    corianderRoot (2^20*z) ≤ 2^10*corianderRoot z + 2^20*min z 1 := by
  by_cases a : z ≤ 1
  · have g : z ≤ Real.sqrt z := Real.le_sqrt_of_sq_le (by nlinarith only [p,a])
    rw [corianderRoot,corianderRoot,min_eq_left g,min_eq_left a]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left (by positivity))
  have g : Real.sqrt z ≤ z := Real.sqrt_le_iff.mpr ⟨p,by nlinarith only [a]⟩
  have r : Real.sqrt (2^20*z) = 2^10*Real.sqrt z := by
    rw [show (2:ℝ)^20 = (2^10)^2 by norm_num,Real.sqrt_mul
      (sq_nonneg _),Real.sqrt_sq (by norm_num)]
  rw [corianderRoot,corianderRoot,min_eq_right g,min_eq_right (not_le.mp a).le]
  exact ((min_le_right ..).trans_eq r).trans (le_add_of_nonneg_right (by positivity))

theorem coriander_sqrt : ∃ B : ℝ, 0 < B ∧ ∀ (j : ℕ) (A : Finset ℕ),
    ∑ a ∈ A, corianderRoot ((2:ℝ)^(20*j)*ridgeMass a) ≤ B*2^(19*j) := by
  obtain ⟨C,p,g⟩ := coriander_weak
  refine ⟨1+4*C,by positivity,?_⟩
  intro j A
  induction j with
  | zero =>
    simp only [Nat.mul_zero,pow_zero,one_mul,mul_one]
    exact (sum_le_sum (fun a (_ : a ∈ A) => min_le_left (ridgeMass a) (Real.sqrt (ridgeMass a)))).trans
      ((ridge_le_one A).trans (le_add_of_nonneg_right (by positivity)))
  | succ j ih =>
    simp only [Nat.mul_succ,add_comm (20*j) 20,pow_add,mul_assoc]
    have w := sum_le_sum (fun a (_ : a ∈ A) =>
      coriander_step ((2:ℝ)^(20*j)*ridgeMass a)
        (mul_nonneg (by positivity) (ridge_mass a).1))
    rw [sum_add_distrib,← mul_sum,← mul_sum] at w
    refine (w.trans (add_le_add (mul_le_mul_of_nonneg_left ih (by positivity))
      (mul_le_mul_of_nonneg_left (g j A) (by positivity)))).trans ?_
    have r : (0:ℝ) ≤ 2^(19*j) := by positivity
    linarith only [r, mul_nonneg p.le r]

end CollatzConjecture.Ceiling.ClippedComponentMass

namespace CollatzConjecture.Ceiling.ClippedComponentMass
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux MovingOddLevels BulkComponentLaw SparseNonperiodicCover RayAccounting MaximalOccupation SquareRootClock CommonOrbitTwentieth ComponentContrast DiagonalVisibility OddTableSquare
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

open Erdos1135.Tao Erdos1135.ND.PositiveDensity



lemma coriander_visit (p : DensityList f) (x : ℕ) :
    dahliaMass f x ≤ ridgeMass (ridgeRoot x) := by
  refine le_of_tendsto' (dahlia_density p x) fun t => ?_
  refine le_of_tendsto_of_tendsto' (p _) (coriander_density _) fun N => ?_
  change positiveStartsFraction (reachesTarget (oddAdvance^[t] x)) N ≤ _
  rw [← total_norm,← total_norm]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro z _
  by_cases u : reachesTarget (oddAdvance^[t] x) z
  · rw [flag_yes (ridge_same ((same_ancestor u).trans
      (same_ancestor (clock_reach odd_advance_clock x t)).symm))]
    exact (flag_bounds _).2
  rw [flag_no u]
  exact (flag_bounds _).1

lemma coriander_path (v : ¬Bounded x) (g : ridgeRoot x = ridgeRoot y) :
    ∃ i j : ℕ, oddAdvance^[i] x = oddAdvance^[j] y :=
  odd_advance_clock.meets (common_infinite.mpr ⟨ridge_equal.mp g,v⟩)

lemma coriander_event (v : ¬Bounded x) (S : Finset ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ z, ridgeRoot z = ridgeRoot x →
      (∃ a ∈ S, reachesTarget a z) → reachesTarget (oddAdvance^[t] x) z := by
  have g : ∀ᶠ t : ℕ in atTop, ∀ a ∈ S, ridgeRoot x = ridgeRoot a →
      reachesTarget (oddAdvance^[t] x) a := by
    refine (eventually_all_finset _).mpr fun a _ => ?_
    by_cases h : ridgeRoot x = ridgeRoot a
    · obtain ⟨i,j,e⟩ := coriander_path v h
      filter_upwards [eventually_ge_atTop i] with t l _
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [add_comm,Function.iterate_add_apply,e,← Function.iterate_add_apply]
      exact clock_reach odd_advance_clock a _
    exact Eventually.of_forall fun _ p => (h p).elim
  filter_upwards [g] with t b z q p
  obtain ⟨a,r,u⟩ := p
  exact follows u (b a r (q.symm.trans (ridge_same (same_ancestor u))))

end CollatzConjecture.Ceiling.ClippedComponentMass

namespace CollatzConjecture.Ceiling.ClippedComponentMass
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux MovingOddLevels BulkComponentLaw SparseNonperiodicCover RayAccounting MaximalOccupation SquareRootClock CommonOrbitTwentieth ComponentContrast DiagonalVisibility OddTableSquare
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

open Erdos1135.Tao Erdos1135.ND.PositiveDensity



lemma coriander_reverse (p : DensityList f) (v : ¬Bounded x) (w : CorianderList C j S) :
    ridgeMass (ridgeRoot x) ≤ dahliaMass f x + C/2^j := by
  obtain ⟨t,r⟩ := (coriander_event v S).exists
  refine le_trans ?_ (add_le_add_left (dahlia_bound p x t) (C/2^j))
  refine le_of_tendsto_of_tendsto (coriander_density _) ((p _).add_const _) ?_
  filter_upwards [w.2] with N g
  refine le_trans ?_ (add_le_add_right g _)
  change positiveStartsFraction _ N ≤
    positiveStartsFraction (reachesTarget (oddAdvance^[t] x)) N + _
  simp only [← total_norm,← add_div,total,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro z _
  by_cases q : ridgeRoot z = ridgeRoot x
  · by_cases h : ∃ a ∈ S, reachesTarget a z
    · rw [flag_yes (r z q h)]
      exact (flag_bounds _).2.trans (le_add_of_nonneg_right (flag_bounds _).1)
    rw [flag_yes h]
    exact (flag_bounds _).2.trans (le_add_of_nonneg_left (flag_bounds _).1)
  rw [flag_no q]
  exact add_nonneg (flag_bounds _).1 (flag_bounds _).1

theorem coriander_mass (p : DensityList f) (v : ¬Bounded x) :
    dahliaMass f x = ridgeMass (ridgeRoot x) := by
  refine le_antisymm (coriander_visit p x) ?_
  obtain ⟨C,_,w⟩ := coriander_cover
  have g : Tendsto (fun j : ℕ => C/(2:ℝ)^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  rw [← add_zero (dahliaMass f x)]
  refine ge_of_tendsto' (g.const_add _) fun j => ?_
  obtain ⟨S,h⟩ := w j
  exact coriander_reverse p v h

end CollatzConjecture.Ceiling.ClippedComponentMass
