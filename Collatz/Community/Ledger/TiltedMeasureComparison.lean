import Collatz.Community.Ledger.LocalDescentLower
import Collatz.Community.Ledger.RetainedRecordBounds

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
# Reciprocal comparison with one or two independently sampled starts

For (3) of n-d6b5035b58. Keep only the positive units, i.e. 3 does
not divide y, that are retained and allowed at the fixed logarithmic
rule with sqrt(3)/2 < C < 1. The allowed set must be closed under
predecessors and contain all nonperiodic sites.

* moreen_error and moreen_zero remove retained multiples of 3,
  simultaneously over every tilt above the fixed slope and every
  destination test allowing the nonperiodic sites.
* tilt_linear and tilt_rectangle compare the finite means to the
  respective sums with weights 1/y and 1/(y z). A test must be in
  [0,1], vanish on excluded sites, and be preserved by first stops
  in each arm. The product error is at most the sum of the two
  exceptional fractions, even for unequal sample lengths.
* tilt_weight and tilt_square pass to the limits for fixed tests.
* tilt_miss applies the scalar result to the density missing 1.
  The list uses only the local plain retention rule in this case.
  Whether a retained site misses 1 remains a global question.

See LocalDescentLower for the common constants. No numerical evaluation
or vanishing of the exceptional reciprocal weight is claimed.
-/

namespace CollatzConjecture.Ceiling.TiltedMeasureComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth GeometricRecordClock TiltedBranchBalance LocalDescentCones LocalDescentLower RetainedRecordBounds
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {W₀ : ℕ → ℕ → Prop}

def MoreenBad (C : ℝ) (x : ℕ) :=
  ∃ (ρ : ℝ) (P : ℕ → Prop) (t : ℕ), C ≤ ρ ∧ BurlapAllows P ∧
    3 ∣ T^[t] x ∧ CamletStay ρ P camletLog (T^[t] x)

lemma moreen_clock (l : 2^(m+r) ≤ x) (h : i ≤ m) : 2^r ≤ T^[i] x := by
  have v : 2^i*2^r ≤ x := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i+r ≤ m+r)).trans l
  exact Nat.le_of_mul_le_mul_left (v.trans (lower_clock x i)) (by positivity)

lemma moreen_control : BurlapControl (1/2) 1 :=
  ⟨by norm_num,by norm_num,by norm_num⟩

def MoreenHigh (r x : ℕ) :=
  BurlapHigh moreen_control (fun v => ¬Cyclic v) r x

lemma moreen_cycle (l : 2^(m+r) ≤ x) (h : Cyclic (T^[m] x)) : MoreenHigh r x := by
  have s : BurlapSlow (1/2) (fun v => ¬Cyclic v) (T^[m] x) := by
    rintro ⟨i,_,_,_,v⟩
    exact v (burlap_cyclic h i)
  have f : burlapDate moreen_control (fun v => ¬Cyclic v) x ≤ m :=
    le_of_not_gt (fun b => burlap_before moreen_control b s)
  exact moreen_clock l f

lemma moreen_move (d : 0 < C) (h : C < 1) (u : C ≤ ρ) (o : 0 < L)
    (t₁ : t < r) (l : 2^(L*r+r) ≤ x) (a : BurlapAllows P)
    (v : CamletStay ρ P camletLog (T^[t] x)) (e : ¬MoreenHigh r x) :
    C^(L*r)*(T^[t] x:ℝ) ≤ T^[L*r] x := by
  have k := orlon_length o r
  have f : 2^(L*r) ≤ x :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right ..)).trans l
  have b : 2^(L*r-t) ≤ T^[t] x := by
    have z := lower_clock x t
    apply Nat.le_of_mul_le_mul_left _ (show 0<(2:ℕ)^t by positivity)
    rw [← pow_add,Nat.add_sub_of_le (by omega : t ≤ L*r)]
    exact f.trans z
  have j : P (T^[L*r] x) := by
    by_contra r₀
    exact e (moreen_cycle l (a _ r₀))
  have g : C^(L*r) ≤ ρ^(L*r-t) := (pow_le_pow_of_le_one d.le h.le (Nat.sub_le ..)).trans
    (pow_le_pow_left₀ d.le u _)
  apply le_of_not_gt
  intro w
  have z := w.trans_le (mul_le_mul_of_nonneg_right g (Nat.cast_nonneg _))
  have m : T^[L*r-t] (T^[t] x) = T^[L*r] x := by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]
  exact v ⟨L*r-t,by omega,Nat.le_log_of_pow_le (by decide : 1 < 2) b,by rwa [m],by rwa [m]⟩

end CollatzConjecture.Ceiling.TiltedMeasureComparison

namespace CollatzConjecture.Ceiling.TiltedMeasureComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth GeometricRecordClock TiltedBranchBalance LocalDescentCones LocalDescentLower RetainedRecordBounds
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {W₀ : ℕ → ℕ → Prop}

lemma moreen_rare (g : TiltSlope C) (h : 2^(L*r) ≤ x)
    (b : C^(L*r)*(T^[t] x:ℝ) ≤ T^[L*r] x) (u : t < r) : TiltRare C L r x := by
  let J := shortcutOddCount (L*r) x
  have a := (shortcut_affine_bounds x (L*r)).2
  rw [odds_count] at a
  have e : (2:ℝ)^(L*r)*T^[L*r] x ≤ 3^J*((x:ℝ)+2^(L*r)) := by exact_mod_cast a
  have m : (2:ℝ)^(L*r) ≤ x := by exact_mod_cast h
  have o : 0 < (x:ℝ) := lt_of_lt_of_le (by positivity) m
  have f : (x:ℝ) ≤ 2^t * T^[t] x := by exact_mod_cast lower_clock x t
  have c := g.pos
  unfold TiltRare
  apply le_of_mul_le_mul_right _ o
  calc
    _ ≤ (2*C)^(L*r)*(2^t*T^[t] x) := mul_le_mul_of_nonneg_left f (by positivity)
    _ = 2^t*(2^(L*r)*(C^(L*r)*T^[t] x)) := by rw [mul_pow];ring
    _ ≤ 2^t*(3^J*((x:ℝ)+2^(L*r))) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left b (by positivity)).trans e) (by positivity)
    _ ≤ 2^t*(3^J*(2*(x:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [m]) (by positivity))
        (by positivity)
    _ = 2^(t+1)*3^J*(x:ℝ) := by rw [pow_succ];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) u)
        (by positivity)) (by positivity)

lemma moreen_cover (g : TiltSlope C) (o : 0 < L) (r N : ℕ) :
    population (MoreenBad C) N ⊆
      population (BurlapMod (2^r) (2^(L*r+r))) N ∪ population (MoreenHigh r) N ∪
      population (TiltRare C L r) N := by
  intro x f
  obtain ⟨m,ρ,P,t,u,a,k,z⟩ := mem_filter.mp f
  by_cases w : BurlapMod (2^r) (2^(L*r+r)) x
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨m,w⟩))
  by_cases i : MoreenHigh r x
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨m,i⟩))
  have p := lt_of_not_ge (fun h => w (Or.inl h))
  have e : t < r := by
    refine lt_of_not_ge fun b => w (Or.inr ?_)
    rw [burlap_multiple k]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ b) _
  have j := moreen_move g.pos g.short u o e p.le a z i
  have d := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right (L*r) r)
  exact mem_union_right _ (mem_filter.mpr ⟨m,moreen_rare g (d.trans p.le) j e⟩)

end CollatzConjecture.Ceiling.TiltedMeasureComparison

namespace CollatzConjecture.Ceiling.TiltedMeasureComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth GeometricRecordClock TiltedBranchBalance LocalDescentCones LocalDescentLower RetainedRecordBounds
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {W₀ : ℕ → ℕ → Prop}

lemma moreen_partial (g : TiltBlock C α L) (u : 2^(L*r) ≤ N) :
    ((population (TiltRare C L r) N).card:ℝ) ≤ 2*N/(2:ℝ)^(6*r) := by
  let m := 2^(L*r)
  have f : population (TiltRare C L r) N ⊆ range (2^(L*r)*(N/m+1)) := by
    intro x h
    exact mem_range.mpr (((mem_Icc.mp (mem_filter.mp h).1).2).trans_lt
      (Nat.lt_mul_div_succ N (by unfold m; positivity : 0 < m)))
  have d := g.rare (r:=r) f (fun x a => (mem_filter.mp a).2)
  have a : m*(N/m+1) ≤ 2*N := by
    rw [mul_add,mul_one,two_mul]
    exact Nat.add_le_add (Nat.mul_div_le ..) u
  rw [le_div_iff₀ (by positivity)]
  exact d.trans (by unfold m at *;exact_mod_cast a)

lemma moreen_total (g : TiltBlock C α L) (u : 2^((L+2)*r) ≤ N)
    (b : ((population (MoreenHigh r) N).card:ℝ) ≤ B*N*(99/100)^r) :
    ((population (MoreenBad C) N).card:ℝ) ≤ (B+4)*N*(99/100)^r := by
  have e : L*r+r+r=(L+2)*r := by ring
  have p := moreen_partial g ((Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : L*r ≤ (L+2)*r)).trans u)
  have m := burlap_mod_count (by positivity : 0 < 2^r) (2^(L*r+r)) N
  push_cast at m
  have a : (2:ℝ)^(L*r+r) ≤ (N:ℝ)/2^r := by
    rw [le_div_iff₀ (by positivity),← pow_add,e]
    exact_mod_cast u
  have z : (N:ℝ)/2^r ≤ N*(99/100:ℝ)^r := by
    rw [div_eq_mul_inv,← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (Nat.cast_nonneg _)
  have j : 2*N/(2:ℝ)^(6*r) ≤ 2*((N:ℝ)/2^r) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have w := (card_le_card (moreen_cover g.toTiltMoment.toTiltSlope g.length r N)).trans
    ((card_union_le ..).trans (Nat.add_le_add (card_union_le ..) le_rfl))
  have d := Nat.cast_le (α:=ℝ) |>.mpr w
  rw [Nat.cast_add,Nat.cast_add] at d
  linarith only [m,p,a,b,z,j,d]

end CollatzConjecture.Ceiling.TiltedMeasureComparison

namespace CollatzConjecture.Ceiling.TiltedMeasureComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth GeometricRecordClock TiltedBranchBalance LocalDescentCones LocalDescentLower RetainedRecordBounds
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {W₀ : ℕ → ℕ → Prop}

/-- Simultaneous over all tilts at least C and all tests which allow
nonperiodic destinations. Even the choice of visit date is free. -/
theorem moreen_error (g : TiltSlope C) :
    ∃ (L : ℕ) (B : ℝ), 0 < L ∧ 0 < B ∧ ∀ r N : ℕ, 2^(L*r) ≤ N →
      ((population (MoreenBad C) N).card:ℝ) ≤ B*N*(99/100)^r := by
  obtain ⟨α,v⟩ := g.moment
  obtain ⟨L,u⟩ := v.block
  obtain ⟨B,h,b⟩ := burlap_tail
  refine ⟨L+2,B+4,by omega,by positivity,?_⟩
  intro r N f
  have a : BurlapAllows (fun v => ¬Cyclic v) := fun _ j => not_not.mp j
  exact moreen_total u f (b le_rfl moreen_control a r N)

theorem moreen_zero (g : TiltSlope C) :
    Tendsto (positiveStartsFraction (MoreenBad C)) atTop (𝓝 0) := by
  obtain ⟨L,B,_,b,h⟩ := moreen_error g
  refine Metric.tendsto_nhds.mpr ?_
  intro ε e
  have u : Tendsto (fun r : ℕ => B*(99/100:ℝ)^r) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 99/100)
        (by norm_num)).const_mul B
  obtain ⟨r,l⟩ := (u.eventually (gt_mem_nhds e)).exists
  filter_upwards [eventually_ge_atTop (2^(L*r)),eventually_gt_atTop 0] with N f p
  rw [Real.dist_eq,sub_zero,← population_rate,abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt ?_ l
  rw [div_le_iff₀ (by positivity : 0 < (N:ℝ)),mul_right_comm B]
  exact h r N f

end CollatzConjecture.Ceiling.TiltedMeasureComparison

namespace CollatzConjecture.Ceiling.TiltedMeasureComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth GeometricRecordClock TiltedBranchBalance LocalDescentCones LocalDescentLower RetainedRecordBounds
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {W₀ : ℕ → ℕ → Prop}

structure TiltRule (P : ℕ → Prop) : Prop where
  allow : BurlapAllows P
  inheritP : ∀ t x, P (T^[t] x) → P x

lemma tilt_plain : TiltRule (fun _ => True) :=
  ⟨fun _ h => False.elim (h trivial),fun _ _ _ => trivial⟩

lemma tilt_transient : TiltRule (fun x => ¬Cyclic x) :=
  ⟨fun _ j => not_not.mp j,fun _ _ h l => h (burlap_cyclic l _)⟩

noncomputable def tiltList (C : ℝ) (P : ℕ → Prop) (N : ℕ) :=
  (Icc 1 N).filter fun y => ¬3 ∣ y ∧ P y ∧ CamletStay C P camletLog y

lemma tilt_list : y ∈ tiltList C P N ↔
    0 < y ∧ y ≤ N ∧ ¬3 ∣ y ∧ P y ∧ CamletStay C P camletLog y := by
  simp only [tiltList,mem_filter,mem_Icc,and_assoc]
  rfl

lemma tilt_list_mono (h : N ≤ M) : tiltList C P N ⊆ tiltList C P M := by
  intro y u
  obtain ⟨a,b,c,d,e⟩ := tilt_list.mp u
  exact tilt_list.mpr ⟨a,b.trans h,c,d,e⟩

lemma tilt_first_pos (u : 0 < x) (v : CamletFirst C P W₀ t x y) : 0 < y := by
  have a := lower_clock x t
  rw [v.endpt] at a
  exact Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at a; omega

lemma tilt_list_iff (g : TiltSlope C) (a : TiltRule P) (u : y ∈ tiltList C P N) :
    DescentCone C y x ↔ ∃ t, CamletFirst C P camletLog t x y := by
  obtain ⟨_,_,_,p,r⟩ := tilt_list.mp u
  have d : ∀ v k, T^[k] v = y → P v :=
    fun v k b => a.inheritP k v (by rwa [b])
  exact exists_congr fun _ => (nainsook_first g.pos g.short d r).symm

lemma tilt_prune (g : TiltSlope C) (a : TiltRule P) (N : ℕ) :
    descentPrune C (tiltList C P N) = tiltList C P N := by
  refine Subset.antisymm (descent_subset ..) ?_
  intro y h
  refine mem_filter.mpr ⟨h,?_⟩
  intro z l e
  obtain ⟨t,v⟩ := (tilt_list_iff g a l).mp e
  have u : CamletFirst C P camletLog 0 y y :=
    ⟨rfl,(tilt_list.mp h).2.2.2.2,fun _ j => False.elim (Nat.not_lt_zero _ j)⟩
  exact (u.unique v).2.le

end CollatzConjecture.Ceiling.TiltedMeasureComparison

namespace CollatzConjecture.Ceiling.TiltedMeasureComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth GeometricRecordClock TiltedBranchBalance LocalDescentCones LocalDescentLower RetainedRecordBounds
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {W₀ : ℕ → ℕ → Prop}

noncomputable def tiltLift (C : ℝ) (P : ℕ → Prop) (N : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  ∑ y ∈ tiltList C P N, if DescentCone C y x then f y else 0

lemma tilt_lift (g : TiltSlope C) (a : TiltRule P) (l : x ∈ Icc 1 N)
    (v : CamletFirst C P camletLog t x y) (f : ℕ → ℝ) :
    tiltLift C P N f x = if ¬3 ∣ y ∧ P y then f y else 0 := by
  obtain ⟨p,h⟩ := mem_Icc.mp l
  have b (z : ℕ) (u : z ∈ tiltList C P N) (e : DescentCone C z x) : y = z := by
    obtain ⟨_,j⟩ := (tilt_list_iff g a u).mp e
    exact (v.unique j).2
  unfold tiltLift
  split
  · rename_i r
    have d := (v.record camlet_log g.pos g.short).start
    have i : y ∈ tiltList C P N := tilt_list.mpr ⟨tilt_first_pos p v,d.trans h,r.1,r.2,v.stop⟩
    rw [sum_eq_single_of_mem y i,ite_eq_left ((tilt_list_iff g a i).mpr ⟨t,v⟩)]
    intro z k j
    exact ite_eq_right (fun m => j (b _ k m).symm)
  rename_i e
  apply sum_eq_zero
  intro z k
  apply ite_eq_right
  intro m
  have r := b z k m
  subst z
  exact e ⟨(tilt_list.mp k).2.2.1,(tilt_list.mp k).2.2.2.1⟩

lemma tilt_lift_sum (C : ℝ) (P : ℕ → Prop) (N : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ Icc 1 N, tiltLift C P N f x) =
    ∑ y ∈ tiltList C P N, ((descentOrigins C N y).card:ℝ)*f y := by
  unfold tiltLift
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro y _
  rw [descentOrigins,← sum_filter,sum_const,nsmul_eq_mul]

lemma tilt_skip (a : TiltRule P) (h : CamletFirst C P camletLog t x y) (p : 3 ∣ y) :
    MoreenBad C x :=
  ⟨C,P,t,le_rfl,a.allow,by rwa [h.endpt],by rw [h.endpt];exact h.stop⟩

end CollatzConjecture.Ceiling.TiltedMeasureComparison

namespace CollatzConjecture.Ceiling.TiltedMeasureComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth GeometricRecordClock TiltedBranchBalance LocalDescentCones LocalDescentLower RetainedRecordBounds
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {W₀ : ℕ → ℕ → Prop}

structure TiltTest (C : ℝ) (P : ℕ → Prop) (f : ℕ → ℝ) : Prop where
  rangeF : ∀ x, 0 ≤ f x ∧ f x ≤ 1
  identity : ∀ t x y, CamletFirst C P camletLog t x y → f x = f y
  allowed : ∀ x, ¬ P x → f x = 0

lemma tilt_test_bounds (g : TiltSlope C) (a : TiltRule P) (h : TiltTest C P f)
    (l : x ∈ Icc 1 N) :
    tiltLift C P N f x ≤ f x ∧ f x ≤ tiltLift C P N f x + flag (MoreenBad C x) := by
  obtain ⟨t,y,v⟩ := camlet_first g.pos g.short P camletLog x
  rw [tilt_lift g a l v,h.identity _ _ _ v]
  have z : 0 ≤ flag (MoreenBad C x) := by unfold flag;split <;> norm_num
  by_cases d : P y
  · by_cases p : 3 ∣ y
    · have r := tilt_skip a v p
      simp only [p,not_true,false_and,ite_false,zero_add,flag,ite_eq_left r]
      exact h.rangeF _
    rw [ite_eq_left (And.intro p d)]
    exact ⟨le_rfl,le_add_of_nonneg_right z⟩
  simp only [d,and_false,ite_false,h.allowed y d,zero_add]
  exact ⟨le_rfl,z⟩

noncomputable def tiltCost (C : ℝ) (P : ℕ → Prop) (N : ℕ) (f : ℕ → ℝ) :=
  ∑ y ∈ tiltList C P N, f y/(y:ℝ)

lemma tilt_weighted (g : TiltSlope C) (a : TiltRule P) (h : TiltTest C P f) (N : ℕ) :
    (∑ y ∈ tiltList C P N, ((descentOrigins C N y).card:ℝ)*f y) ≤ ∑ x ∈ Icc 1 N, f x ∧
    (∑ x ∈ Icc 1 N, f x) ≤
      (∑ y ∈ tiltList C P N, ((descentOrigins C N y).card:ℝ)*f y) +
      (population (MoreenBad C) N).card := by
  rw [← tilt_lift_sum]
  refine ⟨sum_le_sum (fun _ m => (tilt_test_bounds g a h m).1),?_⟩
  refine (sum_le_sum (s:=Icc 1 N) (fun _ m => (tilt_test_bounds g a h m).2)).trans_eq ?_
  simp only [sum_add_distrib,flag,sum_boole,population]

end CollatzConjecture.Ceiling.TiltedMeasureComparison

namespace CollatzConjecture.Ceiling.TiltedMeasureComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth GeometricRecordClock TiltedBranchBalance LocalDescentCones LocalDescentLower RetainedRecordBounds
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {W₀ : ℕ → ℕ → Prop}

lemma tilt_item (v : DescentPrices C X Y) (u : y ∈ tiltList C P N) (b : 0 ≤ W) :
    X*N*(W/(y:ℝ)) ≤ ((descentOrigins C N y).card:ℝ)*W ∧
    ((descentOrigins C N y).card:ℝ)*W ≤ Y*N*(W/(y:ℝ)) := by
  obtain ⟨p,h,z,_⟩ := tilt_list.mp u
  obtain ⟨r,s⟩ := v.price N y p h z
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity),
    le_div_iff₀ (by positivity),mul_right_comm _ W]
  exact ⟨mul_le_mul_of_nonneg_right r b,mul_le_mul_of_nonneg_right s b⟩

lemma tilt_scalar (g : TiltSlope C) (a : TiltRule P) (h : TiltTest C P f)
    (v : DescentPrices C X Y) (N : ℕ) :
    X*N*tiltCost C P N f ≤ ∑ x ∈ Icc 1 N, f x ∧
    (∑ x ∈ Icc 1 N, f x) ≤ Y*N*tiltCost C P N f + (population (MoreenBad C) N).card := by
  obtain ⟨b,e⟩ := tilt_weighted g a h N
  rw [tiltCost,mul_sum,mul_sum]
  exact ⟨(sum_le_sum fun y p => (tilt_item v p (h.rangeF y).1).1).trans b,
    e.trans (add_le_add_left (sum_le_sum fun y p =>
      (tilt_item v p (h.rangeF y).1).2) _)⟩

theorem tilt_linear (g : TiltSlope C) (a : TiltRule P) (h : TiltTest C P f)
    (v : DescentPrices C X Y) (u : 0 < N) :
    X*tiltCost C P N f ≤ (∑ x ∈ Icc 1 N, f x)/(N:ℝ) ∧
    (∑ x ∈ Icc 1 N, f x)/(N:ℝ) ≤ Y*tiltCost C P N f +
      positiveStartsFraction (MoreenBad C) N := by
  obtain ⟨b,e⟩ := tilt_scalar g a h v N
  rw [← population_rate,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),
    add_mul,div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0),mul_right_comm X,mul_right_comm Y]
  exact ⟨b,e⟩

lemma tilt_total (g : TiltSlope C) (a : TiltRule P) (N : ℕ) :
    (∑ y ∈ tiltList C P N, ((descentOrigins C N y).card:ℝ)) ≤ N := by
  rw [← Nat.cast_sum]
  have z := nainsook_sum g.pos g.short (tiltList C P N) N
  rw [tilt_prune g a] at z
  rw [← z]
  apply Nat.cast_le.mpr
  have v : (tiltList C P N).biUnion (descentOrigins C N) ⊆ Icc 1 N := by
    intro x h
    obtain ⟨_,_,p⟩ := mem_biUnion.mp h
    exact (mem_filter.mp p).1
  exact (card_le_card v).trans_eq (by rw [Nat.card_Icc,Nat.add_sub_cancel])

end CollatzConjecture.Ceiling.TiltedMeasureComparison

namespace CollatzConjecture.Ceiling.TiltedMeasureComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth GeometricRecordClock TiltedBranchBalance LocalDescentCones LocalDescentLower RetainedRecordBounds
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {W₀ : ℕ → ℕ → Prop}

variable {F : ℕ → ℕ → ℝ}

structure TiltPair (C : ℝ) (P : ℕ → Prop) (F : ℕ → ℕ → ℝ) : Prop where
  left : ∀ y, TiltTest C P (fun x => F x y)
  right : ∀ x, TiltTest C P (F x)

noncomputable def tiltProduct (C : ℝ) (P : ℕ → Prop) (N M : ℕ) (F : ℕ → ℕ → ℝ) :=
  ∑ y ∈ tiltList C P N, ((descentOrigins C N y).card:ℝ)*
    ∑ z ∈ tiltList C P M, ((descentOrigins C M z).card:ℝ)*F y z

noncomputable def tiltTable (C : ℝ) (P : ℕ → Prop) (N M : ℕ) (F : ℕ → ℕ → ℝ) :=
  ∑ y ∈ tiltList C P N, ∑ z ∈ tiltList C P M, F y z/((y:ℝ)*z)

theorem tilt_product (g : TiltSlope C) (a : TiltRule P) (h : TiltPair C P F)
    (N M : ℕ) :
    tiltProduct C P N M F ≤ (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 M, F x y) ∧
    (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 M, F x y) ≤ tiltProduct C P N M F +
      M*((population (MoreenBad C) N).card:ℝ) + N*((population (MoreenBad C) M).card:ℝ) := by
  let W := fun x => ((descentOrigins C N x).card:ℝ)
  let G := fun x => ∑ y ∈ tiltList C P M, ((descentOrigins C M y).card:ℝ)*F x y
  let D := fun n => ((population (MoreenBad C) n).card:ℝ)
  have f := tilt_total g a N
  have b := sum_le_sum (s:=Icc 1 M) (fun y _ => (tilt_weighted g a (h.left y) N).1)
  have e := sum_le_sum (s:=Icc 1 M) (fun y _ => (tilt_weighted g a (h.left y) N).2)
  rw [sum_comm,sum_comm (s:=Icc 1 M) (t:=Icc 1 N)] at b
  rw [sum_add_distrib,sum_comm,sum_comm (s:=Icc 1 M) (t:=tiltList C P N),
    sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] at e
  have r : (∑ x ∈ tiltList C P N, W x*G x) ≤
      ∑ x ∈ tiltList C P N, W x*∑ y ∈ Icc 1 M, F x y :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (tilt_weighted g a (h.right x) M).1
      (Nat.cast_nonneg _)
  have z : (∑ x ∈ tiltList C P N, W x*∑ y ∈ Icc 1 M, F x y) ≤
      ∑ x ∈ tiltList C P N, W x*(G x+D M) :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (tilt_weighted g a (h.right x) M).2
      (Nat.cast_nonneg _)
  simp only [← mul_sum] at b e
  simp only [mul_add,sum_add_distrib,← sum_mul] at z
  refine ⟨r.trans b,?_⟩
  have u := mul_le_mul_of_nonneg_right f (Nat.cast_nonneg (α:=ℝ) (population (MoreenBad C) M).card)
  refine e.trans ?_
  rw [add_right_comm]
  exact add_le_add_left (z.trans (add_le_add_right u _)) _

end CollatzConjecture.Ceiling.TiltedMeasureComparison

namespace CollatzConjecture.Ceiling.TiltedMeasureComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth GeometricRecordClock TiltedBranchBalance LocalDescentCones LocalDescentLower RetainedRecordBounds
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {F : ℕ → ℕ → ℝ}

variable {W₀ : ℕ → ℕ → Prop}

lemma tilt_joint_item (v : DescentPrices C X Y) (u : y ∈ tiltList C P N)
    (w : z ∈ tiltList C P M) (b : 0 ≤ W) :
    X^2*(N*(M:ℝ))*(W/((y:ℝ)*z)) ≤ ((descentOrigins C N y).card:ℝ)*
      (((descentOrigins C M z).card:ℝ)*W) ∧
    ((descentOrigins C N y).card:ℝ)*(((descentOrigins C M z).card:ℝ)*W) ≤
      Y^2*(N*(M:ℝ))*(W/((y:ℝ)*z)) := by
  obtain ⟨i,j⟩ := tilt_item v w b
  have a := v.lower
  have c := v.upper
  constructor
  · have m := (tilt_item v u (show 0 ≤ X*M*(W/(z:ℝ)) by positivity)).1
    refine le_trans (le_of_eq ?_) (m.trans (mul_le_mul_of_nonneg_left i (Nat.cast_nonneg _)))
    ring
  have m := (tilt_item v u (show 0 ≤ Y*M*(W/(z:ℝ)) by positivity)).2
  exact ((mul_le_mul_of_nonneg_left j (Nat.cast_nonneg _)).trans m).trans_eq (by ring)

lemma tilt_joint_price (v : DescentPrices C X Y) (h : TiltPair C P F)
    (N M : ℕ) :
    X^2*(N*(M:ℝ))*tiltTable C P N M F ≤ tiltProduct C P N M F ∧
    tiltProduct C P N M F ≤ Y^2*(N*(M:ℝ))*tiltTable C P N M F := by
  unfold tiltTable tiltProduct
  simp only [mul_sum]
  constructor
  · exact sum_le_sum fun y p => sum_le_sum fun z q =>
      (tilt_joint_item v p q ((h.right y).rangeF z).1).1
  exact sum_le_sum fun y p => sum_le_sum fun z q =>
    (tilt_joint_item v p q ((h.right y).rangeF z).1).2

end CollatzConjecture.Ceiling.TiltedMeasureComparison

namespace CollatzConjecture.Ceiling.TiltedMeasureComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth GeometricRecordClock TiltedBranchBalance LocalDescentCones LocalDescentLower RetainedRecordBounds
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {F : ℕ → ℕ → ℝ}

variable {W₀ : ℕ → ℕ → Prop}

/-- The same constants and the same two errors work for every test,
including one selected after reading both finite tables. -/
theorem tilt_rectangle (g : TiltSlope C) (a : TiltRule P) (h : TiltPair C P F)
    (v : DescentPrices C X Y) (u : 0 < N) (z : 0 < M) :
    X^2*tiltTable C P N M F ≤ (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 M, F x y)/((N:ℝ)*M) ∧
    (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 M, F x y)/((N:ℝ)*M) ≤
      Y^2*tiltTable C P N M F +
      positiveStartsFraction (MoreenBad C) N + positiveStartsFraction (MoreenBad C) M := by
  obtain ⟨b,e⟩ := tilt_product g a h N M
  obtain ⟨r,s⟩ := tilt_joint_price v h N M
  rw [← population_rate,← population_rate,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · rw [mul_right_comm]
    exact r.trans b
  refine (e.trans (add_le_add_left (add_le_add_left s _) _)).trans_eq ?_
  field_simp

lemma tilt_table_mono (h : TiltPair C P F) (u : N ≤ K) (l : M ≤ L) :
    tiltTable C P N M F ≤ tiltTable C P K L F := by
  have b (x y : ℕ) : 0 ≤ F x y / ((x:ℝ)*y) :=
    div_nonneg ((h.right x).rangeF y).1 (by positivity)
  unfold tiltTable
  refine le_trans (b:=∑ x ∈ tiltList C P N,
      ∑ y ∈ tiltList C P L, F x y/((x:ℝ)*y)) ?_ ?_
  · exact sum_le_sum fun x _ =>
      sum_le_sum_of_subset_of_nonneg (tilt_list_mono l) (fun _ _ _ => b ..)
  exact sum_le_sum_of_subset_of_nonneg (tilt_list_mono u)
    (fun _ _ _ => sum_nonneg fun _ _ => b ..)

end CollatzConjecture.Ceiling.TiltedMeasureComparison

namespace CollatzConjecture.Ceiling.TiltedMeasureComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth GeometricRecordClock TiltedBranchBalance LocalDescentCones LocalDescentLower RetainedRecordBounds
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {W₀ : ℕ → ℕ → Prop}

lemma tilt_transfer (p : 0 < X) (m : Monotone w) (a : Tendsto f atTop (𝓝 Z))
    (e : Tendsto F atTop (𝓝 0))
    (b : ∀ n : ℕ, 0 < n → X*w n ≤ f n ∧ f n ≤ Y*w n+F n) :
    Tendsto w atTop (𝓝 (⨆ i, w i)) ∧ X*(⨆ i, w i) ≤ Z ∧ Z ≤ Y*(⨆ i, w i) := by
  have t : BddAbove (Set.range w) := by
    refine ⟨Z/X,?_⟩
    rintro _ ⟨n,rfl⟩
    rw [le_div_iff₀ p,mul_comm]
    refine ge_of_tendsto a ?_
    filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop n] with i u v
    exact (mul_le_mul_of_nonneg_left (m v) p.le).trans (b i u).1
  have h := tendsto_atTop_ciSup m t
  refine ⟨h,le_of_tendsto_of_tendsto (h.const_mul X) a ?_,?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n u
    exact (b n u).1
  have d := (h.const_mul Y).add e
  rw [add_zero] at d
  refine le_of_tendsto_of_tendsto a d ?_
  filter_upwards [eventually_gt_atTop 0] with n u
  exact (b n u).2

lemma tilt_cost_mono (h : TiltTest C P f) :
    Monotone (fun N => tiltCost C P N f) := by
  intro i j u
  exact sum_le_sum_of_subset_of_nonneg (tilt_list_mono u)
    (fun x _ _ => div_nonneg (h.rangeF x).1 (Nat.cast_nonneg x))

noncomputable def tiltWeight (C : ℝ) (P : ℕ → Prop) (f : ℕ → ℝ) :=
  ⨆ N, tiltCost C P N f

theorem tilt_weight (g : TiltSlope C) (a : TiltRule P) (h : TiltTest C P f)
    (v : DescentPrices C X Y)
    (l : Tendsto (fun N : ℕ => (∑ x ∈ Icc 1 N, f x)/(N:ℝ)) atTop (𝓝 Z)) :
    Tendsto (fun N => tiltCost C P N f) atTop (𝓝 (tiltWeight C P f)) ∧
    X*tiltWeight C P f ≤ Z ∧ Z ≤ Y*tiltWeight C P f :=
  tilt_transfer v.lower (tilt_cost_mono h) l (moreen_zero g) (fun _ u => tilt_linear g a h v u)

end CollatzConjecture.Ceiling.TiltedMeasureComparison

namespace CollatzConjecture.Ceiling.TiltedMeasureComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth GeometricRecordClock TiltedBranchBalance LocalDescentCones LocalDescentLower RetainedRecordBounds
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {F : ℕ → ℕ → ℝ}

variable {W₀ : ℕ → ℕ → Prop}

noncomputable def tiltSquare (C : ℝ) (P : ℕ → Prop) (F : ℕ → ℕ → ℝ) :=
  ⨆ N, tiltTable C P N N F

/-- Two-sided comparison for any pair test with a limiting square mean.
Truncation in the reciprocal sum uses the actual endpoint labels. -/
theorem tilt_square (g : TiltSlope C) (a : TiltRule P) (h : TiltPair C P F)
    (v : DescentPrices C X Y)
    (l : Tendsto (fun N : ℕ => (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, F x y)/((N:ℝ)*N))
      atTop (𝓝 Z)) :
    Tendsto (fun N => tiltTable C P N N F) atTop (𝓝 (tiltSquare C P F)) ∧
    X^2*tiltSquare C P F ≤ Z ∧ Z ≤ Y^2*tiltSquare C P F := by
  have b := moreen_zero g
  have e := b.add b
  rw [zero_add] at e
  have p := v.lower
  refine tilt_transfer (by positivity : 0 < X^2)
    (show Monotone (fun N => tiltTable C P N N F) from
      fun _ _ i => tilt_table_mono h i i) l e ?_
  intro n u
  simpa only [add_assoc] using tilt_rectangle g a h v u u

end CollatzConjecture.Ceiling.TiltedMeasureComparison

namespace CollatzConjecture.Ceiling.TiltedMeasureComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors RareOctaveFlux CommonSetClockLaw PassageCount UniformPassagePower ComponentContrast AnyDateVisit SparseNonperiodicCover SelectedLandingRates CommonOrbitTwentieth GeometricRecordClock TiltedBranchBalance LocalDescentCones LocalDescentLower RetainedRecordBounds
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {W₀ : ℕ → ℕ → Prop}

noncomputable def tiltMiss (x : ℕ) := flag (¬ ReachesOne x)

lemma tilt_miss_test (C : ℝ) : TiltTest C (fun _ => True) tiltMiss := by
  refine ⟨?_,?_,fun _ l => False.elim (l trivial)⟩
  · intro x
    unfold tiltMiss flag
    split <;> norm_num
  intro t x y v
  have b : ReachesOne x ↔ ReachesOne y := by
    rw [← v.endpt]
    exact shortcut_one x t
  rw [tiltMiss,tiltMiss,b]

lemma tilt_miss_mean (l : Tendsto basinOneFraction atTop (𝓝 Z)) :
    Tendsto (fun N : ℕ => (∑ x ∈ Icc 1 N, tiltMiss x)/(N:ℝ)) atTop (𝓝 (1-Z)) := by
  have t : Tendsto badStartFraction atTop (𝓝 (1-Z)) := by
    refine (l.const_sub 1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n a
    exact sub_eq_of_eq_add (by rw [add_comm,basinOneFraction_add_badStartFraction a])
  refine t.congr fun N => ?_
  rw [badStartFraction,← population_rate,population,← sum_boole]
  congr 1


theorem tilt_miss (s : Real.sqrt 3/2 < C) (p : C < 1)
    (v : DescentPrices C X Y) (l : Tendsto basinOneFraction atTop (𝓝 Z)) :
    Tendsto (fun N => tiltCost C (fun _ => True) N tiltMiss) atTop
      (𝓝 (tiltWeight C (fun _ => True) tiltMiss)) ∧
    X*tiltWeight C (fun _ => True) tiltMiss ≤ 1-Z ∧
    1-Z ≤ Y*tiltWeight C (fun _ => True) tiltMiss :=
  tilt_weight (tilt_slope s p) tilt_plain (tilt_miss_test C) v (tilt_miss_mean l)

end CollatzConjecture.Ceiling.TiltedMeasureComparison
