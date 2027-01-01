import Collatz.Community.Ledger.OddThresholdGain
import Collatz.Community.Ledger.MedianGenerationBalance
import Collatz.Community.Ledger.PositiveParentTest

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
# A single difference over odd targets for both open steps

The scalar from n-1194cc7722. At m=n+2 start each positive odd x with
3^m*x <= 4^m at weight 1/x. At each of m and m-1 odd advances let t
be the mass at a given odd endpoint greater than 1. Sum t*min(1,t)
over these endpoints. feltScore is the later sum minus the earlier
one, both for the same starts. It is finite and uses no return tests.

* felt_limit. The limit is r^2 times the probability of a shared infinite
  path, plus r times the total density at foreign cycle entrances.
  Here r=log(4/3)/4.
* felt_squares, felt_compare and felt_lower. Squaring the individual
  entrance densities recovers the shared foreign stem probability.
  The limiting score is at least r^2 times the original obstruction.
* felt_upper. An arbitrarily small cofinal upper is equivalent to
  the full Collatz conjecture.
* felt_one_test. Replacing the readout by max(0,t-1) detects precisely
  the cycle obligation. The scalar gets the remaining term from the
  capped square in MedianGenerationBalance.

The upper bound is open. Uses community common-orbit results including
two_doors and the positive_rectangle test.
-/

namespace CollatzConjecture.Ceiling.OddEndpointTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower ParentBalanceReserve CappedParentBalance OddGenerationRows AdjacentGenerationBalance MedianGenerationBalance OddThresholdGain
open RayAccounting (visit_nonneg scale_small)
open FourthLevelFlux (scale scale_pos)
open InwardBalance (other_door)
open PositiveParentTest (opal_no_extra)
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

lemma felt_sole (a : Cyclic z) (u v : ℕ) (h : u ∈ loomDoors z) (k : v ∈ loomDoors z) :
    u = v := by
  obtain ⟨i,m,e,_⟩ := loom_cycle a
  rw [warp_doors m e,mem_erase] at h k
  rcases loom_options z with d|⟨j,_,d⟩
  · rw [d,mem_singleton] at m
    rw [d,mem_singleton] at h
    exact (h.1 (h.2.trans m.symm)).elim
  rw [d,mem_insert,mem_singleton] at m
  rw [d,mem_insert,mem_singleton] at h k
  omega

lemma felt_one (p : DensityList f) (z : ℕ) : loomFee f z ≤ 1 :=
  loom_pack p fun _ m => (mem_filter.mp m).2

lemma felt_cycle (p : DensityList f) (a : Cyclic z) :
    targetBalance f z = - (loomFee f z)^2 := by
  have t : targetBalance f z = -(∑ u ∈ loomDoors z, f u ^ 2) := by
    obtain ⟨i,m,v,_⟩ := loom_cycle a
    rw [targetBalance,warp_doors m v,← sum_erase_add _ _ m,loom_cycle_eq p v (loom_par.mp m)]
    ring
  rw [t,loomFee]
  rcases (loomDoors z).eq_empty_or_nonempty with h|⟨u,h⟩
  · simp [h]
  rw [sum_eq_single_of_mem u h,sum_eq_single_of_mem u h]
  · intro j k d
    exact (d (felt_sole a j u k h)).elim
  intro j k d
  exact (d (felt_sole a j u k h)).elim

lemma felt_off (p : DensityList f) (a : ¬Cyclic z) :
    loomFee f z = 0 ∧ 0 ≤ targetBalance f z := by
  have b : loomDoors z = ∅ := by
    refine filter_false_of_mem fun u h k => a ?_
    have w := k.2
    rw [loom_par.mp h] at w
    exact w
  rw [loomFee,b,sum_empty,targetBalance,weft_equal p a]
  rcases loom_options z with q|⟨j,d,q⟩
  · simp [q]
  rw [q,sum_pair d,sum_pair d]
  exact ⟨rfl,by nlinarith only [mul_nonneg (visit_nonneg p j) (visit_nonneg p (2*z))]⟩

lemma felt_balance (p : DensityList f) (z : ℕ) :
    |targetBalance f z| - targetBalance f z = 2 * loomFee f z ^ 2 := by
  by_cases a : Cyclic z
  · rw [felt_cycle p a,abs_neg,abs_of_nonneg (sq_nonneg _)]
    ring
  obtain ⟨h,b⟩ := felt_off p a
  rw [abs_of_nonneg b,h]
  ring

lemma felt_four (f : ℕ → ℝ) : loomFee f 4 = f 8 := by
  have a : Cyclic 4 := warp_1.forward ⟨1,by decide⟩
  have h : 8 ∈ loomDoors 4 := mem_filter.mpr ⟨loom_par.mpr (by decide),warp_8⟩
  rw [loomFee,sum_eq_single_of_mem 8 h]
  exact fun j k d => (d (felt_sole a j 8 k h)).elim

end CollatzConjecture.Ceiling.OddEndpointTest

namespace CollatzConjecture.Ceiling.OddEndpointTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower ParentBalanceReserve CappedParentBalance OddGenerationRows AdjacentGenerationBalance MedianGenerationBalance OddThresholdGain
open RayAccounting (visit_nonneg scale_small)
open FourthLevelFlux (scale scale_pos)
open InwardBalance (other_door)
open PositiveParentTest (opal_no_extra)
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

noncomputable def feltGate (f : ℕ → ℝ) (z : ℕ) :=
  if z=4 then 0 else loomFee f z

lemma felt_nn (p : DensityList f) (z : ℕ) : 0 ≤ feltGate f z := by
  rw [feltGate]
  split
  · exact le_rfl
  exact loom_fee_nn p z

lemma felt_le (p : DensityList f) (z : ℕ) : feltGate f z ≤ loomFee f z := by
  rw [feltGate]
  split
  · exact loom_fee_nn p z
  exact le_rfl

lemma felt_sum (p : DensityList f) :
    Summable (feltGate f) ∧ (∑' z, feltGate f z) = warpForeign f := by
  refine ⟨Summable.of_nonneg_of_le (felt_nn p) (felt_le p) (loom_fees p),?_⟩
  rw [warpForeign,(loom_fees p).tsum_eq_add_tsum_ite 4,felt_four,add_sub_cancel_left]
  rfl

lemma felt_sq_le (p : DensityList f) (z : ℕ) : feltGate f z^2 ≤ feltGate f z :=
  sq_le (felt_nn p _) ((felt_le p _).trans (felt_one p _))

lemma felt_sq_sum (p : DensityList f) :
    Summable (fun z => loomFee f z^2) := by
  exact Summable.of_nonneg_of_le (fun z => sq_nonneg _)
    (fun z => sq_le (loom_fee_nn p z) (felt_one p z)) (loom_fees p)

lemma felt_all (p : DensityList f) (w : CommonLaw μ) :
    (∑' z, loomFee f z^2) = μ OtherFork + f 8^2 := by
  have a : (∑' z, (|targetBalance f z| - targetBalance f z)) =
      ∑' z, 2 * loomFee f z^2 := tsum_congr fun z => felt_balance p z
  rw [(junco_summable p).tsum_sub (junco_summable p).of_abs,loom_all p w,loom_total p w,
    obstruction,tsum_mul_left] at a
  linarith only [a]

theorem felt_squares (p : DensityList f) (w : CommonLaw μ) :
    Summable (fun z => feltGate f z^2) ∧ (∑' z, feltGate f z^2) = μ OtherFork := by
  refine ⟨Summable.of_nonneg_of_le (fun z => sq_nonneg _) (felt_sq_le p) (felt_sum p).1,?_⟩
  have a := felt_all p w
  rw [(felt_sq_sum p).tsum_eq_add_tsum_ite 4,felt_four,add_comm (μ _)] at a
  refine (tsum_congr fun z => ?_).trans (add_left_cancel a)
  by_cases b : z=4 <;> simp [feltGate,b]

end CollatzConjecture.Ceiling.OddEndpointTest

namespace CollatzConjecture.Ceiling.OddEndpointTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower ParentBalanceReserve CappedParentBalance OddGenerationRows AdjacentGenerationBalance MedianGenerationBalance OddThresholdGain
open RayAccounting (visit_nonneg scale_small)
open FourthLevelFlux (scale scale_pos)
open InwardBalance (other_door)
open PositiveParentTest (opal_no_extra)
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

variable {μ : (Set ℕ → Prop) → ℝ} {V₁ : ℕ → Finset ℕ}

lemma felt_foreign_nn (p : DensityList f) : 0 ≤ warpForeign f := by
  rw [← (felt_sum p).2]
  exact tsum_nonneg (felt_nn p)

theorem felt_foreign (p : DensityList f) (w : CommonLaw μ) :
    μ OtherFork ≤ warpForeign f ∧ (warpForeign f = 0 ↔ μ OtherFork = 0) := by
  have a : μ OtherFork ≤ warpForeign f := by
    rw [← (felt_sum p).2,← (felt_squares p w).2]
    exact Summable.tsum_le_tsum (felt_sq_le p) (felt_squares p w).1 (felt_sum p).1
  refine ⟨a,fun e => le_antisymm (a.trans e.le) (event_nonneg w _),?_⟩
  intro b
  rw [← (felt_sum p).2]
  refine (tsum_congr (g:=fun _ => (0:ℝ)) fun z => ?_).trans tsum_zero
  have s := (felt_squares p w).1.le_tsum z (fun _ _ => sq_nonneg _)
  rw [(felt_squares p w).2,b] at s
  exact sq_eq_zero_iff.mp (le_antisymm s (sq_nonneg _))

noncomputable def feltValue (f : ℕ → ℝ) (μ : (Set ℕ → Prop) → ℝ) (ρ : ℝ) :=
  ρ^2 * μ Set.Infinite + ρ * warpForeign f

theorem felt_compare (p : DensityList f) (w : CommonLaw μ) (r : 0 < ρ) (l : 2*ρ ≤ 1) :
    ρ^2 * obstruction μ ≤ feltValue f μ ρ := by
  rw [feltValue,obstruction,mul_add]
  refine add_le_add le_rfl ?_
  calc
    _ = ρ * (2*ρ*μ OtherFork) := by ring
    _ ≤ ρ * warpForeign f := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (event_nonneg w _) l).trans (felt_foreign p w).1) r.le

theorem felt_zero (p : DensityList f) (w : CommonLaw μ) (r : 0 < ρ) :
    feltValue f μ ρ = 0 ↔ ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  rw [← obstruction_zero_iff w,feltValue,obstruction]
  have i := event_nonneg w Set.Infinite
  have j := event_nonneg w OtherFork
  have b := felt_foreign_nn p
  have u := (felt_foreign p w).2
  rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    add_eq_zero_iff_of_nonneg i (by positivity),
    mul_eq_zero,mul_eq_zero,mul_eq_zero]
  simp [u,r.ne',pow_ne_zero _ r.ne']

end CollatzConjecture.Ceiling.OddEndpointTest

namespace CollatzConjecture.Ceiling.OddEndpointTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower ParentBalanceReserve CappedParentBalance OddGenerationRows AdjacentGenerationBalance MedianGenerationBalance OddThresholdGain
open RayAccounting (visit_nonneg scale_small)
open FourthLevelFlux (scale scale_pos)
open InwardBalance (other_door)
open PositiveParentTest (opal_no_extra)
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

variable {μ : (Set ℕ → Prop) → ℝ} {V₁ : ℕ → Finset ℕ}

theorem felt_test (p : DensityList f) (h : WeftFirst f ρ V₁)
    (r : 0 < ρ) (l : ρ ≤ 1) :
    (∀ ε : ℝ, 0 < ε → ∀ N, ∃ n ≥ N, warpGain warpH (V₁ n) n < ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  obtain ⟨μ,w⟩ := common_law
  have t : Tendsto (fun n => warpGain warpH (V₁ n) n) atTop (𝓝 (feltValue f μ ρ)) :=
    warp_h p w h r l
  rw [← felt_zero p w r]
  constructor
  · intro b
    by_contra v
    have d : 0 ≤ feltValue f μ ρ := add_nonneg
      (mul_nonneg (sq_nonneg _) (event_nonneg w _)) (mul_nonneg r.le (felt_foreign_nn p))
    have a := lt_of_le_of_ne d (Ne.symm v)
    obtain ⟨N,j⟩ := eventually_atTop.1 (t.eventually (lt_mem_nhds (half_lt_self a)))
    obtain ⟨n,k,g⟩ := b _ (half_pos a) N
    exact (not_lt.mpr (j n k).le) g
  intro v ε e N
  rw [v] at t
  exact ((eventually_ge_atTop N).and (t.eventually (gt_mem_nhds e))).exists

noncomputable def feltScore (n : ℕ) := warpGain warpH (silkSample n) n

theorem felt_limit (p : DensityList f) (w : CommonLaw μ) :
    Tendsto feltScore atTop (𝓝 (feltValue f μ (scale/2))) :=
  warp_h p w (silk_first p) (half_pos scale_pos) silk_small

theorem felt_upper :
    (∀ ε : ℝ, 0 < ε → ∀ N, ∃ n ≥ N, feltScore n < ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  obtain ⟨f,p⟩ := density_list
  exact felt_test p (silk_first p) (half_pos scale_pos) silk_small

theorem felt_lower (w : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ n in atTop, (scale/2)^2 * obstruction μ < feltScore n + ε := by
  obtain ⟨f,p⟩ := density_list
  have a := felt_compare p w (half_pos scale_pos) (by linarith only [scale_small])
  have t := (felt_limit p w).add_const ε
  exact t.eventually (lt_mem_nhds (a.trans_lt (lt_add_of_pos_right _ e)))

end CollatzConjecture.Ceiling.OddEndpointTest

namespace CollatzConjecture.Ceiling.OddEndpointTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower ParentBalanceReserve CappedParentBalance OddGenerationRows AdjacentGenerationBalance MedianGenerationBalance OddThresholdGain
open RayAccounting (visit_nonneg scale_small)
open FourthLevelFlux (scale scale_pos)
open InwardBalance (other_door)
open PositiveParentTest (opal_no_extra)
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

variable {τ : ℝ} {μ : (Set ℕ → Prop) → ℝ} {V₁ : ℕ → Finset ℕ}

lemma felt_bad (w : CommonLaw μ) (g : ¬NoNontrivialCycle) : 0 < μ OtherFork := by
  obtain ⟨a,b,r,u,s,v,d,f,q,_⟩ := two_doors g
  by_cases e : a = 8
  · have l : b ≠ 8 := fun t => q (e.trans t.symm)
    exact w.positive_rectangle s v s v fun _ _ i j => other_door.mpr ⟨b,⟨i,j⟩,f,l⟩
  exact w.positive_rectangle r u r u fun _ _ i j => other_door.mpr ⟨a,⟨i,j⟩,d,e⟩

lemma felt_no_other (w : CommonLaw μ) (g : NoNontrivialCycle) : μ OtherFork = 0 := by
  refine tendsto_nhds_unique (w.at_event _) (tendsto_const_nhds.congr fun N => ?_)
  rw [← mean_event,mean,sum_eq_zero,zero_div]
  intro a m
  have b := (mem_Icc.mp (mem_product.mp m).1).1
  exact flag_no (opal_no_extra g b)

theorem felt_cycle_iff (p : DensityList f) :
    warpForeign f = 0 ↔ NoNontrivialCycle := by
  obtain ⟨μ,w⟩ := common_law
  rw [(felt_foreign p w).2]
  exact ⟨fun b => by_contra fun a => (felt_bad w a).ne' b,felt_no_other w⟩

theorem felt_plateau (p : DensityList f) (h : WeftFirst f ρ V₁)
    (r : 0 < ρ) (l : ρ ≤ τ) :
    Tendsto (fun n => warpGain (warpRise τ) (V₁ n) n) atTop (𝓝 0) ↔
      NoNontrivialCycle := by
  have a := warp_plateau p h r l
  rw [← felt_cycle_iff p]
  constructor
  · intro b
    exact (mul_eq_zero.mp (tendsto_nhds_unique a b)).resolve_left r.ne'
  intro b
  rwa [b,mul_zero] at a

theorem felt_one_test :
    Tendsto (fun n => warpGain (warpRise 1) (silkSample n) n) atTop (𝓝 0) ↔
      NoNontrivialCycle := by
  obtain ⟨f,p⟩ := density_list
  exact felt_plateau p (silk_first p) (half_pos scale_pos) silk_small

end CollatzConjecture.Ceiling.OddEndpointTest
