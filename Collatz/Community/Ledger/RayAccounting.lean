import Collatz.Community.Ledger.IntegerEntryTrace
import Collatz.Community.Ledger.LocalVisitTests
import Collatz.Community.Ledger.UniformLandingFloor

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
# Common events, weighted transport, and the first odd moment

Use the community CommonLaw and the first-landing bound of
UniformLandingFloor, based on the project's port of Lech Mazur's work.
No condition on other cycles. See also Matthew Hart n-d9bdcaa9fd and
the occupation discussion summarized by bradley in n-5463709667.

* discount_floor and keptH_floor give one absolute constant c > 0.
  They compare discounted and original mass on all escaping paths
  via the visit increment contributed by the other parent of an odd edge.
* rows_flux applies the signed trit law twice to the full common set.
* balance_positive proves positivity for a decaying nonnegative potential
  with summable charge, without assuming the potential itself summable.
* odd_rate measures an excess over log(3)/2 using one trit depth at a time.
  It is the same signed term netLimit as in IntegerTritTrace.trace_total.

This file provides the input to the odd square comparison. No assertion
that this excess or the square limit vanishes.
-/

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

def Lands (R x : ℕ) : Prop := ∃ a, Land R a x

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

noncomputable def total (N : ℕ) (P : ℕ → Prop) : ℝ := ∑ x ∈ Icc 1 N, flag (P x)

lemma total_all (N : ℕ) : (∑ _x ∈ Icc 1 N, (1:ℝ)) = N := by simp

lemma total_norm (N : ℕ) (P : ℕ → Prop) : total N P / N = positiveStartsFraction P N := by
  have d : Icc 1 N = Ico 1 (N+1) := by
    ext x
    simp only [mem_Icc,mem_Ico]
    omega
  rw [total,d,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp only [flag,sum_boole,positiveStartsFraction,add_comm 1]

lemma total_card (N : ℕ) (P : ℕ → Prop) :
    total N P = ((Icc 1 N).filter P).card := by simp only [total,flag,sum_boole]

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma total_le (N : ℕ) (P : ℕ → Prop) : total N P ≤ N := by
  rw [total_card,Nat.cast_le]
  exact (card_le_card (filter_subset ..)).trans (by simp)

lemma prob_le (N : ℕ) (P : ℕ → Prop) : positiveStartsFraction P N ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl|h
  · simp [positiveStartsFraction]
  rw [← total_norm,div_le_iff₀ (by positivity : (0:ℝ) < N),one_mul]
  exact total_le N P

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A ceiling for the trit tables from ordinary visits

At a nonperiodic target, the two parents contribute disjoint sets of
starts to its unrestricted visit density. This needs no assumption
about periods elsewhere in the graph.
-/

variable {b : ℕ → ℝ} {w : ℕ → ℕ → ℝ} {A : ℝ}

lemma visit_nonneg (p : DensityList b) (x : ℕ) : 0 ≤ b x := by
  apply ge_of_tendsto' (p x)
  intro n
  unfold predecessorFraction positiveStartsFraction
  positivity

lemma visit_along (p : DensityList b) (r : reachesTarget y x) : b x ≤ b y :=
  le_of_tendsto_of_tendsto' (p x) (p y) (fun n =>
    positiveStartsFraction_mono (fun _ q => follows q r) n)

lemma visit_twice (x : ℕ) : reachesTarget x (2*x) :=
  ⟨1,by simp [collatzStep]⟩

lemma visit_exclusive (v : ¬Cyclic z) (d : x ≠ y)
    (u : collatzStep x = z) (t : collatzStep y = z)
    (r : reachesTarget x a) (s : reachesTarget y a) : False := by
  obtain ⟨_,h,g⟩ := ((reach_eventually a x).and (reach_eventually a y)).exists
  rcases inside_order (mem_path.mp (h.mpr r)) (mem_path.mp (g.mpr s)) with e|e
  · exact v (same_successor_cycle e d u t)
  exact v (same_successor_cycle e d.symm t u)

theorem visit_fork (p : DensityList b) (v : ¬ Cyclic z) (d : x ≠ y)
    (u : collatzStep x = z) (t : collatzStep y = z) : b x + b y ≤ b z := by
  refine le_of_tendsto_of_tendsto' ((p x).add (p y)) (p z) fun n => ?_
  change positiveStartsFraction (reachesTarget x) n +
    positiveStartsFraction (reachesTarget y) n ≤ positiveStartsFraction (reachesTarget z) n
  rw [← total_norm,← total_norm,← total_norm,← add_div]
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

lemma double_off (h : ¬ Cyclic y) : ¬ Cyclic (2*y) :=
  fun c => h (c.forward (visit_twice y))

lemma odd_to_parent (e : 2*y = 3*x+1) : collatzStep x = 2*y := by
  have q : ¬ Even x := by rw [Nat.even_iff];omega
  rw [collatzStep,ite_eq_right q,e]

lemma visit_parents (p : DensityList b) (h : ¬Cyclic (2*y)) (e : 2*y = 3*x+1) :
    b (2*(2*y))+b x ≤ b (2*y) :=
  visit_fork p h (by omega)
    (by simp [collatzStep]) (odd_to_parent e)

lemma cell_to_visit (p : DensityList b) (c : CellLaw w) (R x : ℕ) : w R x ≤ b x :=
  le_of_tendsto_of_tendsto' (c R x) (p x) (fun n =>
    positiveStartsFraction_mono (fun _ q => (firstOddLanding_some_spec q).2.2) n)

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {b : ℕ → ℝ}

lemma density_ceiling (p : DensityList b) (a : ℕ) : b a ≤ 1 :=
  le_of_tendsto' (p a) (fun n => prob_le n _)

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

noncomputable def weight (R : ℕ) (v : ℕ → ℝ) : ℝ := ∑ a ∈ range (R+1), v a

lemma lands_sum (R x : ℕ) :
    flag (Lands R x) = ∑ a ∈ range (R+1), flag (Land R a x) := by
  by_cases g : Lands R x
  · rw [flag_yes g]
    obtain ⟨a,p⟩ := g
    have m := mem_range.mpr (Nat.lt_succ_of_le (firstOddLanding_some_spec p).1)
    rw [sum_eq_single_of_mem a m,flag_yes p]
    exact fun b _ d => flag_no (fun r => d (r.unique p))
  rw [flag_no g]
  exact (sum_eq_zero (fun a _ => flag_no fun p => g ⟨a,p⟩)).symm

lemma weight_sample (R N : ℕ) : total N (Lands R) / N = weight R (cell R N) := by
  simp only [total,lands_sum]
  rw [sum_comm,sum_div,weight]
  exact sum_congr rfl fun a _ => total_norm N (Land R a)

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma exceptional_sum {E : Finset (ℕ × ℕ)} {f : ℕ × ℕ → ℝ}
    (l : ∀ t, f t ≤ 1) (g : ∀ t ∈ square N, t ∉ E → f t = 0) :
    (∑ t ∈ square N, f t) ≤ E.card := by
  rw [← sum_subset (inter_subset_left (s₂:=E)) (fun t h m =>
    g t h (fun e => m (mem_inter.mpr ⟨h,e⟩)))]
  exact (sum_le_sum (fun t _ => l t)).trans (by
    simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_le]
    exact card_le_card inter_subset_right)

lemma tail_sample {E : Finset (ℕ × ℕ)} {ε : ℝ} (n : 0 < N)
    (u : (E.card:ℝ) ≤ ε*(N:ℝ)^2)
    (h : ∀ t ∈ square N, t ∉ E → CutPair R R t.1 t.2) :
    1 - weight R (cell R N) ≤ ε := by
  have z : (0:ℝ) < N := by positivity
  · have a : ∑ t ∈ square N, (1 - flag (Lands R t.1)) * (1:ℝ) ≤ ε*(N:ℝ)^2 := by
      refine (exceptional_sum (E:=E) (fun t => ?_) (fun t m q => ?_)).trans u
      · rw [mul_one]
        exact sub_le_self _ (flag_bounds _).1
      rw [flag_yes (show Lands R t.1 from by obtain ⟨_,_,a,_⟩ := h t m q;exact ⟨_,a⟩),sub_self,zero_mul]
    rw [← square_product (fun x => 1 - flag (Lands R x)) (fun _ => 1),sum_sub_distrib,
      total_all] at a
    rw [← weight_sample]
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos z)).mp
    unfold total
    exact le_trans (le_of_eq (by field_simp)) a

theorem tail_joint (ε : ℝ) (he : 0 < ε) : ∃ L : ℕ, ∀ R ≥ L, ∀ N ≥ L,
    1 - weight R (cell R N) ≤ ε := by
  obtain ⟨B,h⟩ := common_tails ε he
  refine ⟨B+1,fun R r N n => ?_⟩
  obtain ⟨E,u,g⟩ := h N (by omega)
  refine tail_sample (by omega) u (fun t m q => ?_)
  obtain ⟨a,b⟩ := mem_product.mp m
  exact g _ a _ b q R (by omega) R (by omega)

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## The two arguments of a common-event question

A class event is unchanged on deleting any two prefixes.
Each row has a limiting probability given by the signed trit law.
Only this property of the event is used here.
-/

noncomputable def rowAt (Q : Set ℕ → Prop) (n x : ℕ) :=
  positiveStartsFraction (fun y => Q (Common x y)) n

noncomputable def rowValue (Q : Set ℕ → Prop) (x : ℕ) :=
  signedBill (fun y => Q (Common x y)) / scale

noncomputable def sampleOf (f : ℕ → ℝ) (n : ℕ) :=
  (∑ x ∈ Icc 1 n, f x)/(n:ℝ)

variable {Q : Set ℕ → Prop} {d : ℝ} {f : ℕ → ℝ}

lemma sampleOf_limit (g : Tendsto (Av f) atTop (𝓝 d)) :
    Tendsto (sampleOf f) atTop (𝓝 d) := by
  have a := scaled_sum g 1 (by decide)
  simp only [Nat.div_one,Nat.cast_one,div_one,mul_one] at a
  have c : Tendsto (fun n : ℕ => f 0 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := a.sub c
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  have e : Icc 1 n = Ico 1 (n+1) := by ext; simp
  rw [sampleOf,e,sum_Ico_eq_sum_range,← sub_div,sum_range_succ',add_sub_cancel_right]
  simp [add_comm 1]

lemma rowAt_bounds (Q : Set ℕ → Prop) (n x : ℕ) : 0 ≤ rowAt Q n x ∧ rowAt Q n x ≤ 1 :=
  ⟨by unfold rowAt positiveStartsFraction;positivity,prob_le _ _⟩

lemma rowAt_limit (e : ClassEvent Q) (x : ℕ) :
    Tendsto (fun n => rowAt Q n x) atTop (𝓝 (rowValue Q x)) := by
  have g : ∀ y, Q (Common x (T y)) ↔ Q (Common x y) :=
    fun y => (e (show reachesTarget x x from ⟨0,rfl⟩) (T_collatz y)).symm
  obtain ⟨d,v,_⟩ := odd_limit (P:=fun y => Q (Common x y))
    (fun y => by simpa only [T_even] using (g (2*y)).symm) 0 (fun y _ => g y)
  rw [rowValue,signedBill,invariant_formula g v,mul_div_cancel_left₀ _ scale_pos.ne']
  exact v

lemma rowValue_bounds (e : ClassEvent Q) (x : ℕ) :
    0 ≤ rowValue Q x ∧ rowValue Q x ≤ 1 :=
  ⟨ge_of_tendsto' (rowAt_limit e x) (fun n => (rowAt_bounds Q n x).1),
   le_of_tendsto' (rowAt_limit e x) (fun n => (rowAt_bounds Q n x).2)⟩

lemma rowAt_move (e : ClassEvent Q) (r : reachesTarget a x) (n : ℕ) :
    rowAt Q n x = rowAt Q n a := by
  unfold rowAt
  have q : (fun y => Q (Common x y)) = fun y => Q (Common a y) :=
    funext fun y => propext (e r (show reachesTarget y y from ⟨0,rfl⟩))
  rw [q]

lemma rowValue_move (e : ClassEvent Q) (r : reachesTarget a x) :
    rowValue Q x = rowValue Q a :=
  tendsto_nhds_unique ((rowAt_limit e x).congr (rowAt_move e r)) (rowAt_limit e a)

theorem sample_rows (Q : Set ℕ → Prop) (n : ℕ) :
    sampleOf (rowAt Q n) n = observation n Q := by
  have e : Icc 1 n = Ico 1 (n+1) := by ext; simp
  rw [sampleOf,e,sum_Ico_eq_sum_range,observation]
  simp only [Nat.add_sub_cancel,add_comm 1,rowAt,pairFraction]

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A triangular array of row averages

Any fixed family of low landing labels sees simultaneous convergence
of its rows. The remaining starts have arbitrarily small total weight.
-/

variable {Q : Set ℕ → Prop} {ε : ℝ} {μ : (Set ℕ → Prop) → ℝ}

lemma common_sample_error (e : ClassEvent Q) (h : 0 < N) (s : 0 < ε)
    (r : ∀ x ≤ R, |rowAt Q N x-rowValue Q x| < ε) :
    |observation N Q - sampleOf (rowValue Q) N| ≤ ε+1-weight R (cell R N) := by
  have b (x : ℕ) :
      |rowAt Q N x-rowValue Q x| ≤ ε+1-flag (Lands R x) := by
    by_cases q : Lands R x
    · obtain ⟨a,p⟩ := q
      obtain ⟨v,_,u⟩ := firstOddLanding_some_spec p
      rw [flag_yes (show Lands R x from ⟨a,p⟩),add_sub_cancel_right,
        rowAt_move e u,rowValue_move e u]
      exact (r a v).le
    rw [flag_no q,sub_zero,abs_le]
    constructor <;> linarith [(rowAt_bounds Q N x).1,(rowAt_bounds Q N x).2,
      (rowValue_bounds e x).1,(rowValue_bounds e x).2]
  rw [← sample_rows,sampleOf,sampleOf,← sub_div,abs_div,← sum_sub_distrib,
    abs_of_nonneg (show (0:ℝ) ≤ N by positivity)]
  have l : (0:ℝ) < N := by positivity
  have t := (abs_sum_le_sum_abs (fun x => rowAt Q N x-rowValue Q x) (Icc 1 N)).trans
    (sum_le_sum (s:=Icc 1 N) fun x _ => b x)
  refine (div_le_div_of_nonneg_right t l.le).trans ?_
  rw [sum_sub_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,sub_div,
    mul_div_cancel_left₀ _ l.ne',← weight_sample]
  exact le_rfl

theorem common_row_limit (g : CommonLaw μ) (e : ClassEvent Q) :
    Tendsto (sampleOf (rowValue Q)) atTop (𝓝 (μ Q)) := by
  rw [Metric.tendsto_nhds]
  intro ε s
  obtain ⟨R,k⟩ := tail_joint (ε/4) (by positivity)
  have f : ∀ᶠ n in atTop, ∀ x ∈ range (R+1), |rowAt Q n x-rowValue Q x| < ε/4 := by
    refine (eventually_all_finset _).mpr fun x _ => ?_
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp (rowAt_limit e x) (ε/4) (by positivity))
  filter_upwards [f,eventually_ge_atTop R,
    Metric.tendsto_nhds.mp (g.at_event Q) (ε/4) (by positivity),eventually_gt_atTop 0]
    with n r a h l
  have t := common_sample_error e l (by positivity : 0 < ε/4)
    (R:=R) fun x b => r x (mem_range.mpr (by omega))
  rw [Real.dist_eq,abs_sub_comm] at h
  rw [Real.dist_eq,abs_sub_comm]
  exact (abs_sub_le _ (observation n Q) _).trans_lt (by linarith only [h,t,k R le_rfl n a,s])

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {Q : Set ℕ → Prop} {μ : (Set ℕ → Prop) → ℝ}

lemma rows_flux (g : CommonLaw μ) (e : ClassEvent Q) :
    (∑' x, rowValue Q x*supply x) = scale*μ Q := by
  have a : ∀ x, 0 ≤ rowValue Q x := fun x => (rowValue_bounds e x).1
  have b : ∀ x, rowValue Q x ≤ 1 := fun x => (rowValue_bounds e x).2
  have r : ∀ x, rowValue Q (2*x) = rowValue Q x := fun x => rowValue_move e (visit_twice x)
  have f : ∀ x > 0, rowValue Q (T x) = rowValue Q x :=
    fun x _ => (rowValue_move e (T_collatz x)).symm
  obtain ⟨d,h⟩ := eventual_mean a b r 0 f
  have q := tendsto_nhds_unique (sampleOf_limit h) (common_row_limit g e)
  simpa only [range_zero,sum_empty,sub_zero,q] using flux_law a b r f h

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma event_nonneg {μ : (Set ℕ → Prop) → ℝ} (h : CommonLaw μ) (Q : Set ℕ → Prop) :
    0 ≤ μ Q := by
  refine ge_of_tendsto' (h.at_event Q) ?_
  intro n
  unfold observation pairFraction positiveStartsFraction
  positivity

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma from_double (r : reachesTarget (2*y) x) : Arrive y x := by
  obtain ⟨i,u⟩ := r
  induction i using Nat.strong_induction_on generalizing x with
  | _ i ih =>
    by_cases q : i = 0
    · subst i
      rw [Function.iterate_zero_apply] at u
      subst x
      exact ⟨1,by rw [Function.iterate_one,T_even]⟩
    rcases Nat.even_or_odd x with ⟨a,rfl⟩|o
    · rw [← two_mul] at u ⊢
      have g : collatzStep^[i-1] a = 2*y := by
        have h : collatzStep (2*a) = a := by simp [collatzStep]
        conv_rhs => rw [← u,← Nat.sub_add_cancel (by omega : 1 ≤ i),Function.iterate_succ_apply,h]
      apply arrive_pre
      rw [T_even]
      exact ih _ (by omega) g
    apply arrive_pre
    have e : collatzStep x = 2*T x := by
      rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o),T_odd o]
    by_cases l : i = 1
    · rw [l,Function.iterate_one,e] at u
      rw [show T x = y by omega]
      exact arrive_zero y
    have g : collatzStep^[i-2] (T x) = 2*y := by
      have h : collatzStep (2*T x) = T x := by simp [collatzStep]
      conv_rhs => rw [← u,← Nat.sub_add_cancel (by omega : 2 ≤ i),
        Function.iterate_succ_apply,e,Function.iterate_succ_apply,h]
    exact ih _ (by omega) g

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Which clocks can be used to count common states?

A clock goes forward a positive number of ordinary steps.
It must retain a meeting on every infinite common tail. No
synchronization of the two dates is required.
-/

structure OrbitClock (U : ℕ → ℕ) : Prop where
  moves : ∀ x, ∃ t : ℕ, 0 < t ∧ collatzStep^[t] x = U x
  meets : ∀ {x y}, (Common x y).Infinite → ∃ i j : ℕ, U^[i] x = U^[j] y

theorem ordinary_clock : OrbitClock collatzStep :=
  ⟨fun _ => ⟨1,by decide,rfl⟩,fun h => Same.iff_paths.mp (common_nonempty.mp h.nonempty)⟩

lemma even_common (h : (Common x y).Nonempty) : ∃ z, 2*z ∈ Common x y := by
  obtain ⟨z,a,b⟩ := h
  rcases Nat.even_or_odd z with ⟨k,rfl⟩|o
  · exact ⟨k,by rw [two_mul];exact ⟨a,b⟩⟩
  have g : reachesTarget (2*T z) z :=
    ⟨1,by rw [Function.iterate_one,collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o),T_odd o]⟩
  exact ⟨T z,follows a g,follows b g⟩

theorem shortcut_clock : OrbitClock T := by
  constructor
  · intro x
    obtain ⟨k,q,u⟩ := shortcut_ordinary x
    exact ⟨k,by omega,u⟩
  intro x y h
  obtain ⟨z,a,b⟩ := even_common h.nonempty
  obtain ⟨i,u⟩ := from_double a
  obtain ⟨j,v⟩ := from_double b
  exact ⟨i,j,u.trans v.symm⟩

variable {U : ℕ → ℕ}

lemma clock_moves (q : OrbitClock U) (x i : ℕ) :
    ∃ k : ℕ, i ≤ k ∧ collatzStep^[k] x = U^[i] x := by
  induction i with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ i ih =>
    obtain ⟨n,l,a⟩ := ih
    obtain ⟨k,s,b⟩ := q.moves (U^[i] x)
    exact ⟨k+n,by omega,by rw [Function.iterate_add_apply,a,b,Function.iterate_succ_apply']⟩

lemma clock_reach (q : OrbitClock U) (x i : ℕ) : reachesTarget (U^[i] x) x := by
  obtain ⟨n,_,e⟩ := clock_moves q x i
  exact ⟨n,e⟩

lemma clock_strict (q : OrbitClock U) (g : ¬Bounded x) (l : i < j) : U^[i] x ≠ U^[j] x := by
  intro h
  obtain ⟨k,u,v⟩ := clock_moves q (U^[i] x) (j-i)
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel l.le,← h] at v
  have t : Cyclic (U^[i] x) := ⟨k,by omega,v⟩
  exact g ((ancestor_bounded (clock_reach q x i)).mpr t.bounded)

lemma clock_injective (q : OrbitClock U) (g : ¬Bounded x) :
    Function.Injective (fun i : ℕ => U^[i] x) := by
  intro i j h
  rcases lt_trichotomy i j with u|u|u
  · exact (clock_strict q g u h).elim
  · exact u
  exact (clock_strict q g u h.symm).elim

noncomputable def shortList (U : ℕ → ℕ) (t x : ℕ) :=
  (range t).image fun i => U^[i] x

lemma trace_mem : a ∈ shortList U t x ↔ ∃ i < t, U^[i] x = a := by
  simp [shortList]

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A genuine third clock for the same square

The return map sees every later high state. In particular
it keeps at least one meeting from each shared escaping tail.
-/

lemma turn_moves (x : ℕ) :
    ∃ k : ℕ, 0 < k ∧ collatzStep^[k] x = turn x := by
  obtain ⟨i,u,r⟩ := turn_clock x
  obtain ⟨k,s,v⟩ := clock_moves shortcut_clock x i
  exact ⟨k,by omega,v.trans r⟩

lemma turn_reach (x : ℕ) : reachesTarget (turn x) x := by
  obtain ⟨k,_,v⟩ := turn_moves x
  exact ⟨k,v⟩

lemma keep_high (l : 0 < x) (q : High y) (t : Arrive y x) :
    ∃ i : ℕ, turn^[i] x = y := by
  obtain ⟨i,e⟩ := t
  induction i using Nat.strong_induction_on generalizing x with
  | _ i ih =>
    cases i with
    | zero => exact ⟨0,e⟩
    | succ i =>
      rw [Function.iterate_succ_apply] at e
      by_cases c : High (T x)
      · obtain ⟨j,f⟩ := ih i (by omega) (t_pos l) e
        exact ⟨j+1,by rw [Function.iterate_succ_apply,turn,ite_eq_left c,f]⟩
      cases i with
      | zero =>
        rw [Function.iterate_zero_apply] at e
        exact (c (e.symm ▸ q)).elim
      | succ i =>
        rw [Function.iterate_succ_apply] at e
        obtain ⟨j,f⟩ := ih i (by omega) (t_pos (t_pos l)) e
        exact ⟨j+1,by rw [Function.iterate_succ_apply,turn,ite_eq_right c,f]⟩

lemma escaping_pos (p : ¬Bounded x) : 0 < x := by
  by_contra! h
  have v : x = 0 := by omega
  exact p (v.symm ▸ (show Cyclic 0 from ⟨1,by decide,by decide⟩).bounded)

lemma escaping_later (p : ¬Bounded x) (q : reachesTarget y x) : ¬Bounded y :=
  mt (ancestor_bounded q).mpr p

theorem return_clock : OrbitClock turn := by
  refine ⟨turn_moves,?_⟩
  intro x y g
  obtain ⟨i,j,e⟩ := shortcut_clock.meets g
  have u := (common_infinite.mp g).2
  have v := escaping_later u (clock_reach shortcut_clock x i)
  have w : ¬Bounded y := mt (ancestor_bounded (clock_reach shortcut_clock y j)).mp (e ▸ v)
  have h := turn_high (escaping_pos v)
  obtain ⟨k,_,t⟩ := turn_clock (T^[i] x)
  obtain ⟨a,p⟩ := keep_high (escaping_pos u) h
    ⟨k+i,by rwa [Function.iterate_add_apply]⟩
  obtain ⟨b,r⟩ := keep_high (escaping_pos w) h
    ⟨k+j,by rw [Function.iterate_add_apply,← e,t]⟩
  exact ⟨a,b,p.trans r.symm⟩

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma finite_of_stays (p : Bounded x) : FiniteT x := by
  obtain ⟨B,h⟩ := p
  refine ⟨B,fun n => ?_⟩
  obtain ⟨i,_,e⟩ := clock_moves shortcut_clock x n
  rw [← e]
  exact h i

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

def active (R : ℕ) : Finset ℕ :=
  (range (R+1)).filter fun a => a % 2 = 1 ∧ ¬3 ∣ a

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

def UnitFloor (w : ℕ → ℕ → ℝ) (A : ℝ) : Prop :=
  ∀ R, ∀ a ∈ active R, 1 ≤ A*R*w R a

theorem unit_floor : ∃ A : ℝ, 0 < A ∧ ∀ w : ℕ → ℕ → ℝ, CellLaw w → UnitFloor w A := by
  obtain ⟨A,u,h⟩ := UniformLandingFloor.first_landing_floor
  refine ⟨A,u,?_⟩
  intro w c R a r
  obtain ⟨v,o,g⟩ := mem_filter.mp r
  exact h R a (Nat.odd_iff.mpr o) g (Nat.le_of_lt_succ (mem_range.mp v)) _ (c R a)

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

def raised (x : ℕ) := 4*x+1

lemma raised_odd (x : ℕ) : Odd (raised x) := ⟨2*x,by unfold raised;omega⟩

lemma raised_path (x : ℕ) : collatzStep^[2] (raised x) = entrance x := by
  have b : collatzStep (raised x) = 3*raised x+1 := by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr (raised_odd x))]
  rw [Function.iterate_succ_apply',Function.iterate_one,b]
  have t : 3*raised x+1 = 2*entrance x := by unfold raised entrance;omega
  rw [t]
  simp [collatzStep]

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A lower bound for the other parent of an odd arrow

The same argument applies to every transient segment. The total
cost of all its odd inputs is bounded by the growth in ordinary
visit density along the segment.
-/

lemma two_raised (x : ℕ) : reachesTarget (entrance x) (raised (raised x)) := by
  have t : collatzStep^[2] (entrance (raised x)) = entrance x := by
    rw [Function.iterate_succ_apply,entrance_step (raised_odd x),
      ← Function.iterate_succ_apply,raised_path]
  exact follows ⟨2,raised_path _⟩ ⟨2,t⟩

lemma sibling_unit (l : 0 < x) :
    ∃ a ≤ 21*x, Odd a ∧ ¬3 ∣ a ∧ reachesTarget (entrance x) a := by
  by_cases q : 3 ∣ raised x
  · exact ⟨raised (raised x),by unfold raised;omega,raised_odd _,
      by unfold raised at *;omega,two_raised _⟩
  exact ⟨raised x,by unfold raised;omega,raised_odd _,q,2,raised_path _⟩

variable {b : ℕ → ℝ} {w : ℕ → ℕ → ℝ} {A : ℝ}

lemma sibling_floor (p : DensityList b) (c : CellLaw w) (g : UnitFloor w A)
    (s : 0 < A) (l : 0 < x) : 1 ≤ A*(21*x)*b (entrance x) := by
  obtain ⟨a,r,o,z,h⟩ := sibling_unit l
  have v := g (21*x) a
    (mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.odd_iff.mp o,z⟩)
  push_cast at v
  exact v.trans (mul_le_mul_of_nonneg_left
    ((cell_to_visit p c _ _).trans (visit_along p h)) (by positivity))

theorem odd_visit_increase (p : DensityList b) (c : CellLaw w) (g : UnitFloor w A)
    (s : 0 < A) (o : Odd x) (t : ¬Cyclic (T x)) :
    1/(3*(x:ℝ)) ≤ 7*A*(b (T x)-b x) := by
  have l := o.pos
  have j : collatzStep x = 2*T x := by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o),T_odd o]
  have z : ¬Cyclic (collatzStep x) := j.symm ▸ double_off t
  have a := visit_fork p z (show entrance x ≠ x by unfold entrance;omega) (entrance_step o) rfl
  have e : reachesTarget (T x) (collatzStep x) := by rw [j];exact visit_twice _
  have f := a.trans (visit_along p e)
  rw [div_le_iff₀ (by positivity)]
  have q := mul_le_mul_of_nonneg_left f (show (0:ℝ) ≤ A*(21*x) by positivity)
  linarith only [q,sibling_floor p c g s l]

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {b : ℕ → ℝ} {w : ℕ → ℕ → ℝ} {A : ℝ}

lemma factor_cost (p : DensityList b) (c : CellLaw w) (g : UnitFloor w A)
    (s : 0 < A) (v : ¬Cyclic (T x)) :
    Real.exp (7*A*(b x-b (T x))) ≤ factor x := by
  rw [factor]
  by_cases o : Odd x
  · have l := o.pos
    have q := odd_visit_increase p c g s o v
    rw [ite_eq_left o,show 7*A*(b x-b (T x)) = -(7*A*(b (T x)-b x)) by ring,Real.exp_neg]
    have u : 0 < (x:ℝ) := by positivity
    have a : (3*(x:ℝ)+1)/(3*x) ≤ Real.exp (7*A*(b (T x)-b x)) := by
      rw [add_div,div_self (by positivity : 3*(x:ℝ) ≠ 0),add_comm]
      exact (add_le_add_left q _).trans (Real.add_one_le_exp _)
    rw [← inv_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr a
  rw [ite_eq_right o,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr (visit_along p (T_collatz x)))

lemma turn_cost (p : DensityList b) (c : CellLaw w) (g : UnitFloor w A)
    (s : 0 < A) (v : ¬Cyclic (turn x)) :
    Real.exp (7*A*(b x-b (turn x))) ≤ turnFactor x := by
  rw [turnFactor,turn] at *
  split
  · next h => rw [ite_eq_left h] at v;exact factor_cost p c g s v
  next h =>
    rw [ite_eq_right h] at v
    have u : ¬Cyclic (T x) := fun r => v (r.forward (T_collatz _))
    rw [show 7*A*(b x-b (T (T x))) =
      7*A*(b x-b (T x))+7*A*(b (T x)-b (T (T x))) by ring,Real.exp_add]
    exact mul_le_mul (factor_cost p c g s u) (factor_cost p c g s v)
      (Real.exp_pos _).le (factor_pos _).le

lemma discount_cost (p : DensityList b) (c : CellLaw w) (g : UnitFloor w A)
    (s : 0 < A) (t : ℕ) (v : ¬Cyclic (turn^[t] x)) :
    Real.exp (7*A*(b x-b (turn^[t] x))) ≤ discount x t := by
  induction t generalizing x with
  | zero => simp [discount]
  | succ t ih =>
    rw [Function.iterate_succ_apply] at v ⊢
    have u : ¬Cyclic (turn x) := fun r => v (r.forward (clock_reach return_clock _ t))
    rw [discount,show 7*A*(b x-b (turn^[t] (turn x))) =
      7*A*(b x-b (turn x))+7*A*(b (turn x)-b (turn^[t] (turn x))) by ring,Real.exp_add]
    exact mul_le_mul (turn_cost p c g s u) (ih v) (Real.exp_pos _).le (turn_factor_pos _).le

theorem discount_floor : ∃ c : ℝ, 0 < c ∧ ∀ x t : ℕ,
    ¬Cyclic (turn^[t] x) → c ≤ discount x t := by
  obtain ⟨A,s,g⟩ := unit_floor
  obtain ⟨w,c⟩ := has_cell_law
  obtain ⟨b,p⟩ := density_list
  refine ⟨Real.exp (-(7*A)),Real.exp_pos _,fun x t v => ?_⟩
  apply le_trans _ (discount_cost p c (g w c) s t v)
  apply Real.exp_le_exp.mpr
  rw [← mul_neg_one]
  exact mul_le_mul_of_nonneg_left (by linarith [visit_nonneg p x,density_ceiling p (turn^[t] x)]) (by positivity)

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A sign theorem for a nonnegative carrier

The carrier g need not be summable. Only its discrepancy d has
to be summable. The finite estimate keeps the last image of
each seed as its entire boundary.
-/

def Balance (g d : ℕ → ℝ) :=
  ∀ y B : ℕ, 2*y < B →
    ∑ x ∈ range B, flag (T x = y)*g x = g y + d y

variable {g d : ℕ → ℝ} {S A : Finset ℕ}

lemma image_le (h : ∀ x, 0 ≤ g x) (A : Finset ℕ) (u : ℕ → ℕ) :
    ∑ y ∈ A.image u, g y ≤ ∑ x ∈ A, g (u x) := by
  have v : ∀ x ∈ A, u x ∈ A.image u := fun _ q => mem_image_of_mem u q
  rw [← sum_fiberwise_of_maps_to v (fun x => g (u x))]
  refine sum_le_sum fun y p => ?_
  obtain ⟨x,q,rfl⟩ := mem_image.mp p
  exact single_le_sum (f:=fun a => g (u a)) (fun _ _ => h _) (mem_filter.mpr ⟨q,rfl⟩)

lemma carrier_le (h : ∀ x, 0 ≤ g x) (b : Balance g d) (y : ℕ) (A : Finset ℕ) :
    ∑ x ∈ A with T x = y, g x ≤ g y + d y := by
  let B := 2*y + A.sup id + 1
  have l : A ⊆ range B := by
    intro x q
    have u : x ≤ A.sup id := le_sup (f:=id) q
    exact mem_range.mpr (by unfold B;omega)
  rw [← b y B (by unfold B;omega),sum_filter]
  simp only [flag,ite_mul,one_mul,zero_mul]
  exact sum_le_sum_of_subset_of_nonneg l fun x _ _ => by split;exact h _;exact le_rfl

lemma balance_on (h : ∀ x, 0 ≤ g x) (b : Balance g d)
    (u : A ⊆ S) (v : ∀ x ∈ A, T x ∈ S) :
    -∑ x ∈ S \ A, g x ≤ ∑ x ∈ S, d x := by
  have t := sum_le_sum (s:=S) (fun y _ => carrier_le h b y A)
  rw [sum_fiberwise_of_maps_to v,sum_add_distrib] at t
  rw [sum_sdiff_eq_sub u]
  linarith

noncomputable def tube (A : Finset ℕ) (n : ℕ) := A.biUnion (shortList T n)

lemma in_tube : x ∈ tube A n ↔ ∃ z ∈ A, ∃ i < n, T^[i] z = x := by
  simp only [tube,mem_biUnion,trace_mem]

lemma tube_extends (A : Finset ℕ) (n : ℕ) :
    A ⊆ tube A (n+1) ∧ tube A n ⊆ tube A (n+1) ∧
    (∀ x ∈ tube A n, T x ∈ tube A (n+1)) ∧
    tube A (n+1) \ tube A n ⊆ A.image (T^[n]) := by
  refine ⟨fun x m => in_tube.mpr ⟨x,m,0,by omega,rfl⟩,?_,?_,?_⟩
  · intro x q
    obtain ⟨z,e,i,l,p⟩ := in_tube.mp q
    exact in_tube.mpr ⟨z,e,i,by omega,p⟩
  · intro x q
    obtain ⟨z,e,i,l,p⟩ := in_tube.mp q
    exact in_tube.mpr ⟨z,e,i+1,by omega,by rw [Function.iterate_succ_apply',p]⟩
  intro x m
  obtain ⟨s,t⟩ := mem_sdiff.mp m
  obtain ⟨z,e,i,l,p⟩ := in_tube.mp s
  have r : ¬ i < n := fun f => t (in_tube.mpr ⟨z,e,i,f,p⟩)
  exact mem_image.mpr ⟨z,e,by rwa [← show i=n by omega]⟩

lemma tube_balance (h : ∀ x, 0 ≤ g x) (b : Balance g d) (A : Finset ℕ) (n : ℕ) :
    -∑ x ∈ A, g (T^[n] x) ≤ ∑ y ∈ tube A (n+1), d y := by
  obtain ⟨_,u,v,l⟩ := tube_extends A n
  exact (neg_le_neg ((sum_le_sum_of_subset_of_nonneg l (fun x _ _ => h _)).trans
    (image_le h _ _))).trans (balance_on h b u v)

theorem balance_positive (h : ∀ x, 0 ≤ g x) (b : Balance g d) (s : Summable d)
    (a : ∀ x, Tendsto (fun n => g (T^[n] x)) atTop (𝓝 0)) :
    0 ≤ ∑' x, d x := by
  by_contra! p
  let c := (∑' x, d x)/2
  obtain ⟨A,u⟩ := eventually_atTop.mp (s.hasSum.eventually (gt_mem_nhds
    (show (∑' x, d x) < c from by dsimp [c];linarith)))
  have t : Tendsto (fun n => -∑ x ∈ A, g (T^[n] x)) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum A (fun x _ => a x)).neg
  have l := le_of_tendsto' t fun n => (tube_balance h b A n).trans
    (u _ (tube_extends A n).1).le
  dsimp [c] at l
  linarith

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A conjugacy between discounted and ordinary transport on escapes
-/

lemma kept_turn (x : ℕ) : kept x = turnFactor x * kept (turn x) := by
  have t := (to_kept x).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique t ((to_kept (turn x)).const_mul (turnFactor x))

lemma kept_step (x : ℕ) : kept x = factor x * kept (T x) := by
  rcases Nat.eq_zero_or_pos x with rfl|u
  · have e : T 0=0 := rfl
    simp [e,factor]
  have q := kept_turn x
  by_cases a : High (T x)
  · simpa only [turnFactor,turn,a,ite_true] using q
  have t := kept_turn (T x)
  simp only [turnFactor,turn,below_next (t_pos u) a,ite_true] at t
  rw [t]
  simpa only [turnFactor,turn,a,ite_false,mul_assoc] using q

lemma bounded_discount (q : Bounded x) (l : 0 < x) : kept x = 0 :=
  tendsto_nhds_unique (to_kept x) (discount_zero l (finite_of_stays q))

noncomputable def keptH (x : ℕ) := kept x * TaoDensity.H x

theorem kept_balance : Balance keptH keptTrit := by
  intro y B l
  rw [keptH,keptTrit,← mul_add,← incoming_base l,pushAt,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases u : T x = y
  · rw [pieceTo,ite_eq_left u,flag_yes u,one_mul,keptH,kept_step,u]
    ring
  rw [pieceTo,ite_eq_right u,flag_no u,zero_mul,mul_zero]

noncomputable def freeH (x : ℕ) := flag (¬Bounded x) * TaoDensity.H x

noncomputable def freeSupply (x : ℕ) := flag (¬Bounded x) * supply x

theorem free_balance : Balance freeH freeSupply := by
  intro y B l
  rw [freeH,freeSupply,← mul_add,add_comm,← in_sum y l,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases u : T x = y
  · subst y
    rw [flag_yes rfl,one_mul,one_mul,freeH,
      show (¬Bounded x) = (¬Bounded (T x)) from propext (not_congr (ancestor_bounded (T_collatz x)))]
  rw [flag_no u,zero_mul,zero_mul,mul_zero]

lemma freeSupply_sum : Summable freeSupply :=
  label_summable (fun _ => (flag_bounds _).1) (fun _ => (flag_bounds _).2)

lemma bounded_keptH (q : Bounded x) : keptH x = 0 := by
  rcases Nat.eq_zero_or_pos x with rfl|l
  · simp [keptH,TaoDensity.H]
  rw [keptH,bounded_discount q l,zero_mul]

lemma keptH_le (x : ℕ) : keptH x ≤ freeH x := by
  by_cases q : Bounded x
  · rw [bounded_keptH q,freeH,flag_no (not_not.mpr q),zero_mul]
  rw [freeH,flag_yes q,one_mul,keptH]
  exact mul_le_of_le_one_left (H_nonneg _) (kept_range x).2

lemma keptH_nonneg (x : ℕ) : 0 ≤ keptH x :=
  mul_nonneg (kept_range x).1 (H_nonneg x)

theorem keptH_floor : ∃ c : ℝ, 0 < c ∧ ∀ x, c*freeH x ≤ keptH x := by
  obtain ⟨c,l,f⟩ := discount_floor
  refine ⟨c,l,fun x => ?_⟩
  by_cases q : Bounded x
  · rw [bounded_keptH q,freeH,flag_no (not_not.mpr q),zero_mul,mul_zero]
  rw [freeH,flag_yes q,one_mul,keptH]
  exact mul_le_mul_of_nonneg_right (ge_of_tendsto' (to_kept x) fun n => f x n
    (fun s => escaping_later q (clock_reach return_clock x n) s.bounded)) (H_nonneg _)

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma exists_top (k : ℕ) : ∃ z < 3^k, ∀ x, h k x ≤ h k z := by
  have p := pow_pos (by decide : (0:ℕ) < 3) k
  obtain ⟨z,m,g⟩ := Finset.exists_max_image (range (3^k)) (h k)
    ⟨0,mem_range.mpr p⟩
  refine ⟨z,mem_range.mp m,fun x => ?_⟩
  exact (h_reduce k x).symm.trans_le (g _ (mem_range.mpr (Nat.mod_lt x p)))

lemma twice_max {k : ℕ} (p : z%3=2) (t : ∀ x, h (k+1) x ≤ h (k+1) z) :
    h (k+1) (2*z) ≤ 1/2 * h (k+1) z := by
  let a := (2*z) % 3^(k+1)
  have f : a%3=1 := by
    dsimp [a]
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega : k+1 ≠ 0))]
    omega
  have q := h_exact k a (Nat.mod_lt _ (by positivity))
  rw [ite_eq_right (by omega : a%3≠2),add_zero] at q
  exact (h_reduce (k+1) (2*z)).symm.trans_le
    (q.trans_le (mul_le_mul_of_nonneg_left (t _) (by norm_num)))

theorem peak (k x : ℕ) : h k x ≤ (2:ℝ)^k := by
  induction k generalizing x with
  | zero => simpa only [pow_zero] using h_le 0 x
  | succ k ih =>
    obtain ⟨z,m,g⟩ := exists_top (k+1)
    refine (g x).trans ?_
    have q := h_exact k z m
    by_cases c : z%3=2
    · rw [ite_eq_left c] at q
      rw [pow_succ]
      linarith [twice_max c g,ih ((2*z-1)/3)]
    rw [ite_eq_right c] at q
    linarith [g (2*z),show (0:ℝ) < 2^(k+1) by positivity]

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A lower and an upper bound on the signed total
-/

lemma Balance.sub {f g a b : ℕ → ℝ} (u : Balance f a) (v : Balance g b) :
    Balance (fun x => f x - g x) (fun x => a x - b x) := by
  intro y B l
  simp only [mul_sub,sum_sub_distrib,u y B l,v y B l]
  ring

lemma Balance.smul {f a : ℕ → ℝ} (u : Balance f a) (c : ℝ) :
    Balance (fun x => c*f x) (fun x => c*a x) := by
  intro y B l
  simp only [mul_left_comm _ c,← mul_sum,u y B l,mul_add]

lemma H_fade : Tendsto TaoDensity.H atTop (𝓝 0) := by
  have t : Tendsto (Nat.log 3) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (3^k)] with y h
    simpa [Nat.log_pow (by decide : 1 < 3)] using Nat.log_mono_right (b:=3) h
  have f := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).comp t).const_mul 2
  rw [mul_zero] at f
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds f
    (Eventually.of_forall H_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with y q
  have r : (3:ℝ)^Nat.log 3 y ≤ y := by exact_mod_cast Nat.pow_log_le_self 3 q.ne'
  change h (kk y) y / (y:ℝ) ≤ 2*(2/3)^Nat.log 3 y
  rw [div_pow,← mul_div_assoc,← pow_succ']
  exact div_le_div₀ (by positivity) (peak _ _) (by positivity) r

lemma free_fade (x : ℕ) :
    Tendsto (fun n => freeH (T^[n] x)) atTop (𝓝 0) := by
  by_cases q : Bounded x
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    change (0:ℝ) = freeH (T^[n] x)
    rw [freeH,flag_no (not_not.mpr ((ancestor_bounded (clock_reach shortcut_clock x n)).mp q)),zero_mul]
  have z : Tendsto (fun n => T^[n] x) atTop atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact (clock_injective shortcut_clock q).tendsto_cofinite
  refine (H_fade.comp z).congr' (Eventually.of_forall fun n => ?_)
  change TaoDensity.H (T^[n] x) = freeH (T^[n] x)
  rw [freeH,flag_yes (escaping_later q (clock_reach shortcut_clock x n)),one_mul]

lemma kept_fade (x : ℕ) :
    Tendsto (fun n => keptH (T^[n] x)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (free_fade x)
    (fun _ => keptH_nonneg _) (fun _ => keptH_le _)

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma path_end (x t : ℕ) :
    pathWeight x (t+1) = pathWeight x t * factor (T^[t] x) := by
  induction t generalizing x with
  | zero => simp [pathWeight]
  | succ t ih =>
    rw [pathWeight,ih (T x),pathWeight,Function.iterate_succ_apply,mul_assoc]

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma path_anti (x : ℕ) : Antitone (pathWeight x) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [path_end]
  exact mul_le_of_le_one_right (path_range ..).1.le (factor_le _)

lemma return_product (x t : ℕ) : pathWeight x (duration x t) = discount x t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [duration,discount,← ih,turnFactor,stride,turn]
    by_cases q : High (T x)
    · rw [ite_eq_left q,ite_eq_left q,ite_eq_left q,add_comm,pathWeight]
    rw [ite_eq_right q,ite_eq_right q,ite_eq_right q,add_comm,pathWeight,pathWeight,mul_assoc]

lemma retained_product (x t : ℕ) : kept x ≤ pathWeight x t := by
  refine le_trans ?_ (path_anti x (duration_ge x t))
  rw [return_product]
  exact ciInf_le (discount_below x) t

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma path_later (x i m : ℕ) :
    pathWeight x (i+m) = pathWeight x i * pathWeight (T^[i] x) m := by
  induction i generalizing x with
  | zero => simp [pathWeight]
  | succ i ih =>
    rw [Nat.succ_add,pathWeight,pathWeight,Function.iterate_succ_apply,ih,mul_assoc]

lemma retained_later (x i : ℕ) : kept x = pathWeight x i * kept (T^[i] x) := by
  induction i generalizing x with
  | zero => simp [pathWeight]
  | succ i ih =>
    rw [kept_step x,ih (T x),pathWeight,Function.iterate_succ_apply,mul_assoc]

lemma path_limit (x : ℕ) : Tendsto (pathWeight x) atTop (𝓝 (kept x)) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨i,p⟩ := ((to_kept x).eventually
    (gt_mem_nhds (lt_add_of_pos_right (kept x) e))).exists
  filter_upwards [eventually_ge_atTop (duration x i)] with n a
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (retained_product ..))]
  have v := path_anti x a
  rw [return_product] at v
  linarith only [v,p]

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma matched_bounded (p : Same x y) : Bounded x ↔ Bounded y := by
  obtain ⟨_,u,v⟩ := common_nonempty.mpr p
  exact (ancestor_bounded u).trans (ancestor_bounded v).symm

lemma both_escape (h : (Common x y).Infinite) : ¬Bounded x ∧ ¬Bounded y := by
  obtain ⟨p,q⟩ := common_infinite.mp h
  exact ⟨q,mt (matched_bounded p).mpr q⟩

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma scale_small : scale ≤ 1 := by
  rw [scale]
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)]

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

def oddStem (x : ℕ) : ℕ :=
  if 0 < x ∧ Even x then oddStem (x/2) else x
termination_by x

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A common trit table at every tested target

Truncate the targets inside the first period. For the limiting
identities it suffices to retain each fixed target eventually.
No relation between the time allowed for deciding the label and
the trit precision is imposed.
-/

noncomputable def tableCost (n y : ℕ) :=
  if Odd y then h n y / ((y:ℝ)*(3*y+1)) else 0

noncomputable def tableRead (n M : ℕ) (P : ℕ → Prop) :=
  ∑ y ∈ range M, flag (P y)*tableCost n y

noncomputable def readPiece (n M : ℕ) (P : ℕ → Prop) (y : ℕ) :=
  if y < M then flag (P y)*tableCost n y else 0

lemma table_nonneg (n y : ℕ) : 0 ≤ tableCost n y := by
  rw [tableCost]
  split
  · exact div_nonneg (h_nonneg _ _) (by positivity)
  exact le_rfl

lemma table_pay (n y : ℕ) : tableCost n y = (1-factor y)*(h n y / (y:ℝ)) := by
  rw [tableCost,factor]
  by_cases a : Odd y
  · have l := a.pos
    rw [ite_eq_left a,ite_eq_left a]
    field_simp
    ring
  rw [ite_eq_right a,ite_eq_right a,sub_self,zero_mul]

lemma table_limit (y : ℕ) :
    Tendsto (fun n => tableCost n y) atTop (𝓝 (traceCost y)) := by
  by_cases a : Odd y
  · simp only [tableCost,traceCost,a,ite_true,traceValue]
    exact (positive_integer_trace y a.pos).div_const _
  simp [tableCost,traceCost,a]

lemma read_series (n M : ℕ) (P : ℕ → Prop) :
    tableRead n M P = ∑' y, readPiece n M P y := by
  rw [tsum_eq_sum (s:=range M) fun y m => show readPiece n M P y = 0 from
    ite_eq_right (fun v => m (mem_range.mpr v))]
  exact sum_congr rfl fun y e => (ite_eq_left (mem_range.mp e)).symm

lemma read_dom (u : M ≤ 3^n) (P : ℕ → Prop) (y : ℕ) :
    ‖readPiece n M P y‖ ≤ paid rootEnvelope y := by
  rw [readPiece]
  split
  next v =>
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (flag_bounds _).1,Real.norm_eq_abs,
      abs_of_nonneg (table_nonneg ..)]
    refine (mul_le_of_le_one_left (table_nonneg ..) (flag_bounds _).2).trans ?_
    rcases Nat.eq_zero_or_pos y with rfl|a
    · simp [tableCost,paid,factor]
    rw [table_pay]
    exact cost_bound (Nat.log_lt_of_lt_pow a.ne' (v.trans_le u))
  rw [norm_zero]
  exact paid_nonneg rootEnvelope_nonneg _

variable {P : ℕ → Prop} {A : ℕ → ℕ → Prop} {k m : ℕ → ℕ}

theorem one_table_limit (p : Tendsto k atTop atTop) (r : Tendsto m atTop atTop)
    (u : ∀ᶠ n in atTop, m n ≤ 3^(k n))
    (e : ∀ y, ∀ᶠ n in atTop, A n y ↔ P y) :
    Tendsto (fun n => tableRead (k n) (m n) (A n)) atTop (𝓝 (portion P traceCost)) := by
  simp_rw [read_series]
  unfold portion
  apply tendsto_tsum_of_dominated_convergence envelope_summable
  · intro y
    refine (((table_limit y).comp p).const_mul (flag (P y))).congr' ?_
    filter_upwards [e y,r.eventually (eventually_gt_atTop y)] with n a l
    change flag (P y)*tableCost (k n) y = readPiece (k n) (m n) (A n) y
    rw [readPiece,ite_eq_left l,a]
  exact u.mono fun _ h => read_dom h _

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma table_power : Tendsto (fun n : ℕ => 3^n) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A corrected odd reciprocal moment, at any cutoff

Compare Weaver, Ternary harmonic moments and Collatz orbit
occupation, rStation 176, and bradley's summary n-5463709667.
Our proof uses the shortcut table and finite summation. The
subtracted outer even strip has bounded mass at the cut below.
-/

noncomputable def hRow (k y : ℕ) := h k y / y

noncomputable def rowOdd (k y : ℕ) :=
  if Odd y then hRow k y else 0

noncomputable def rowNet (k y : ℕ) :=
  hRow k y - hRow k (2*y)

noncomputable def oddMoment (k : ℕ) := ∑ y ∈ range (3^k), rowOdd k y

noncomputable def correctedMoment (k M : ℕ) := ∑ y ∈ range M, rowNet k y

lemma h_row_nn (k y : ℕ) : 0 ≤ hRow k y :=
  div_nonneg (h_nonneg _ _) (Nat.cast_nonneg _)

lemma finite_recursion (k y : ℕ) :
    rowNet (k+1) y = if y%3=2 then factor (inputAt y)*hRow k (inputAt y) else 0 := by
  rcases Nat.eq_zero_or_pos y with rfl|a
  · simp [rowNet,hRow]
  have z : 0 < (y:ℝ) := by positivity
  rw [rowNet,hRow,hRow,trit_step k y]
  by_cases q : y%3=2
  · have g : 0 < (inputAt y:ℝ) := by exact_mod_cast (input_relation q).2.pos
    rw [ite_eq_left q,ite_eq_left q,input_factor q,hRow]
    push_cast
    field_simp
    ring
  rw [ite_eq_right q,ite_eq_right q,add_zero]
  push_cast
  ring

lemma triple_pair (k j : ℕ) :
    rowNet (k+1) (3*j) + rowNet (k+1) (3*j+1) + rowNet (k+1) (3*j+2) =
      (rowOdd k (2*j)-tableCost k (2*j))+(rowOdd k (2*j+1)-tableCost k (2*j+1)) := by
  have b : ¬Odd (2*j) := Nat.not_odd_iff_even.mpr ⟨j,by omega⟩
  have e : inputAt (3*j+2) = 2*j+1 := by unfold inputAt;omega
  rw [finite_recursion,finite_recursion,finite_recursion,ite_eq_right (by omega : ¬3*j%3=2),
    ite_eq_right (by omega : ¬(3*j+1)%3=2),ite_eq_left (by omega : (3*j+2)%3=2),e,
    rowOdd,rowOdd,ite_eq_right b,ite_eq_left (odd_two_mul_add_one j),
    table_pay,table_pay,even_factor,hRow]
  ring

theorem next_moment (k M : ℕ) :
    correctedMoment (k+1) (3*M) =
      (∑ y ∈ range (2*M), rowOdd k y) - ∑ y ∈ range (2*M), tableCost k y := by
  rw [correctedMoment,sum_three_mul,← sum_sub_distrib,sum_two_mul]
  exact sum_congr rfl fun j _ => triple_pair k j

lemma even_strip (k M : ℕ) :
    (∑ y ∈ range (2*M), rowOdd k y) - correctedMoment k M =
      ∑ y ∈ Ico M (2*M), hRow k y := by
  have e : (∑ y ∈ range (2*M), rowOdd k y) + ∑ y ∈ range M, hRow k (2*y) =
      ∑ y ∈ range (2*M), hRow k y := by
    rw [sum_two_mul,sum_two_mul,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have b : ¬Odd (2*j) := Nat.not_odd_iff_even.mpr ⟨j,by omega⟩
    rw [rowOdd,rowOdd,ite_eq_right b,ite_eq_left (odd_two_mul_add_one j),zero_add,add_comm]
  rw [correctedMoment,sum_Ico_eq_sub _ (by omega : M ≤ 2*M)]
  simp only [rowNet,sum_sub_distrib]
  linarith only [e]

theorem corrected_edge (k M : ℕ) :
    correctedMoment (k+1) (3*M) - correctedMoment k M =
      (∑ y ∈ Ico M (2*M), hRow k y) - ∑ y ∈ range (2*M), tableCost k y := by
  rw [next_moment,← even_strip]
  ring

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A cut where the boundary measure equals H exactly

Use M=4·3^n at depth n+2. Then [M,2M) lies strictly
inside one ternary shell, including both endpoints of
each parity window. No approximation in the trit variable
is needed there.
-/

def innerCut (n : ℕ) := 4*3^n

noncomputable def centeredOdd (n : ℕ) := correctedMoment (n+2) (innerCut n)

lemma strip_equality {y : ℕ} (a : y ∈ Ico (innerCut n) (2*innerCut n)) :
    hRow (n+2) y = TaoDensity.H y := by
  rw [mem_Ico,innerCut] at a
  have t : Nat.log 3 y = n+1 := Nat.log_eq_of_pow_le_of_lt_pow
    (by rw [pow_succ];omega) (by rw [pow_succ,pow_succ];omega)
  rw [hRow,TaoDensity.H,kk,t]

lemma dyadic_strip {u : ℕ} (a : u ≤ 1) :
    Tendsto (fun m => ∑ j ∈ Ico (2*m) (4*m), TaoDensity.H (2*j+u))
      atTop (𝓝 (1/2*Real.log 2)) := by
  have v : Tendsto (Av (fun _ => 1)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n l
    simp [Av,l.ne']
  have f := late_shift (fun _ => zero_le_one) (fun _ => le_rfl) 0 (fun _ _ => rfl)
  have e : Real.log 4 - Real.log 2 = Real.log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    ring
  simpa only [one_mul,Nat.cast_ofNat,e] using
    weighted_window (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ => rfl)
      f v (a:=2) (b:=4) (by decide) (by decide) (by decide) a

lemma strip_value : Tendsto
    (fun n => ∑ y ∈ Ico (innerCut n) (2*innerCut n), hRow (n+2) y) atTop (𝓝 (Real.log 2)) := by
  have a := (dyadic_strip (by decide : 0 ≤ 1)).add (dyadic_strip (by decide : 1 ≤ 1))
  rw [show (1:ℝ)/2*Real.log 2 + 1/2*Real.log 2 = Real.log 2 by ring] at a
  refine (a.comp table_power).congr fun n => ?_
  rw [sum_congr rfl (fun y w => strip_equality w)]
  simp only [Function.comp_apply,add_zero,innerCut]
  rw [← sum_add_distrib,sum_Ico_eq_sub _ (by omega : 2*3^n ≤ 4*3^n),
    sum_Ico_eq_sub _ (by omega : 4*3^n ≤ 2*(4*3^n)),sum_two_mul TaoDensity.H,
    show 4*3^n = 2*(2*3^n) by ring,sum_two_mul TaoDensity.H]

lemma interior_limit : Tendsto (fun n => ∑ y ∈ range (2*innerCut n), tableCost (n+2) y)
    atTop (𝓝 (scale-netLimit)) := by
  have d : Tendsto (fun n => 2*innerCut n) atTop atTop := by
    apply tendsto_atTop_mono _ table_power
    intro n
    unfold innerCut
    omega
  have g : (∑' x, traceCost x) = scale-netLimit := eq_sub_of_add_eq trace_total
  have t := one_table_limit (A:=fun _ _ => True) (P:=fun _ => True)
    (tendsto_add_atTop_nat 2) d (Eventually.of_forall fun n => by
      rw [innerCut,pow_succ,pow_succ];omega)
    (fun _ => Eventually.of_forall fun _ => Iff.rfl)
  simpa only [portion,flag,ite_true,one_mul,tableRead,g] using t

theorem centered_odd_limit : Tendsto (fun n => centeredOdd (n+1)-centeredOdd n)
    atTop (𝓝 (Real.log 3/2 + netLimit)) := by
  have t := strip_value.sub interior_limit
  have e : Real.log 2 - (scale-netLimit) = Real.log 3/2+netLimit := by
    rw [scale,Real.log_div (by norm_num) (by norm_num),
      show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [e] at t
  refine t.congr fun n => ?_
  rw [centeredOdd,centeredOdd,show innerCut (n+1) = 3*innerCut n by unfold innerCut;ring,
    show n+1+2=n+2+1 by omega,corrected_edge]

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A bounded cost for replacing the centered by the ordinary moment

The discarded pieces fit inside one period and each term is
bounded by the mass of its cell divided by the cut.
-/

lemma row_odd_range (k y : ℕ) : 0 ≤ rowOdd k y ∧ rowOdd k y ≤ hRow k y := by
  unfold rowOdd
  split <;> simp [h_row_nn]

lemma row_tail (k : ℕ) (u : 0 < M) :
    ∑ y ∈ Ico M (3^k), hRow k y ≤ (3:ℝ)^k/M := by
  have s : Ico M (3^k) ⊆ range (3^k) := fun _ w => mem_range.mpr (mem_Ico.mp w).2
  have d := sum_le_sum_of_subset_of_nonneg (f:=h k) s (fun _ _ _ => h_nonneg ..)
  rw [h_sum] at d
  refine le_trans (b:=∑ y ∈ Ico M (3^k), h k y / M) (sum_le_sum fun y w =>
    div_le_div_of_nonneg_left (h_nonneg ..) (by positivity)
    (Nat.cast_le.mpr (mem_Ico.mp w).1)) ?_
  rw [← sum_div]
  exact div_le_div_of_nonneg_right d (by positivity)

lemma outside_strip (k : ℕ) (w : 2*M ≤ 3^k) :
    0 ≤ oddMoment k - correctedMoment k M ∧
    oddMoment k - correctedMoment k M ≤ ∑ y ∈ Ico M (3^k), hRow k y := by
  have e : oddMoment k - correctedMoment k M =
      (∑ y ∈ Ico M (2*M), hRow k y) + ∑ y ∈ Ico (2*M) (3^k), rowOdd k y := by
    rw [← even_strip,sum_Ico_eq_sub _ w,oddMoment]
    ring
  rw [e]
  refine ⟨add_nonneg (sum_nonneg fun _ _ => h_row_nn ..)
    (sum_nonneg fun _ _ => (row_odd_range ..).1),?_⟩
  refine (add_le_add (le_refl _) (sum_le_sum (s:=Ico (2*M) (3^k))
    fun y _ => (row_odd_range k y).2)).trans_eq ?_
  rw [sum_Ico_eq_sub _ (by omega : M ≤ 2*M),sum_Ico_eq_sub _ w,
    sum_Ico_eq_sub _ (by omega : M ≤ 3^k)]
  ring

theorem centered_margin (n : ℕ) :
    0 ≤ oddMoment (n+2) - centeredOdd n ∧ oddMoment (n+2) - centeredOdd n ≤ 9/4 := by
  have z : 2*innerCut n ≤ 3^(n+2) := by
    rw [innerCut,pow_succ,pow_succ]
    omega
  have g := outside_strip _ z
  refine ⟨g.1,(g.2.trans (row_tail _ (by unfold innerCut;positivity))).trans_eq ?_⟩
  rw [innerCut,pow_succ,pow_succ]
  push_cast
  field_simp
  ring

end CollatzConjecture.Ceiling.RayAccounting

namespace CollatzConjecture.Ceiling.RayAccounting
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## The odd reciprocal moment has an unconditional limit

The excess over one half of log 3 is exactly the signed mass
that survives the one-trit push. A single unbounded start
makes this excess positive.
-/

noncomputable def oddRate (k : ℕ) := (k⁻¹:ℝ) * oddMoment k

lemma increment_mean {f : ℕ → ℝ} {a : ℝ} (t : Tendsto (fun n => f (n+1)-f n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (n⁻¹:ℝ)*f n) atTop (𝓝 a) := by
  have v : Tendsto (fun n : ℕ => (n⁻¹:ℝ)*f 0) atTop (𝓝 0) := by
    simp_rw [inv_mul_eq_div]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have d := t.cesaro.add v
  rw [add_zero] at d
  exact d.congr fun n => by rw [sum_range_sub f,← mul_add,sub_add_cancel]

theorem odd_rate : Tendsto oddRate atTop (𝓝 (Real.log 3/2 + netLimit)) := by
  let f (k : ℕ) := centeredOdd (k-2)
  have g : Tendsto (fun k => f (k+1)-f k) atTop (𝓝 (Real.log 3/2+netLimit)) := by
    apply (tendsto_add_atTop_iff_nat 2).mp
    exact centered_odd_limit.congr fun n => by
      simp only [f,Nat.add_sub_cancel,show n+2+1-2 = n+1 by omega]
  have z : Tendsto (fun k : ℕ => (9/4:ℝ)/k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have e := (increment_mean g).add z
  rw [add_zero] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (increment_mean g) e ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k a
    have d := (centered_margin (k-2)).1
    rw [Nat.sub_add_cancel a] at d
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp d) (by positivity)
  filter_upwards [eventually_ge_atTop 2] with k a
  have d := (centered_margin (k-2)).2
  rw [Nat.sub_add_cancel a] at d
  rw [← inv_mul_eq_div,← mul_add]
  exact mul_le_mul_of_nonneg_left (by unfold f;linarith only [d]) (by positivity)

end CollatzConjecture.Ceiling.RayAccounting
