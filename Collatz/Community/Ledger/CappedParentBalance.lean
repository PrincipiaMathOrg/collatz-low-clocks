import Collatz.Community.Ledger.ParentBalanceReserve
import Collatz.Community.Ledger.RayAccounting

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
# Transfer to the full balance, including infinitely many possible cycles

Analytic part of n-13fdb2d004. Write f z for the natural density of
visiting the ordinary target z. Given two nonnegative arrays F n z and
G n z, think of F as arrivals at generation n and G as the feeding
array, using n for even departures and n-1 for odd departures.
Read each with a square capped at 1. LoomData asks for the following.

* At each fixed z, both capped squares tend to (r*f z)^2 off cycles
  and to 1 on cycles. This is a pointwise hypothesis.
* At every sufficiently late n, F is obtained by pushing G through
  the ordinary map, and G n u is bounded by C*f u off cycles with
  the same C for all n,u. No bound on G on a cycle is needed.

Then loom_norm gives convergence in the sum of absolute errors over
all targets, with leading factor r^2 on targetBalance. The proof uses
a product bound off cycles and a separate summable linear budget for
entrances to cycles. At a periodic vertex its periodic parent's cap
cancels exactly in the limit. The signed sum recovers the infinite
common path probability (loom_signed). The absolute sum with twice
the fourth row removed recovers the full obstruction (loom_score).

For positive r the cofinal upper is equivalent to convergence of all
positive starts (loom_test). This module gives the transfer only.
It does not assume or prove the upper. Constructing the input arrays
and proving their pointwise limits are separate parts of the argument.
-/

namespace CollatzConjecture.Ceiling.CappedParentBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ParentBalanceReserve
open CertifiedTargetMargin (total total_norm)
open RayAccounting (visit_nonneg visit_along visit_fork)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma door_unique (p : Door a) (q : Door z)
    (u : reachesTarget a x) (v : reachesTarget z x) : a = z := by
  by_contra e
  exact p.1 (p.common q e u v a ⟨u,u⟩)

end CollatzConjecture.Ceiling.CappedParentBalance

namespace CollatzConjecture.Ceiling.CappedParentBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ParentBalanceReserve
open CertifiedTargetMargin (total total_norm)
open RayAccounting (visit_nonneg visit_along visit_fork)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

noncomputable def regionValue (S : Finset ℕ) (s : Set ℕ) := ∑ z ∈ S, delta s z

lemma region_diff (K : ℕ) (s : Set ℕ) :
    regionValue (range (K+1)) s = gain K s - loss K s := by
  rw [regionValue,gain,loss,sub_neg_eq_add,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rcases lt_trichotomy (delta s z) 0 with l|l|l
  · rw [ite_eq_right (not_lt.mpr l.le),ite_eq_left l,zero_add]
  · simp [l]
  rw [ite_eq_left l,ite_eq_right (not_lt.mpr l.le),add_zero]

lemma region_tail (K x y : ℕ) :
    |regionValue (range (K+1)) (Common x y) - flag (Common x y).Infinite| ≤
      difference K (Common x y) := by
  rw [region_diff,difference,headSum_eq,points]
  by_cases a : NoFork (Common x y)
  · rw [loss_zero a,flag_no (not_not.mpr a),abs_le]
    have h := score_bound K x y
    rw [headSum_eq,points,flag_no (not_not.mpr a),loss_zero a] at h
    constructor <;> linarith only [h]
  rw [flag_yes a,flag_no (mt infinite_injective a),abs_le]
  constructor <;> linarith only [(gain_bounds K x y).2,(loss_bounds K x y).2]

noncomputable def signedHead (K : ℕ) (v : ℕ → ℝ) :=
  ∑ z ∈ range (K+1), targetBalance v z

lemma signed_mean (K N : ℕ) :
    |signedHead K (densitiesAt N) - mean N (fun s => flag s.Infinite)| ≤
      mean N (difference K) := by
  simp only [signedHead,← mean_delta]
  rw [← mean_sum N _ (fun z s => delta s z),← mean_sub,mean,mean,abs_div,
    abs_of_nonneg (sq_nonneg (N:ℝ))]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun p _ => region_tail K p.1 p.2)) (sq_nonneg _)

variable {b : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

theorem signed_error (p : DensityList b) (h : CommonLaw μ) (k : 4 ≤ K) :
    |signedHead K b - μ Set.Infinite| ≤ obstruction μ - targetExcess K b := by
  have v := tendsto_finsetSum (f:=fun z N => targetBalance (densitiesAt N) z)
    (range (K+1)) (fun z _ => balance_limit p z)
  exact le_of_tendsto_of_tendsto' ((v.sub (event_limit h Set.Infinite)).abs)
    (difference_limit p h k) (signed_mean K)

theorem signed_limit (p : DensityList b) (h : CommonLaw μ) :
    Tendsto (fun K => signedHead K b) atTop (𝓝 (μ Set.Infinite)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [eventually_ge_atTop 4, (Metric.tendsto_nhds.mp (excess_limit p h)) _ he]
    with K k r
  rw [Real.dist_eq,abs_lt] at r
  rw [Real.dist_eq]
  exact (signed_error p h k).trans_lt (by linarith only [r.1])

end CollatzConjecture.Ceiling.CappedParentBalance

namespace CollatzConjecture.Ceiling.CappedParentBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ParentBalanceReserve
open CertifiedTargetMargin (total total_norm)
open RayAccounting (visit_nonneg visit_along visit_fork)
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

noncomputable def loomCap (t : ℝ) := min 1 t ^ 2

lemma loom_nn (x : ℝ) : 0 ≤ loomCap x := sq_nonneg _

lemma loom_sq (x : ℝ) (p : 0 ≤ x) : loomCap x ≤ x^2 :=
  pow_le_pow_left₀ (le_min zero_le_one p) (min_le_right _ _) _

lemma loom_mono (p : 0 ≤ X) (h : X ≤ Y) : loomCap X ≤ loomCap Y :=
  pow_le_pow_left₀ (le_min zero_le_one p) (min_le_min_left _ h) _

lemma loom_step (p : 0 ≤ X) (q : 0 ≤ Y) :
    loomCap (X+Y)-loomCap X-loomCap Y ≤ 2*X*Y := by
  by_cases a : 1 ≤ X
  · have u : 1 ≤ X+Y := by linarith
    have e : loomCap (X+Y) = loomCap X := by
      simp only [loomCap,min_eq_left a,min_eq_left u]
    linarith only [e,loom_nn Y, mul_nonneg p q]
  by_cases b : 1 ≤ Y
  · have u : 1 ≤ X+Y := by linarith
    have e : loomCap (X+Y) = loomCap Y := by
      simp only [loomCap,min_eq_left b,min_eq_left u]
    linarith only [e,loom_nn X, mul_nonneg p q]
  have z := loom_sq (X+Y) (add_nonneg p q)
  rw [show loomCap X = X^2 by rw [loomCap,min_eq_right (le_of_not_ge a)],
      show loomCap Y = Y^2 by rw [loomCap,min_eq_right (le_of_not_ge b)]]
  linarith only [z]

lemma loom_cross (p : 0 ≤ X) (q : 0 ≤ Y) :
    |loomCap (X+Y)-(loomCap X+loomCap Y)| ≤ 2*X*Y := by
  refine abs_le.mpr ⟨?_,by linarith only [loom_step p q]⟩
  rcases le_total X Y with a|a
  · have h := loom_mono q (le_add_of_nonneg_left p)
    nlinarith only [h,loom_sq X p,mul_le_mul_of_nonneg_left a p, mul_nonneg p q]
  have h := loom_mono p (le_add_of_nonneg_right q)
  nlinarith only [h,loom_sq Y q,mul_le_mul_of_nonneg_right a q, mul_nonneg p q]

lemma loom_gate (p : 0 ≤ X) (q : 0 ≤ Y) :
    |loomCap (X+Y)-(loomCap X+loomCap Y)| ≤ 2*Y := by
  have c : loomCap Y ≤ Y := by
    by_cases b : 1 ≤ Y
    · simpa only [loomCap,min_eq_left b,one_pow] using b
    exact (loom_sq _ q).trans (by nlinarith [le_of_not_ge b])
  have h := loom_mono p (le_add_of_nonneg_right q)
  refine abs_le.mpr ⟨by linarith only [h,c,q],?_⟩
  by_cases a : 1 ≤ X
  · have u : 1 ≤ X+Y := by linarith
    have e : loomCap (X+Y) = loomCap X := by
      simp only [loomCap,min_eq_left a,min_eq_left u]
    linarith only [e,q,loom_nn Y]
  nlinarith only [loom_step p q,mul_le_mul_of_nonneg_right (le_of_not_ge a) q]

end CollatzConjecture.Ceiling.CappedParentBalance

namespace CollatzConjecture.Ceiling.CappedParentBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ParentBalanceReserve
open CertifiedTargetMargin (total total_norm)
open RayAccounting (visit_nonneg visit_along visit_fork)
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

lemma loom_par : u ∈ parents (2*z) z ↔ collatzStep u = z :=
  ⟨fun h => (mem_filter.mp h).2,parent_mem⟩

lemma loom_options (z : ℕ) :
    parents (2*z) z = {2*z} ∨ ∃ u, u ≠ 2*z ∧ parents (2*z) z = {u,2*z} := by
  by_cases a : ∃ u, u ≠ 2*z ∧ collatzStep u = z
  · obtain ⟨u,d,e⟩ := a
    refine Or.inr ⟨u,d,?_⟩
    ext x
    rw [loom_par,mem_insert,mem_singleton]
    simp only [collatzStep,Nat.even_iff] at e ⊢
    split at e <;> split <;> omega
  left
  ext x
  rw [loom_par,mem_singleton]
  exact ⟨fun r => by_contra fun d => a ⟨x,d,r⟩,fun h => by rw [h];simp [collatzStep]⟩

lemma loom_cycle (a : Cyclic z) :
    ∃ u ∈ parents (2*z) z, Cyclic u ∧ reachesTarget u z := by
  obtain ⟨t,h,s⟩ := a
  cases t with
  | zero => omega
  | succ t =>
    rw [Function.iterate_succ_apply'] at s
    have e : reachesTarget (collatzStep^[t] z) z := ⟨t,rfl⟩
    refine ⟨_,loom_par.mpr s,?_,e⟩
    exact Cyclic.forward (x:=z) ⟨t+1,h,by rw [Function.iterate_succ_apply',s]⟩ e

lemma loom_cycle_eq (p : DensityList f) (c : Cyclic u) (h : collatzStep u = z) :
    f z = f u := by
  have r : reachesTarget z u := ⟨1,h⟩
  obtain ⟨a,t,q,w⟩ := loom_cycle (c.forward r)
  have e := q.injective c ((loom_par.mp t).trans h.symm)
  exact le_antisymm (visit_along p (e ▸ w)) (visit_along p r)

noncomputable def loomDoors (z : ℕ) := (parents (2*z) z).filter Door

noncomputable def loomFee (f : ℕ → ℝ) (z : ℕ) := ∑ u ∈ loomDoors z, f u

lemma loom_fee_nn (p : DensityList f) (z : ℕ) : 0 ≤ loomFee f z :=
  sum_nonneg fun u _ => visit_nonneg p u

lemma loom_fee (p : DensityList f) (h : collatzStep u = z) (v : ¬Cyclic u)
    (a : Cyclic z) : f u ≤ loomFee f z :=
  single_le_sum (f:=f) (fun u _ => visit_nonneg p u)
    (mem_filter.mpr ⟨loom_par.mpr h,show Door u from ⟨v,h.symm ▸ a⟩⟩)

end CollatzConjecture.Ceiling.CappedParentBalance

namespace CollatzConjecture.Ceiling.CappedParentBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ParentBalanceReserve
open CertifiedTargetMargin (total total_norm)
open RayAccounting (visit_nonneg visit_along visit_fork)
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

lemma loom_one (p : DensityList f) (z : ℕ) : f z ≤ 1 := by
  refine le_of_tendsto (p z) (Eventually.of_forall fun n => ?_)
  change positiveStartsFraction (reachesTarget z) n ≤ 1
  rw [← total_norm]
  rcases Nat.eq_zero_or_pos n with rfl|a
  · simp
  rw [div_le_iff₀ (by exact_mod_cast a : (0:ℝ) < n),one_mul]
  calc
    _ ≤ ∑ _x ∈ Icc 1 n, (1:ℝ) := sum_le_sum fun _ _ => (flag_bounds _).2
    _ = _ := by simp

lemma loom_pack (p : DensityList f) (s : ∀ a ∈ S, Door a) :
    (∑ a ∈ S, f a) ≤ 1 := by
  refine le_of_tendsto (tendsto_finsetSum (f:=fun a n => predecessorFraction a n)
    (a:=f) S (fun a _ => p a)) (Eventually.of_forall fun n => ?_)
  change (∑ a ∈ S, positiveStartsFraction (reachesTarget a) n) ≤ 1
  simp_rw [← total_norm]
  rw [← sum_div]
  rcases Nat.eq_zero_or_pos n with rfl|u
  · simp
  rw [div_le_iff₀ (by exact_mod_cast u : (0:ℝ) < n),one_mul]
  unfold total
  rw [sum_comm]
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans (by simp)
  intro x _
  by_cases e : ∃ a ∈ S, reachesTarget a x
  · obtain ⟨a,m,r⟩ := e
    rw [sum_eq_single_of_mem a m,flag_yes r]
    intro b t d
    exact flag_no fun h => d (door_unique (s b t) (s a m) h r)
  rw [sum_eq_zero fun a m => flag_no fun h => e ⟨a,m,h⟩]
  exact zero_le_one

lemma loom_fees (p : DensityList f) : Summable (loomFee f) := by
  refine summable_of_sum_range_le (c:=1) (loom_fee_nn p) fun n => ?_
  have h : (↑(range n) : Set ℕ).PairwiseDisjoint loomDoors := by
    intro i _ j _ d
    exact disjoint_left.mpr fun x r t =>
      d ((loom_par.mp (mem_filter.mp r).1).symm.trans (loom_par.mp (mem_filter.mp t).1))
  unfold loomFee
  rw [← sum_biUnion h]
  apply loom_pack p
  intro a m
  obtain ⟨u,_,t⟩ := mem_biUnion.mp m
  exact (mem_filter.mp t).2

end CollatzConjecture.Ceiling.CappedParentBalance

namespace CollatzConjecture.Ceiling.CappedParentBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ParentBalanceReserve
open CertifiedTargetMargin (total total_norm)
open RayAccounting (visit_nonneg visit_along visit_fork)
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

noncomputable def loomRead (F G : ℕ → ℝ) (z : ℕ) :=
  loomCap (F z) - ∑ u ∈ parents (2*z) z, loomCap (G u)

noncomputable def loomBound (f : ℕ → ℝ) (C : ℝ) (z : ℕ) :=
  C^2 * |targetBalance f z| + 2*C*loomFee f z

lemma loom_cost (p : DensityList f) (C : ℝ) : Summable (loomBound f C) :=
  ((junco_summable p).mul_left (C^2)).add ((loom_fees p).mul_left (2*C))

lemma loom_cross_cost (p : DensityList f) (c : 0 ≤ C) (v : ¬Cyclic z)
    (a : parents (2*z) z = {x,y}) (d : x ≠ y) (r : collatzStep x = z)
    (s : collatzStep y = z) (m : 0 ≤ X) (n : 0 ≤ Y) (j : X ≤ C * f x) (k : Y ≤ C * f y) :
    |loomCap (X+Y)-(loomCap X+loomCap Y)| ≤ loomBound f C z := by
  have b := visit_fork p v d r s
  have h := pow_le_pow_left₀ (add_nonneg (visit_nonneg p x) (visit_nonneg p y)) b 2
  have t : 2*f x*f y ≤ |targetBalance f z| := by
    refine le_trans ?_ (le_abs_self _)
    rw [targetBalance,a,sum_pair d]
    linarith only [h]
  refine (loom_cross m n).trans ?_
  unfold loomBound
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (loom_fee_nn p z))
  calc
    _ ≤ 2*(C*f x)*(C*f y) := mul_le_mul (mul_le_mul_of_nonneg_left j (by norm_num)) k n
      (mul_nonneg (by norm_num) (m.trans j))
    _ = C^2*(2*f x*f y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left t (sq_nonneg C)

lemma loom_gate_cost (p : DensityList f) (c : 0 ≤ C)
    (r : collatzStep x = z) (s : collatzStep y = z)
    (d : x ≠ y) (w : Cyclic x) (m : 0 ≤ X) (n : 0 ≤ Y)
    (k : ¬Cyclic y → Y ≤ C * f y) :
    |loomCap (X+Y)-(loomCap X+loomCap Y)| ≤ loomBound f C z := by
  have t : ¬Cyclic y := fun h => d (w.injective h (r.trans s.symm))
  refine (loom_gate m n).trans ?_
  unfold loomBound
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((k t).trans
    (mul_le_mul_of_nonneg_left (loom_fee p s t (w.forward ⟨1,r⟩)) c)) (by norm_num)

end CollatzConjecture.Ceiling.CappedParentBalance

namespace CollatzConjecture.Ceiling.CappedParentBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ParentBalanceReserve
open CertifiedTargetMargin (total total_norm)
open RayAccounting (visit_nonneg visit_along visit_fork)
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

def LoomConserved (F G : ℕ → ℝ) :=
  ∀ z, F z = ∑ u ∈ parents (2*z) z, G u

def LoomPaid (f G : ℕ → ℝ) (C : ℝ) :=
  ∀ u, 0 ≤ G u ∧ (¬Cyclic u → G u ≤ C * f u)

lemma loom_majorant {G : ℕ → ℝ} (p : DensityList f)
    (c : 0 ≤ C) (h : LoomConserved F G) (v : LoomPaid f G C) (z : ℕ) :
    |loomRead F G z| ≤ loomBound f C z := by
  rw [loomRead,h z]
  rcases loom_options z with a|⟨u,d,a⟩
  · rw [a,sum_singleton,sum_singleton,sub_self,abs_zero]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (loom_fee_nn p z))
  rw [a,sum_pair d,sum_pair d]
  have r := loom_par.mp (show u ∈ parents (2*z) z by rw [a];simp)
  have s : collatzStep (2*z) = z := by simp [collatzStep]
  by_cases b : Cyclic z
  · obtain ⟨i,m,e,_⟩ := loom_cycle b
    rw [a,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact loom_gate_cost p c r s d e (v i).1 (v _).1 (v _).2
    rw [add_comm (G u),add_comm (loomCap (G u))]
    exact loom_gate_cost p c s r d.symm e (v _).1 (v _).1 (v _).2
  exact loom_cross_cost p c b a d r s (v _).1 (v _).1
    ((v _).2 (fun t => b (t.forward ⟨1,r⟩)))
    ((v _).2 (fun t => b (t.forward ⟨1,s⟩)))

end CollatzConjecture.Ceiling.CappedParentBalance

namespace CollatzConjecture.Ceiling.CappedParentBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ParentBalanceReserve
open CertifiedTargetMargin (total total_norm)
open RayAccounting (visit_nonneg visit_along visit_fork)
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

noncomputable def loomMark (f : ℕ → ℝ) (ρ : ℝ) (u : ℕ) :=
  if Cyclic u then (1:ℝ) else (ρ*f u)^2

lemma loom_replace (p : DensityList f) (ρ : ℝ) (z : ℕ) :
    loomMark f ρ z - (ρ*f z)^2 =
      ∑ u ∈ parents (2*z) z, (loomMark f ρ u - (ρ*f u)^2) := by
  by_cases b : Cyclic z
  · obtain ⟨i,m,e,_⟩ := loom_cycle b
    rw [sum_eq_single_of_mem i m]
    · rw [loomMark,loomMark,ite_eq_left b,ite_eq_left e,loom_cycle_eq p e (loom_par.mp m)]
    intro j t d
    have v : ¬Cyclic j :=
      fun x => d (x.injective e ((loom_par.mp t).trans (loom_par.mp m).symm))
    rw [loomMark,ite_eq_right v,sub_self]
  rw [loomMark,ite_eq_right b,sub_self]
  symm
  apply sum_eq_zero
  intro u m
  have v : ¬Cyclic u := fun x => b (x.forward ⟨1,loom_par.mp m⟩)
  rw [loomMark,ite_eq_right v,sub_self]

lemma loom_identify (p : DensityList f) (ρ : ℝ) (z : ℕ) :
    loomMark f ρ z - (∑ u ∈ parents (2*z) z, loomMark f ρ u)
      = ρ^2 * targetBalance f z := by
  have h := loom_replace p ρ z
  rw [sum_sub_distrib] at h
  simp_rw [mul_pow] at h
  rw [← mul_sum] at h
  rw [targetBalance,mul_sub]
  linarith only [h]

def LoomSettles (f : ℕ → ℝ) (ρ : ℝ) (g : ℕ → ℕ → ℝ) :=
  ∀ z, Tendsto (fun n => loomCap (g n z)) atTop (𝓝 (loomMark f ρ z))

lemma loom_point {G : ℕ → ℕ → ℝ} (p : DensityList f)
    (a : LoomSettles f ρ g) (b : LoomSettles f ρ G) (z : ℕ) :
    Tendsto (fun n => loomRead (g n) (G n) z) atTop (𝓝 (ρ^2 * targetBalance f z)) := by
  rw [← loom_identify p]
  exact (a z).sub (tendsto_finsetSum (f:=fun u n => loomCap (G n u))
    (a:=loomMark f ρ) (parents (2*z) z) (fun u _ => b u))

end CollatzConjecture.Ceiling.CappedParentBalance

namespace CollatzConjecture.Ceiling.CappedParentBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ParentBalanceReserve
open CertifiedTargetMargin (total total_norm)
open RayAccounting (visit_nonneg visit_along visit_fork)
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

structure LoomData (f : ℕ → ℝ) (ρ : ℝ) (F G : ℕ → ℕ → ℝ) : Prop where
  current : LoomSettles f ρ F
  incoming : LoomSettles f ρ G
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, LoomConserved (F n) (G n) ∧ LoomPaid f (G n) C

variable {G : ℕ → ℕ → ℝ}

lemma loom_envelope (p : DensityList f) (h : LoomData f ρ g G) :
    ∃ B : ℕ → ℝ, Summable B ∧ ∀ᶠ n in atTop, ∀ z, |loomRead (g n) (G n) z| ≤ B z := by
  obtain ⟨C,c,k⟩ := h.bound
  refine ⟨loomBound f C,loom_cost p _,?_⟩
  filter_upwards [k] with n v
  exact loom_majorant p c v.1 v.2

theorem loom_norm (p : DensityList f) (h : LoomData f ρ g G) :
    (∀ᶠ n in atTop, Summable (fun z => |loomRead (g n) (G n) z - ρ^2 * targetBalance f z|)) ∧
    Tendsto (fun n => ∑' z, |loomRead (g n) (G n) z - ρ^2 * targetBalance f z|)
      atTop (𝓝 0) := by
  obtain ⟨B,k,b⟩ := loom_envelope p h
  have v := k.add ((junco_summable p).mul_left (ρ^2))
  have a : ∀ᶠ n in atTop, ∀ z, |loomRead (g n) (G n) z - ρ^2 * targetBalance f z| ≤
      B z + ρ^2 * |targetBalance f z| := by
    filter_upwards [b] with n u
    intro z
    refine (abs_sub _ _).trans (add_le_add (u z) ?_)
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  constructor
  · filter_upwards [a] with n u
    exact Summable.of_nonneg_of_le (fun z => abs_nonneg _) u v
  have t := tendsto_tsum_of_dominated_convergence (𝓕:=atTop)
    (f:=fun n z => |loomRead (g n) (G n) z - ρ^2 * targetBalance f z|)
    (g:=fun _ => (0:ℝ)) v
  simp only [tsum_zero] at t
  refine t (fun z => ?_) ?_
  · have j := ((loom_point p h.current h.incoming z).sub_const (ρ^2 * targetBalance f z)).abs
    rw [sub_self,abs_zero] at j
    exact j
  filter_upwards [a] with n u
  intro z
  rw [Real.norm_eq_abs,abs_abs]
  exact u z

end CollatzConjecture.Ceiling.CappedParentBalance

namespace CollatzConjecture.Ceiling.CappedParentBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ParentBalanceReserve
open CertifiedTargetMargin (total total_norm)
open RayAccounting (visit_nonneg visit_along visit_fork)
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

variable {G : ℕ → ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

lemma loom_total (p : DensityList f) (w : CommonLaw μ) :
    (∑' z, targetBalance f z) = μ Set.Infinite := by
  have b := (junco_summable p).of_abs.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique (b.comp (tendsto_add_atTop_nat 1)) (signed_limit p w)

lemma loom_all (p : DensityList f) (w : CommonLaw μ) :
    (∑' z, |targetBalance f z|) = obstruction μ + 2*f 8^2 :=
  tendsto_nhds_unique (junco_summable p).hasSum.tendsto_sum_nat (junco_full p w)

theorem loom_signed (p : DensityList f) (w : CommonLaw μ) (h : LoomData f ρ g G) :
    Tendsto (fun n => ∑' z, loomRead (g n) (G n) z) atTop (𝓝 (ρ^2 * μ Set.Infinite)) := by
  obtain ⟨B,k,b⟩ := loom_envelope p h
  rw [← loom_total p w,← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence k (loom_point p h.current h.incoming) ?_
  simpa only [Real.norm_eq_abs] using b

theorem loom_absolute (p : DensityList f) (w : CommonLaw μ) (h : LoomData f ρ g G) :
    Tendsto (fun n => ∑' z, |loomRead (g n) (G n) z|) atTop
      (𝓝 (ρ^2 * (obstruction μ + 2*f 8^2))) := by
  obtain ⟨B,k,b⟩ := loom_envelope p h
  rw [← loom_all p w,← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence k (fun z => ?_) ?_
  · have u := (loom_point p h.current h.incoming z).abs
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at u
    exact u
  simpa only [Real.norm_eq_abs,abs_abs] using b

noncomputable def loomScore (F G : ℕ → ℝ) :=
  (∑' z, |loomRead F G z|) - 2*|loomRead F G 4|

theorem loom_score (p : DensityList f) (w : CommonLaw μ) (h : LoomData f ρ g G) :
    Tendsto (fun n => loomScore (g n) (G n)) atTop (𝓝 (ρ^2 * obstruction μ)) := by
  have u := (loom_point p h.current h.incoming 4).abs
  rw [show targetBalance f 4 = -f 8^2 from
    tendsto_nhds_unique (balance_limit p 4) (((p 8).pow 2).neg.congr fun N => (reference N).symm),
    abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _)] at u
  have r := (loom_absolute p w h).sub (u.const_mul 2)
  rw [show ρ^2 * (obstruction μ + 2 * f 8 ^ 2) - 2 * (ρ ^ 2 * f 8 ^ 2) =
       ρ^2 * obstruction μ by ring] at r
  exact r

end CollatzConjecture.Ceiling.CappedParentBalance

namespace CollatzConjecture.Ceiling.CappedParentBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ParentBalanceReserve
open CertifiedTargetMargin (total total_norm)
open RayAccounting (visit_nonneg visit_along visit_fork)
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

variable {G : ℕ → ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

theorem loom_test (p : DensityList f) (r : 0 < ρ) (h : LoomData f ρ g G) :
    (∀ ε : ℝ, 0 < ε → ∀ N, ∃ n ≥ N, loomScore (g n) (G n) < ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  obtain ⟨μ,w⟩ := common_law
  have t := loom_score p w h
  rw [← obstruction_zero_iff w]
  constructor
  · intro l
    by_contra v
    have d : 0 < obstruction μ := lt_of_le_of_ne (obstruction_nonneg w) (Ne.symm v)
    have a : 0 < ρ^2 * obstruction μ := by positivity
    obtain ⟨N,b⟩ := eventually_atTop.1 (t.eventually
      (lt_mem_nhds (show ρ^2 * obstruction μ/2 < ρ^2 * obstruction μ by linarith)))
    obtain ⟨n,k,g⟩ := l _ (half_pos a) N
    exact (not_lt.mpr (b n k).le) g
  intro v ε e N
  rw [v,mul_zero] at t
  exact ((eventually_ge_atTop N).and (t.eventually (gt_mem_nhds e))).exists

theorem loom_strict (p : DensityList f) (r : 0 < ρ) (h : LoomData f ρ g G)
    (b : ∀ N, ∃ n ≥ N, loomScore (g n) (G n) ≤ 0) :
    ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  refine (loom_test p r h).1 fun ε e N => ?_
  obtain ⟨n,k,t⟩ := b N
  exact ⟨n,k,t.trans_lt e⟩

end CollatzConjecture.Ceiling.CappedParentBalance
