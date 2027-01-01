import Collatz.Community.Ledger.TritRowTransport
import Collatz.Community.Ledger.ShortcutSparsity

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
# Compare x and its immediate shortcut successor in just one table

On the odd inputs x<3^k use the positive part of
(3*h(k+1,x) - 2*h(k+1,Tx))/(3*x). Both entries have depth k+1.

* juniper_gap_limit. The sum of the pointwise absolute differences
  from the positive row increments of TritRowTransport tends to zero.
  Bounded vertices are paid from the decreasing budget. Along an
  escaping path the alternate parents have summable root weight.
  Every finite depth is controlled by ShortcutSparsity.every_depth.
* juniper_zero and juniper_test. Vanishing of the sum, or just a
  cofinally vanishing maximum, is equivalent to NoDivergentOrbit.
* juniper_persist. Every fixed positive drop is eventually on an
  escaping orbit and remains visible along subsequent odd iterates.

No upper estimate ruling out these drops is assumed or proved.
The cycle step is separate.
-/

namespace CollatzConjecture.Ceiling.SingleTableDrop
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation ShortcutSparsity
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


/-- Discounted decrease across an odd shortcut, using only depth k+1. -/
noncomputable def juniperDrop (k x : ℕ) :=
  if x < 3^k ∧ Odd x then
    max ((3*h (k+1) x - 2*h (k+1) (T x))/(3*(x:ℝ))) 0
  else 0

noncomputable def juniperFee (k x : ℕ) :=
  if x < 3^k ∧ Odd x then h (k+1) (2*T x) / (3*(x:ℝ)) else 0

noncomputable def juniperError (k x : ℕ) := galeMass 1 k x - juniperDrop k x

lemma juniper_formula (k x : ℕ) :
    juniperDrop k x = max (galeRow k x - juniperFee k x) 0 := by
  rw [juniperDrop,gale_raw,juniperFee]
  split
  · next g =>
      have t := T_odd g.2
      have u : T x%3=2 := by omega
      have v : inputAt (T x) = x := by unfold inputAt;omega
      rw [trit_step k (T x),ite_eq_left u,v]
      congr 1
      have l : 0 < (x:ℝ) := by exact_mod_cast g.2.pos
      field_simp
      ring
  simp

lemma juniper_box (k x : ℕ) :
    0 ≤ juniperDrop k x ∧ juniperDrop k x ≤ galeMass 1 k x ∧
    0 ≤ juniperError k x ∧ juniperError k x ≤ juniperFee k x := by
  have v : 0 ≤ juniperFee k x := by
    unfold juniperFee
    split
    · exact div_nonneg (h_nonneg ..) (by positivity)
    exact le_rfl
  have a : juniperDrop k x ≤ galeMass 1 k x := by
    rw [juniper_formula,galeMass,one_mul]
    exact max_le_max (sub_le_self _ v) le_rfl
  rw [juniperError]
  refine ⟨by rw [juniper_formula];exact le_max_right ..,a,sub_nonneg.mpr a,?_⟩
  rw [juniper_formula,galeMass,one_mul,sub_le_iff_le_add]
  exact max_le (by linarith only [le_max_left (galeRow k x-juniperFee k x) 0])
    (add_nonneg v (le_max_right ..))

end CollatzConjecture.Ceiling.SingleTableDrop

namespace CollatzConjecture.Ceiling.SingleTableDrop
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation ShortcutSparsity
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


lemma juniper_stem (x : ℕ) : rootValue x ≤ rootValue (oddStem x) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.eq_zero_or_pos x with rfl|u
    · simp [oddStem]
    rcases Nat.even_or_odd x with e|o
    · rw [← stem_even e]
      have h : T x < x := by rw [T,ite_eq_left e];omega
      refine le_trans ?_ (ih (T x) h)
      obtain ⟨y,rfl⟩ := e
      rw [← two_mul,T_even]
      exact root_half_step _
    rw [stem_odd o]

noncomputable def juniperSide (x : ℕ) := if Odd x then rootValue (2*T x) else 0

lemma juniper_side (x : ℕ) : 0 ≤ juniperSide x ∧
    juniperSide x ≤ rootValue (oddAdvance x) - rootValue x + traceCost x := by
  have t : factor x*rootValue x + juniperSide x ≤ rootValue (T x) := by
    by_cases o : Odd x
    · rw [juniperSide,ite_eq_left o]
      exact double_input o
    rw [juniperSide,ite_eq_right o,add_zero]
    exact root_forward _
  have g : factor x*rootValue x + juniperSide x ≤ rootValue (oddAdvance x) :=
    t.trans (juniper_stem _)
  rw [cost_eq,paid]
  refine ⟨?_,by linarith only [g]⟩
  unfold juniperSide
  split
  · exact root_nonneg _
  exact le_rfl

lemma juniper_bound (v : TraceFloor C) (k x : ℕ) :
    juniperFee k x ≤ (4/C)*juniperSide x := by
  by_cases g : x < 3^k ∧ Odd x
  · rw [juniperFee,ite_eq_left g,juniperSide,ite_eq_left g.2]
    have w := every_depth v k (2*T x)
    have h : ((2*T x:ℕ):ℝ) ≤ 2*(3*(x:ℝ)) := by
      exact_mod_cast (show 2*T x ≤ 2*(3*x) by have := T_odd g.2;have := g.2.pos;omega)
    have l := mul_le_mul_of_nonneg_left h (root_nonneg (2*T x))
    have p : 0 < (x:ℝ) := by exact_mod_cast g.2.pos
    have a := v.1
    rw [traceValue] at w
    field_simp
    linarith only [l,w]
  rw [juniperFee,ite_eq_right g]
  exact mul_nonneg (div_nonneg (by norm_num) v.1.le) (juniper_side x).1

end CollatzConjecture.Ceiling.SingleTableDrop

namespace CollatzConjecture.Ceiling.SingleTableDrop
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation ShortcutSparsity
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


lemma juniper_initial (p : 0 < N) (x : ℕ) : initialMean N (firstWeight x) ≤ 1 := by
  have v : 0 < (N:ℝ) := by exact_mod_cast p
  rw [initialMean,div_le_iff₀ v,one_mul]
  have h : (∑ y ∈ Icc 1 N, firstWeight x y) ≤ ∑ _y ∈ Icc 1 N, (1:ℝ) :=
    sum_le_sum fun y _ => (first_range _ _).2
  simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] using h

lemma juniper_low (v : ¬Bounded x) : rootValue x ≤ scale := by
  have f : ¬Arrive x (T x) := by
    rintro ⟨i,g⟩
    have d := clock_strict shortcut_clock v (show 0 < i+1 by omega)
    rw [Function.iterate_zero_apply,Function.iterate_succ_apply,g] at d
    exact d rfl
  by_contra! h
  obtain ⟨N,l,p⟩ := ((eventually_gt_atTop 0).and
    (uniform_nonperiodic _ (sub_pos.mpr h))).exists
  have r := (abs_lt.mp (p x (escaping_pos v) f)).1
  have t := mul_le_mul_of_nonneg_left (juniper_initial l x) scale_pos.le
  linarith only [r,t]

/-- At odd steps of one escaping path, the alternate parent
has summable root weight. -/
theorem juniper_ray (v : ¬Bounded x) :
    Summable (fun i : ℕ => juniperSide (oddAdvance^[i] x)) := by
  let f := fun i : ℕ => oddAdvance^[i] x
  have p := clock_injective odd_advance_clock v
  refine summable_of_sum_range_le (c:=scale+∑' t, traceCost t)
    (fun i => (juniper_side _).1) fun n => ?_
  have h := sum_le_sum (s:=range n) (fun i _ => (juniper_side (f i)).2)
  change (∑ i ∈ range n, juniperSide (f i)) ≤ _
  apply h.trans
  rw [sum_add_distrib]
  have a : ∑ i ∈ range n, (rootValue (oddAdvance (f i))-rootValue (f i)) =
      rootValue (f n) - rootValue (f 0) := by
    simpa only [f,Function.iterate_succ_apply'] using
      sum_range_sub (fun i => rootValue (f i)) n
  rw [a,← sum_image (f:=traceCost) (g:=f) p.injOn]
  exact add_le_add ((sub_le_self _ (root_nonneg _)).trans
    (juniper_low (escaping_later v (clock_reach odd_advance_clock x n))))
    (trace_cost_sum.sum_le_tsum _ (fun t _ => cost_nonneg t))

end CollatzConjecture.Ceiling.SingleTableDrop

namespace CollatzConjecture.Ceiling.SingleTableDrop
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation ShortcutSparsity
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


lemma juniper_shadow (k x : ℕ) :
    0 ≤ juniperError k x ∧ juniperError k x ≤ galeMass 1 k x := by
  obtain ⟨l,_,u,_⟩ := juniper_box k x
  exact ⟨u,sub_le_self _ l⟩

lemma juniper_bounded (v : Bounded x) (m : ℕ) :
    Tendsto (fun t : ℕ => juniperError (m+t) (oddAdvance^[t] x)) atTop (𝓝 0) := by
  have a : Tendsto (fun t : ℕ => galeBudget 1 (m+t) - galeLimit 1) atTop (𝓝 0) := by
    simpa [Function.comp_def,add_comm] using
      ((gale_event 1).sub_const (galeLimit 1)).comp (tendsto_add_atTop_nat m)
  refine squeeze_zero (fun t => (juniper_shadow _ _).1) (fun t => ?_) a
  exact (juniper_shadow _ _).2.trans (gale_one 1 (m+t)
    ((ancestor_bounded (clock_reach odd_advance_clock x t)).mp v))

theorem juniper_follow (x m : ℕ) :
    Tendsto (fun t : ℕ => juniperError (m+t) (oddAdvance^[t] x)) atTop (𝓝 0) := by
  by_cases v : Bounded x
  · exact juniper_bounded v m
  obtain ⟨c,h⟩ := floor_exists
  have a := (juniper_ray v).tendsto_atTop_zero.const_mul (4/c)
  rw [mul_zero] at a
  exact squeeze_zero (fun t => (juniper_shadow _ _).1)
    (fun t => (juniper_box _ _).2.2.2.trans (juniper_bound h _ _)) a

end CollatzConjecture.Ceiling.SingleTableDrop

namespace CollatzConjecture.Ceiling.SingleTableDrop
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation ShortcutSparsity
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


noncomputable def juniperSum (k : ℕ) := ∑ x ∈ range (3^k), juniperDrop k x

noncomputable def juniperGap (k : ℕ) := ∑ x ∈ range (3^k), juniperError k x

lemma juniper_gap (k : ℕ) : juniperGap k = galeTotal 1 k - juniperSum k := by
  simp only [juniperGap,juniperError,sum_sub_distrib,galeTotal,juniperSum]

lemma juniper_nonneg (k : ℕ) : 0 ≤ juniperGap k :=
  sum_nonneg fun x _ => (juniper_shadow k x).1

lemma juniper_sub (k : ℕ) (S : Finset ℕ) :
    (∑ x ∈ S, juniperDrop k x) ≤ juniperSum k := by
  have e : ∑ x ∈ S, juniperDrop k x =
      ∑ x ∈ S ∩ range (3^k), juniperDrop k x := by
    refine (sum_subset inter_subset_left fun x u g => ?_).symm
    have h : ¬ x < 3^k := fun t => g (mem_inter.mpr ⟨u,mem_range.mpr t⟩)
    simp [juniperDrop,h]
  rw [e]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun x _ _ => (juniper_box _ _).1)

lemma juniper_capture (m t : ℕ) :
    juniperGap (m+t) ≤ galeTail 1 m + ∑ x ∈ range (3^m),
      juniperError (m+t) (oddAdvance^[t] x) := by
  let S := (range (3^m)).image (oddAdvance^[t])
  have v : (∑ x ∈ S, juniperError (m+t) x) ≤
      ∑ x ∈ range (3^m), juniperError (m+t) (oddAdvance^[t] x) :=
    sum_image_le_of_nonneg (fun _ _ => (juniper_shadow _ _).1)
  have f : galeBudget 1 (m+t) - galeHit 1 (m+t) S ≤ galeTail 1 m :=
    gale_capture _ _ _
  rw [galeBudget,galeHit] at f
  simp only [juniperError,sum_sub_distrib] at v
  rw [juniper_gap]
  simp only [juniperError,sum_sub_distrib]
  linarith only [v,f,juniper_sub (m+t) S,gale_tail_nonneg 1 (m+t)]

end CollatzConjecture.Ceiling.SingleTableDrop

namespace CollatzConjecture.Ceiling.SingleTableDrop
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation ShortcutSparsity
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


/-- The sum of the pointwise errors goes to zero without any assumption
about escape or periodic orbits. -/
theorem juniper_gap_limit : Tendsto juniperGap atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨m,l⟩ := ((gale_tail_zero 1).eventually (gt_mem_nhds (half_pos e))).exists
  have v : Tendsto (fun t => ∑ x ∈ range (3^m),
      juniperError (m+t) (oddAdvance^[t] x)) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum (range (3^m))
      (fun x _ => juniper_follow x m)
  obtain ⟨N,h⟩ := eventually_atTop.1 (v.eventually (gt_mem_nhds (half_pos e)))
  filter_upwards [eventually_ge_atTop (m+N)] with k u
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (juniper_nonneg _)]
  exact (juniper_capture m t).trans_lt
    (by simpa only [add_halves] using add_lt_add l (h t (by omega)))

theorem juniper_limit : Tendsto juniperSum atTop (𝓝 (galeLimit 1)) := by
  have v := (gale_total_limit 1).sub juniper_gap_limit
  rw [sub_zero] at v
  exact v.congr fun k => by rw [juniper_gap,sub_sub_cancel]

theorem juniper_zero : Tendsto juniperSum atTop (𝓝 0) ↔ NoDivergentOrbit :=
  ⟨fun h => gale_small_iff.mp (tendsto_nhds_unique juniper_limit h),
    fun h => (gale_small_iff.mpr h) ▸ juniper_limit⟩

lemma juniper_uniform (k x : ℕ) : juniperError k x ≤ juniperGap k := by
  by_cases u : x < 3^k
  · exact single_le_sum (f:=juniperError k) (fun y _ => (juniper_shadow k y).1)
      (mem_range.mpr u)
  have f : galeMass 1 k x = 0 := by simp [galeMass,gale_raw,u]
  exact (juniper_shadow k x).2.trans (f.trans_le (juniper_nonneg k))

end CollatzConjecture.Ceiling.SingleTableDrop

namespace CollatzConjecture.Ceiling.SingleTableDrop
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation ShortcutSparsity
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


/-- Only one table and a local comparison at each odd x. -/
def JuniperSmall :=
  ∀ c : ℝ, 0 < c → ∀ M : ℕ, ∃ k ≥ M, ∀ x < 3^k, Odd x →
    3*h (k+1) x ≤ 2*h (k+1) (T x) + c*(3*(x:ℝ))

lemma juniper_unit (l : x < 3^k) (o : Odd x) (v : 0 ≤ C) :
    juniperDrop k x ≤ C ↔ 3*h (k+1) x ≤ 2*h (k+1) (T x) + C*(3*(x:ℝ)) := by
  have p : 0 < (x:ℝ) := by exact_mod_cast o.pos
  rw [juniperDrop,ite_eq_left (And.intro l o),max_le_iff,and_iff_left v,
    div_le_iff₀ (by positivity),sub_le_iff_le_add,add_comm _ (2*h _ _)]

theorem juniper_test : JuniperSmall ↔ NoDivergentOrbit := by
  rw [← gale_test]
  constructor
  · intro test c l M
    obtain ⟨N,h⟩ := eventually_atTop.mp (juniper_gap_limit.eventually (gt_mem_nhds (half_pos l)))
    obtain ⟨k,g,b⟩ := test (c/2) (half_pos l) (max M N)
    refine ⟨k,by omega,fun x w o => (gale_unit o w l.le).mp ?_⟩
    have e := (juniper_unit w o (half_pos l).le).mpr (b x w o)
    have f := (juniper_uniform k x).trans_lt (h k (by omega))
    unfold juniperError at f
    linarith only [e,f]
  intro test c l M
  obtain ⟨k,g,b⟩ := test c l M
  exact ⟨k,g,fun x w o => (juniper_unit w o l.le).mp
    ((juniper_box k x).2.1.trans ((gale_unit o w l.le).mpr (b x w o)))⟩

theorem juniper_persist (l : 0 < C) :
    ∀ᶠ k in atTop, ∀ y, C ≤ juniperDrop k y →
      ¬Bounded y ∧ ∀ t, C/4 < juniperDrop (k+t) (oddAdvance^[t] y) := by
  obtain ⟨N,h⟩ := eventually_atTop.mp (juniper_gap_limit.eventually
    (gt_mem_nhds (show (0:ℝ)<C/4 by positivity)))
  filter_upwards [eventually_ge_atTop N,gale_persist 1 l] with k g p y e
  obtain ⟨v,u⟩ := p y (e.trans (juniper_box _ _).2.1)
  refine ⟨v,fun t => ?_⟩
  have f := (juniper_uniform (k+t) (oddAdvance^[t] y)).trans_lt (h (k+t) (by omega))
  unfold juniperError at f
  linarith only [f,u t]

end CollatzConjecture.Ceiling.SingleTableDrop
