import Collatz.Community.Ledger.SingleTableDrop
import Collatz.Community.Ledger.TritTableDrawdown
import Collatz.Community.Ledger.TritBandScreen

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
# Sharp rates for single-table comparisons along odd trajectories

Let n=k+m. On each odd x<3^n take t=min(m,n-kk x), where kk is
the ternary digit length. With U the odd advance, P the product
of 3y/(3y+1) over t odd departures, and W_n(y)=h_n(y)/y, sum

    max(W_n(x) - W_n(U^t x)/P, 0).

Both entries come from depth n. laurelSum k m takes t as above.
laurelMax k m takes the maximum over lengths 0 through t separately
for EACH address.

* laurel_sandwich. The excess at the endpoint of any odd segment
  has an all-depth bound from the limiting trace at both ends.
* laurel_window. The discrepancy from the two-table positive
  increase costs a sum of m charges tending to zero per date.
* laurel_long. Both sums divided by m tend to netLimit uniformly
  in k as m grows. laurel_lower and laurel_ceiling give the sharp
  lower and upper rates for arbitrary widths as n grows. Width
  one attains the upper endpoint galeLimit 1 by laurel_short.
* laurel_test and laurel_every. Vanishing along any choice of
  widths on a subsequence and uniform vanishing for the strongest
  adaptive test are each equivalent to NoDivergentOrbit.

These are escape tests only. No vanishing estimate is assumed or
proved. Uses the trit recursion and trace floor, finite capture of
the positive row changes and the uniform drawdown theorem.
-/

namespace CollatzConjecture.Ceiling.OddSegmentRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown
open ShortcutSparsity (every_depth)
open TritBandScreen (kept_pos)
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


/-!
## Controlling the competing parents over an interval

For A = 2/c use two simultaneous positive flows. One is W_j.
The other is A times the limiting flow minus W_j. Thus the
excess at ANY later vertex is dominated by the corresponding
excess for the limiting flow.
-/

lemma laurel_top (p : TraceFloor C) (k y : ℕ) :
    hRow (k+1) y ≤ (2/C)*rootValue y := by
  rcases Nat.eq_zero_or_pos y with rfl|u
  · simpa [hRow] using mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 2) p.1.le)
      (root_nonneg 0)
  have f := every_depth p k y
  have v := p.1
  have w : 0 < (y:ℝ) := by exact_mod_cast u
  rw [traceValue] at f
  rw [hRow]
  field_simp
  linarith only [f]

lemma laurel_half (p : TraceFloor C) (k y : ℕ) :
    0 ≤ hRow (k+2) y - hRow (k+2) (2*y) ∧
    hRow (k+2) y - hRow (k+2) (2*y) ≤
      (2/C) * (rootValue y - rootValue (2*y)) := by
  change 0 ≤ rowNet (k+2) y ∧ rowNet (k+2) y ≤ _
  rw [finite_recursion]
  have z : 0 ≤ 2/C := div_nonneg (by norm_num) p.1.le
  split
  · next a =>
      obtain ⟨e,o⟩ := input_relation a
      have u : T (inputAt y) = y := by have := T_odd o;omega
      have s := double_input o
      rw [u] at s
      refine ⟨mul_nonneg (factor_pos _).le (h_row_nn ..),?_⟩
      refine (mul_le_mul_of_nonneg_left (laurel_top p _ _) (factor_pos _).le).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr s) z
  exact ⟨le_rfl,mul_nonneg z (sub_nonneg.mpr (root_half_step _))⟩

lemma laurel_stem (p : TraceFloor C) (k y : ℕ) :
    0 ≤ hRow (k+2) (oddStem y) - hRow (k+2) y ∧
    hRow (k+2) (oddStem y) - hRow (k+2) y ≤
      (2/C) * (rootValue (oddStem y) - rootValue y) := by
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    rcases Nat.eq_zero_or_pos y with rfl|v
    · simp [oddStem]
    rcases Nat.even_or_odd y with e|o
    · have h : T y < y := by rw [T,ite_eq_left e];omega
      obtain ⟨a,b⟩ := ih (T y) h
      rw [← stem_even e]
      obtain ⟨z,rfl⟩ := e
      rw [← two_mul,T_even] at a b ⊢
      obtain ⟨q,r⟩ := laurel_half p k z
      constructor <;> linarith only [a,b,q,r]
    simp [stem_odd o]

end CollatzConjecture.Ceiling.OddSegmentRates

namespace CollatzConjecture.Ceiling.OddSegmentRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown
open ShortcutSparsity (every_depth)
open TritBandScreen (kept_pos)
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


lemma laurel_arrow (p : TraceFloor C) (o : Odd x) (k : ℕ) :
    0 ≤ hRow (k+2) (oddAdvance x) - factor x * hRow (k+1) x ∧
    hRow (k+2) (oddAdvance x) - factor x * hRow (k+1) x ≤
      (2/C) * (rootValue (oddAdvance x) - factor x * rootValue x) := by
  have f : hRow (k+2) (T x) - hRow (k+2) (2*T x) = factor x * hRow (k+1) x := by
    have q := T_odd o
    have h : T x%3=2 := by omega
    have e : inputAt (T x) = x := by unfold inputAt;omega
    change rowNet (k+2) (T x) = _
    rw [finite_recursion,ite_eq_left h,e]
  obtain ⟨a,b⟩ := laurel_stem p k (T x)
  have w := mul_le_mul_of_nonneg_left (double_input o)
    (div_nonneg (by norm_num : (0:ℝ) ≤ 2) p.1.le)
  unfold oddAdvance
  constructor
  · linarith only [a,f,h_row_nn (k+2) (2*T x)]
  linarith only [b,f,w,laurel_top p (k+1) (2*T x)]

lemma laurel_odd (o : Odd x) (t : ℕ) : Odd (oddAdvance^[t] x) := by
  simpa only [oddPath,stem_odd o] using visits_odd o.pos t

/-- After any number of odd advances, compare with the inherited row. -/
theorem laurel_sandwich (p : TraceFloor C) (o : Odd x) (v : 0 < k) (t : ℕ) :
    0 ≤ hRow (k+t) (oddAdvance^[t] x) - oddDiscount x t * hRow k x ∧
    hRow (k+t) (oddAdvance^[t] x) - oddDiscount x t * hRow k x ≤
      (2/C)*(rootValue (oddAdvance^[t] x) - oddDiscount x t * rootValue x) := by
  induction t with
  | zero => simp [oddDiscount]
  | succ t ih =>
    obtain ⟨i,h⟩ := Nat.exists_eq_succ_of_ne_zero (show k+t ≠ 0 by omega)
    have a := laurel_arrow p (laurel_odd o t) i
    rw [← Nat.add_assoc,Function.iterate_succ_apply',oddDiscount,prod_range_succ,h]
    simp only [oddDiscount,h] at ih
    have w := (factor_pos (oddAdvance^[t] x)).le
    constructor
    · linarith only [a.1,mul_nonneg w ih.1]
    linarith only [a.2,mul_le_mul_of_nonneg_left ih.2 w]

end CollatzConjecture.Ceiling.OddSegmentRates

namespace CollatzConjecture.Ceiling.OddSegmentRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown
open ShortcutSparsity (every_depth)
open TritBandScreen (kept_pos)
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


/-- On an unbounded path the undiscounted part of the trace increases
to a finite supremum. The unspent difference bounds ALL later excesses. -/
noncomputable def laurelValue (y : ℕ) := kept y * rootValue y

noncomputable def laurelLine (y i : ℕ) := laurelValue (oddAdvance^[i] y)

noncomputable def laurelEnd (y : ℕ) := ⨆ i, laurelLine y i

lemma laurel_kept (x : ℕ) :
    kept x = factor x * kept (oddAdvance x) := by
  obtain ⟨i,w,e⟩ := stem_path (T x)
  rw [kept_step,retained_later (T x) i,w,e,one_mul]
  rfl

lemma laurel_path (x i : ℕ) :
    kept x = oddDiscount x i * kept (oddAdvance^[i] x) := by
  induction i with
  | zero => simp [oddDiscount]
  | succ i ih =>
    rw [Function.iterate_succ_apply',oddDiscount,prod_range_succ,mul_assoc,← laurel_kept]
    exact ih

lemma laurel_mono (x : ℕ) : Monotone (laurelLine x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [laurelLine,laurelLine,Function.iterate_succ_apply',laurelValue,laurelValue,laurel_kept,
    mul_comm (factor _),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((root_forward _).trans (juniper_stem _)) (kept_range _).1

lemma laurel_bdd (v : ¬Bounded x) : BddAbove (Set.range (laurelLine x)) := by
  refine ⟨scale,?_⟩
  rintro _ ⟨i,rfl⟩
  exact (mul_le_of_le_one_left (root_nonneg _) (kept_range _).2).trans
    (juniper_low (escaping_later v (clock_reach odd_advance_clock x i)))

lemma laurel_top_line (v : ¬Bounded x) (t : ℕ) :
    laurelValue (oddAdvance^[t] x) ≤ laurelEnd x :=
  le_ciSup (laurel_bdd v) t

lemma laurel_end_le (v : ¬Bounded x) (t : ℕ) :
    laurelEnd (oddAdvance^[t] x) ≤ laurelEnd x := by
  refine ciSup_le fun i => ?_
  rw [laurelLine,← Function.iterate_add_apply]
  exact laurel_top_line v _

theorem laurel_remaining (v : ¬Bounded x) :
    Tendsto (fun t : ℕ => laurelEnd x - laurelValue (oddAdvance^[t] x)) atTop (𝓝 0) := by
  have q : Tendsto (laurelLine x) atTop (𝓝 (laurelEnd x)) :=
    tendsto_atTop_ciSup (laurel_mono x) (laurel_bdd v)
  simpa only [sub_self,laurelLine] using q.const_sub (laurelEnd x)

end CollatzConjecture.Ceiling.OddSegmentRates

namespace CollatzConjecture.Ceiling.OddSegmentRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown
open ShortcutSparsity (every_depth)
open TritBandScreen (kept_pos)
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


noncomputable def laurelTail (c : ℝ) (x : ℕ) :=
  ((2/c)*(laurelEnd x - laurelValue x)) / kept x

lemma laurel_nonneg (p : TraceFloor C) (v : ¬Bounded x) :
    0 ≤ laurelTail C x := by
  have g : laurelValue x ≤ laurelEnd x := laurel_top_line v 0
  exact div_nonneg (mul_nonneg (div_nonneg (by norm_num) p.1.le) (sub_nonneg.mpr g))
    (kept_range _).1

lemma laurel_excess (p : TraceFloor C) (o : Odd x) (v : 0 < k) (t : ℕ)
    (e : ¬Bounded x) :
    hRow (k+t) (oddAdvance^[t] x) / oddDiscount x t - hRow k x ≤
      laurelTail C x := by
  have f := (laurel_sandwich p o v t).2
  have u := (odd_discount_range x t).1
  let y := oddAdvance^[t] x
  have r := mul_le_mul_of_nonneg_left f (kept_range y).1
  rw [laurelTail,le_div_iff₀ (kept_pos e),laurelValue,laurel_path x t]
  have a : (hRow (k+t) y / oddDiscount x t - hRow k x) *
      (oddDiscount x t * kept y) =
      kept y * (hRow (k+t) y - oddDiscount x t * hRow k x) := by
    field_simp
  rw [a]
  refine r.trans ?_
  have h := mul_le_mul_of_nonneg_left (laurel_top_line e t)
    (div_nonneg (by norm_num : (0:ℝ) ≤ 2) p.1.le)
  dsimp only [y]
  rw [laurelValue] at h
  linarith only [h]

theorem laurel_tail_zero (p : TraceFloor C) (v : ¬Bounded x) :
    Tendsto (fun t : ℕ => laurelTail C (oddAdvance^[t] x)) atTop (𝓝 0) := by
  have h := ((laurel_remaining v).const_mul (2/C)).div_const (kept x)
  rw [mul_zero,zero_div] at h
  refine squeeze_zero (fun t => laurel_nonneg p
    (escaping_later v (clock_reach odd_advance_clock x t))) (fun t => ?_) h
  have a := kept_pos v
  have z : kept x ≤ kept (oddAdvance^[t] x) := by
    rw [laurel_path x t]
    exact mul_le_of_le_one_left (kept_range _).1 (odd_discount_range ..).2
  unfold laurelTail
  refine div_le_div₀ ?_ ?_ a z
  · exact mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 2) p.1.le) (sub_nonneg.mpr (laurel_top_line v t))
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (laurel_end_le v t) _) (div_nonneg (by norm_num : (0:ℝ) ≤ 2) p.1.le)

end CollatzConjecture.Ceiling.OddSegmentRates

namespace CollatzConjecture.Ceiling.OddSegmentRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown
open ShortcutSparsity (every_depth)
open TritBandScreen (kept_pos)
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


/-- A charge per positive row which is independent of every later date. -/
noncomputable def laurelFee (c : ℝ) (k y : ℕ) :=
  if Bounded y then galeMass 1 k y else min (galeMass 1 k y) (laurelTail c y)

noncomputable def laurelCost (c : ℝ) (k : ℕ) :=
  ∑ y ∈ range (3^k), laurelFee c k y

lemma laurel_fee_range (p : TraceFloor C) (k y : ℕ) :
    0 ≤ laurelFee C k y ∧ laurelFee C k y ≤ galeMass 1 k y := by
  unfold laurelFee
  split
  · exact ⟨gale_nonneg ..,le_rfl⟩
  next v => exact ⟨le_min (gale_nonneg ..) (laurel_nonneg p v),min_le_left ..⟩

lemma laurel_cost_nonneg (p : TraceFloor C) (k : ℕ) : 0 ≤ laurelCost C k :=
  sum_nonneg fun _ _ => (laurel_fee_range p ..).1

lemma laurel_fee_zero (p : TraceFloor C) (x m : ℕ) :
    Tendsto (fun t : ℕ => laurelFee C (m+t) (oddAdvance^[t] x)) atTop (𝓝 0) := by
  by_cases v : Bounded x
  · have a : Tendsto (fun t : ℕ => galeBudget 1 (m+t) - galeLimit 1) atTop (𝓝 0) := by
      simpa [Function.comp_def,add_comm] using
        ((gale_event 1).sub_const (galeLimit 1)).comp (tendsto_add_atTop_nat m)
    refine squeeze_zero (fun t => (laurel_fee_range p ..).1) (fun t => ?_) a
    exact (laurel_fee_range p ..).2.trans (gale_one 1 (m+t)
      ((ancestor_bounded (clock_reach odd_advance_clock x t)).mp v))
  refine squeeze_zero (fun t => (laurel_fee_range p ..).1) (fun t => ?_) (laurel_tail_zero p v)
  rw [laurelFee,ite_eq_right (escaping_later v (clock_reach odd_advance_clock x t))]
  exact min_le_right ..

end CollatzConjecture.Ceiling.OddSegmentRates

namespace CollatzConjecture.Ceiling.OddSegmentRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown
open ShortcutSparsity (every_depth)
open TritBandScreen (kept_pos)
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


lemma laurel_fee_off (k y : ℕ) (u : 3^k ≤ y) (p : TraceFloor C) :
    laurelFee C k y = 0 := by
  obtain ⟨a,b⟩ := laurel_fee_range p k y
  exact le_antisymm (b.trans (by simp [galeMass,gale_off u])) a

lemma laurel_finite (p : TraceFloor C) (k : ℕ) (S : Finset ℕ) :
    (∑ y ∈ S, laurelFee C k y) ≤ laurelCost C k := by
  have f : (∑ y ∈ S, laurelFee C k y) =
      ∑ y ∈ S ∩ range (3^k), laurelFee C k y := by
    refine (sum_subset inter_subset_left fun y l g => laurel_fee_off k y ?_ p).symm
    exact le_of_not_gt fun h => g (mem_inter.mpr ⟨l,mem_range.mpr h⟩)
  rw [f]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => (laurel_fee_range p ..).1)

lemma laurel_retained (p : TraceFloor C) (k : ℕ) (S : Finset ℕ) :
    galeHit 1 k S - (∑ y ∈ S, laurelFee C k y) ≤ galeTotal 1 k - laurelCost C k := by
  let f y := galeMass 1 k y - laurelFee C k y
  have a : ∀ y, 0 ≤ f y := fun y => sub_nonneg.mpr (laurel_fee_range p ..).2
  have q : (∑ y ∈ S, f y) = ∑ y ∈ S ∩ range (3^k), f y := by
    refine (sum_subset inter_subset_left fun y l g => ?_).symm
    have e : 3^k ≤ y := le_of_not_gt fun h => g (mem_inter.mpr ⟨l,mem_range.mpr h⟩)
    simp [f,galeMass,gale_off e,laurel_fee_off _ _ e p]
  rw [galeHit,galeTotal,laurelCost,← sum_sub_distrib,← sum_sub_distrib]
  exact q.trans_le (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun y _ _ => a y))

lemma laurel_capture (p : TraceFloor C) (m t : ℕ) :
    laurelCost C (m+t) ≤ galeTail 1 m + ∑ x ∈ range (3^m),
      laurelFee C (m+t) (oddAdvance^[t] x) := by
  let S := (range (3^m)).image (oddAdvance^[t])
  have v : (∑ y ∈ S, laurelFee C (m+t) y) ≤
      ∑ x ∈ range (3^m), laurelFee C (m+t) (oddAdvance^[t] x) :=
    sum_image_le_of_nonneg (fun _ _ => (laurel_fee_range p ..).1)
  have f : galeBudget 1 (m+t) - galeHit 1 (m+t) S ≤ galeTail 1 m := gale_capture _ _ _
  rw [galeBudget] at f
  linarith only [v,f,laurel_retained p (m+t) S,gale_tail_nonneg 1 (m+t)]

theorem laurel_cost_zero (p : TraceFloor C) : Tendsto (laurelCost C) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨m,l⟩ := ((gale_tail_zero 1).eventually (gt_mem_nhds (half_pos e))).exists
  have v : Tendsto (fun t => ∑ x ∈ range (3^m),
      laurelFee C (m+t) (oddAdvance^[t] x)) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum (range (3^m))
      (fun x _ => laurel_fee_zero p x m)
  obtain ⟨N,h⟩ := eventually_atTop.1 (v.eventually (gt_mem_nhds (half_pos e)))
  filter_upwards [eventually_ge_atTop (m+N)] with k u
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (laurel_cost_nonneg p _)]
  exact (laurel_capture p m t).trans_lt
    (by simpa only [add_halves] using add_lt_add l (h t (by omega)))

end CollatzConjecture.Ceiling.OddSegmentRates

namespace CollatzConjecture.Ceiling.OddSegmentRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown
open ShortcutSparsity (every_depth)
open TritBandScreen (kept_pos)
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


/-- Use only the table at depth k+m. If a row did not yet fit at depth k,
start at its first possible depth. -/
noncomputable def laurelDrop (k m y : ℕ) :=
  if Odd y then
    let t := min m (k+m-kk y)
    max (hRow (k+m) y - hRow (k+m) (oddAdvance^[t] y) / oddDiscount y t) 0
  else 0

noncomputable def laurelGain (k m y : ℕ) :=
  if Odd y then max (pulse (k+m) y - pulse k y) 0 else 0

lemma laurel_read (o : Odd y) (a : kk y ≤ k+m) :
    laurelGain k m y =
      max (hRow (k+m) y - hRow (max k (kk y)) y) 0 := by
  have g : pulse k y = pulse (max k (kk y)) y := by
    rcases le_total k (kk y) with l|l
    · rw [max_eq_right l,pulse_out l,pulse_out le_rfl]
    rw [max_eq_left l]
  rw [laurelGain,ite_eq_left o,g,pulse_inside a,pulse_inside (le_max_right ..),
    sub_sub_sub_cancel_right]

lemma laurel_drop_box (p : TraceFloor C) (k m y : ℕ) :
    0 ≤ laurelDrop k m y ∧ laurelDrop k m y ≤ laurelGain k m y ∧
    (¬Bounded y → laurelGain k m y - laurelDrop k m y ≤ laurelTail C y) := by
  by_cases o : Odd y
  case neg =>
    simp only [laurelGain,laurelDrop,ite_eq_right o,le_refl,sub_zero,true_and]
    exact laurel_nonneg p
  by_cases a : kk y ≤ k+m
  case neg =>
    have h : laurelDrop k m y = 0 := by
      simp [laurelDrop,o,Nat.sub_eq_zero_of_le (by omega : k+m ≤ kk y),oddDiscount]
    have w : laurelGain k m y = 0 := by
      simp [laurelGain,pulse_out (by omega : k+m ≤ kk y),pulse_out (by omega : k ≤ kk y)]
    rw [w,h,sub_zero]
    exact ⟨le_rfl,le_rfl,laurel_nonneg p⟩
  let j := max k (kk y)
  let t := min m (k+m-kk y)
  have f : j + t = k+m := by unfold j t;omega
  have u : 0 < j := lt_of_lt_of_le (show 0 < kk y by unfold kk;omega) (le_max_right ..)
  have b := (laurel_sandwich p o u t).1
  rw [f] at b
  have d : hRow j y ≤ hRow (k+m) (oddAdvance^[t] y) / oddDiscount y t := by
    rw [le_div_iff₀ (odd_discount_range y t).1,mul_comm]
    exact sub_nonneg.mp b
  rw [laurel_read o a,laurelDrop,ite_eq_left o]
  dsimp only
  refine ⟨le_max_right ..,max_le_max (sub_le_sub_left d _) le_rfl,fun v => ?_⟩
  have l := laurel_excess p o u t v
  rw [f] at l
  rw [sub_le_iff_le_add]
  refine max_le ?_ (add_nonneg (laurel_nonneg p v) (le_max_right ..))
  change hRow (k+m) y - hRow j y ≤ laurelTail C y +
    max (hRow (k+m) y - hRow (k+m) (oddAdvance^[t] y) / oddDiscount y t) 0
  linarith only [l,le_max_left (hRow (k+m) y -
    hRow (k+m) (oddAdvance^[t] y) / oddDiscount y t) 0]

end CollatzConjecture.Ceiling.OddSegmentRates

namespace CollatzConjecture.Ceiling.OddSegmentRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown
open ShortcutSparsity (every_depth)
open TritBandScreen (kept_pos)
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


lemma laurel_cover (k m y : ℕ) :
    laurelGain k m y ≤ ∑ i ∈ range m, galeMass 1 (k+i) y := by
  have a : ∑ i ∈ range m, galeRow (k+i) y =
      if Odd y then pulse (k+m) y - pulse k y else 0 := by
    by_cases o : Odd y
    · simp only [galeRow,ite_eq_left o]
      simpa only [Nat.add_zero,Nat.add_assoc] using
        sum_range_sub (fun i => pulse (k+i) y) m
    simp [galeRow,o]
  have u : 0 ≤ ∑ i ∈ range m, galeMass 1 (k+i) y :=
    sum_nonneg fun _ _ => gale_nonneg ..
  have b : ∑ i ∈ range m, galeRow (k+i) y ≤ ∑ i ∈ range m, galeMass 1 (k+i) y :=
    sum_le_sum fun i _ => by rw [galeMass,one_mul];exact le_max_left ..
  rw [a] at b
  rw [laurelGain]
  split
  · next o =>
      rw [ite_eq_left o] at b
      exact max_le b u
  exact u

/-- At each row, use the smaller of the remaining discounted excess and
the sum of the positive changes. The resulting price counts each row
at most once per depth. -/
lemma laurel_bill (p : TraceFloor C) (k m y : ℕ) :
    laurelGain k m y - laurelDrop k m y ≤ ∑ i ∈ range m, laurelFee C (k+i) y := by
  obtain ⟨a,_,b⟩ := laurel_drop_box p k m y
  have w := (sub_le_self (laurelGain k m y) a).trans (laurel_cover k m y)
  by_cases v : Bounded y
  · simpa only [laurelFee,ite_eq_left v] using w
  by_cases h : ∃ i ∈ range m, laurelTail C y ≤ galeMass 1 (k+i) y
  · obtain ⟨i,u,l⟩ := h
    have q : laurelFee C (k+i) y ≤ ∑ j ∈ range m, laurelFee C (k+j) y :=
      single_le_sum (f:=fun r => laurelFee C (k+r) y)
        (fun _ _ => (laurel_fee_range p ..).1) u
    rw [laurelFee,ite_eq_right v,min_eq_right l] at q
    exact (b v).trans q
  refine w.trans (sum_le_sum fun i u => ?_)
  rw [laurelFee,ite_eq_right v]
  exact le_min le_rfl (le_of_not_ge (fun l => h ⟨i,u,l⟩))

noncomputable def laurelSum (k m : ℕ) :=
  ∑ y ∈ range (3^(k+m)), laurelDrop k m y

/-- Compare the two-table centered positive increase to a single
table and actual odd trajectories. No asymptotic term here. -/
theorem laurel_window (p : TraceFloor C) (k m : ℕ) :
    0 ≤ ebbRise k m - laurelSum k m ∧
    ebbRise k m - laurelSum k m ≤ ∑ i ∈ range m, laurelCost C (k+i) := by
  change 0 ≤ (∑ y ∈ range (3^(k+m)), laurelGain k m y) - laurelSum k m ∧
    (∑ y ∈ range (3^(k+m)), laurelGain k m y) - laurelSum k m ≤ _
  rw [laurelSum,← sum_sub_distrib]
  refine ⟨sum_nonneg fun y _ => sub_nonneg.mpr (laurel_drop_box p k m y).2.1,?_⟩
  refine (sum_le_sum fun y _ => laurel_bill p k m y).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun _ _ => laurel_finite p _ _

end CollatzConjecture.Ceiling.OddSegmentRates

namespace CollatzConjecture.Ceiling.OddSegmentRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown
open ShortcutSparsity (every_depth)
open TritBandScreen (kept_pos)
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


/-- Start the comparison at whichever base date gives the greatest
single-table drop. This choice is independent at each address. -/
noncomputable def laurelBest (k m y : ℕ) :=
  (range (m+1)).sup' (by simp) fun i => laurelDrop (k+i) (m-i) y

noncomputable def laurelMax (k m : ℕ) :=
  ∑ y ∈ range (3^(k+m)), laurelBest k m y

lemma laurel_choice (k m y : ℕ) :
    ∃ i ≤ m, laurelBest k m y = laurelDrop (k+i) (m-i) y := by
  obtain ⟨i,l,h⟩ := Finset.exists_mem_eq_sup' (s:=range (m+1)) (by simp)
    (fun i => laurelDrop (k+i) (m-i) y)
  exact ⟨i,Nat.le_of_lt_succ (mem_range.mp l),h⟩

lemma laurel_no_worse (k m : ℕ) : laurelSum k m ≤ laurelMax k m := by
  refine sum_le_sum fun y _ => ?_
  simpa only [laurelBest,Nat.add_zero,Nat.sub_zero] using
    (Finset.le_sup' (s:=range (m+1)) (fun i => laurelDrop (k+i) (m-i) y)
      (mem_range.mpr (Nat.succ_pos m)))

lemma laurel_row_upper (k m y : ℕ) (g : ℕ → ℕ) (e : g y ≤ m) :
    laurelDrop (k+g y) (m-g y) y ≤ laurelGain k m y + ebbLoss k g y := by
  obtain ⟨c,p⟩ := floor_exists
  refine (laurel_drop_box p (k+g y) (m-g y) y).2.1.trans ?_
  have h : k+g y+(m-g y) = k+m := by omega
  by_cases o : Odd y
  · simp only [laurelGain,ebbLoss,ite_eq_left o,h]
    refine max_le ?_ (add_nonneg (le_max_right ..) (le_max_right ..))
    linarith only [le_max_left (pulse (k+m) y - pulse k y) 0,
      le_max_left (pulse k y - pulse (k+g y) y) 0]
  simp [laurelGain,ebbLoss,o]

/-- Optimising separate lengths after seeing the table earns at most
one absolute additive allowance above the two-table positive increase. -/
theorem laurel_max_bound (k m : ℕ) :
    laurelMax k m ≤ ebbRise k m + ebbCap := by
  choose g h f using laurel_choice k m
  have v := sum_le_sum (s:=range (3^(k+m)) ) fun y _ => laurel_row_upper k m y g (h y)
  simp_rw [← f] at v
  rw [sum_add_distrib] at v
  exact v.trans (add_le_add le_rfl (ebb_finite k g _))

end CollatzConjecture.Ceiling.OddSegmentRates

namespace CollatzConjecture.Ceiling.OddSegmentRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown
open ShortcutSparsity (every_depth)
open TritBandScreen (kept_pos)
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


lemma laurel_average (t : Tendsto F atTop (𝓝 0)) (e : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k m : ℕ, (∑ i ∈ range m, F (k+i)) ≤ m*ε+B := by
  let G := fun n => max (F n - ε) 0
  obtain ⟨N,h⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds e))
  have s : Summable G := by
    refine summable_of_ne_finset_zero (s:=range N) fun i v => ?_
    have f : N ≤ i := le_of_not_gt fun l => v (mem_range.mpr l)
    exact max_eq_right (sub_nonpos.mpr (h i f).le)
  have a : ∀ i, 0 ≤ G i := fun _ => le_max_right ..
  refine ⟨∑' i, G i,tsum_nonneg a,fun k m => ?_⟩
  have b : ∑ i ∈ range m, G (k+i) ≤ ∑' i, G i := by
    have r : Function.Injective (fun i : ℕ => k+i) := fun _ _ g => Nat.add_left_cancel g
    rw [← sum_image (f:=G) (g:=fun i => k+i) r.injOn]
    exact s.sum_le_tsum _ (fun i _ => a i)
  have c : ∑ i ∈ range m, F (k+i) ≤ ∑ i ∈ range m, (ε+G (k+i)) :=
    sum_le_sum fun i _ => sub_le_iff_le_add'.mp (le_max_left ..)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at c
  exact c.trans (add_le_add le_rfl b)

theorem laurel_slope (e : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k m : ℕ,
      (m:ℝ)*(netLimit - ε) - B ≤ laurelSum k m ∧
      laurelMax k m ≤ m*(netLimit + ε) + B := by
  obtain ⟨c,p⟩ := floor_exists
  obtain ⟨A,a,h⟩ := laurel_average (laurel_cost_zero p) e
  have v := swell_increment.sub_const netLimit
  rw [sub_self] at v
  obtain ⟨D,d,g⟩ := laurel_average v e
  have w : 0 ≤ ∑' x, reefCost x := tsum_nonneg reef_cost_nn
  refine ⟨A + (∑' x, reefCost x) + D + 2*ebbCap,by have := ebb_cap_nn;positivity,fun k m => ?_⟩
  constructor
  · have l := (laurel_window p k m).2
    linarith only [l,h k m,ebb_rate k m,ebb_price_bound k m,d,ebb_cap_nn]
  have z := g k m
  have t : ∑ i ∈ range m, (swellSigned (k+i+1) - swellSigned (k+i)) =
      swellSigned (k+m) - swellSigned k := by
    simpa only [Nat.add_zero,Nat.add_assoc] using sum_range_sub (fun i => swellSigned (k+i)) m
  rw [sum_sub_distrib,t,sum_const,card_range,nsmul_eq_mul] at z
  linarith only [z,a,w,laurel_max_bound k m,ebb_rise_bound k m]

end CollatzConjecture.Ceiling.OddSegmentRates

namespace CollatzConjecture.Ceiling.OddSegmentRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown
open ShortcutSparsity (every_depth)
open TritBandScreen (kept_pos)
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


/-- The payoffs from the longest available comparison and from the
best comparison at each address have the same uniform long-window rate. -/
theorem laurel_long (e : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ,
      (m:ℝ)*(netLimit - ε) ≤ laurelSum k m ∧
      laurelMax k m ≤ m*(netLimit + ε) := by
  obtain ⟨B,_,h⟩ := laurel_slope (half_pos e)
  obtain ⟨M,f⟩ := exists_nat_gt (B / (ε/2))
  filter_upwards [eventually_ge_atTop M] with m u k
  have v := (div_lt_iff₀ (half_pos e)).mp
    (f.trans_le (show (M:ℝ) ≤ m by exact_mod_cast u))
  obtain ⟨a,b⟩ := h k m
  constructor <;> linarith only [v,a,b]

lemma laurel_late (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, (m:ℝ)*(netLimit - ε) ≤ laurelSum k m := by
  obtain ⟨c,p⟩ := floor_exists
  have h := (laurel_cost_zero p).add (gale_tail_zero 1)
  rw [zero_add] at h
  obtain ⟨N,f⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds e))
  filter_upwards [eventually_ge_atTop N] with k u m
  have a : ∑ i ∈ range m, (laurelCost c (k+i)+galeTail 1 (k+i)) ≤ ∑ _i ∈ range m, ε :=
    sum_le_sum fun i _ => (f (k+i) (by omega)).le
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at a
  have v := ebb_rate k m
  rw [ebbRemainder] at v
  linarith only [a,v,(laurel_window p k m).2]

theorem laurel_lower (e : 0 < ε) :
    ∃ N : ℕ, ∀ k m : ℕ, N ≤ k+m → (m:ℝ)*(netLimit - ε) ≤ laurelSum k m := by
  obtain ⟨L,h⟩ := eventually_atTop.mp (laurel_long e)
  obtain ⟨K,f⟩ := eventually_atTop.mp (laurel_late e)
  refine ⟨K+L, fun k m u => ?_⟩
  rcases le_total L m with a|a
  · exact (h m a k).1
  exact f k (by omega) m

end CollatzConjecture.Ceiling.OddSegmentRates

namespace CollatzConjecture.Ceiling.OddSegmentRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown
open ShortcutSparsity (every_depth)
open TritBandScreen (kept_pos)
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


lemma laurel_all_bound (k m : ℕ) :
    laurelMax k m ≤ ∑ i ∈ range m, galeTotal 1 (k+i) := by
  obtain ⟨c,p⟩ := floor_exists
  have v (y : ℕ) : laurelBest k m y ≤ ∑ j ∈ range m, galeMass 1 (k+j) y := by
    obtain ⟨i,u,h⟩ := laurel_choice k m y
    rw [h]
    refine ((laurel_drop_box p ..).2.1.trans (laurel_cover ..)).trans ?_
    have f : ∑ j ∈ range m, galeMass 1 (k+j) y =
        ∑ j ∈ range i, galeMass 1 (k+j) y +
        ∑ j ∈ range (m-i), galeMass 1 (k+i+j) y := by
      simpa only [Nat.add_sub_of_le u,Nat.add_assoc] using
        sum_range_add (fun j => galeMass 1 (k+j) y) i (m-i)
    rw [f]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => gale_nonneg ..)
  refine (sum_le_sum (s:=range (3^(k+m))) (fun y _ => v y)).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun _ _ => gale_removed 1 _ _

end CollatzConjecture.Ceiling.OddSegmentRates

namespace CollatzConjecture.Ceiling.OddSegmentRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown
open ShortcutSparsity (every_depth)
open TritBandScreen (kept_pos)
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


/-!
## The two extremal rates

The limiting signed rate is the sharp lower endpoint, approached
at every long width. The limit of positive changes alone is the
sharp upper endpoint, approached at width one.
-/

lemma laurel_one (k : ℕ) : ebbRise k 1 = galeTotal 1 k := by
  let f y := galeMass 1 k y
  have v : ∑ y ∈ range (3^(k+1)), f y = ∑ y ∈ range (3^k), f y :=
    finite_defect (fun y e => by simp [f,galeMass,gale_off e])
      (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ k))
  refine Eq.trans ?_ v
  refine sum_congr rfl fun y _ => ?_
  by_cases o : Odd y <;> simp [f,galeMass,galeRow,o]

theorem laurel_short : Tendsto (fun k : ℕ => laurelSum k 1) atTop (𝓝 (galeLimit 1)) := by
  obtain ⟨c,p⟩ := floor_exists
  have low := (gale_total_limit 1).sub (laurel_cost_zero p)
  rw [sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low (gale_total_limit 1) ?_ ?_
  · intro k
    have v := (laurel_window p k 1).2
    rw [laurel_one,sum_range_one,Nat.add_zero] at v
    exact sub_le_comm.mp v
  intro k
  have g := (laurel_window p k 1).1
  rw [laurel_one] at g
  exact sub_nonneg.mp g

theorem laurel_ceiling (e : 0 < ε) :
    ∃ N : ℕ, ∀ k m : ℕ, N ≤ k+m → laurelMax k m ≤ m*(galeLimit 1 + ε) := by
  obtain ⟨L,u⟩ := eventually_atTop.mp (laurel_long e)
  obtain ⟨K,g⟩ := eventually_atTop.mp ((gale_total_limit 1).eventually
    (gt_mem_nhds (lt_add_of_pos_right (galeLimit 1) e)))
  refine ⟨K+L, fun k m a => ?_⟩
  rcases le_total L m with b|b
  · exact (u m b k).2.trans
      (mul_le_mul_of_nonneg_left (add_le_add gale_net le_rfl) (Nat.cast_nonneg _))
  have r : ∑ i ∈ range m, galeTotal 1 (k+i) ≤ ∑ _i ∈ range m, (galeLimit 1+ε) :=
    sum_le_sum fun i _ => (g (k+i) (by omega)).le
  rw [sum_const,card_range,nsmul_eq_mul] at r
  exact (laurel_all_bound k m).trans r

end CollatzConjecture.Ceiling.OddSegmentRates

namespace CollatzConjecture.Ceiling.OddSegmentRates
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown
open ShortcutSparsity (every_depth)
open TritBandScreen (kept_pos)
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

theorem laurel_upper (h : NoDivergentOrbit) (e : 0 < ε) :
    ∃ N : ℕ, ∀ k m : ℕ, N ≤ k+m → laurelMax k m ≤ m*ε := by
  simpa only [gale_small_iff.mpr h,zero_add] using laurel_ceiling e

def LaurelSome := ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ k m : ℕ, 0 < m ∧ N ≤ k+m ∧ laurelSum k m ≤ m*ε

def LaurelEvery := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ k m : ℕ, N ≤ k+m → laurelMax k m ≤ m*ε

theorem laurel_test : LaurelSome ↔ NoDivergentOrbit := by
  constructor
  · intro test x _
    by_contra v
    have e := net_pos v
    have z : 0 < netLimit/3 := by positivity
    obtain ⟨N,h⟩ := laurel_lower z
    obtain ⟨k,m,u,a,b⟩ := test _ z N
    have l := mul_pos (show (0:ℝ) < m by exact_mod_cast u) e
    linarith only [l,b,h k m a]
  intro h ε e N
  obtain ⟨K,g⟩ := laurel_upper h e
  exact ⟨K+N,1,by omega,by omega,(laurel_no_worse ..).trans (g _ _ (by omega))⟩

theorem laurel_every : LaurelEvery ↔ NoDivergentOrbit := by
  refine ⟨fun h => laurel_test.mp ?_,fun h _ e => laurel_upper h e⟩
  intro ε e N
  obtain ⟨K,g⟩ := h _ e
  exact ⟨K+N,1,by omega,by omega,(laurel_no_worse ..).trans (g _ _ (by omega))⟩

end CollatzConjecture.Ceiling.OddSegmentRates
