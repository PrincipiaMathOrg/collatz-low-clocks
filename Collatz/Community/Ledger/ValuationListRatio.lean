import Collatz.Community.Ledger.OddSegmentRates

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
# Competition from the other valuation lists

For odd x let y=U^t x be its t-th odd successor, a the number of
halvings so far, and pi_t the project's Syracuse residue distribution.
Put R_t=2^a pi_t(y) and J_t=pi_{t+1}(3y+1)/pi_t(y).

* indigo_growth and indigo_same. R_{t+1} >= R_t(1+J_t), J_t>0.
* indigo_bdd_iff, indigo_infinite. R_t stays bounded exactly for an
  unbounded trajectory. On any bounded trajectory R_t tends to infinity.
* indigo_series_iff, indigo_compete. An unbounded trajectory has
  summable J_t. Every bounded trajectory has J_t bounded below by
  a strictly positive constant at all sufficiently late dates.
* indigo_uniform. Along an unbounded trajectory with odd states z,
  R_t(z)/z tends to zero as z progresses, uniformly in ALL lengths t.
* indigo_fixed and indigo_test. Boundedness of every positive orbit is
  equivalent to finding at each x=5 mod 12 just one prefix with R_t(x)
  at least c*x, for any fixed c>0. A finite initial exception is allowed.

Uses the community Syracuse tables, integer trace and the uniform
segment bound. The threshold is an open target, not a proved lower
bound. The cycle question is separate.
-/

namespace CollatzConjecture.Ceiling.ValuationListRatio
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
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

open Erdos1135.Tao


/-!
## Count the actual bits in each odd segment

No random shortcut on the original integer is assumed. The product
of geometric weights 2^(-a) belongs to the comparison distribution
used by the project's ternary tables.
-/

lemma indigo_strip (o : Odd y) (a : ℕ) : oddStem (2^a*y) = y := by
  induction a with
  | zero => simpa only [pow_zero,one_mul] using stem_odd o
  | succ a ih =>
    rw [pow_succ',mul_assoc,← stem_even (even_two_mul _),T_even]
    exact ih

lemma indigo_syracuse (o : Odd y) : oddAdvance y = syracuse y := by
  obtain ⟨a,r⟩ := Nat.exists_eq_succ_of_ne_zero (syracuseExponent_pos_of_odd o).ne'
  have u : T y = 2^a*syracuse y := by
    apply Nat.mul_left_cancel (by decide : 0 < 2)
    rw [T_odd o,← two_pow_syracuseExponent_mul_syracuse,r,pow_succ',mul_assoc]
  rw [oddAdvance,u,indigo_strip (syracuse_odd _)]

def indigoBits (x t : ℕ) :=
  ∑ i ∈ range t, syracuseExponent (oddAdvance^[i] x)

lemma indigo_next (x t : ℕ) :
    indigoBits x (t+1) = indigoBits x t + syracuseExponent (oddAdvance^[t] x) :=
  sum_range_succ _ _

lemma indigo_step (o : Odd y) :
    (2:ℝ)^(syracuseExponent y) * (oddAdvance y:ℝ) * factor y = 3*y := by
  have a : (2:ℝ)^(syracuseExponent y) * (oddAdvance y:ℝ) = 3*y+1 := by
    rw [indigo_syracuse o]
    exact_mod_cast two_pow_syracuseExponent_mul_syracuse y
  rw [a,factor,ite_eq_left o]
  field_simp

lemma indigo_clock (o : Odd x) (t : ℕ) :
    (2:ℝ)^(indigoBits x t) * (oddAdvance^[t] x:ℝ) * oddDiscount x t = 3^t*(x:ℝ) := by
  induction t with
  | zero => simp [indigoBits,oddDiscount]
  | succ t ih =>
    rw [indigo_next,pow_add,Function.iterate_succ_apply',oddDiscount,prod_range_succ,
      pow_succ',mul_assoc 3,← ih]
    rw [oddDiscount]
    have w := indigo_step (laurel_odd o t)
    linear_combination (2:ℝ)^(indigoBits x t) *
      (∏ i ∈ range t, factor (oddAdvance^[i] x)) * w

end CollatzConjecture.Ceiling.ValuationListRatio

namespace CollatzConjecture.Ceiling.ValuationListRatio
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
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

open Erdos1135.Tao


/-- Probability of the output trit residue divided by the probability
of the chronological list of exponents producing it. -/
noncomputable def indigoRatio (x t : ℕ) :=
  (2:ℝ)^(indigoBits x t) *
    syracPMFMassVector t ((oddAdvance^[t] x : ℕ) : ZMod (3^t))

lemma indigo_exact (o : Odd x) (t : ℕ) :
    indigoRatio x t =
      (x:ℝ) * (hRow t (oddAdvance^[t] x) / oddDiscount x t) := by
  let y := oddAdvance^[t] x
  have v : 0 < (y:ℝ) := by exact_mod_cast (laurel_odd o t).pos
  have w := (odd_discount_range x t).1
  change (2:ℝ)^(indigoBits x t) * syracPMFMassVector t (y : ZMod (3^t)) =
    (x:ℝ) * (hRow t y / oddDiscount x t)
  rw [hRow,h]
  field_simp
  have g : (2:ℝ)^(indigoBits x t) * (y:ℝ) * oddDiscount x t = 3^t*(x:ℝ) :=
    indigo_clock o t
  linear_combination syracPMFMassVector t (y : ZMod (3^t)) * g

lemma indigo_zero (o : Odd x) : indigoRatio x 0 = 1 := by
  have h : 0 < (x:ℝ) := by exact_mod_cast o.pos
  simp only [indigo_exact o,hRow,trit_zeroth,Function.iterate_zero_apply,
    oddDiscount,range_zero,prod_empty,div_one]
  field_simp

lemma indigo_unit (o : Odd y) : ¬3 ∣ oddAdvance y := by
  rw [indigo_syracuse o]
  intro q
  have t := dvd_mul_of_dvd_right q (2^syracuseExponent y)
  rw [two_pow_syracuseExponent_mul_syracuse] at t
  omega

lemma indigo_positive (o : Odd x) (t : ℕ) : 0 < h t (oddAdvance^[t] x) := by
  cases t with
  | zero => rw [trit_zeroth];norm_num
  | succ t =>
    rw [Function.iterate_succ_apply']
    exact unit_trit (indigo_unit (laurel_odd o t)) _

end CollatzConjecture.Ceiling.ValuationListRatio

namespace CollatzConjecture.Ceiling.ValuationListRatio
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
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

open Erdos1135.Tao


/-- The extra contribution already at the first shortcut, before
any remaining powers of two are removed. -/
noncomputable def indigoOther (x t : ℕ) :=
  (2:ℝ)^(indigoBits x t) *
    syracPMFMassVector (t+1) ((3*(oddAdvance^[t] x)+1 : ℕ) : ZMod (3^(t+1)))

lemma indigo_branch (o : Odd y) (t : ℕ) :
    3 * h t y + h (t+1) (3*y+1) ≤
      (2:ℝ)^(syracuseExponent y) * h (t+1) (oddAdvance y) := by
  obtain ⟨a,r⟩ := Nat.exists_eq_succ_of_ne_zero (syracuseExponent_pos_of_odd o).ne'
  have u : T y = 2^a*syracuse y := by
    apply Nat.mul_left_cancel (by decide : 0 < 2)
    rw [T_odd o,← two_pow_syracuseExponent_mul_syracuse,r,pow_succ',mul_assoc]
  have z := h_step t y (T y) (T_odd o)
  rw [T_odd o,u] at z
  rw [r,indigo_syracuse o,pow_succ']
  linarith only [z,h_two_pow t (syracuse y) a]

lemma indigo_growth (o : Odd x) (t : ℕ) :
    indigoRatio x t + indigoOther x t ≤ indigoRatio x (t+1) := by
  have b := indigo_branch (laurel_odd o t) t
  simp only [h,pow_succ'] at b
  rw [indigoRatio,indigoOther,indigoRatio,indigo_next,pow_add (2:ℝ),Function.iterate_succ_apply']
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<3*3^t by positivity)
  have f := mul_le_mul_of_nonneg_left b
    (by positivity : (0:ℝ) ≤ 2^(indigoBits x t))
  linarith only [f]

lemma indigo_other_pos (x t : ℕ) : 0 < indigoOther x t := by
  have a := unit_trit (y:=3*(oddAdvance^[t] x)+1) (by omega) (t+1)
  rw [h] at a
  exact mul_pos (by positivity) (pos_of_mul_pos_right a (by positivity))

theorem indigo_strict (o : Odd x) : StrictMono (indigoRatio x) :=
  strictMono_nat_of_lt_succ fun i =>
    (lt_add_of_pos_right _ (indigo_other_pos x i)).trans_le (indigo_growth o i)

lemma indigo_at_least (o : Odd x) (t : ℕ) : 1 ≤ indigoRatio x t :=
  (indigo_zero o).symm.trans_le ((indigo_strict o).monotone (Nat.zero_le _))

end CollatzConjecture.Ceiling.ValuationListRatio

namespace CollatzConjecture.Ceiling.ValuationListRatio
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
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

open Erdos1135.Tao


lemma indigo_discount (x : ℕ) (t : ℕ) : kept x ≤ oddDiscount x t := by
  rw [laurel_path x t]
  exact mul_le_of_le_one_right (odd_discount_range ..).1.le (kept_range _).2

lemma indigo_cap (p : TraceFloor C) (o : Odd x) (v : ¬Bounded x) (t : ℕ) :
    indigoRatio x t ≤ (x:ℝ) * ((2/C)*scale / kept x) := by
  refine ((indigo_strict o) (Nat.lt_succ_self t)).le.trans ?_
  rw [indigo_exact o]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have a : 0 ≤ (2/C)*scale :=
    mul_nonneg (div_nonneg (by norm_num) p.1.le) scale_pos.le
  refine div_le_div₀ a ?_ (kept_pos v) (indigo_discount x _)
  exact (laurel_top p _ _).trans (mul_le_mul_of_nonneg_left
    (juniper_low (escaping_later v (clock_reach odd_advance_clock x _)))
    (div_nonneg (by norm_num : (0:ℝ) ≤ 2) p.1.le))

theorem indigo_escape (o : Odd x) (v : ¬Bounded x) : BddAbove (Set.range (indigoRatio x)) := by
  obtain ⟨c,p⟩ := floor_exists
  exact ⟨_,fun _ ⟨t,e⟩ => e ▸ indigo_cap p o v t⟩

lemma indigo_spending (o : Odd x) (m : ℕ) :
    (∑ i ∈ range m, indigoOther x i) + 1 ≤ indigoRatio x m := by
  have a := sum_le_sum (s:=range m) fun i _ =>
    le_sub_iff_add_le'.mpr (indigo_growth o i)
  rw [sum_range_sub,indigo_zero o] at a
  exact le_sub_iff_add_le.mp a

theorem indigo_summable (o : Odd x) (v : ¬Bounded x) : Summable (indigoOther x) := by
  obtain ⟨B,h⟩ := indigo_escape o v
  refine summable_of_sum_range_le (c:=B-1) (fun i => (indigo_other_pos x i).le) fun m => ?_
  exact le_sub_iff_add_le.mpr ((indigo_spending o m).trans (h (Set.mem_range_self m)))

end CollatzConjecture.Ceiling.ValuationListRatio

namespace CollatzConjecture.Ceiling.ValuationListRatio
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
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

open Erdos1135.Tao


/-- The extra contribution divided by the observed word ratio.
The binary clock cancels exactly. -/
noncomputable def indigoShare (x t : ℕ) :=
  h (t+1) (3*(oddAdvance^[t] x)+1) / (3*h t (oddAdvance^[t] x))

lemma indigo_same (o : Odd x) (t : ℕ) :
    indigoShare x t * indigoRatio x t = indigoOther x t := by
  have v := indigo_positive o t
  have f : 0 < syracPMFMassVector t ((oddAdvance^[t] x : ℕ) : ZMod (3^t)) := by
    rw [h] at v
    exact pos_of_mul_pos_right v (by positivity)
  simp only [indigoShare,indigoRatio,indigoOther,h,pow_succ']
  field_simp

lemma indigo_limits (p : TraceFloor C) (B : ℕ) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ t : ℕ in atTop, ∀ y ∈ Icc 1 B,
      h t y < E ∧ C/2 < h (t+1) (3*y+1) := by
  let s := ∑ y ∈ Icc 1 B, traceValue y
  have a : 0 ≤ s := sum_nonneg fun _ _ => integer_nonneg _
  refine ⟨s+1,by positivity,(eventually_all_finset _).mpr ?_⟩
  intro y u
  have q : traceValue y ≤ s := single_le_sum (f:=traceValue) (fun _ _ => integer_nonneg _) u
  have b : traceValue y < s+1 := q.trans_lt (lt_add_one _)
  have f : C/2 < traceValue (3*y+1) := (half_lt_self p.1).trans_le (p.2 _ (by omega))
  exact ((positive_integer_trace y (mem_Icc.mp u).1).eventually (gt_mem_nhds b)).and
    ((single_trace_limit (3*y+1)).eventually (lt_mem_nhds f))

lemma indigo_compete (o : Odd x) (v : Bounded x) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℕ in atTop, d ≤ indigoShare x t := by
  obtain ⟨B,h⟩ := v
  obtain ⟨c,p⟩ := floor_exists
  obtain ⟨E,a,u⟩ := indigo_limits p B
  have l := p.1
  refine ⟨c/(6*E),by positivity,?_⟩
  filter_upwards [u] with t f
  obtain ⟨i,e⟩ := clock_reach odd_advance_clock x t
  have b : oddAdvance^[t] x ≤ B := e ▸ h i
  obtain ⟨r,s⟩ := f _ (mem_Icc.mpr ⟨(laurel_odd o t).pos,b⟩)
  have g := indigo_positive o t
  rw [indigoShare,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left r.le l.le,mul_le_mul_of_nonneg_left s.le a.le]

end CollatzConjecture.Ceiling.ValuationListRatio

namespace CollatzConjecture.Ceiling.ValuationListRatio
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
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

open Erdos1135.Tao


lemma indigo_comparison (o : Odd x) (t : ℕ) :
    0 < indigoShare x t ∧ indigoShare x t ≤ indigoOther x t := by
  have v := indigo_other_pos x t
  rw [← indigo_same o t] at v ⊢
  have a := indigo_at_least o t
  have p := pos_of_mul_pos_left v (zero_le_one.trans a)
  exact ⟨p,le_mul_of_one_le_right p.le a⟩

lemma indigo_series (o : Odd x) (b : BddAbove (Set.range (indigoRatio x))) :
    Summable (indigoShare x) := by
  obtain ⟨B,h⟩ := b
  refine Summable.of_nonneg_of_le (fun i => (indigo_comparison o i).1.le)
    (fun i => (indigo_comparison o i).2) ?_
  refine summable_of_sum_range_le (c:=B-1) (fun i => (indigo_other_pos x i).le) fun m => ?_
  exact le_sub_iff_add_le.mpr ((indigo_spending o m).trans (h (Set.mem_range_self m)))

/-- A positive bounded orbit cannot have a vanishing competitor share. -/
theorem indigo_zero_iff (o : Odd x) :
    Tendsto (indigoShare x) atTop (𝓝 0) ↔ ¬Bounded x := by
  constructor
  · intro h q
    obtain ⟨d,a,b⟩ := indigo_compete o q
    exact a.not_ge (ge_of_tendsto h b)
  intro v
  exact (indigo_series o (indigo_escape o v)).tendsto_atTop_zero

theorem indigo_series_iff (o : Odd x) :
    Summable (indigoShare x) ↔ ¬Bounded x :=
  ⟨fun h => (indigo_zero_iff o).mp h.tendsto_atTop_zero,
    fun v => indigo_series o (indigo_escape o v)⟩

theorem indigo_bdd_iff (o : Odd x) :
    BddAbove (Set.range (indigoRatio x)) ↔ ¬Bounded x :=
  ⟨fun b => (indigo_series_iff o).mp (indigo_series o b),indigo_escape o⟩

theorem indigo_infinite (o : Odd x) :
    Tendsto (indigoRatio x) atTop atTop ↔ Bounded x := by
  constructor
  · intro h
    by_contra v
    obtain ⟨B,w⟩ := indigo_escape o v
    obtain ⟨m,s⟩ := (h.eventually (eventually_gt_atTop B)).exists
    exact s.not_ge (w (Set.mem_range_self m))
  intro v
  have u := mt (indigo_bdd_iff o).mp (not_not.mpr v)
  refine (indigo_strict o).monotone.tendsto_atTop_atTop fun b => ?_
  obtain ⟨_,⟨t,rfl⟩,h⟩ := not_bddAbove_iff.mp u b
  exact ⟨t,h.le⟩

end CollatzConjecture.Ceiling.ValuationListRatio

namespace CollatzConjecture.Ceiling.ValuationListRatio
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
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

open Erdos1135.Tao


lemma indigo_first (x t : ℕ) :
    oddDiscount x (t+1) = oddDiscount (oddAdvance x) t * factor x := by
  simp only [oddDiscount,prod_range_succ',Function.iterate_succ_apply,Function.iterate_zero_apply]

lemma indigo_receipt (o : Odd x) (t : ℕ) :
    indigoRatio x (t+1) =
      (x:ℝ) * (hRow (1+t) (oddAdvance^[t] (oddAdvance x)) /
        oddDiscount (oddAdvance x) t / factor x) := by
  rw [indigo_exact o,indigo_first,Function.iterate_succ_apply,div_mul_eq_div_div,Nat.add_comm 1]

lemma indigo_half (o : Odd x) : (1:ℝ)/2 ≤ factor x := by
  have v : (1:ℝ) ≤ x := by exact_mod_cast o.pos
  rw [factor,ite_eq_left o,le_div_iff₀ (by positivity)]
  linarith

noncomputable def indigoBound (c : ℝ) (x : ℕ) :=
  2 * (3/(x:ℝ) + laurelTail c x)

lemma indigo_restart (p : TraceFloor C) (o : Odd x) (v : ¬Bounded x) (t : ℕ) :
    indigoRatio x t < (x:ℝ)*indigoBound C (oddAdvance x) := by
  have b := escaping_later v (clock_reach odd_advance_clock x 1)
  change ¬Bounded (oddAdvance x) at b
  have w := laurel_excess p (laurel_odd o 1) (show 0 < 1 by decide) t b
  simp only [Function.iterate_one] at w
  have u : hRow 1 (oddAdvance x) ≤ 3 / (oddAdvance x:ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    simpa only [pow_one] using h_le 1 (oddAdvance x)
  have f : 0 ≤ 3 / (oddAdvance x:ℝ) + laurelTail C (oddAdvance x) :=
    add_nonneg (by positivity) (laurel_nonneg p b)
  refine ((indigo_strict o) (Nat.lt_succ_self t)).trans_le ?_
  rw [indigo_receipt o,indigoBound]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [div_le_iff₀ (factor_pos x)]
  linarith only [w,u,mul_le_mul_of_nonneg_left (indigo_half o) f]

lemma indigo_bound_zero (p : TraceFloor C) (v : ¬Bounded x) :
    Tendsto (fun i : ℕ => indigoBound C (oddAdvance^[i] x)) atTop (𝓝 0) := by
  have t : Tendsto (fun i : ℕ => oddAdvance^[i] x) atTop atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact (clock_injective odd_advance_clock v).tendsto_cofinite
  have a : Tendsto (fun i : ℕ => (3:ℝ) / (oddAdvance^[i] x : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp t)
  have f := (a.add (laurel_tail_zero p v)).const_mul 2
  rw [zero_add,mul_zero] at f
  exact f

end CollatzConjecture.Ceiling.ValuationListRatio

namespace CollatzConjecture.Ceiling.ValuationListRatio
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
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

open Erdos1135.Tao


/-- For every sufficiently late start on one escaping odd ray the ratio
is small relative to the start, simultaneously at ALL word lengths. -/
theorem indigo_uniform (o : Odd x) (v : ¬Bounded x) (e : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ t : ℕ,
      indigoRatio (oddAdvance^[i] x) t < ε * (oddAdvance^[i] x : ℝ) := by
  obtain ⟨c,p⟩ := floor_exists
  have a := (indigo_bound_zero p v).comp (tendsto_add_atTop_nat 1)
  filter_upwards [a.eventually (gt_mem_nhds e)] with i h t
  change indigoBound c (oddAdvance^[i+1] x) < ε at h
  rw [Function.iterate_succ_apply'] at h
  refine (indigo_restart p (laurel_odd o i)
    (escaping_later v (clock_reach odd_advance_clock x i)) t).trans_le ?_
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _)

lemma indigo_rise (o : Odd x) (v : ¬Bounded x) :
    ∃ i : ℕ, oddAdvance^[i] x < oddAdvance^[i+1] x := by
  by_contra! h
  have b : Antitone (fun i : ℕ => oddAdvance^[i] x) := antitone_nat_of_succ_le h
  obtain ⟨t,g⟩ := ((odd_high v).eventually (eventually_gt_atTop x)).exists
  have d := b (Nat.zero_le t)
  rw [oddPath,stem_odd o] at g
  exact g.not_ge d

lemma indigo_up (o : Odd y) (a : y < oddAdvance y) :
    oddAdvance y = T y ∧ oddAdvance y % 3 = 2 := by
  have f := T_odd o
  rcases Nat.even_or_odd (T y) with q|q
  · have l : oddAdvance y ≤ T (T y) := by
      rw [oddAdvance,← stem_even q];exact stem_drop _
    have u : T (T y) = T y / 2 := by rw [T,ite_eq_left q]
    omega
  rw [oddAdvance,stem_odd q]
  exact ⟨rfl,by omega⟩

lemma indigo_run (o : Odd x) :
    ∃ i : ℕ, oddAdvance^[i] x % 4 = 1 := by
  by_contra! h
  have a : ∀ i : ℕ, 2^i * (oddAdvance^[i] x+1) = 3^i * (x+1) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have q := T_odd (laurel_odd o i)
      have s : Odd (T (oddAdvance^[i] x)) := by
        have := Nat.odd_iff.mp (laurel_odd o i)
        exact Nat.odd_iff.mpr (by have := h i;omega)
      have u : 2*(T (oddAdvance^[i] x)+1) = 3*(oddAdvance^[i] x+1) := by omega
      rw [Function.iterate_succ_apply',oddAdvance,stem_odd s,pow_succ,mul_assoc,u,
        mul_left_comm,ih,← mul_assoc,← pow_succ']
  obtain ⟨i,u⟩ := pow_unbounded_of_one_lt (x+1) (show (1:ℕ)<2 by decide)
  have f : Nat.Coprime (2^i) (3^i) := (show Nat.Coprime 2 3 by decide).pow _ _
  have g : 2^i ∣ x+1 := f.dvd_of_dvd_mul_left (by rw [← a];exact dvd_mul_right ..)
  exact u.not_ge (Nat.le_of_dvd (by omega) g)

end CollatzConjecture.Ceiling.ValuationListRatio

namespace CollatzConjecture.Ceiling.ValuationListRatio
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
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

open Erdos1135.Tao


lemma indigo_ridge (o : Odd x) (q : x%3=2) (u : oddAdvance^[i] x%4=1) :
    ∃ j : ℕ, oddAdvance^[j] x%12=5 := by
  induction i generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply] at u
    exact ⟨0,by rw [Function.iterate_zero_apply];omega⟩
  | succ i ih =>
    by_cases h : x%4=1
    · exact ⟨0,by rw [Function.iterate_zero_apply];omega⟩
    have r := T_odd o
    have w : Odd (T x) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp o;omega)
    have f : oddAdvance x % 3 = 2 := by rw [oddAdvance,stem_odd w];omega
    rw [Function.iterate_succ_apply] at u
    obtain ⟨j,l⟩ := ih (laurel_odd o 1) f u
    exact ⟨j+1,by rw [Function.iterate_succ_apply];exact l⟩

lemma indigo_peak (o : Odd x) (v : ¬Bounded x) :
    ∃ i : ℕ, oddAdvance^[i] x%12=5 := by
  obtain ⟨i,u⟩ := indigo_rise o v
  rw [Function.iterate_succ_apply'] at u
  have q := (indigo_up (laurel_odd o i) u).2
  rw [← Function.iterate_succ_apply' oddAdvance] at q
  obtain ⟨j,g⟩ := indigo_run (laurel_odd o (i+1))
  obtain ⟨s,h⟩ := indigo_ridge (laurel_odd o (i+1)) q g
  exact ⟨s+(i+1),by rw [Function.iterate_add_apply];exact h⟩

lemma indigo_late_peak (o : Odd x) (v : ¬Bounded x) (N : ℕ) :
    ∃ i ≥ N, oddAdvance^[i] x%12=5 := by
  obtain ⟨s,h⟩ := indigo_peak (laurel_odd o N)
    (escaping_later v (clock_reach odd_advance_clock x N))
  exact ⟨s+N,by omega,by rw [Function.iterate_add_apply];exact h⟩

end CollatzConjecture.Ceiling.ValuationListRatio

namespace CollatzConjecture.Ceiling.ValuationListRatio
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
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

open Erdos1135.Tao


/-- Test just the residue class 5 modulo 12. At each address we only
need one finite prefix. The threshold may be any fixed positive multiple
of the start and the length can depend on that start. -/
def IndigoTest :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ x : ℕ, N < x → x%12 = 5 →
    ∃ t : ℕ, c*x ≤ indigoRatio x t

theorem indigo_failure (v : ¬Bounded x) (e : 0 < ε) (B : ℕ) :
    ∃ y : ℕ, B < y ∧ y%12=5 ∧ ¬Bounded y ∧ ∀ t : ℕ, indigoRatio y t < ε*y := by
  obtain ⟨t,h,_⟩ := stem_path x
  have u : ¬Bounded (oddStem x) := h ▸ escaping_later v (clock_reach shortcut_clock x t)
  have o := visits_odd_stem (escaping_pos v)
  have a : ∀ᶠ i : ℕ in atTop, B < oddAdvance^[i] (oddStem x) :=
    (odd_high v).eventually (eventually_gt_atTop B)
  obtain ⟨N,g⟩ := eventually_atTop.mp (a.and (indigo_uniform o u e))
  obtain ⟨i,l,f⟩ := indigo_late_peak o u N
  exact ⟨_,(g i l).1,f,escaping_later u (clock_reach odd_advance_clock _ i),(g i l).2⟩

theorem indigo_test : IndigoTest ↔ NoDivergentOrbit := by
  constructor
  · rintro ⟨c,p,N,g⟩ x _
    by_contra v
    obtain ⟨y,h,f,_,b⟩ := indigo_failure v p N
    obtain ⟨t,u⟩ := g y h f
    exact (b t).not_ge u
  intro h
  refine ⟨1,by norm_num,0,fun x u f => ?_⟩
  have o : Odd x := Nat.odd_iff.mpr (by omega)
  exact (((indigo_infinite o).mpr (h x u)).eventually (eventually_ge_atTop _)).exists

theorem indigo_fixed (e : 0 < ε) :
    (∀ x : ℕ, x%12 = 5 → ∃ t : ℕ, ε*x ≤ indigoRatio x t) ↔ NoDivergentOrbit := by
  refine ⟨fun h => indigo_test.mp ⟨ε,e,0,fun x _ => h x⟩,fun h x f => ?_⟩
  have o : Odd x := Nat.odd_iff.mpr (by omega)
  exact (((indigo_infinite o).mpr (h x o.pos)).eventually (eventually_ge_atTop _)).exists

end CollatzConjecture.Ceiling.ValuationListRatio
