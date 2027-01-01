import Collatz.Community.Ledger.IntegerCostVariation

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
# First depth moment on high costs at every integer output

Let D_k be the normalized joint Syracuse law at depth k+1 minus
the law at depth k with one independent cost gap appended. Then
there is one nonnegative summable E, simultaneous in all k and all
positive integer outputs y, such that

  (k+2) sum_{3l >= 5k} |D_k(y,l)| <= y^2 E_k.

See cumin_joint and cumin_trace. IntegerCostVariation does not have
the factor k+2. With this additional factor the result controls late
defects in a comparison of individual central cost layers.

In the discounted integer transport insert the weight
2 + max(0,log y + l log 2 - k log 3). The even transfer preserves
it exactly. The odd transfer increases it by at most 1/(3x), so
half of the original discount survives. A first cost moment on the
boundary strip is enough. Prove that with JointCostOscillation and
the geometric generating function.

This is an estimate on one part of the signed cost defects. There is
no conclusion about a normalized rare increment on a moving orbit.
-/

namespace CollatzConjecture.Ceiling.HighCostMoment
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace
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

variable {w : List ℕ+}

lemma cumin_growth (l : ℕ) :
    8+(l:ℝ) ≤ 8*(7/6:ℝ)^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih,Nat.cast_nonneg (α:=ℝ) l]

lemma cumin_discount (p : 8*k ≤ l) :
    8+(l:ℝ) ≤ 8*((7/8:ℝ)^8)^k*(4/3:ℝ)^l := by
  refine (cumin_growth l).trans ?_
  rw [← pow_mul,show (7/6:ℝ)=(7/8)*(4/3) by norm_num,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
      (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num) p) (by norm_num)) (by positivity)

lemma cumin_far (k t : ℕ) :
    (∑ l ∈ Ico (8*k) t, (8+(l:ℝ))*oatLaw k l) ≤ 8*(2*(7/8:ℝ)^8)^k := by
  have v : (∑ l ∈ Ico (8*k) t, (4/3:ℝ)^l * oatLaw k l) ≤ 2^k := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (oat_moment k t)
    · exact fun _ u => mem_range.mpr (mem_Ico.mp u).2
    · exact fun l _ _ => mul_nonneg (by positivity) (oat_law_nonneg ..)
  rw [mul_comm (2:ℝ),mul_pow,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun l hl => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cumin_discount (mem_Ico.mp hl).1) (oat_law_nonneg ..)

end CollatzConjecture.Ceiling.HighCostMoment

namespace CollatzConjecture.Ceiling.HighCostMoment
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace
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

variable {w : List ℕ+}

noncomputable def cuminSlice (k l : ℕ) :=
  (8+(l:ℝ)) * ∑ y ∈ range (3^(k+1)), |oatDelta k y l|

lemma cumin_near (k t : ℕ) (u : t ≤ 8*(k+1))
    (p : 0 < C) (h : ∀ l : ℕ,
      ∑ y ∈ range (3^(k+1)), |oatDelta k y l| ≤ (3:ℝ)^(k+1)*(C/(k+1:ℝ)^4)) :
    (∑ l ∈ range t, cuminSlice k l) ≤
      (3:ℝ)^(k+1)*(128*C*(1/(k+1:ℝ)^2)) := by
  have b : (t:ℝ) ≤ 8*(k+1:ℝ) := by exact_mod_cast u
  have v (l : ℕ) (hl : l ∈ range t) :
      cuminSlice k l ≤ 16*(k+1:ℝ)*((3:ℝ)^(k+1)*(C/(k+1:ℝ)^4)) := by
    have a : (l:ℝ) ≤ t := by exact_mod_cast (mem_range.mp hl).le
    exact mul_le_mul (by linarith only [a,b,Nat.cast_nonneg (α:=ℝ) k])
      (h l) (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  refine (sum_le_sum v).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq ?_
  field_simp
  ring

lemma cumin_high (k t : ℕ) :
    (∑ l ∈ Ico (8*(k+1)) t, cuminSlice k l) ≤
      (3:ℝ)^(k+1)*(16*(2*(7/8:ℝ)^8)^(k+1)) := by
  rw [show (16:ℝ) = 2*8 by norm_num,mul_assoc (2:ℝ) 8]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cumin_far (k+1) t) (by norm_num : (0:ℝ) ≤ 2))
    (by positivity))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun l _ => ?_
  unfold cuminSlice
  exact (mul_le_mul_of_nonneg_left (oat_tail_slice k l)
    (by positivity : 0 ≤ 8+(l:ℝ))).trans_eq (by ring)

end CollatzConjecture.Ceiling.HighCostMoment

namespace CollatzConjecture.Ceiling.HighCostMoment
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace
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

variable {w : List ℕ+}

noncomputable def cuminError (k t : ℕ) :=
  (∑ l ∈ range t, cuminSlice k l) / (3:ℝ)^(k+1)

theorem cumin_envelope :
    ∃ F : ℕ → ℝ, Summable F ∧ (∀ k, 0 ≤ F k) ∧ ∀ k t, cuminError k t ≤ F k := by
  obtain ⟨C,p,h⟩ := oat_one 4
  let f := fun k : ℕ => 128*C*(1/(k:ℝ)^2) + 16*(2*(7/8:ℝ)^8)^k
  have v : Summable f :=
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (128*C)).add
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num :
        (2*(7/8:ℝ)^8) < 1)).mul_left 16)
  refine ⟨fun k => f (k+1), (summable_nat_add_iff 1).mpr v,
    fun k => by dsimp [f]; positivity,?_⟩
  intro k t
  dsimp only [f]
  rw [cuminError,div_le_iff₀ (by positivity),mul_comm _ ((3:ℝ)^(k+1)),mul_add]
  push_cast
  let s := min t (8*(k+1))
  rw [← sum_range_add_sum_Ico _ (show s ≤ t from min_le_left ..)]
  refine add_le_add (cumin_near k s (min_le_right ..) p (h k)) ?_
  have e : Ico s t = Ico (8*(k+1)) t := by
    ext l
    simp only [mem_Ico,s]
    omega
  rw [e]
  exact cumin_high k t

end CollatzConjecture.Ceiling.HighCostMoment

namespace CollatzConjecture.Ceiling.HighCostMoment
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace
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

variable {w : List ℕ+}

/-- Upper bound on log size from the cost, the number of odd steps,
    and the output. The constant 2 retains half the odd discount. -/
noncomputable def cuminLog (k y l : ℕ) :=
  Real.log y + (l:ℝ)*Real.log 2 - (k:ℝ)*Real.log 3

noncomputable def cuminWeight (k y l : ℕ) :=
  2 + max 0 (cuminLog k y l)

lemma cumin_pos (k y l : ℕ) : 2 ≤ cuminWeight k y l :=
  le_add_of_nonneg_right (le_max_left ..)

lemma cumin_nn (k y l : ℕ) : 0 ≤ cuminWeight k y l :=
  (by norm_num : (0:ℝ) ≤ 2).trans (cumin_pos ..)

lemma cumin_even (p : 0 < y) (k l : ℕ) :
    cuminWeight k y (l+1) = cuminWeight k (2*y) l := by
  unfold cuminWeight cuminLog
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity)]
  congr 2
  ring

lemma cumin_log (q : 2*y=3*x+1) (p : 0 < x) (k l : ℕ) :
    cuminLog (k+1) y (l+1) ≤ cuminLog k x l + 1/(3*(x:ℝ)) := by
  have g : 0 < y := by omega
  have h : (0:ℝ) < 3*x := by positivity
  have z : 2*(y:ℝ) = 3*x+1 := by exact_mod_cast q
  have a := Real.log_le_sub_one_of_pos
    (by positivity : 0 < 2*(y:ℝ)/(3*x))
  rw [Real.log_div (by positivity) h.ne',Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by norm_num) (by positivity),z,add_div,div_self h.ne'] at a
  unfold cuminLog
  push_cast
  linarith only [a]

lemma cumin_discount_log (q : 2*y=3*x+1) (p : 0 < x) (k l : ℕ) :
    3*(x:ℝ) * cuminWeight (k+1) y (l+1) ≤ (3*(x:ℝ)+1/2)*cuminWeight k x l := by
  have z : cuminWeight (k+1) y (l+1) ≤ cuminWeight k x l + 1/(3*(x:ℝ)) := by
    unfold cuminWeight
    rw [add_assoc]
    exact add_le_add_right (max_le
      (add_nonneg (le_max_left ..) (by positivity))
      ((cumin_log q p k l).trans (add_le_add_left (le_max_right ..) _))) _
  have g := mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 3*(x:ℝ))
  rw [mul_add,mul_div_cancel₀ _ (by positivity)] at g
  linarith only [g,cumin_pos k x l]

end CollatzConjecture.Ceiling.HighCostMoment

namespace CollatzConjecture.Ceiling.HighCostMoment
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace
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

variable {w : List ℕ+}

lemma cumin_edge_size (q : 0 < y) (b : y ≤ 2*3^(k+1)) (l : ℕ) :
    cuminWeight k y l ≤ 8+(l:ℝ) := by
  have v : (y:ℝ) ≤ 6*(3:ℝ)^k := by
    exact_mod_cast (show y ≤ 6*3^k by rw [pow_succ] at b;omega)
  have w := Real.log_le_log (by positivity) v
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at w
  have i : Real.log 6 ≤ 6-1 := Real.log_le_sub_one_of_pos (by norm_num)
  have j := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < 2)) (Nat.cast_nonneg (α:=ℝ) l)
  unfold cuminWeight cuminLog
  rw [add_max]
  exact max_le (by linarith only [Nat.cast_nonneg (α:=ℝ) l]) (by linarith only [w,i,j])

lemma cumin_log_gap : 0 < 5*Real.log 2 - 3*Real.log 3 := by
  have v := Real.log_lt_log (by norm_num : (0:ℝ)<3^3)
    (by norm_num : (3:ℝ)^3 < 2^5)
  rw [Real.log_pow,Real.log_pow] at v
  norm_num at v
  exact sub_pos.mpr v

noncomputable def cuminSlope := (5*Real.log 2 - 3*Real.log 3)/3

lemma cumin_slope : 0 < cuminSlope := div_pos cumin_log_gap (by norm_num)

lemma cumin_high_weight (p : 0 < y) (g : 5*k ≤ 3*l) :
    cuminSlope*k ≤ cuminWeight k y l := by
  have h : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast p)
  have v : 5*(k:ℝ) ≤ 3*l := by exact_mod_cast g
  have j := mul_le_mul_of_nonneg_right v (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  refine le_trans ?_ (show 2+cuminLog k y l ≤ cuminWeight k y l from
    add_le_add_right (le_max_right ..) _)
  unfold cuminLog cuminSlope
  linarith only [h,j]

end CollatzConjecture.Ceiling.HighCostMoment

namespace CollatzConjecture.Ceiling.HighCostMoment
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace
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

variable {w : List ℕ+}

noncomputable def cuminCell (k y l : ℕ) :=
  cuminWeight k y l * |oatDelta k y l| / y

noncomputable def cuminRow (k t y : ℕ) :=
  ∑ l ∈ range t, cuminCell k y l

lemma cumin_cell_nn (k y l : ℕ) : 0 ≤ cuminCell k y l :=
  div_nonneg (mul_nonneg (cumin_nn ..) (abs_nonneg _)) (by positivity)

lemma cumin_row_nn (k t y : ℕ) : 0 ≤ cuminRow k t y :=
  sum_nonneg fun _ _ => cumin_cell_nn ..

lemma cumin_paid (q : 2*y=3*x+1) (p : 0 < x) (k l : ℕ) :
    cuminWeight (k+1) y (l+1) * (3/2*|oatDelta k x l|) / y ≤
      cuminCell k x l - cuminCell k x l / (2*(3*(x:ℝ)+1)) := by
  have v := mul_le_mul_of_nonneg_right (cumin_discount_log q p k l)
    (abs_nonneg (oatDelta k x l))
  have g : (y:ℝ) = (3*x+1)/2 := by
    have d : 2*(y:ℝ) = 3*x+1 := by exact_mod_cast q
    linarith only [d]
  unfold cuminCell
  rw [g]
  field_simp
  linarith only [v]

lemma cumin_cell (k y l : ℕ) :
    cuminCell (k+1) y (l+1) ≤ cuminCell (k+1) (2*y) l +
      if y%3=2 then cuminCell k (inputAt y) l -
        cuminCell k (inputAt y) l / (2*(3*(inputAt y:ℝ)+1)) else 0 := by
  rcases Nat.eq_zero_or_pos y with rfl|p
  · simp [cuminCell]
  have z : cuminCell (k+1) (2*y) l =
      cuminWeight (k+1) y (l+1) * (|oatDelta (k+1) (2*y) l| / 2) / y := by
    unfold cuminCell
    rw [cumin_even p]
    push_cast
    ring
  rw [z]
  unfold cuminCell
  rw [rye_recurrence]
  split
  · rename_i h
    obtain ⟨q,o⟩ := input_relation h
    refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_add_le ..) (cumin_nn ..)) (by positivity)) ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<3/2),mul_add,add_div]
    exact add_le_add_right (cumin_paid q o.pos k l) _
  rw [add_zero,add_zero,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]

end CollatzConjecture.Ceiling.HighCostMoment

namespace CollatzConjecture.Ceiling.HighCostMoment
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace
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

variable {w : List ℕ+}

noncomputable def cuminOdd (k t y : ℕ) := if Odd y then cuminRow k t y else 0

noncomputable def cuminNet (k t y : ℕ) := cuminRow k t y - cuminRow k t (2*y)

noncomputable def cuminFee (k t y : ℕ) := cuminOdd k t y / (2*(3*y+1))

lemma cumin_odd_nn (k t y : ℕ) : 0 ≤ cuminOdd k t y := by
  unfold cuminOdd
  split
  · exact cumin_row_nn ..
  exact le_rfl

lemma cumin_fee_nn (k t y : ℕ) : 0 ≤ cuminFee k t y :=
  div_nonneg (cumin_odd_nn ..) (by positivity)

set_option maxHeartbeats 45000 in
lemma cumin_shift (k t y : ℕ) :
    cuminRow k t y ≤ ∑ l ∈ range t, cuminCell k y (l+1) := by
  have g := (sum_range_succ (cuminCell k y) t).symm.trans (sum_range_succ' (cuminCell k y) t)
  rw [show cuminCell k y 0 = 0 by simp [cuminCell,rye_zero],add_zero] at g
  unfold cuminRow
  exact le_add_of_nonneg_right (cumin_cell_nn k y t) |>.trans_eq g

set_option maxHeartbeats 65000 in
lemma cumin_line (k t y : ℕ) : cuminNet (k+1) t y ≤
    if y%3=2 then cuminRow k t (inputAt y) -
      cuminRow k t (inputAt y) / (2*(3*(inputAt y:ℝ)+1)) else 0 := by
  rw [cuminNet,sub_le_iff_le_add,add_comm _ (cuminRow (k+1) t (2*y))]
  refine (cumin_shift (k+1) t y).trans ?_
  refine le_trans (sum_le_sum (s:=range t) (fun l _ => cumin_cell k y l)) ?_
  rw [sum_add_distrib]
  by_cases q : y%3=2
  · simp only [ite_eq_left q,cuminRow,sum_sub_distrib,sum_div,le_refl]
  simp only [ite_eq_right q,cuminRow,sum_const_zero,le_refl]

end CollatzConjecture.Ceiling.HighCostMoment

namespace CollatzConjecture.Ceiling.HighCostMoment
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace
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

variable {w : List ℕ+}

lemma cumin_triple (k t j : ℕ) :
    cuminNet (k+1) t (3*j) + cuminNet (k+1) t (3*j+1) + cuminNet (k+1) t (3*j+2) ≤
      (cuminOdd k t (2*j)-cuminFee k t (2*j))+
        (cuminOdd k t (2*j+1)-cuminFee k t (2*j+1)) := by
  refine (add_le_add (add_le_add (cumin_line k t (3*j)) (cumin_line k t (3*j+1)))
    (cumin_line k t (3*j+2))).trans_eq ?_
  have b : ¬Odd (2*j) := Nat.not_odd_iff_even.mpr ⟨j,by omega⟩
  have e : inputAt (3*j+2) = 2*j+1 := by unfold inputAt;omega
  rw [ite_eq_right (by omega : ¬3*j%3=2),ite_eq_right (by omega : ¬(3*j+1)%3=2),
    ite_eq_left (by omega : (3*j+2)%3=2),e]
  simp only [cuminFee,cuminOdd,ite_eq_right b,ite_eq_left (odd_two_mul_add_one j),
    zero_div,sub_zero,add_zero,zero_add]

noncomputable def cuminMoment (k t M : ℕ) := ∑ y ∈ range M, cuminNet k t y

lemma cumin_next_moment (k t M : ℕ) :
    cuminMoment (k+1) t (3*M) ≤
      (∑ y ∈ range (2*M), cuminOdd k t y) - ∑ y ∈ range (2*M), cuminFee k t y := by
  rw [cuminMoment,sum_three_mul,← sum_sub_distrib,sum_two_mul]
  exact sum_le_sum fun j _ => cumin_triple k t j

lemma cumin_strip (k t M : ℕ) :
    (∑ y ∈ range (2*M), cuminOdd k t y) - cuminMoment k t M =
      ∑ y ∈ Ico M (2*M), cuminRow k t y := by
  have e : (∑ y ∈ range (2*M), cuminOdd k t y) + ∑ y ∈ range M, cuminRow k t (2*y) =
      ∑ y ∈ range (2*M), cuminRow k t y := by
    rw [sum_two_mul,sum_two_mul,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have b : ¬Odd (2*j) := Nat.not_odd_iff_even.mpr ⟨j,by omega⟩
    rw [cuminOdd,cuminOdd,ite_eq_right b,ite_eq_left (odd_two_mul_add_one j),zero_add,add_comm]
  rw [cuminMoment,sum_Ico_eq_sub _ (by omega : M ≤ 2*M)]
  simp only [cuminNet,sum_sub_distrib]
  linarith only [e]

end CollatzConjecture.Ceiling.HighCostMoment

namespace CollatzConjecture.Ceiling.HighCostMoment
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace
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

variable {w : List ℕ+}

noncomputable def cuminEnergy (k t : ℕ) :=
  ∑ y ∈ range (2*3^(k+1)), cuminOdd k t y

noncomputable def cuminCost (k t : ℕ) :=
  ∑ y ∈ range (2*3^(k+1)), cuminFee k t y

lemma cumin_energy_nn (k t : ℕ) : 0 ≤ cuminEnergy k t :=
  sum_nonneg fun _ _ => cumin_odd_nn ..

lemma cumin_cost_nn (k t : ℕ) : 0 ≤ cuminCost k t :=
  sum_nonneg fun _ _ => cumin_fee_nn ..

lemma cumin_edge (k t : ℕ) :
    cuminEnergy k t - cuminMoment k t (3^(k+1)) ≤ cuminError k t := by
  rw [cuminEnergy,cumin_strip,sum_Ico_eq_sum_range,show 2*3^(k+1)-3^(k+1)=3^(k+1) by omega]
  unfold cuminError cuminSlice
  simp_rw [mul_sum]
  rw [sum_comm (s:=range t)]
  rw [sum_div]
  refine sum_le_sum fun y p => ?_
  rw [sum_div]
  refine sum_le_sum fun l _ => ?_
  rw [cuminCell,oat_period]
  have u := mem_range.mp p
  have v := cumin_edge_size (by positivity : 0 < 3^(k+1)+y)
    (by omega : 3^(k+1)+y ≤ 2*3^(k+1)) l
  push_cast
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right v (abs_nonneg _))
    (by positivity)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity)
    (by positivity) (le_add_of_nonneg_right (by positivity))

end CollatzConjecture.Ceiling.HighCostMoment

namespace CollatzConjecture.Ceiling.HighCostMoment
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace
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

variable {w : List ℕ+}

noncomputable def cuminBase (t y : ℕ) :=
  ∑ l ∈ range t, (8+(l:ℝ))*|oatDelta 0 y l|

lemma cumin_start (t : ℕ) : cuminEnergy 0 t ≤ 2*(3*cuminError 0 t) := by
  refine (sum_le_sum (g:=cuminBase t) (fun y u => ?_)).trans ?_
  · rw [cuminOdd]
    split
    · rename_i h
      refine sum_le_sum fun l _ => ?_
      refine le_trans (div_le_self (mul_nonneg (cumin_nn 0 y l) (abs_nonneg _))
        (by exact_mod_cast h.pos : (1:ℝ) ≤ y)) ?_
      exact mul_le_mul_of_nonneg_right (cumin_edge_size h.pos (mem_range.mp u).le l) (abs_nonneg _)
    unfold cuminBase
    positivity
  · have g (y : ℕ) : cuminBase t (3^(0+1)+y) = cuminBase t y := by
      simp only [cuminBase,oat_period]
    rw [two_mul,sum_range_add]
    simp_rw [g]
    unfold cuminError cuminSlice
    simp_rw [mul_sum]
    rw [sum_comm (s:=range t)]
    rw [pow_one,pow_one]
    change (∑ y ∈ range 3, cuminBase t y) + _ ≤ 2*(3*((∑ y ∈ range 3, cuminBase t y)/3))
    ring_nf
    exact le_rfl

theorem cumin_budget (k t : ℕ) :
    cuminEnergy (k+1) t + cuminCost k t ≤ cuminEnergy k t + cuminError (k+1) t := by
  have e := cumin_edge (k+1) t
  rw [pow_succ' (3:ℕ) (k+1)] at e
  have h : cuminMoment (k+1) t (3*3^(k+1)) ≤ cuminEnergy k t - cuminCost k t :=
    cumin_next_moment ..
  linarith only [e,h]

end CollatzConjecture.Ceiling.HighCostMoment

namespace CollatzConjecture.Ceiling.HighCostMoment
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace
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

variable {w : List ℕ+}

lemma cumin_partial :
    ∃ C : ℝ, ∀ n t, (∑ k ∈ range n, cuminCost k t) ≤ C := by
  obtain ⟨F,g,h,a⟩ := cumin_envelope
  have v := (summable_nat_add_iff 1).mpr g
  refine ⟨2*(3*F 0) + ∑' k, F (k+1),?_⟩
  intro n t
  have d : (∑ k ∈ range n, cuminCost k t) ≤
      ∑ k ∈ range n, ((cuminEnergy k t-cuminEnergy (k+1) t)+F (k+1)) := by
    refine sum_le_sum fun k _ => ?_
    linarith only [cumin_budget k t,a (k+1) t]
  have s : ∑ k ∈ range n, F (k+1) ≤ ∑' k, F (k+1) :=
    v.sum_le_tsum _ (fun k _ => h _)
  rw [sum_add_distrib,sum_range_sub' (fun k => cuminEnergy k t)] at d
  linarith only [d,s,cumin_energy_nn n t,cumin_start t,a 0 t]

lemma cumin_monotone (k : ℕ) : Monotone (fun t => cuminCost k t) := by
  intro t u e
  refine sum_le_sum fun y _ => div_le_div_of_nonneg_right ?_ (by positivity)
  unfold cuminOdd
  split
  · exact sum_le_sum_of_subset_of_nonneg (range_mono e) (fun _ _ _ => cumin_cell_nn ..)
  exact le_rfl

noncomputable def cuminLimit (k : ℕ) := ⨆ t, cuminCost k t

lemma cumin_bdd (k : ℕ) : BddAbove (Set.range (fun t => cuminCost k t)) := by
  obtain ⟨C,h⟩ := cumin_partial
  refine ⟨C,?_⟩
  rintro _ ⟨t,rfl⟩
  exact (single_le_sum (f:=fun i => cuminCost i t) (fun _ _ => cumin_cost_nn ..)
    (mem_range.mpr (Nat.lt_succ_self k))).trans (h (k+1) t)

lemma cumin_limit (k : ℕ) :
    Tendsto (fun t => cuminCost k t) atTop (𝓝 (cuminLimit k)) :=
  tendsto_atTop_ciSup (cumin_monotone k) (cumin_bdd k)

lemma cumin_upper (k t : ℕ) : cuminCost k t ≤ cuminLimit k :=
  le_ciSup (cumin_bdd k) t

theorem cumin_limit_series : Summable cuminLimit := by
  obtain ⟨C,h⟩ := cumin_partial
  refine summable_of_sum_range_le (fun k => (cumin_cost_nn k 0).trans (cumin_upper k 0))
    (c:=C) (fun n => ?_)
  exact le_of_tendsto (tendsto_finsetSum (f:=fun k t => cuminCost k t) (range n) (fun k _ => cumin_limit k))
    (Eventually.of_forall (h n))

end CollatzConjecture.Ceiling.HighCostMoment

namespace CollatzConjecture.Ceiling.HighCostMoment
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace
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

variable {w : List ℕ+}

lemma cumin_limit_nn (k : ℕ) : 0 ≤ cuminLimit k :=
  (cumin_cost_nn k 0).trans (cumin_upper k 0)

noncomputable def cuminCostMass (k t y : ℕ) :=
  ∑ l ∈ range t, cuminWeight k y l * |oatDelta k y l|

theorem cumin_inside (o : Odd y) (u : y < 2*3^(k+1)) (t : ℕ) :
    cuminCostMass k t y ≤ (y:ℝ)^2 * (8*cuminLimit k) := by
  have p := o.pos
  have v : cuminFee k t y ≤ cuminCost k t :=
    single_le_sum (f:=cuminFee k t) (fun _ _ => cumin_fee_nn ..) (mem_range.mpr u)
  have e := v.trans (cumin_upper k t)
  rw [cuminFee,cuminOdd,ite_eq_left o,cuminRow] at e
  simp only [cuminCell,← sum_div] at e
  rw [div_div,div_le_iff₀ (by positivity)] at e
  have a : (1:ℝ) ≤ y := by exact_mod_cast p
  have b : (y:ℝ)*(2*(3*y+1)) ≤ y*(8*(y:ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith only [a]) (by positivity)
  exact e.trans ((mul_le_mul_of_nonneg_left b (cumin_limit_nn k)).trans_eq (by ring))

noncomputable def cuminFast (k y l : ℕ) :=
  if 5*k ≤ 3*l then |oatDelta k y l| else (0:ℝ)

lemma cumin_fast_nn (k y l : ℕ) : 0 ≤ cuminFast k y l := by
  unfold cuminFast
  split
  · exact abs_nonneg _
  exact le_rfl

lemma cumin_long (o : Odd y) (u : y < 2*3^(k+1)) (t : ℕ) :
    (k:ℝ) * (∑ l ∈ range t, cuminFast k y l) ≤
      (y:ℝ)^2 * (8*cuminLimit k) / cuminSlope := by
  rw [le_div_iff₀' cumin_slope, ← mul_assoc, mul_sum]
  refine le_trans (sum_le_sum ?_) (cumin_inside o u t)
  intro l _
  unfold cuminFast
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_right (cumin_high_weight o.pos h) (abs_nonneg _)
  rw [mul_zero]
  exact mul_nonneg (cumin_nn ..) (abs_nonneg _)

end CollatzConjecture.Ceiling.HighCostMoment

namespace CollatzConjecture.Ceiling.HighCostMoment
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace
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

variable {w : List ℕ+}

noncomputable def cuminAmount (k t y : ℕ) :=
  ∑ l ∈ range t, cuminFast k y l

lemma cumin_minor (k t y : ℕ) : cuminAmount k t y ≤ ryeAbs k t y := by
  refine sum_le_sum fun l _ => ?_
  unfold cuminFast
  split
  · exact le_rfl
  exact abs_nonneg _

lemma cumin_odd (o : Odd y) (k t : ℕ) :
    (k:ℝ) * cuminAmount k t y ≤
       (y:ℝ)^2 * (8*cuminLimit k / cuminSlope + oatError k t) := by
  rw [mul_add,← mul_div_assoc]
  by_cases v : y < 2*3^(k+1)
  · exact (cumin_long o v t).trans (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg _) (oat_error_nonneg ..)))
  have a : (3:ℝ)^(k+1) ≤ y := by exact_mod_cast (show 3^(k+1) ≤ y by omega)
  have b : (k:ℝ) ≤ y := by
    have r : k+1 < 3^(k+1) := Nat.lt_pow_self (by decide)
    exact_mod_cast (show k ≤ y by omega)
  refine le_trans (mul_le_mul_of_nonneg_left
    ((cumin_minor k t y).trans (rye_any k t y)) (Nat.cast_nonneg k)) ?_
  rw [← mul_assoc]
  refine le_trans ?_ (le_add_of_nonneg_left
    (div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num)
      (cumin_limit_nn k))) cumin_slope.le))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul b a (by positivity) (by positivity))
    (oat_error_nonneg ..)

lemma cumin_odd_bound :
    ∃ G : ℕ → ℝ, Summable G ∧ (∀ k, 0 ≤ G k) ∧
      ∀ k y t : ℕ, Odd y → (k+2:ℝ) * cuminAmount k t y ≤ (y:ℝ)^2*G k := by
  obtain ⟨F,v,z,h⟩ := oat_envelope
  obtain ⟨E,s,u,j⟩ := rye_envelope
  let G := fun k => 8*cuminLimit k/cuminSlope + F k + 2*E k
  have g : Summable G :=
    (((cumin_limit_series.mul_left 8).div_const cuminSlope).add v).add (s.mul_left 2)
  have w (k : ℕ) : 0 ≤ G k := add_nonneg
    (add_nonneg (div_nonneg (mul_nonneg (by norm_num) (cumin_limit_nn k))
      cumin_slope.le) (z k)) (mul_nonneg (by norm_num) (u k))
  refine ⟨G,g,w,fun k y t o => ?_⟩
  have e := (cumin_odd o k t).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (h k t) _) (sq_nonneg _))
  have a := (cumin_minor k t y).trans (j k y t o.pos)
  unfold G
  linarith only [e,a]

end CollatzConjecture.Ceiling.HighCostMoment

namespace CollatzConjecture.Ceiling.HighCostMoment
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace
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

variable {w : List ℕ+}

lemma cumin_none (k y : ℕ) : cuminFast k y 0 = 0 := by
  simp [cuminFast,rye_zero]

lemma cumin_even_gap (k y l : ℕ) :
    cuminFast (k+1) (2*y) l ≤ 2*cuminFast (k+1) y (l+1) +
      if y%3=2 then 3*cuminFast k (inputAt y) l else 0 := by
  by_cases q : 5*(k+1) ≤ 3*l
  · simp only [cuminFast,ite_eq_left q,ite_eq_left (show 5*k ≤ 3*l by omega),
      ite_eq_left (show 5*(k+1) ≤ 3*(l+1) by omega)]
    exact rye_even_gap k y l
  rw [show cuminFast (k+1) (2*y) l = 0 by rw [cuminFast,ite_eq_right q]]
  refine add_nonneg (mul_nonneg (by norm_num) (cumin_fast_nn ..)) ?_
  split
  · exact mul_nonneg (by norm_num) (cumin_fast_nn ..)
  exact le_rfl

lemma cumin_twice (k t y : ℕ) :
    cuminAmount (k+1) t (2*y) ≤ 2*cuminAmount (k+1) (t+1) y +
      if y%3=2 then 3*cuminAmount k t (inputAt y) else 0 := by
  simp only [cuminAmount,sum_range_succ' _ t,cumin_none,add_zero]
  refine (sum_le_sum (fun l _ => cumin_even_gap k y l)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum]
  by_cases q : y%3=2
  · simp only [ite_eq_left q,← mul_sum]
  simp only [ite_eq_right q,sum_const_zero]

end CollatzConjecture.Ceiling.HighCostMoment

namespace CollatzConjecture.Ceiling.HighCostMoment
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace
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

variable {w : List ℕ+}

lemma cumin_twice_fee (q : y%3=2) (u : 0 ≤ C)
    (j : (k+2:ℝ) * cuminAmount k t (inputAt y) ≤ (inputAt y:ℝ)^2*C) :
    (k+1+2:ℝ) * (3*cuminAmount k t (inputAt y)) ≤ 2*(y:ℝ)^2*C := by
  have a : 3*(inputAt y:ℝ) ≤ 2*y := by
    exact_mod_cast (show 3*inputAt y ≤ 2*y by have := (input_relation q).1;omega)
  have b : 9*(inputAt y:ℝ)^2 ≤ 4*(y:ℝ)^2 := by
    nlinarith only [pow_le_pow_left₀ (by positivity) a 2]
  have z : 0 ≤ cuminAmount k t (inputAt y) :=
    sum_nonneg fun _ _ => cumin_fast_nn ..
  linarith only [j,mul_le_mul_of_nonneg_right b u,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) z]

lemma cumin_bound (k : ℕ) (u : 0 ≤ C)
    (h : ∀ i t z : ℕ, Odd z → i=k ∨ i=k+1 →
      (i+2:ℝ)*cuminAmount i t z ≤ (z:ℝ)^2*C)
    (p : 0 < y) (t : ℕ) :
    (k+1+2:ℝ)*cuminAmount (k+1) t y ≤ (y:ℝ)^2*C := by
  induction y using Nat.strong_induction_on generalizing t with
  | ind y ih =>
    rcases Nat.even_or_odd y with ⟨z,rfl⟩|o
    · rw [← two_mul]
      have g := ih z (by omega) (by omega) (t+1)
      refine le_trans (mul_le_mul_of_nonneg_left (cumin_twice k t z) (by positivity)) ?_
      push_cast
      have f : (k+1+2:ℝ)*(if z%3=2 then 3*cuminAmount k t (inputAt z) else 0) ≤
          2*(z:ℝ)^2*C := by
        split
        · rename_i q
          exact cumin_twice_fee q u (h _ _ _ (input_relation q).2 (Or.inl rfl))
        rw [mul_zero]
        exact mul_nonneg (by positivity) u
      rw [mul_add]
      linarith only [g,f]
    · simpa only [Nat.cast_add,Nat.cast_one] using h (k+1) t y o (Or.inr rfl)

end CollatzConjecture.Ceiling.HighCostMoment

namespace CollatzConjecture.Ceiling.HighCostMoment
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace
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

variable {w : List ℕ+}

/-- A first moment in depth for the upper part of the cost discrepancies.
    The same summable sequence works for every positive integer. -/
theorem cumin_joint :
    ∃ E : ℕ → ℝ, Summable E ∧ (∀ k, 0 ≤ E k) ∧
      ∀ k y t : ℕ, 0 < y → (k+2:ℝ)*cuminAmount k t y ≤ (y:ℝ)^2*E k := by
  obtain ⟨G,g,u,h⟩ := cumin_odd_bound
  obtain ⟨F,_,z,j⟩ := rye_envelope
  let E : ℕ → ℝ := fun k => match k with
    | 0 => 2*F 0
    | i+1 => G i + G (i+1)
  have e : Summable E := (summable_nat_add_iff 1).mp (g.add ((summable_nat_add_iff 1).mpr g))
  refine ⟨E,e,?_,?_⟩
  · rintro (_|k)
    · exact mul_nonneg (by norm_num) (z 0)
    exact add_nonneg (u k) (u _)
  rintro (_|k) y t p
  · dsimp only [E]
    push_cast
    linarith only [(cumin_minor 0 t y).trans (j 0 y t p)]
  · push_cast
    refine cumin_bound k (C:=G k + G (k+1)) (add_nonneg (u k) (u _)) ?_ p t
    intro i l x o a
    refine (h i x l o).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rcases a with rfl|rfl
    · exact le_add_of_nonneg_right (u _)
    exact le_add_of_nonneg_left (u _)

theorem cumin_trace (p : 0 < y) :
    Summable (fun k : ℕ => (k+2:ℝ) * ∑' l, cuminFast k y l) := by
  obtain ⟨E,v,_,h⟩ := cumin_joint
  refine (v.mul_left ((y:ℝ)^2)).of_nonneg_of_le ?_ ?_
  · intro k
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ => cumin_fast_nn ..)
  intro k
  rw [← tsum_mul_left]
  refine Real.tsum_le_of_sum_range_le
    (fun _ => mul_nonneg (by positivity) (cumin_fast_nn ..)) (fun t => ?_)
  rw [← mul_sum]
  exact h k y t p

end CollatzConjecture.Ceiling.HighCostMoment
