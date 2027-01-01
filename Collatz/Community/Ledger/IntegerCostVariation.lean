import Collatz.Community.Ledger.JointCostOscillation
import Collatz.Community.Ledger.IntegerTritTrace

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
# Summable variation in cost at every positive integer

Use JointCostOscillation's table P_k(y,l), normalized by 3^k.
Write D_k = P_{k+1} - P_k * B where B is the law of one independent
positive geometric gap and the convolution is in l.

* rye_recurrence. The cost difference has the shortcut recursion at
  each total l, tracking the cost of each input.
* rye_envelope. There is a nonnegative summable E(k) with
  sum_{l<t} |D_k(y,l)| <= y^2 * E(k) simultaneously for every t,k
  and every positive integer y.
* rye_trace. In particular at each fixed y>0, the sum over all k,l
  of the absolute discrepancies is finite.

The full-period estimate of JointCostOscillation does not by itself
give a statement at a fixed integer. Adapt the corrected moment from
OddTableSquare to absolute cost differences. Even inputs cancel in
the moment. The odd rows have discount 3x/(3x+1), leaving a positive
term at each fixed odd x. The upper strip costs at most one period
average. Use the same recursion backwards to handle even x.

No uniform small error after division by the mass of a rare output
is asserted. The application is Eric Hou's question on cost layers.
-/

namespace CollatzConjecture.Ceiling.IntegerCostVariation
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerTritTrace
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

lemma rye_mod (k y z : ℕ) :
    3*z+1 ≡ 2*y [MOD 3^(k+1)] ↔ y%3=2 ∧ z ≡ inputAt y [MOD 3^k] := by
  rw [pow_succ']
  constructor
  · intro h
    have e : 3*z+1 ≡ 2*y [MOD 3] :=
      h.of_dvd (dvd_mul_right ..)
    rw [Nat.ModEq] at e
    have g : y%3=2 := by omega
    rw [(input_relation g).1] at h
    exact ⟨g,Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (h.add_right_cancel' 1)⟩
  · rintro ⟨g,h⟩
    rw [(input_relation g).1]
    exact (h.mul_left' 3).add_right 1

lemma rye_residue (k y : ℕ) (z : ZMod (3^(k+1))) :
    1+3*z=2*y ↔
      y%3=2 ∧ taoZModThreeProjection (Nat.le_succ k) z = (inputAt y : ZMod (3^k)) := by
  have h := rye_mod k y z.val
  rw [← ZMod.natCast_eq_natCast_iff,← ZMod.natCast_eq_natCast_iff] at h
  have e : (z.val : ZMod (3^k)) = taoZModThreeProjection (Nat.le_succ k) z := by
    rw [← taoZModThreeProjection_natCast (Nat.le_succ k),ZMod.natCast_zmod_val]
  rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_mul,e] at h
  rw [add_comm 1]
  simpa only [Nat.cast_ofNat,Nat.cast_one] using h

end CollatzConjecture.Ceiling.IntegerCostVariation

namespace CollatzConjecture.Ceiling.IntegerCostVariation
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerTritTrace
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

lemma rye_gap (k y : ℕ) (u : b < l) (w : List ℕ+) :
    taoSection7OffsetPrefix (k+1) (k+1) (oatGap l b :: w) = (y : ZMod (3^(k+1))) ↔
      (1+3*taoSection7OffsetPrefix (k+1) k w) =
        (2:ZMod (3^(k+1)))^(l-b)*y := by
  rw [taoSection7OffsetPrefix_cons,oat_gap u]
  have e := taoZModThreePow_inv_two_pow_mul (k+1) (l-b)
  constructor
  · intro h
    rw [← h,← mul_assoc,mul_comm _ (((2:ZMod (3^(k+1)))^(l-b))⁻¹),e,one_mul]
  · intro h
    rw [h,← mul_assoc,e,one_mul]

lemma rye_high (k y : ℕ) (u : b < l) (w : List ℕ+) :
    taoSection7OffsetPrefix (k+1) (k+1) (oatGap (l+1) b :: w) =
      (y : ZMod (3^(k+1))) ↔
    taoSection7OffsetPrefix (k+1) (k+1) (oatGap l b :: w) =
      ((2*y:ℕ) : ZMod (3^(k+1))) := by
  rw [rye_gap k y (Nat.lt_succ_of_lt u),rye_gap k (2*y) u,show l+1-b=l-b+1 by omega,
    pow_succ (2:ZMod (3^(k+1))),Nat.cast_mul,Nat.cast_ofNat,mul_assoc]

lemma rye_low (k y l : ℕ) (w : List ℕ+) :
    taoSection7OffsetPrefix (k+1) (k+1) (oatGap (l+1) l :: w) =
      (y : ZMod (3^(k+1))) ↔
    y%3=2 ∧ taoSection7OffsetPrefix k k w = (inputAt y : ZMod (3^k)) := by
  rw [rye_gap k y (Nat.lt_succ_self _), show l.succ-l=1 by omega,pow_one,rye_residue,
    taoSection7OffsetPrefix_projection_eq_offsetZMod k 1 w,taoSection7OffsetZMod_eq_offsetPrefix]

end CollatzConjecture.Ceiling.IntegerCostVariation

namespace CollatzConjecture.Ceiling.IntegerCostVariation
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerTritTrace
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

noncomputable def ryeCount (k y l : ℕ) :=
  ∑ w ∈ oatWords k l, if taoSection7OffsetPrefix k k w = (y : ZMod (3^k))
    then (1:ℝ) else 0

lemma rye_count (k y l : ℕ) :
    ryeCount (k+1) y (l+1) = ryeCount (k+1) (2*y) l +
      if y%3=2 then ryeCount k (inputAt y) l else 0 := by
  rw [ryeCount,oat_prepend,sum_range_succ,ryeCount,oat_prepend]
  congr 1
  · refine sum_congr rfl fun b hb => sum_congr rfl fun w _ => ?_
    simp only [rye_high k y (mem_range.mp hb) w]
  · by_cases h : y%3=2 <;> simp only [rye_low,h, true_and, false_and,
      ite_true,ite_false,sum_const_zero,ryeCount]

lemma rye_probability (k y l : ℕ) :
    oatMass k y l = (3:ℝ)^k * (ryeCount k y l / 2^l) := by
  rw [oatMass,oat_mass]
  rfl

lemma rye_empty (k y : ℕ) : oatMass (k+1) y 0 = 0 := by
  simp only [oatMass,oat_last,oatNext,range_zero,sum_empty,mul_zero]

lemma rye_step (k y l : ℕ) :
    oatMass (k+1) y (l+1) = oatMass (k+1) (2*y) l/2 +
      if y%3=2 then 3/2*oatMass k (inputAt y) l else 0 := by
  simp only [rye_probability,rye_count,pow_succ]
  split <;> ring

end CollatzConjecture.Ceiling.IntegerCostVariation

namespace CollatzConjecture.Ceiling.IntegerCostVariation
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerTritTrace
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

lemma rye_next (k y l : ℕ) :
    oatNext (oatMass (k+1) y) (l+1) = oatNext (oatMass (k+1) (2*y)) l/2 +
      if y%3=2 then 3/2*oatNext (oatMass k (inputAt y)) l else 0 := by
  induction l with
  | zero => simp [oatNext,rye_empty]
  | succ l ih =>
    rw [oat_next _ (l+1),ih,rye_step k y l,oat_next _ l,oat_next _ l]
    split <;> ring

lemma rye_zero (k y : ℕ) : oatDelta k y 0 = 0 := by
  simp [oatDelta,rye_empty,oatNext]

theorem rye_recurrence (k y l : ℕ) :
    oatDelta (k+1) y (l+1) = oatDelta (k+1) (2*y) l/2 +
      if y%3=2 then 3/2*oatDelta k (inputAt y) l else 0 := by
  unfold oatDelta
  rw [rye_step (k+1) y l,rye_next]
  split <;> ring

end CollatzConjecture.Ceiling.IntegerCostVariation

namespace CollatzConjecture.Ceiling.IntegerCostVariation
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerTritTrace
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

noncomputable def ryeAbs (k t y : ℕ) :=
  ∑ l ∈ range t, |oatDelta k y l|

lemma rye_nn (k t y : ℕ) : 0 ≤ ryeAbs k t y :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma rye_period (k t y : ℕ) : ryeAbs k t (3^(k+1)+y) = ryeAbs k t y := by
  simp only [ryeAbs,oat_period]

lemma rye_shift (k t y : ℕ) :
    ryeAbs k t y ≤ ∑ l ∈ range t, |oatDelta k y (l+1)| := by
  let f := fun l => |oatDelta k y l|
  have e := (sum_range_succ f t).symm.trans (sum_range_succ' f t)
  have z : f 0 = 0 := by simp [f,rye_zero]
  rw [z,add_zero] at e
  exact le_add_of_nonneg_right (abs_nonneg _ : 0 ≤ f t) |>.trans_eq e

lemma rye_abs (k t y : ℕ) :
    ryeAbs (k+1) t y ≤ ryeAbs (k+1) t (2*y)/2 +
      if y%3=2 then 3/2*ryeAbs k t (inputAt y) else 0 := by
  refine (rye_shift _ _ _).trans ?_
  by_cases q : y%3=2
  · simp only [rye_recurrence,ite_eq_left q,ryeAbs,sum_div,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun l _ => ?_
    simpa only [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos (by norm_num : (0:ℝ) < 3)] using
      abs_add_le (oatDelta (k+1) (2*y) l/2) (3/2*oatDelta k (inputAt y) l)
  simp only [rye_recurrence,ite_eq_right q,add_zero,ryeAbs,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2),sum_div,le_refl]

end CollatzConjecture.Ceiling.IntegerCostVariation

namespace CollatzConjecture.Ceiling.IntegerCostVariation
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerTritTrace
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

noncomputable def ryeRow (k t y : ℕ) := ryeAbs k t y / y

noncomputable def ryeOdd (k t y : ℕ) := if Odd y then ryeRow k t y else 0

noncomputable def ryeNet (k t y : ℕ) := ryeRow k t y - ryeRow k t (2*y)

noncomputable def ryeFee (k t y : ℕ) := ryeOdd k t y / (3*y+1)

lemma rye_row_nn (k t y : ℕ) : 0 ≤ ryeRow k t y :=
  div_nonneg (rye_nn ..) (by positivity)

lemma rye_odd_nn (k t y : ℕ) : 0 ≤ ryeOdd k t y := by
  unfold ryeOdd
  split
  · exact rye_row_nn ..
  exact le_rfl

lemma rye_fee_nn (k t y : ℕ) : 0 ≤ ryeFee k t y :=
  div_nonneg (rye_odd_nn ..) (by positivity)

lemma rye_line (k t y : ℕ) : ryeNet (k+1) t y ≤
    if y%3=2 then factor (inputAt y)*ryeRow k t (inputAt y) else 0 := by
  rcases Nat.eq_zero_or_pos y with rfl|a
  · simp [ryeNet,ryeRow]
  have z : 0 < (y:ℝ) := by positivity
  rw [ryeNet,ryeRow,ryeRow,sub_le_iff_le_add]
  refine (div_le_div_of_nonneg_right (rye_abs k t y) z.le).trans_eq ?_
  by_cases q : y%3=2
  · have g : 0 < (inputAt y:ℝ) := by exact_mod_cast (input_relation q).2.pos
    rw [ite_eq_left q,ite_eq_left q,input_factor q,ryeRow]
    push_cast
    field_simp
    ring
  rw [ite_eq_right q,ite_eq_right q]
  push_cast
  ring

end CollatzConjecture.Ceiling.IntegerCostVariation

namespace CollatzConjecture.Ceiling.IntegerCostVariation
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerTritTrace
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

lemma rye_triple (k t j : ℕ) :
    ryeNet (k+1) t (3*j) + ryeNet (k+1) t (3*j+1) + ryeNet (k+1) t (3*j+2) ≤
      (ryeOdd k t (2*j)-ryeFee k t (2*j))+
        (ryeOdd k t (2*j+1)-ryeFee k t (2*j+1)) := by
  refine (add_le_add (add_le_add (rye_line k t (3*j)) (rye_line k t (3*j+1)))
    (rye_line k t (3*j+2))).trans_eq ?_
  have b : ¬Odd (2*j) := Nat.not_odd_iff_even.mpr ⟨j,by omega⟩
  have e : inputAt (3*j+2) = 2*j+1 := by unfold inputAt;omega
  rw [ite_eq_right (by omega : ¬3*j%3=2),ite_eq_right (by omega : ¬(3*j+1)%3=2),
    ite_eq_left (by omega : (3*j+2)%3=2),e]
  simp only [ryeFee,ryeOdd,factor,ite_eq_right b,ite_eq_left (odd_two_mul_add_one j)]
  field_simp
  ring

noncomputable def ryeMoment (k t M : ℕ) := ∑ y ∈ range M, ryeNet k t y

lemma rye_next_moment (k t M : ℕ) :
    ryeMoment (k+1) t (3*M) ≤
      (∑ y ∈ range (2*M), ryeOdd k t y) - ∑ y ∈ range (2*M), ryeFee k t y := by
  rw [ryeMoment,sum_three_mul,← sum_sub_distrib,sum_two_mul]
  exact sum_le_sum fun j _ => rye_triple k t j

lemma rye_strip (k t M : ℕ) :
    (∑ y ∈ range (2*M), ryeOdd k t y) - ryeMoment k t M =
      ∑ y ∈ Ico M (2*M), ryeRow k t y := by
  have e : (∑ y ∈ range (2*M), ryeOdd k t y) + ∑ y ∈ range M, ryeRow k t (2*y) =
      ∑ y ∈ range (2*M), ryeRow k t y := by
    rw [sum_two_mul,sum_two_mul,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have b : ¬Odd (2*j) := Nat.not_odd_iff_even.mpr ⟨j,by omega⟩
    rw [ryeOdd,ryeOdd,ite_eq_right b,ite_eq_left (odd_two_mul_add_one j),zero_add,add_comm]
  rw [ryeMoment,sum_Ico_eq_sub _ (by omega : M ≤ 2*M)]
  simp only [ryeNet,sum_sub_distrib]
  linarith only [e]

end CollatzConjecture.Ceiling.IntegerCostVariation

namespace CollatzConjecture.Ceiling.IntegerCostVariation
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerTritTrace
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

noncomputable def ryeEnergy (k t : ℕ) :=
  ∑ y ∈ range (2*3^(k+1)), ryeOdd k t y

noncomputable def ryeCost (k t : ℕ) :=
  ∑ y ∈ range (2*3^(k+1)), ryeFee k t y

lemma rye_energy_nn (k t : ℕ) : 0 ≤ ryeEnergy k t :=
  sum_nonneg fun _ _ => rye_odd_nn ..

lemma rye_cost_nn (k t : ℕ) : 0 ≤ ryeCost k t :=
  sum_nonneg fun _ _ => rye_fee_nn ..

lemma rye_edge (k t : ℕ) :
    ryeEnergy k t - ryeMoment k t (3^(k+1)) ≤ oatError k t := by
  rw [ryeEnergy,rye_strip,sum_Ico_eq_sum_range,show 2*3^(k+1)-3^(k+1)=3^(k+1) by omega,
    oatError,sum_div]
  refine sum_le_sum fun y _ => ?_
  rw [ryeRow,rye_period]
  push_cast
  exact div_le_div_of_nonneg_left (rye_nn ..) (by positivity)
    (le_add_of_nonneg_right (by positivity))

lemma rye_start (t : ℕ) : ryeEnergy 0 t ≤ 2*(3*oatError 0 t) := by
  refine (sum_le_sum (g:=fun y => ryeAbs 0 t y) (fun y _ => ?_)).trans ?_
  · rw [ryeOdd]
    split
    · rename_i h
      exact div_le_self (rye_nn ..) (by exact_mod_cast h.pos : (1:ℝ) ≤ y)
    exact rye_nn ..
  · rw [two_mul,sum_range_add]
    simp_rw [rye_period]
    rw [oatError,pow_one,pow_one]
    change _ + _ ≤ 2*(3*((∑ y ∈ range 3, ryeAbs 0 t y)/3))
    ring_nf
    exact le_rfl

theorem rye_budget (k t : ℕ) :
    ryeEnergy (k+1) t + ryeCost k t ≤ ryeEnergy k t + oatError (k+1) t := by
  have e := rye_edge (k+1) t
  rw [pow_succ' (3:ℕ) (k+1)] at e
  have h : ryeMoment (k+1) t (3*3^(k+1)) ≤ ryeEnergy k t - ryeCost k t :=
    rye_next_moment ..
  linarith only [e,h]

end CollatzConjecture.Ceiling.IntegerCostVariation

namespace CollatzConjecture.Ceiling.IntegerCostVariation
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerTritTrace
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

lemma rye_partial :
    ∃ C : ℝ, ∀ n t, (∑ k ∈ range n, ryeCost k t) ≤ C := by
  obtain ⟨F,g,h,a⟩ := oat_envelope
  have v := (summable_nat_add_iff 1).mpr g
  refine ⟨2*(3*F 0) + ∑' k, F (k+1),?_⟩
  intro n t
  have d : (∑ k ∈ range n, ryeCost k t) ≤
      ∑ k ∈ range n, ((ryeEnergy k t-ryeEnergy (k+1) t)+F (k+1)) := by
    refine sum_le_sum fun k _ => ?_
    linarith only [rye_budget k t,a (k+1) t]
  have s : ∑ k ∈ range n, F (k+1) ≤ ∑' k, F (k+1) :=
    v.sum_le_tsum _ (fun k _ => h _)
  rw [sum_add_distrib,sum_range_sub' (fun k => ryeEnergy k t)] at d
  linarith only [d,s,rye_energy_nn n t,rye_start t,a 0 t]

lemma rye_monotone (k : ℕ) : Monotone (fun t => ryeCost k t) := by
  intro t u e
  refine sum_le_sum fun y _ => div_le_div_of_nonneg_right ?_ (by positivity)
  unfold ryeOdd
  split
  · exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
      (range_mono e) (fun _ _ _ => abs_nonneg _)) (by positivity)
  exact le_rfl

noncomputable def ryeLimit (k : ℕ) := ⨆ t, ryeCost k t

lemma rye_bdd (k : ℕ) : BddAbove (Set.range (fun t => ryeCost k t)) := by
  obtain ⟨C,h⟩ := rye_partial
  refine ⟨C,?_⟩
  rintro _ ⟨t,rfl⟩
  exact (single_le_sum (f:=fun i => ryeCost i t) (fun _ _ => rye_cost_nn ..)
    (mem_range.mpr (Nat.lt_succ_self k))).trans (h (k+1) t)

lemma rye_limit (k : ℕ) :
    Tendsto (fun t => ryeCost k t) atTop (𝓝 (ryeLimit k)) :=
  tendsto_atTop_ciSup (rye_monotone k) (rye_bdd k)

lemma rye_upper (k t : ℕ) : ryeCost k t ≤ ryeLimit k :=
  le_ciSup (rye_bdd k) t

theorem rye_limit_series : Summable ryeLimit := by
  obtain ⟨C,h⟩ := rye_partial
  refine summable_of_sum_range_le (fun k => (rye_cost_nn k 0).trans (rye_upper k 0))
    (c:=C) (fun n => ?_)
  exact le_of_tendsto (tendsto_finsetSum (f:=fun k t => ryeCost k t) (range n) (fun k _ => rye_limit k))
    (Eventually.of_forall (h n))

end CollatzConjecture.Ceiling.IntegerCostVariation

namespace CollatzConjecture.Ceiling.IntegerCostVariation
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerTritTrace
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

lemma rye_any (k t y : ℕ) :
    ryeAbs k t y ≤ (3:ℝ)^(k+1) * oatError k t := by
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    by_cases v : y < 3^(k+1)
    · rw [oatError,mul_div_cancel₀ _ (by positivity)]
      exact single_le_sum (f:=ryeAbs k t) (fun _ _ => rye_nn ..) (mem_range.mpr v)
    have h : 0 < 3^(k+1) := by positivity
    have e : ryeAbs k t y = ryeAbs k t (y-3^(k+1)) :=
      (congrArg (ryeAbs k t) (by omega : y = 3^(k+1)+(y-3^(k+1)))).trans (rye_period ..)
    rw [e]
    exact ih _ (by omega)

lemma rye_limit_nn (k : ℕ) : 0 ≤ ryeLimit k :=
  (rye_cost_nn k 0).trans (rye_upper k 0)

lemma rye_inside (o : Odd y) (u : y < 2*3^(k+1)) (t : ℕ) :
    ryeAbs k t y ≤ (y:ℝ)^2 * (4*ryeLimit k) := by
  have p := o.pos
  have v : ryeFee k t y ≤ ryeCost k t :=
    single_le_sum (f:=ryeFee k t) (fun _ _ => rye_fee_nn ..) (mem_range.mpr u)
  have e := v.trans (rye_upper k t)
  rw [ryeFee,ryeOdd,ite_eq_left o,ryeRow,div_div,div_le_iff₀ (by positivity)] at e
  have a : (1:ℝ) ≤ y := by exact_mod_cast p
  have b : (y:ℝ)*(3*y+1) ≤ y*(4*(y:ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith only [a]) (by positivity)
  exact e.trans ((mul_le_mul_of_nonneg_left b (rye_limit_nn k)).trans_eq (by ring))

lemma rye_odd (o : Odd y) (k t : ℕ) :
    ryeAbs k t y ≤ (y:ℝ)^2*(4*ryeLimit k+oatError k t) := by
  rw [mul_add]
  by_cases h : y < 2*3^(k+1)
  · exact (rye_inside o h t).trans (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg _) (oat_error_nonneg ..)))
  have a : (3:ℝ)^(k+1) ≤ y := by exact_mod_cast (show 3^(k+1) ≤ y by omega)
  have b : (y:ℝ) ≤ y^2 := by
    have : (1:ℝ) ≤ y := by exact_mod_cast o.pos
    nlinarith
  exact (rye_any k t y).trans ((mul_le_mul_of_nonneg_right
    (a.trans b) (oat_error_nonneg ..)).trans (le_add_of_nonneg_left
    (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (rye_limit_nn k)))))

end CollatzConjecture.Ceiling.IntegerCostVariation

namespace CollatzConjecture.Ceiling.IntegerCostVariation
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerTritTrace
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

lemma rye_even_gap (k y l : ℕ) :
    |oatDelta (k+1) (2*y) l| ≤ 2*|oatDelta (k+1) y (l+1)| +
      if y%3=2 then 3*|oatDelta k (inputAt y) l| else 0 := by
  by_cases q : y%3=2
  · rw [ite_eq_left q]
    have e : oatDelta (k+1) (2*y) l =
        2*oatDelta (k+1) y (l+1) - 3*oatDelta k (inputAt y) l := by
      rw [rye_recurrence,ite_eq_left q]
      ring
    rw [e]
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_mul, abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos (by norm_num : (0:ℝ) < 3)]
  rw [rye_recurrence,ite_eq_right q,ite_eq_right q,add_zero,add_zero,
    abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact le_of_eq (by ring)

lemma rye_even (k t y : ℕ) : ryeAbs (k+1) t (2*y) ≤ 2*ryeAbs (k+1) (t+1) y +
    if y%3=2 then 3*ryeAbs k t (inputAt y) else 0 := by
  simp only [ryeAbs,sum_range_succ' _ t,rye_zero,abs_zero,add_zero]
  refine (sum_le_sum (fun l _ => rye_even_gap k y l)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum]
  by_cases q : y%3=2
  · simp only [ite_eq_left q,← mul_sum]
  simp only [ite_eq_right q,sum_const_zero]

end CollatzConjecture.Ceiling.IntegerCostVariation

namespace CollatzConjecture.Ceiling.IntegerCostVariation
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerTritTrace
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

lemma rye_bound (k : ℕ) (u : 0 ≤ C)
    (h : ∀ i t, i=k ∨ i=k+1 → 4*ryeLimit i+oatError i t ≤ C)
    (p : 0 < y) (t : ℕ) :
    ryeAbs (k+1) t y ≤ (y:ℝ)^2*C := by
  induction y using Nat.strong_induction_on generalizing t with
  | ind y ih =>
    rcases Nat.even_or_odd y with ⟨z,rfl⟩|o
    · rw [← two_mul]
      have g := ih z (by omega) (by omega) (t+1)
      refine (rye_even k t z).trans ?_
      push_cast
      have f : (if z%3=2 then 3*ryeAbs k t (inputAt z) else 0) ≤
          2*(z:ℝ)^2*C := by
        split
        · rename_i q
          have j := rye_odd (input_relation q).2 k t
          have m := j.trans (mul_le_mul_of_nonneg_left (h _ _ (Or.inl rfl)) (sq_nonneg _))
          have a : 3*(inputAt z:ℝ) ≤ 2*z := by
            exact_mod_cast (show 3*inputAt z ≤ 2*z by have := (input_relation q).1;omega)
          have b : 3*(inputAt z:ℝ)^2 ≤ 2*(z:ℝ)^2 := by
            nlinarith [pow_le_pow_left₀ (by positivity) a 2]
          linarith only [m,mul_le_mul_of_nonneg_right b u]
        exact mul_nonneg (by positivity) u
      linarith only [g,f]
    · exact (rye_odd o _ _).trans (mul_le_mul_of_nonneg_left (h _ _ (Or.inr rfl))
        (sq_nonneg _))

end CollatzConjecture.Ceiling.IntegerCostVariation

namespace CollatzConjecture.Ceiling.IntegerCostVariation
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerTritTrace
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

/-- A single summable sequence of bounds works at every positive integer.
The factor y^2 multiplies the bound on depth k, uniformly over cost cutoffs. -/
theorem rye_envelope :
    ∃ E : ℕ → ℝ, Summable E ∧ (∀ k, 0 ≤ E k) ∧
      ∀ k y t, 0 < y → ryeAbs k t y ≤ (y:ℝ)^2*E k := by
  obtain ⟨F,v,z,h⟩ := oat_envelope
  let G := fun k => 4*ryeLimit k + F k
  have g : Summable G := (rye_limit_series.mul_left 4).add v
  have u (k : ℕ) : 0 ≤ G k :=
    add_nonneg (mul_nonneg (by norm_num) (rye_limit_nn k)) (z k)
  let E : ℕ → ℝ := fun k => match k with
    | 0 => 3*F 0
    | j+1 => G j + G (j+1)
  have e : Summable E := (summable_nat_add_iff 1).mp (g.add ((summable_nat_add_iff 1).mpr g))
  refine ⟨E,e,?_,?_⟩
  · rintro (_|k)
    · exact mul_nonneg (by norm_num) (z 0)
    exact add_nonneg (u k) (u _)
  rintro (_|k) y t p
  · have j : (1:ℝ) ≤ y := by exact_mod_cast p
    have q : (1:ℝ) ≤ (y:ℝ)^2 := one_le_pow₀ j
    refine (rye_any 0 t y).trans ?_
    rw [zero_add,pow_one]
    exact (mul_le_mul_of_nonneg_left (h 0 t) (by norm_num)).trans
      (le_mul_of_one_le_left (mul_nonneg (by norm_num) (z 0)) q)
  · refine rye_bound k (C:=G k + G (k+1)) (add_nonneg (u k) (u _)) ?_ p t
    intro i l a
    have d : 4*ryeLimit i + oatError i l ≤ G i := add_le_add (le_refl _) (h _ _)
    rcases a with rfl|rfl
    · exact d.trans (le_add_of_nonneg_right (u _))
    exact d.trans (le_add_of_nonneg_left (u _))

/-- The sum over all depths of the total variation in the cost vector,
relative to appending an independent geometric gap, converges pointwise. -/
theorem rye_trace (p : 0 < y) :
    Summable (fun k : ℕ => ∑' l, |oatDelta k y l|) ∧
    ∀ k : ℕ, Summable (fun l : ℕ => |oatDelta k y l|) := by
  obtain ⟨E,v,_,h⟩ := rye_envelope
  exact ⟨(v.mul_left ((y:ℝ)^2)).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _)
      (fun k => Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) (fun t => h k y t p)),
    fun k => summable_of_sum_range_le (fun _ => abs_nonneg _) (fun t => h k y t p)⟩

end CollatzConjecture.Ceiling.IntegerCostVariation
