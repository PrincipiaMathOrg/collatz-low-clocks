import Collatz.Community.Ledger.TritWeightStability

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
# Summable variation for the joint table of cost and Syracuse output

Write P_k(y,l) for 3^k times the probability of output y modulo
3^k and total cost l from k independent positive geometric exponents.
Let B be the cost law of one exponent and use convolution in cost.
The discrepancy D_k = P_{k+1} - P_k * B lives at resolution k+1.

* oat_cost_bound. For every fixed total, uniformly in its value, the
  mean absolute discrepancy over the whole period decays faster than
  any given power of k.
* oat_envelope. Even after summing absolute values over all costs up
  to an arbitrary cutoff, one summable envelope in k works for the
  period average. This is an averaged statement, not pointwise.

On adjoining the final inverse digit at fixed cost l the new trit
is translated by 3^k / 2^l independently of the split of the cost.
Apply glaze_all from TritWeightStability to the other k inverse digits.
Use the exponential moment at 4/3 for the cost tail above 4(k+1).

This is a step towards Eric Hou's question on the distribution of
cost layers after conditioning on a single Syracuse output.
-/

namespace CollatzConjecture.Ceiling.JointCostOscillation
open Finset Filter Topology InvariantDensity TaoDensity TritWeightStability TritMixingLift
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

/-- Exactly n positive inverse exponents with binary cost l. -/
noncomputable def oatWords (n l : ℕ) := liftRow n l l

lemma oat_mem : w ∈ oatWords n l ↔ w.length = n ∧ taoTupleWeight w = l :=
  mem_liftRow le_rfl

def oatGap (l b : ℕ) : ℕ+ := ⟨l-b-1+1, Nat.succ_pos _⟩

lemma oat_gap (h : b < l) : (oatGap l b : ℕ) = l-b := by
  change l-b-1+1 = l-b
  omega

lemma oat_append (n l : ℕ) (g : List ℕ+ → ℝ) :
    ∑ w ∈ oatWords (n+1) l, g w =
      ∑ b ∈ range l, ∑ w ∈ oatWords n b, g (w ++ [oatGap l b]) := by
  symm
  rw [sum_sigma']
  refine sum_bij (fun z _ => z.2 ++ [oatGap l z.1]) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨b,w⟩ hz
    obtain ⟨hb,hw⟩ := mem_sigma.mp hz
    obtain ⟨hl,ht⟩ := oat_mem.mp hw
    have hu : b < l := mem_range.mp hb
    rw [oat_mem,List.length_append,hl,taoTupleWeight_append,ht]
    simp only [List.length_cons,List.length_nil,taoTupleWeight_cons,taoTupleWeight_nil,
      add_zero,oat_gap hu]
    exact ⟨trivial,by omega⟩
  · rintro ⟨b,w⟩ hw ⟨d,v⟩ hv he
    obtain ⟨wl,wt⟩ := oat_mem.mp (mem_sigma.mp hw).2
    obtain ⟨vl,vt⟩ := oat_mem.mp (mem_sigma.mp hv).2
    have e : w = v := List.append_inj_left he (wl.trans vl.symm)
    have h : b = d := wt.symm.trans ((congrArg taoTupleWeight e).trans vt)
    exact congrArg₂ Sigma.mk h e
  · intro w hw
    induction w using List.reverseRecOn with
    | nil => simp [oat_mem] at hw
    | append_singleton w a _ =>
      rw [oat_mem,List.length_append,taoTupleWeight_append] at hw
      simp only [List.length_cons,List.length_nil,Nat.add_right_cancel_iff,
        taoTupleWeight_cons,taoTupleWeight_nil,add_zero] at hw
      have u : taoTupleWeight w < l := by have := a.pos; omega
      refine ⟨⟨taoTupleWeight w,w⟩,mem_sigma.mpr
        ⟨mem_range.mpr u,oat_mem.mpr ⟨hw.1,rfl⟩⟩,?_⟩
      have e : oatGap l (taoTupleWeight w) = a := by
        apply Subtype.ext
        change (oatGap l (taoTupleWeight w) : ℕ) = (a:ℕ)
        rw [oat_gap u]
        omega
      exact congrArg (fun i => w ++ [i]) e

end CollatzConjecture.Ceiling.JointCostOscillation

namespace CollatzConjecture.Ceiling.JointCostOscillation
open Finset Filter Topology InvariantDensity TaoDensity TritWeightStability TritMixingLift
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

lemma oat_reverse (n l : ℕ) (g : List ℕ+ → ℝ) :
    ∑ w ∈ oatWords n l, g w.reverse = ∑ w ∈ oatWords n l, g w := by
  refine sum_bij' (fun w _ => w.reverse) (fun w _ => w.reverse)
    ?_ ?_ (fun w _ => List.reverse_reverse w) (fun w _ => List.reverse_reverse w)
    (fun _ _ => rfl)
  all_goals simp only [oat_mem,List.length_reverse,taoTupleWeight_reverse,imp_self,
    implies_true]

lemma oat_prepend (n l : ℕ) (g : List ℕ+ → ℝ) :
    ∑ w ∈ oatWords (n+1) l, g w =
      ∑ b ∈ range l, ∑ w ∈ oatWords n b, g (oatGap l b :: w) := by
  rw [← oat_reverse, oat_append]
  refine sum_congr rfl fun b _ => ?_
  simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append]
    using oat_reverse n b (fun w => g (oatGap l b :: w))

lemma oat_mass (n k l : ℕ) (x : ZMod (3^n)) :
    glazeMass n k l x =
      (∑ w ∈ oatWords k l, if taoSection7OffsetPrefix n k w = x then (1:ℝ) else 0) / 2^l := by
  simpa only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,oatWords]
    using glaze_words (j:=k) (le_refl l) (fun y : ZMod (3^n) => if y=x then (1:ℝ) else 0)

/-- Joint mass as a density relative to the uniform residue, before
    dividing by the marginal of the observed output. -/
noncomputable def oatMass (k y l : ℕ) :=
  (3:ℝ)^k * glazeMass k k l (y : ZMod (3^k))

/-- Add an independent positive geometric gap to the total cost. -/
noncomputable def oatNext (p : ℕ → ℝ) (l : ℕ) :=
  ∑ b ∈ range l, p b / 2^(l-b)

noncomputable def oatDelta (k y l : ℕ) :=
  oatMass (k+1) y l - oatNext (oatMass k y) l

end CollatzConjecture.Ceiling.JointCostOscillation

namespace CollatzConjecture.Ceiling.JointCostOscillation
open Finset Filter Topology InvariantDensity TaoDensity TritWeightStability TritMixingLift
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

lemma oat_halves (n b m : ℕ) :
    (((2:ZMod (3^n))^b)⁻¹)*((2:ZMod (3^n))^m)⁻¹ =
      ((2:ZMod (3^n))^(b+m))⁻¹ := by
  apply left_inv_eq_right_inv (a:=(2:ZMod (3^n))^(b+m))
  · rw [pow_add,mul_assoc,← mul_assoc (((2:ZMod (3^n))^m)⁻¹),mul_comm _ ((2:ZMod (3^n))^b),
      mul_assoc,taoZModThreePow_inv_two_pow_mul,mul_one,taoZModThreePow_inv_two_pow_mul]
  · rw [mul_comm,taoZModThreePow_inv_two_pow_mul]

lemma oat_prefix (hw : w ∈ oatWords k b) (hb : b < l) (n : ℕ) :
    taoSection7OffsetPrefix n (k+1) (w ++ [oatGap l b]) =
      taoSection7OffsetPrefix n k w + 3^k*((2:ZMod (3^n))^l)⁻¹ := by
  obtain ⟨hl,ht⟩ := oat_mem.mp hw
  have e : taoSection7OffsetPrefix n 0 [] = 0 := by simp [taoSection7OffsetPrefix]
  rw [taoSection7OffsetPrefix_append _ _ _ _ _ hl,
    taoSection7OffsetPrefix_cons n 0, e, mul_zero,add_zero,mul_one,ht,oat_gap hb,
    mul_assoc, oat_halves,Nat.add_sub_of_le hb.le]

lemma oat_last (n k l : ℕ) (x : ZMod (3^n)) :
    glazeMass n (k+1) l x = oatNext
      (fun b => glazeMass n k b (x-3^k*((2:ZMod (3^n))^l)⁻¹)) l := by
  rw [oat_mass,oat_append,oatNext,sum_div]
  refine sum_congr rfl fun b hb => ?_
  have hu := mem_range.mp hb
  rw [oat_mass,← div_mul_eq_div_div,← pow_add,Nat.add_sub_of_le hu.le]
  congr 1
  refine sum_congr rfl fun w hw => ?_
  simp only [oat_prefix hw hu,eq_sub_iff_add_eq]

end CollatzConjecture.Ceiling.JointCostOscillation

namespace CollatzConjecture.Ceiling.JointCostOscillation
open Finset Filter Topology InvariantDensity TaoDensity TritWeightStability TritMixingLift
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

lemma oat_fiber (k b : ℕ) (x : ZMod (3^(k+1))) :
    zmodPowFiberSum k (k+1) (glazeMass (k+1) k b) x =
      glazeMass k k b (taoZModThreeProjection (Nat.le_succ k) x) := by
  let p := taoZModThreeProjection (Nat.le_succ k)
  have e := glaze_words (j:=k) (le_refl b) (fun y : ZMod (3^(k+1)) =>
    if p y = p x then (1:ℝ) else 0)
  rw [oat_mass]
  refine Eq.trans ?_ (e.trans ?_)
  · unfold zmodPowFiberSum
    refine sum_congr rfl fun y _ => ?_
    simp only [zmodSameResidueModPow_iff_projection_eq (Nat.le_succ k),p,
      mul_ite,mul_one,mul_zero]
  · apply congrArg (fun z : ℝ => z/2^b)
    refine sum_congr rfl fun w _ => ?_
    have h : p (taoSection7OffsetPrefix (k+1) k w) = taoSection7OffsetPrefix k k w := by
      exact (taoSection7OffsetPrefix_projection_eq_offsetZMod k 1 w).trans
        (taoSection7OffsetZMod_eq_offsetPrefix _ _)
    simp only [h,p]

noncomputable def oatShift (k l : ℕ) (x : ZMod (3^(k+1))) :=
  x - 3^k*((2:ZMod (3^(k+1)))^l)⁻¹

lemma oat_project (k l : ℕ) (x : ZMod (3^(k+1))) :
    taoZModThreeProjection (Nat.le_succ k) (oatShift k l x) =
    taoZModThreeProjection (Nat.le_succ k) x := by
  rw [oatShift,sub_eq_add_neg,← mul_neg,glaze_project]

end CollatzConjecture.Ceiling.JointCostOscillation

namespace CollatzConjecture.Ceiling.JointCostOscillation
open Finset Filter Topology InvariantDensity TaoDensity TritWeightStability TritMixingLift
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

noncomputable def oatPrice (k b : ℕ) (x : ZMod (3^(k+1))) :=
  glazeMass (k+1) k b x - zmodPowFiberAverageScale k (k+1) *
    zmodPowFiberSum k (k+1) (glazeMass (k+1) k b) x

lemma oat_price (k y l b : ℕ) :
    (3:ℝ)^(k+1)*oatPrice k b (oatShift k l y) =
      (3:ℝ)^(k+1)*glazeMass (k+1) k b (oatShift k l y) - oatMass k y b := by
  rw [oatPrice,oat_fiber,oat_project,map_natCast,oatMass,zmodPowFiberAverageScale]
  push_cast
  field_simp

lemma oat_difference (k y l : ℕ) :
    oatDelta k y l =
      (3:ℝ)^(k+1) * oatNext (fun b => oatPrice k b (oatShift k l y)) l := by
  simp only [oatDelta,oatMass,oat_last,oatNext, mul_sum,← sum_sub_distrib,
    ← mul_div_assoc,← sub_div]
  refine sum_congr rfl fun b _ => ?_
  rw [oat_price]
  rfl

lemma oat_column (k l b : ℕ) :
    ∑ y ∈ range (3^(k+1)), |oatPrice k b (oatShift k l y)| =
    taoZModPowOscillation k (k+1) (glazeMass (k+1) k b) := by
  let g := fun x => |oatPrice k b x|
  exact (sum_range_zmod (k+1) (fun x => g (oatShift k l x))).trans
    (Equiv.sum_comp (Equiv.subRight (3^k*((2:ZMod (3^(k+1)))^l)⁻¹)) g)

end CollatzConjecture.Ceiling.JointCostOscillation

namespace CollatzConjecture.Ceiling.JointCostOscillation
open Finset Filter Topology InvariantDensity TaoDensity TritWeightStability TritMixingLift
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

lemma oat_next (p : ℕ → ℝ) (l : ℕ) :
    oatNext p (l+1) = (oatNext p l + p l)/2 := by
  rw [oatNext,oatNext,sum_range_succ,add_div,sum_div,Nat.add_sub_cancel_left,pow_one]
  congr 1
  refine sum_congr rfl fun b hb => ?_
  have h := mem_range.mp hb
  rw [show l+1-b=l-b+1 by omega,pow_succ,div_mul_eq_div_div]

lemma oat_bound (p : ℕ → ℝ) (h : ∀ l, p l ≤ C) (hc : 0 ≤ C) (l : ℕ) :
    oatNext p l ≤ C := by
  induction l with
  | zero => simpa [oatNext] using hc
  | succ l ih =>
    rw [oat_next]
    linarith only [ih,h l]

lemma oat_average (k l : ℕ) :
    ∑ y ∈ range (3^(k+1)), |oatDelta k y l| ≤
      (3:ℝ)^(k+1) * oatNext
        (fun b => taoZModPowOscillation k (k+1) (glazeMass (k+1) k b)) l := by
  simp_rw [oat_difference,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (3:ℝ)^(k+1))]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold oatNext
  refine le_trans (sum_le_sum (fun y _ => abs_sum_le_sum_abs _ _)) ?_
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  simp_rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^(l-b))]
  rw [← sum_div,oat_column]

theorem oat_cost_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ l : ℕ,
      ∑ y ∈ range (3^(k+1)), |oatDelta k y l| ≤ (3:ℝ)^(k+1) * (C/(k+1:ℝ)^m) := by
  obtain ⟨B,C,_,p,h⟩ := glaze_all m
  refine ⟨C,p,?_⟩
  filter_upwards [eventually_ge_atTop B] with k u
  intro l
  refine (oat_average k l).trans (mul_le_mul_of_nonneg_left
    (oat_bound _ ?_ (by positivity) _) (by positivity))
  intro b
  simpa only [Nat.cast_add,Nat.cast_one] using h (k+1) k b (by omega) (by omega)
    (by rw [Nat.add_sub_cancel_left,mul_one];omega)

end CollatzConjecture.Ceiling.JointCostOscillation

namespace CollatzConjecture.Ceiling.JointCostOscillation
open Finset Filter Topology InvariantDensity TaoDensity TritWeightStability TritMixingLift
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

/-- Unconditioned law of the sum of n independent positive geometric gaps. -/
noncomputable def oatLaw (n l : ℕ) :=
  ∑ x, glazeMass n n l x

lemma oat_law (n k l : ℕ) : ∑ x, glazeMass n k l x = oatLaw k l := by
  have g (a : ℕ) := glaze_words (j:=k) (le_refl l) (fun _ : ZMod (3^a) => (1:ℝ))
  simp only [mul_one] at g
  exact (g n).trans (g k).symm

lemma oat_next_sum {ι : Type*} (p : ι → ℕ → ℝ) (s : Finset ι) (l : ℕ) :
    ∑ i ∈ s, oatNext (p i) l = oatNext (fun b => ∑ i ∈ s, p i b) l := by
  simp only [oatNext,sum_div]
  rw [sum_comm]

lemma oat_law_next (k : ℕ) : oatLaw (k+1) = oatNext (oatLaw k) := by
  funext l
  let p := fun x b => glazeMass (k+1) k b (oatShift k l x)
  have e (b : ℕ) : ∑ x, p x b = oatLaw k b :=
    (Equiv.sum_comp (Equiv.subRight (3^k*((2:ZMod (3^(k+1)))^l)⁻¹))
      (glazeMass (k+1) k b)).trans (oat_law _ _ _)
  rw [← funext e, ← oat_next_sum p univ]
  exact sum_congr rfl fun x _ => oat_last _ _ _ _

lemma oat_sum (k l : ℕ) :
    ∑ y ∈ range (3^k), oatMass k y l = (3:ℝ)^k * oatLaw k l := by
  rw [oatLaw,← sum_range_zmod k,mul_sum]
  rfl

lemma oat_nonneg (k y l : ℕ) : 0 ≤ oatMass k y l :=
  mul_nonneg (by positivity) (taoGatedSubmass_nonneg ..)

lemma oat_law_nonneg (k l : ℕ) : 0 ≤ oatLaw k l :=
  sum_nonneg fun _ _ => taoGatedSubmass_nonneg ..

lemma oat_next_nonneg (g : ℕ → ℝ) (h : ∀ l, 0 ≤ g l) (l : ℕ) :
    0 ≤ oatNext g l :=
  sum_nonneg fun _ _ => div_nonneg (h _) (by positivity)

end CollatzConjecture.Ceiling.JointCostOscillation

namespace CollatzConjecture.Ceiling.JointCostOscillation
open Finset Filter Topology InvariantDensity TaoDensity TritWeightStability TritMixingLift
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

lemma oat_plus (k y l : ℕ) : oatMass k (3^k+y) l = oatMass k y l := by
  rw [oatMass,Nat.cast_add,ZMod.natCast_self,zero_add]
  rfl

lemma oat_repeat (k y l : ℕ) :
    oatMass k (3^(k+1)+y) l = oatMass k y l := by
  rw [pow_succ,show 3^k*3+y=3^k+(3^k+(3^k+y)) by ring,oat_plus,oat_plus,oat_plus]

lemma oat_period (k y l : ℕ) :
    oatDelta k (3^(k+1)+y) l = oatDelta k y l := by
  simp only [oatDelta,oat_plus,oatNext,oat_repeat]

lemma oat_old (k l : ℕ) :
    ∑ y ∈ range (3^(k+1)), oatMass k y l = (3:ℝ)^(k+1)*oatLaw k l := by
  rw [pow_succ,pow_succ,show 3^k*3=3^k+(3^k+3^k) by ring,sum_range_add]
  simp_rw [oat_plus]
  rw [sum_range_add]
  simp_rw [oat_plus,oat_sum]
  ring

lemma oat_next_scale (p : ℕ → ℝ) (C : ℝ) (l : ℕ) :
    oatNext (fun b => C*p b) l = C*oatNext p l := by
  simp only [oatNext,mul_sum,← mul_div_assoc]

lemma oat_tail_slice (k l : ℕ) :
    ∑ y ∈ range (3^(k+1)), |oatDelta k y l| ≤
      (3:ℝ)^(k+1)*(2*oatLaw (k+1) l) := by
  unfold oatDelta
  refine le_trans (sum_le_sum (fun y _ => abs_sub _ _)) ?_
  simp_rw [abs_of_nonneg (oat_nonneg ..),abs_of_nonneg (oat_next_nonneg _ (oat_nonneg k _) l)]
  rw [sum_add_distrib, oat_sum, oat_next_sum]
  simp_rw [oat_old]
  rw [oat_next_scale,← oat_law_next]
  exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.JointCostOscillation

namespace CollatzConjecture.Ceiling.JointCostOscillation
open Finset Filter Topology InvariantDensity TaoDensity TritWeightStability TritMixingLift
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

lemma oat_word_zero (l : ℕ) :
    oatWords 0 l = if l = 0 then {[]} else ∅ := by
  ext w
  rw [oat_mem,List.length_eq_zero_iff]
  split <;> simp_all
  grind

lemma oat_law_zero (l : ℕ) : oatLaw 0 l = if l=0 then 1 else 0 := by
  have e := glaze_words (j:=0) (le_refl l) (fun _ : ZMod (3^0) => (1:ℝ))
  simp only [mul_one] at e
  change _ = (∑ _w ∈ oatWords 0 l, (1:ℝ)) / 2^l at e
  rw [oatLaw,e,oat_word_zero]
  split <;> simp_all

lemma oat_moment_next (p : ℕ → ℝ) (h : ∀ l, 0 ≤ p l) (n : ℕ) :
    (∑ l ∈ range n, (4/3:ℝ)^l * oatNext p l) ≤
      2 * ∑ l ∈ range n, (4/3:ℝ)^l * p l := by
  let f := fun l => (4/3:ℝ)^l * oatNext p l
  have e : (∑ l ∈ range n, (4/3:ℝ)^l * (p l * 2 - oatNext p l)) =
      3 * (f n - f 0) := by
    rw [← sum_range_sub f,mul_sum]
    refine sum_congr rfl fun l _ => ?_
    dsimp only [f]
    rw [oat_next,pow_succ]
    ring
  have u : f 0 = 0 := by simp [f,oatNext]
  have z : 0 ≤ f n := mul_nonneg (by positivity) (oat_next_nonneg _ h n)
  simp_rw [mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul] at e
  linarith only [e,u,z]

lemma oat_moment (k n : ℕ) :
    ∑ l ∈ range n, (4/3:ℝ)^l * oatLaw k l ≤ 2^k := by
  induction k with
  | zero =>
    simp only [oat_law_zero,mul_ite,mul_one,mul_zero,sum_ite_eq',pow_zero]
    split <;> norm_num
  | succ k ih =>
    rw [oat_law_next,pow_succ']
    exact (oat_moment_next _ (oat_law_nonneg k) n).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

end CollatzConjecture.Ceiling.JointCostOscillation

namespace CollatzConjecture.Ceiling.JointCostOscillation
open Finset Filter Topology InvariantDensity TaoDensity TritWeightStability TritMixingLift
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

lemma oat_cost_tail (k t : ℕ) :
    ∑ l ∈ Ico (4*k) t, oatLaw k l ≤ (81/128:ℝ)^k := by
  have p : 0 < (4/3:ℝ)^(4*k) := by positivity
  apply le_of_mul_le_mul_left _ p
  rw [mul_sum,pow_mul,← mul_pow,show (4/3:ℝ)^4*(81/128)=2 by norm_num]
  refine le_trans (sum_le_sum (g:=fun l => (4/3:ℝ)^l * oatLaw k l) ?_) ?_
  · intro l hl
    rw [← pow_mul]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4/3) (mem_Ico.mp hl).1) (oat_law_nonneg _ _)
  · refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (oat_moment k t)
    · exact fun l u => mem_range.mpr (mem_Ico.mp u).2
    · exact fun l _ _ => mul_nonneg (by positivity) (oat_law_nonneg ..)

/-- Total discrepancy in a residue period through a finite cost cutoff. -/
noncomputable def oatError (k t : ℕ) :=
  (∑ y ∈ range (3^(k+1)), ∑ l ∈ range t, |oatDelta k y l|) / (3:ℝ)^(k+1)

lemma oat_error_nonneg (k t : ℕ) : 0 ≤ oatError k t := by
  unfold oatError
  positivity

lemma oat_far (k t : ℕ) :
    (∑ l ∈ Ico (4*(k+1)) t, ∑ y ∈ range (3^(k+1)), |oatDelta k y l|) ≤
      (3:ℝ)^(k+1)*(2*(81/128:ℝ)^(k+1)) := by
  refine (sum_le_sum (fun l _ => oat_tail_slice k l)).trans ?_
  rw [← mul_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (oat_cost_tail (k+1) t) (by norm_num)) (by positivity)

end CollatzConjecture.Ceiling.JointCostOscillation

namespace CollatzConjecture.Ceiling.JointCostOscillation
open Finset Filter Topology InvariantDensity TaoDensity TritWeightStability TritMixingLift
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

lemma oat_one (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k l : ℕ,
      ∑ y ∈ range (3^(k+1)), |oatDelta k y l| ≤ (3:ℝ)^(k+1) * (C/(k+1:ℝ)^m) := by
  obtain ⟨C,p,h⟩ := oat_cost_bound m
  obtain ⟨N,g⟩ := eventually_atTop.mp h
  refine ⟨max C (2*(N+1:ℝ)^m),by positivity,?_⟩
  intro k l
  rcases le_total N k with a|a
  · exact (g k a l).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_max_left ..) (by positivity)) (by positivity))
  refine (oat_average k l).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (oat_bound _ (fun b => glaze_mass_small (Nat.le_succ k) b) (by norm_num) _).trans ?_
  rw [le_div_iff₀ (by positivity)]
  have e : (k:ℝ) ≤ N := by exact_mod_cast a
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ (k+1:ℝ)) (add_le_add_left e 1) m)
    (by norm_num)).trans (le_max_right ..)

lemma oat_near (k t : ℕ) (u : t ≤ 4*(k+1))
    (p : 0 < C) (h : ∀ l : ℕ,
      ∑ y ∈ range (3^(k+1)), |oatDelta k y l| ≤ (3:ℝ)^(k+1) * (C/(k+1:ℝ)^3)) :
    (∑ l ∈ range t, ∑ y ∈ range (3^(k+1)), |oatDelta k y l|) ≤
      (3:ℝ)^(k+1)*(4*C*(1/(k+1:ℝ)^2)) := by
  refine (sum_le_sum (fun l _ => h l)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  have e : (t:ℝ) ≤ 4*(k+1:ℝ) := by exact_mod_cast u
  refine (mul_le_mul_of_nonneg_right e (by positivity)).trans_eq ?_
  field_simp

end CollatzConjecture.Ceiling.JointCostOscillation

namespace CollatzConjecture.Ceiling.JointCostOscillation
open Finset Filter Topology InvariantDensity TaoDensity TritWeightStability TritMixingLift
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

/-- The discrepancy between the next joint table and one independent
extra cost has a summable envelope in depth, uniform in the cost cutoff. -/
theorem oat_envelope :
    ∃ F : ℕ → ℝ, Summable F ∧ (∀ k, 0 ≤ F k) ∧ ∀ k t, oatError k t ≤ F k := by
  obtain ⟨C,p,h⟩ := oat_one 3
  let f := fun k : ℕ => 4*C*(1/(k:ℝ)^2) + 2*(81/128:ℝ)^k
  have v : Summable f :=
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (4*C)).add
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num :
        (81/128:ℝ) < 1)).mul_left 2)
  refine ⟨fun k => f (k+1), (summable_nat_add_iff 1).mpr v,
    fun k => by dsimp [f]; positivity,?_⟩
  intro k t
  dsimp only [f]
  rw [oatError,div_le_iff₀ (by positivity),mul_comm _ ((3:ℝ)^(k+1)),mul_add,sum_comm]
  push_cast
  let s := min t (4*(k+1))
  rw [← sum_range_add_sum_Ico _ (show s ≤ t from min_le_left ..)]
  refine add_le_add (oat_near k s (min_le_right ..) p (h k)) ?_
  have e : Ico s t = Ico (4*(k+1)) t := by
    ext l
    simp only [mem_Ico,s]
    omega
  rw [e]
  exact oat_far k t

end CollatzConjecture.Ceiling.JointCostOscillation
