import Collatz.Community.Ledger.IntegerCostVariation
import Collatz.Community.Ledger.HarmonicClockLaw
import Collatz.Community.Ledger.UniformTraceFloor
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
# Cost given the exact Syracuse output at every fixed integer

At depth n condition the project's geometric comparison on output
y mod 3^n. The comparison before conditioning is the sum of n
independent positive geometric gaps of parameter one half.

* dill_fixed. For every fixed positive integer y coprime to 3, the
  conditional cost law approaches the unconditioned negative binomial
  law in total variation. All tests may change with n.
* dill_uniform. Before division by the mass h_n(y), one error o(y^2)
  works for every positive integer simultaneously as n tends to infinity.
* dill_early. Explicit estimate on the effect of replacing an early
  prefix by an arbitrary cost law from one of the tables.

Use IntegerCostVariation and the duality of adding a geometric
variable with the fair clock from HarmonicClockLaw. Each step costs
at most the total variation of the corresponding cost defect.
The early steps are smoothed out by the remaining independent gaps.
For any fixed output, use the integer trace and the community floor
on its limiting density. No regularity is assumed of a test in cost.

For Eric Hou's question. Fixed output is important. This statement
does not allow arbitrary conditioning at a moving output.
-/

namespace CollatzConjecture.Ceiling.ConditionalCostLaw
open Finset Filter Topology InvariantDensity TaoDensity TritWeightStability JointCostOscillation IntegerCostVariation IntegerTritTrace HarmonicClockLaw UniformTraceFloor TritBandScreen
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

lemma dill_partition {ι κ : Type*} (p : PMF ι) (G : ι → ℕ) (g : ι → κ) (y : κ) :
    HasSum (fun l => taoGatedSubmass p (fun w => G w=l) g y)
      ((p.map g) y).toReal := by
  let q := fun l => taoGatedOptionPMF p (fun w => G w=l) g (some y)
  have e : ∑' l, q l = (p.map g) y := by
    unfold q taoGatedOptionPMF
    simp only [PMF.map_apply]
    rw [tsum_comm]
    refine tsum_congr fun w => ?_
    rw [tsum_eq_single (G w)]
    · simp [taoGatedOptionKey]
    · intro l hl
      simp [taoGatedOptionKey,Ne.symm hl]
  rw [← e,ENNReal.tsum_toReal_eq (fun _ => PMF.apply_ne_top _ _)]
  exact ENNReal.hasSum_toReal (e ▸ PMF.apply_ne_top _ _)

theorem dill_mass (k y : ℕ) : HasSum (oatMass k y) (h k y) := by
  let g := taoSection7OffsetPrefix k k
  have e : syracPMF k = (geom2PNatListPMF k).map g := by
    rw [syracPMF_eq_geom2PNatListPMF_map_taoSection7OffsetZMod]
    exact congrArg (fun G => (geom2PNatListPMF k).map G)
      (funext fun w => taoSection7OffsetZMod_eq_offsetPrefix _ w)
  rw [show h k y = (3:ℝ)^k * syracPMFMassVector k (y:ZMod (3^k)) from rfl,
    syracPMFMassVector,e]
  exact (dill_partition _ taoTupleWeight g (y : ZMod (3^k))).mul_left _

end CollatzConjecture.Ceiling.ConditionalCostLaw

namespace CollatzConjecture.Ceiling.ConditionalCostLaw
open Finset Filter Topology InvariantDensity TaoDensity TritWeightStability JointCostOscillation IntegerCostVariation IntegerTritTrace HarmonicClockLaw UniformTraceFloor TritBandScreen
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

noncomputable def dillRead (k y : ℕ) (f : ℕ → ℝ) :=
  ∑' l, oatMass k y l * f l

lemma dill_paid {G : ℕ → ℝ} (p : Summable G) (v : PineTest f) :
    Summable fun l => G l * f l :=
  p.norm.of_norm_bounded fun l => by
    rw [norm_mul,Real.norm_eq_abs (f l)]
    exact mul_le_of_le_one_right (norm_nonneg _) (pine_test v l)

lemma dill_read (k y : ℕ) (v : PineTest f) :
    HasSum (fun l => oatMass k y l * f l) (dillRead k y f) :=
  (dill_paid (dill_mass k y).summable v).hasSum

lemma dill_range (k y : ℕ) (v : PineTest f) :
    dillRead k y f ∈ Set.Icc (0:ℝ) (h k y) := by
  refine ⟨tsum_nonneg fun l => mul_nonneg (oat_nonneg ..) (v l).1,?_⟩
  rw [← (dill_mass k y).tsum_eq]
  exact ((dill_read k y v).summable.tsum_le_tsum
    (fun l => mul_le_of_le_one_right (oat_nonneg ..) (v l).2) (dill_mass k y).summable)

lemma dill_one (k y : ℕ) : dillRead k y (fun _ => 1) = h k y := by
  simpa only [dillRead,mul_one] using (dill_mass k y).tsum_eq

lemma dill_next (k : ℕ) (p : 0 < y) : Summable (oatNext (oatMass k y)) := by
  have v := ((rye_trace p).2 k).of_abs
  refine ((dill_mass (k+1) y).summable.sub v).congr fun l => ?_
  simp only [oatDelta,sub_sub_cancel]

end CollatzConjecture.Ceiling.ConditionalCostLaw

namespace CollatzConjecture.Ceiling.ConditionalCostLaw
open Finset Filter Topology InvariantDensity TaoDensity TritWeightStability JointCostOscillation IntegerCostVariation IntegerTritTrace HarmonicClockLaw UniformTraceFloor TritBandScreen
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

lemma dill_dual {G : ℕ → ℝ} (p : Summable G) (q : Summable (oatNext G))
    (v : PineTest f) (j : ℕ) :
    (∑' l, oatNext G l * pineClock j f l) =
      ∑' l, G l * pineClock (j+1) f l := by
  let c := pineClock j f
  let b := pineClock (j+1) f
  let a := oatNext G
  have z : a 0 = 0 := by simp [a,oatNext]
  have u : Summable (fun l => a l*c l) := dill_paid q (pine_clock_test _ v)
  have w : Summable (fun l => a l*b l) := dill_paid q (pine_clock_test _ v)
  have d : Summable (fun l => G l*b l) := dill_paid p (pine_clock_test _ v)
  change (∑' l, a l*c l) = ∑' l, G l*b l
  apply add_right_cancel (b:= ∑' l, a l*b l)
  rw [← u.tsum_add w,← d.tsum_add w,(u.add w).tsum_eq_zero_add,z,zero_mul,zero_mul,
    zero_add,zero_add]
  refine tsum_congr fun l => ?_
  have e : 2*a (l+1) = a l + G l := by dsimp [a];rw [oat_next];ring
  have g : 2*b l = c (l+1) + b (l+1) := pine_clock_step _ v _
  linear_combination b l*e - a (l+1)*g

end CollatzConjecture.Ceiling.ConditionalCostLaw

namespace CollatzConjecture.Ceiling.ConditionalCostLaw
open Finset Filter Topology InvariantDensity TaoDensity TritWeightStability JointCostOscillation IntegerCostVariation IntegerTritTrace HarmonicClockLaw UniformTraceFloor TritBandScreen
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

noncomputable def dillLoss (y k : ℕ) := ∑' l, |oatDelta k y l|

lemma dill_loss_nn (y k : ℕ) : 0 ≤ dillLoss y k :=
  tsum_nonneg fun _ => abs_nonneg _

lemma dill_compare {P Q : ℕ → ℝ} {a b : ℝ} (v : PineTest f)
    (p : HasSum (fun l => P l*f l) a) (q : HasSum (fun l => Q l*f l) b)
    (g : Summable (fun l => |P l - Q l|)) :
    |a-b| ≤ ∑' l, |P l - Q l| := by
  refine le_of_tendsto_of_tendsto (p.sub q).tendsto_sum_nat.abs g.hasSum.tendsto_sum_nat ?_
  refine Eventually.of_forall fun t => ?_
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun l _ => ?_)
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (pine_test v l)

lemma dill_shifted (p : 0 < y) (k j : ℕ) (v : PineTest f) :
    HasSum (fun l => oatNext (oatMass k y) l * pineClock j f l)
      (dillRead k y (pineClock (j+1) f)) := by
  have g := dill_next k p
  have a := (dill_paid g (pine_clock_test j v)).hasSum
  rw [dill_dual (dill_mass k y).summable g v j] at a
  exact a

lemma dill_step (p : 0 < y) (k j : ℕ) (v : PineTest f) :
    |dillRead (k+1) y (pineClock j f) - dillRead k y (pineClock (j+1) f)| ≤
      dillLoss y k :=
  dill_compare (P:=oatMass (k+1) y) (Q:=oatNext (oatMass k y)) (pine_clock_test j v)
    (dill_read (k+1) y (pine_clock_test j v)) (dill_shifted p k j v) ((rye_trace p).2 k)

set_option maxHeartbeats 85000 in
lemma dill_span (p : 0 < y) (u : k ≤ n) (v : PineTest f) :
    |dillRead n y f - dillRead k y (pineClock (n-k) f)| ≤
      ∑ i ∈ Ico k n, dillLoss y i := by
  let g := fun i => dillRead i y (pineClock (n-i) f)
  have e : g n = dillRead n y f := by simp [g,pine_clock_zero]
  have z : g k = dillRead k y (pineClock (n-k) f) := rfl
  rw [← e,← z, ← sum_Ico_sub g u]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  have a := (mem_Ico.mp hi).2
  dsimp only [g]
  rw [show n-i=n-(i+1)+1 by omega]
  exact dill_step p i _ v

end CollatzConjecture.Ceiling.ConditionalCostLaw

namespace CollatzConjecture.Ceiling.ConditionalCostLaw
open Finset Filter Topology InvariantDensity TaoDensity TritWeightStability JointCostOscillation IntegerCostVariation IntegerTritTrace HarmonicClockLaw UniformTraceFloor TritBandScreen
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

lemma dill_pointwise (k y l : ℕ) :
    oatMass k y l ≤ (3:ℝ)^k * oatLaw k l := by
  unfold oatMass oatLaw
  exact mul_le_mul_of_nonneg_left (single_le_sum
    (f:=glazeMass k k l) (fun _ _ => taoGatedSubmass_nonneg ..)
    (mem_univ _)) (by positivity)

lemma dill_price (k y t : ℕ) :
    (∑ l ∈ range t, oatMass k y l * ((l:ℝ)+2*k)) ≤ (3+2*(k:ℝ))*6^k := by
  have v (l : ℕ) : (l:ℝ)+2*k ≤ (3+2*(k:ℝ))*(4/3:ℝ)^l := by
    have a := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/3 by norm_num) l
    rw [show (1:ℝ)+1/3=4/3 by norm_num] at a
    have b : 1 ≤ (4/3:ℝ)^l := one_le_pow₀ (by norm_num)
    nlinarith
  calc
    _ ≤ (3+2*(k:ℝ))*3^k * ∑ l ∈ range t, (4/3:ℝ)^l * oatLaw k l := by
      rw [mul_sum]
      refine sum_le_sum fun l _ =>
        (mul_le_mul (dill_pointwise k y l) (v l) (by positivity)
          (mul_nonneg (by positivity) (oat_law_nonneg ..))).trans_eq (by ring)
    _ ≤ (3+2*(k:ℝ))*3^k * 2^k :=
      mul_le_mul_of_nonneg_left (oat_moment k t) (by positivity)
    _ = _ := by rw [mul_assoc,← mul_pow];norm_num

end CollatzConjecture.Ceiling.ConditionalCostLaw

namespace CollatzConjecture.Ceiling.ConditionalCostLaw
open Finset Filter Topology InvariantDensity TaoDensity TritWeightStability JointCostOscillation IntegerCostVariation IntegerTritTrace HarmonicClockLaw UniformTraceFloor TritBandScreen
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

lemma dill_smooth (u : k+r^2+2 ≤ n) (v : PineTest f) (l : ℕ) :
    (r:ℝ) * |pineClock (n-k) f l - pineClock n f 0| ≤ (l:ℝ) + 2*k := by
  have a := pine_shift (by omega : r^2+2 ≤ n-k) v l
  have b := pine_stitch (by omega : r^2+2 ≤ n-k) v k
  rw [Nat.add_sub_of_le (by omega : k ≤ n),abs_sub_comm] at b
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (pineClock (n-k) f 0) _)
    (Nat.cast_nonneg r)).trans ?_
  rw [mul_add]
  exact add_le_add a b

theorem dill_early (u : k+r^2+2 ≤ n) (v : PineTest f) (y : ℕ) :
    (r:ℝ)*|dillRead k y (pineClock (n-k) f) - h k y * pineClock n f 0| ≤
      (3+2*(k:ℝ))*6^k := by
  have a := (dill_read k y (pine_clock_test (n-k) v)).sub
    ((dill_mass k y).mul_right (pineClock n f 0))
  refine le_of_tendsto (a.tendsto_sum_nat.abs.const_mul (r:ℝ))
    (Eventually.of_forall fun t => ?_)
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (Nat.cast_nonneg r)).trans ?_
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (dill_price k y t)
  intro l _
  rw [← mul_sub,abs_mul,abs_of_nonneg (oat_nonneg ..),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (dill_smooth u v l) (oat_nonneg ..)

end CollatzConjecture.Ceiling.ConditionalCostLaw

namespace CollatzConjecture.Ceiling.ConditionalCostLaw
open Finset Filter Topology InvariantDensity TaoDensity TritWeightStability JointCostOscillation IntegerCostVariation IntegerTritTrace HarmonicClockLaw UniformTraceFloor TritBandScreen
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

lemma dill_flat (n x : ℕ) : pineClock n (fun _ => 1) x = 1 := by
  exact (pine_clock_sum n x pine_one).unique
    ((pine_law n).congr_fun (fun i => mul_one (pineLaw n i)))

lemma dill_stable (p : 0 < y) (u : k ≤ n) :
    |h n y - h k y| ≤ ∑ i ∈ Ico k n, dillLoss y i := by
  have g : pineClock (n-k) (fun _ => 1) = fun _ => 1 := funext (dill_flat _)
  have f := dill_span p u pine_one
  rw [g,dill_one,dill_one] at f
  exact f

lemma dill_tail (u : k ≤ n) (p : 0 < y) (v : PineTest f) :
    |dillRead n y f - h n y * pineClock n f 0| ≤
      2*(∑ i ∈ Ico k n, dillLoss y i) +
      |dillRead k y (pineClock (n-k) f) - h k y * pineClock n f 0| := by
  have a := dill_span p u v
  have b : |h n y * pineClock n f 0 - h k y * pineClock n f 0| ≤
      ∑ i ∈ Ico k n, dillLoss y i := by
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (pine_test (pine_clock_test _ v) _)).trans (dill_stable p u)
  have e := abs_sub_le (dillRead n y f) (dillRead k y (pineClock (n-k) f))
    (h n y * pineClock n f 0)
  have d := abs_sub_le (dillRead k y (pineClock (n-k) f)) (h k y * pineClock n f 0)
    (h n y * pineClock n f 0)
  rw [abs_sub_comm (h k y * pineClock n f 0)] at d
  linarith only [e,d,a,b]

end CollatzConjecture.Ceiling.ConditionalCostLaw

namespace CollatzConjecture.Ceiling.ConditionalCostLaw
open Finset Filter Topology InvariantDensity TaoDensity TritWeightStability JointCostOscillation IntegerCostVariation IntegerTritTrace HarmonicClockLaw UniformTraceFloor TritBandScreen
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

lemma dill_reserve (e : 0 < ε) :
    ∃ k : ℕ, ∀ n y : ℕ, 0 < y →
      ∑ i ∈ Ico k n, dillLoss y i ≤ (y:ℝ)^2*ε := by
  obtain ⟨E,v,z,h⟩ := rye_envelope
  obtain ⟨k,g⟩ := ((tendsto_sum_nat_add E).eventually (gt_mem_nhds e)).exists
  refine ⟨k,fun n y p => ?_⟩
  have b : ∑ i ∈ Ico k n, E i ≤ ε := by
    rw [sum_Ico_eq_sum_range]
    simp_rw [Nat.add_comm k]
    exact (((summable_nat_add_iff k).mpr v).sum_le_tsum _ (fun i _ => z _)).trans g.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (sq_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun i _ =>
    Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) (fun t => h i y t p)

/-- One common onset works for the cost law at every positive target
    when the error is scaled by the square of the target. -/
theorem dill_uniform (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, 0 < y → ∀ f : ℕ → ℝ, PineTest f →
      |dillRead n y f - h n y * pineClock n f 0| < (y:ℝ)^2*ε := by
  obtain ⟨k,u⟩ := dill_reserve (by positivity : 0 < ε/4)
  obtain ⟨r,g⟩ := exists_nat_gt (((3+2*(k:ℝ))*6^k)/(ε/2))
  have p : 0 < (r:ℝ) := lt_trans (by positivity) g
  rw [div_lt_iff₀ (by positivity)] at g
  filter_upwards [eventually_ge_atTop (k+r^2+2)] with n a
  intro y q f v
  have m : |dillRead k y (pineClock (n-k) f) - h k y * pineClock n f 0| < ε/2 := by
    apply lt_of_mul_lt_mul_left _ p.le
    exact (dill_early a v y).trans_lt g
  have c : ε/2 ≤ (y:ℝ)^2*(ε/2) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by exact_mod_cast q))
  exact (dill_tail (by omega : k ≤ n) q v).trans_lt
    (by linarith only [m,c,u n y q])

end CollatzConjecture.Ceiling.ConditionalCostLaw

namespace CollatzConjecture.Ceiling.ConditionalCostLaw
open Finset Filter Topology InvariantDensity TaoDensity TritWeightStability JointCostOscillation IntegerCostVariation IntegerTritTrace HarmonicClockLaw UniformTraceFloor TritBandScreen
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

/-- Conditional cost observable at depth n given a prescribed output
    modulo 3^n. Use the normalization only at a unit output. -/
noncomputable def dillMean (n y : ℕ) (f : ℕ → ℝ) :=
  dillRead n y f / h n y

lemma dill_unit (u : ¬3 ∣ y) (n : ℕ) (v : PineTest f) :
    dillMean n y f ∈ Set.Icc (0:ℝ) 1 := by
  have p := unit_trit u n
  exact ⟨div_nonneg (dill_range n y v).1 p.le,
    (div_le_one p).mpr (dill_range n y v).2⟩

lemma dill_identity (u : ¬3 ∣ y) (n : ℕ) (f : ℕ → ℝ) :
    dillRead n y f = h n y * dillMean n y f := by
  rw [dillMean,mul_div_cancel₀ _ (unit_trit u n).ne']

theorem dill_fixed (u : ¬3 ∣ y) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ, PineTest f →
      |dillMean n y f - pineClock n f 0| < ε := by
  have p : 0 < y := by omega
  obtain ⟨C,c,d⟩ := unit_trace_floor
  have b := (half_lt_self c).trans_le (d y u)
  have w := (positive_integer_trace y p).eventually (lt_mem_nhds b)
  filter_upwards [dill_uniform (by positivity : 0 < C/2*ε/(y:ℝ)^2),w] with n a z
  intro f v
  have l := a y p f v
  rw [dill_identity u,← mul_sub,abs_mul,abs_of_pos (unit_trit u n),
    mul_div_cancel₀ _ (by positivity)] at l
  exact lt_of_mul_lt_mul_left (l.trans_le (mul_le_mul_of_nonneg_right z.le e.le))
    (unit_trit u _).le

end CollatzConjecture.Ceiling.ConditionalCostLaw
