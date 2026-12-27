import Collatz.Community.Ledger.ValuationListRatio
import Collatz.Community.Ledger.IntegerCostVariation
import Collatz.Community.Ledger.FeeAgreementBounds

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
# Recover both parts of the agreement obstruction from one joint square

Take the project's positive gap lists of length n and sum S <= 2n,
with the most recent gap first. Use the integral numerator B of
the real offset B/2^S, and the least nonnegative representative
r of that offset mod 3^n. Keep just odd r > 1. Define

  E_n(z) = sum (3^n / (2^S r - z B))^2.

* kiwi_reverse and kiwi_sum identify the retained lists bijectively
  with actual odd inputs, using the project's trit offset prefix.
* kiwi_bound: at z = 1-(4/5)^n, the difference between the mass
  of odd starts x < M still above 1 after n odd advances, with
  weights x^(-2), and E_n(z) belongs to [0,4(8/9)^n+2(5/6)^n]
  for every M >= 4^n.
* kumquat_move_limit and kumquat_test: this moving energy tends to
  the inverse square mass E of odd starts missing 1. Arbitrarily
  small readings at arbitrarily late depths test both open steps.
* kumquat_inner_limit, kumquat_outer_limit, kumquat_jump:
  taking n to infinity at fixed z < 1 and then z to 1 from below
  counts only escaping odd starts. The difference is precisely
  the mass of odd starts in other periodic components.
* apricot_lower, apricot_upper: for p the missing natural density,
  p^22 <= C E and E <= C p^2. The first uses the strict contact-time
  inequality of CommonOrbitTwentieth. The second uses maximal_population.
* apricot_gap, apricot_range: the agreement obstruction eta forces
  E_n(1-(4/5)^n) >= c eta^11 eventually, and E^21 <= C eta^2.
  Obtaining the cofinal upper bound remains open.

Uses the Tao gap law of jtsonis, the community first-landing and
density results, the trit and odd path comparisons, and the common
orbit estimates. Thanks to Coda for checking the summand and error,
and to Matthew Hart and Fugue for the slope and rate refinements.
-/

namespace CollatzConjecture.Ceiling.JointOffsetEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace RayAccounting OddTableSquare TritBandScreen OddSegmentRates ValuationListRatio JointCostOscillation IntegerCostVariation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open Fork FirstExitPredecessors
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

/-- The project lists the last gap first. -/
noncomputable def kiwiGap (y : ℕ) : ℕ+ :=
  ⟨max 1 (syracuseExponent y),by omega⟩

lemma kiwi_gap (o : Odd y) : (kiwiGap y:ℕ) = syracuseExponent y :=
  max_eq_right (syracuseExponent_pos_of_odd o)

noncomputable def kiwiWord (x : ℕ) : ℕ → List ℕ+
  | 0 => []
  | n+1 => kiwiGap (oddAdvance^[n] x) :: kiwiWord x n

def kiwiBias : List ℕ+ → ℕ
  | [] => 0
  | _ :: w => 2^(taoTupleWeight w) + 3*kiwiBias w

lemma kiwi_len (x n : ℕ) : (kiwiWord x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [kiwiWord,List.length_cons,ih]

lemma kiwi_cost (o : Odd x) (n : ℕ) : taoTupleWeight (kiwiWord x n) = indigoBits x n := by
  induction n with
  | zero => simp [kiwiWord,indigoBits,taoTupleWeight_nil]
  | succ n ih =>
    rw [kiwiWord,taoTupleWeight_cons,kiwi_gap (laurel_odd o n),ih,indigo_next,Nat.add_comm]

lemma kiwi_edge (o : Odd x) :
    2^((kiwiGap x):ℕ)*oddAdvance x = 3*x+1 := by
  rw [kiwi_gap o,indigo_syracuse o,two_pow_syracuseExponent_mul_syracuse]

lemma kiwi_bias (o : Odd x) (n : ℕ) :
    2^(indigoBits x n)*oddAdvance^[n] x = 3^n*x+kiwiBias (kiwiWord x n) := by
  induction n with
  | zero => simp [kiwiWord,kiwiBias,indigoBits]
  | succ n ih =>
    rw [indigo_next,pow_add,Function.iterate_succ_apply',Nat.mul_assoc,
      ← kiwi_gap (laurel_odd o n),kiwi_edge (laurel_odd o n),kiwiWord,kiwiBias,
      kiwi_cost o,pow_succ]
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm _ 3,Nat.mul_assoc,ih]
    ring

end CollatzConjecture.Ceiling.JointOffsetEnergy

namespace CollatzConjecture.Ceiling.JointOffsetEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace RayAccounting OddTableSquare TritBandScreen OddSegmentRates ValuationListRatio JointCostOscillation IntegerCostVariation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open Fork FirstExitPredecessors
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

lemma kiwi_cut (a : ℕ+) (w : List ℕ+) (y : ℕ) :
    taoSection7OffsetPrefix (w.length+1) (w.length+1) (a::w) =
      (y : ZMod (3^(w.length+1))) ↔
    ∃ z : ℕ, Odd z ∧ 2^(a:ℕ)*y = 3*z+1 ∧
      taoSection7OffsetPrefix w.length w.length w = (z : ZMod (3^w.length)) := by
  let t := 2^((a:ℕ)-1)*y
  have e : 2^(a:ℕ)*y = 2*t := by
    unfold t
    rw [← Nat.mul_assoc,← pow_succ',Nat.sub_add_cancel a.pos]
  have h : (2:ZMod (3^(w.length+1)))^(a:ℕ)*y = 2*(t:ZMod (3^(w.length+1))) := by
    have v := congrArg (fun u : ℕ => (u : ZMod (3^(w.length+1)))) e
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using v
  have p := taoZModThreePow_inv_two_pow_mul (w.length+1) (a:ℕ)
  rw [taoSection7OffsetPrefix_cons,show ∀ u : ZMod (3^(w.length+1)),
    ((2:ZMod (3^(w.length+1)))^(a:ℕ))⁻¹*u=y ↔
      u=(2:ZMod (3^(w.length+1)))^(a:ℕ)*y from by
    intro u
    constructor
    · intro q
      rw [← q,← mul_assoc,mul_comm _ (((2:ZMod (3^(w.length+1)))^(a:ℕ))⁻¹),p,one_mul]
    · intro q
      rw [q,← mul_assoc,p,one_mul], h,rye_residue,
    taoSection7OffsetPrefix_projection_eq_offsetZMod w.length 1 w,
    taoSection7OffsetZMod_eq_offsetPrefix,e]
  constructor
  · rintro ⟨d,r⟩
    exact ⟨_,(input_relation d).2,(input_relation d).1,r⟩
  · rintro ⟨z,_,r,b⟩
    rw [show inputAt t = z by unfold inputAt;omega]
    exact ⟨by omega,b⟩

lemma kiwi_back (o : Odd x) (p : Odd y) (a : ℕ+) (h : 2^(a:ℕ)*y=3*x+1) :
    oddAdvance x = y ∧ kiwiGap x = a := by
  have b : 2^((kiwiGap x):ℕ)*oddAdvance x = 2^(a:ℕ)*y := (kiwi_edge o).trans h.symm
  have d : Odd (oddAdvance x) := laurel_odd o 1
  have e : oddAdvance x = y := by
    rw [← indigo_strip d (kiwiGap x:ℕ),b,indigo_strip p]
  rw [e] at b
  refine ⟨e,Subtype.ext ?_⟩
  exact Nat.pow_right_injective (by decide : 1 < 2) (Nat.mul_right_cancel p.pos b)

end CollatzConjecture.Ceiling.JointOffsetEnergy

namespace CollatzConjecture.Ceiling.JointOffsetEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace RayAccounting OddTableSquare TritBandScreen OddSegmentRates ValuationListRatio JointCostOscillation IntegerCostVariation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open Fork FirstExitPredecessors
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

lemma kiwi_reverse (w : List ℕ+) (o : Odd y)
    (h : taoSection7OffsetPrefix w.length w.length w = (y : ZMod (3^w.length))) :
    ∃ x : ℕ, Odd x ∧ oddAdvance^[w.length] x = y ∧ kiwiWord x w.length = w := by
  induction w generalizing y with
  | nil => exact ⟨y,o,rfl,rfl⟩
  | cons a w ih =>
    obtain ⟨z,p,d,g⟩ := (kiwi_cut a w y).mp h
    obtain ⟨x,b,c,f⟩ := ih p g
    obtain ⟨u,v⟩ := kiwi_back p o a d
    refine ⟨x,b,?_,?_⟩
    · rw [List.length_cons,Function.iterate_succ_apply',c,u]
    · rw [List.length_cons,kiwiWord,c,v,f]

lemma kiwi_forward (o : Odd x) (n : ℕ) :
    taoSection7OffsetPrefix n n (kiwiWord x n) =
      (oddAdvance^[n] x : ZMod (3^n)) := by
  induction n with
  | zero =>
    have u : Subsingleton (ZMod (3^0)) := by rw [pow_zero];infer_instance
    exact u.elim _ _
  | succ n ih =>
    have e := (kiwi_cut (kiwiGap (oddAdvance^[n] x)) (kiwiWord x n)
      (oddAdvance^[n+1] x))
    rw [kiwi_len] at e
    rw [kiwiWord,e,Function.iterate_succ_apply']
    exact ⟨_,laurel_odd o n,kiwi_edge (laurel_odd o n),ih⟩

noncomputable def kiwiTarget (n : ℕ) (w : List ℕ+) :=
  (taoSection7OffsetPrefix n n w).val

lemma kiwi_target (o : Odd x) (d : oddAdvance^[n] x < 3^n) :
    kiwiTarget n (kiwiWord x n) = oddAdvance^[n] x := by
  rw [kiwiTarget,kiwi_forward o,ZMod.val_natCast,Nat.mod_eq_of_lt d]

lemma kiwi_start (w : List ℕ+) (e : w.length = n) (p : Odd (kiwiTarget n w)) :
    ∃ x : ℕ, Odd x ∧ oddAdvance^[n] x = kiwiTarget n w ∧ kiwiWord x n = w := by
  subst n
  exact kiwi_reverse w p (ZMod.natCast_zmod_val _).symm

end CollatzConjecture.Ceiling.JointOffsetEnergy

namespace CollatzConjecture.Ceiling.JointOffsetEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace RayAccounting OddTableSquare TritBandScreen OddSegmentRates ValuationListRatio JointCostOscillation IntegerCostVariation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open Fork FirstExitPredecessors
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

noncomputable def kiwiWords (n : ℕ) :=
  ((range (2*n+1)).biUnion fun l => oatWords n l).filter fun w =>
    Odd (kiwiTarget n w) ∧ 1 < kiwiTarget n w

lemma kiwi_mem :
    w ∈ kiwiWords n ↔ w.length = n ∧ taoTupleWeight w ≤ 2*n ∧
      Odd (kiwiTarget n w) ∧ 1 < kiwiTarget n w := by
  simp only [kiwiWords,mem_filter,mem_biUnion,mem_range,oat_mem]
  constructor
  · rintro ⟨⟨l,u,b,c⟩,d,e⟩
    exact ⟨b,by omega,d,e⟩
  · rintro ⟨b,c,d,e⟩
    exact ⟨⟨_,Nat.lt_succ_of_le c,b,rfl⟩,d,e⟩

noncomputable def kiwiInputs (n : ℕ) :=
  (range (2^(2*n))).filter fun x =>
    Odd x ∧ indigoBits x n ≤ 2*n ∧ oddAdvance^[n] x < 3^n ∧ 1 < oddAdvance^[n] x

lemma kiwi_inputs :
    x ∈ kiwiInputs n ↔ Odd x ∧ indigoBits x n ≤ 2*n ∧
      oddAdvance^[n] x < 3^n ∧ 1 < oddAdvance^[n] x := by
  rw [kiwiInputs,mem_filter,mem_range,and_iff_right_iff_imp]
  rintro ⟨o,b,d,_⟩
  have t := kiwi_bias o n
  have a : 3^n*x < 2^(2*n)*3^n :=
    calc 3^n*x ≤ 2^(indigoBits x n)*oddAdvance^[n] x := by rw [t];exact Nat.le_add_right _ _
         _ ≤ 2^(2*n)*oddAdvance^[n] x :=
           Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) b)
         _ < 2^(2*n)*3^n := Nat.mul_lt_mul_of_pos_left d (by positivity)
  rw [Nat.mul_comm (2^(2*n))] at a
  exact Nat.lt_of_mul_lt_mul_left a

end CollatzConjecture.Ceiling.JointOffsetEnergy

namespace CollatzConjecture.Ceiling.JointOffsetEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace RayAccounting OddTableSquare TritBandScreen OddSegmentRates ValuationListRatio JointCostOscillation IntegerCostVariation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open Fork FirstExitPredecessors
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

lemma kiwi_inj (a : x ∈ kiwiInputs n) (b : y ∈ kiwiInputs n)
    (e : kiwiWord x n = kiwiWord y n) : x = y := by
  obtain ⟨o,_,d,_⟩ := kiwi_inputs.mp a
  obtain ⟨p,_,u,_⟩ := kiwi_inputs.mp b
  have t := kiwi_bias o n
  rw [← kiwi_cost o,← kiwi_target o d,e,kiwi_cost p,kiwi_target p u,kiwi_bias p] at t
  exact Nat.mul_left_cancel (by positivity : 0 < 3^n) (Nat.add_right_cancel t.symm)

theorem kiwi_sum (n : ℕ) (g : List ℕ+ → ℝ) :
    (∑ w ∈ kiwiWords n, g w) = ∑ x ∈ kiwiInputs n, g (kiwiWord x n) := by
  symm
  refine sum_bij (fun x _ => kiwiWord x n) ?_ (fun _ a _ b => kiwi_inj a b) ?_ (fun _ _ => rfl)
  · intro x a
    obtain ⟨o,c,d,e⟩ := kiwi_inputs.mp a
    rw [kiwi_mem,kiwi_len,kiwi_cost o,kiwi_target o d]
    exact ⟨rfl,c,laurel_odd o n,e⟩
  · intro w a
    obtain ⟨t,c,d,e⟩ := kiwi_mem.mp a
    obtain ⟨x,o,u,b⟩ := kiwi_start w t d
    refine ⟨x,kiwi_inputs.mpr ⟨o,?_,?_,?_⟩,b⟩
    · rwa [← kiwi_cost o,b]
    · rw [u]
      exact ZMod.val_lt _
    · rwa [u]

/-- At z = 0 this is an individual list square, at z = 1 it removes
    the real intercept and recovers the original inverse square. -/
noncomputable def kiwiTerm (n : ℕ) (z : ℝ) (w : List ℕ+) :=
  ((3:ℝ)^n / (2^(taoTupleWeight w)*(kiwiTarget n w:ℝ)-z*(kiwiBias w:ℝ)))^2

noncomputable def kiwiEnergy (n : ℕ) (z : ℝ) :=
  ∑ w ∈ kiwiWords n, kiwiTerm n z w

end CollatzConjecture.Ceiling.JointOffsetEnergy

namespace CollatzConjecture.Ceiling.JointOffsetEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace RayAccounting OddTableSquare TritBandScreen OddSegmentRates ValuationListRatio JointCostOscillation IntegerCostVariation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open Fork FirstExitPredecessors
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

noncomputable def kiwiRate (q t : ℝ) :=
  (t / (t + q*(1-t)))^2

lemma kiwi_rate_range (p : 0 ≤ X) (b : 0 ≤ Y) (d : Y ≤ 1) :
    0 ≤ kiwiRate X Y ∧ kiwiRate X Y ≤ 1 := by
  have a := mul_nonneg p (sub_nonneg.mpr d)
  refine ⟨sq_nonneg _,pow_le_one₀ (div_nonneg b (by linarith)) ?_⟩
  exact div_le_one_of_le₀ (by linarith) (by linarith)

lemma kiwi_rate_cost (p : 0 ≤ X) (b : 0 < Y) (d : Y ≤ 1) :
    1-kiwiRate X Y ≤ 2*X/Y := by
  let r := Y/(Y+X*(1-Y))
  have a := mul_nonneg p (sub_nonneg.mpr d)
  have e : 0 < Y+X*(1-Y) := by linarith
  have f : 1-r ≤ X/Y := by
    unfold r
    field_simp
    nlinarith [mul_nonneg p (sq_nonneg Y),mul_nonneg p a]
  change 1-r^2 ≤ _
  rw [mul_div_assoc]
  nlinarith [sq_nonneg (1-r)]

lemma kiwi_term_eq (a : x ∈ kiwiInputs n) (p : 0 ≤ X) :
    kiwiTerm n (1-X) (kiwiWord x n) =
      1/(x:ℝ)^2 * kiwiRate X (oddDiscount x n) := by
  obtain ⟨o,_,d,_⟩ := kiwi_inputs.mp a
  let t := (2:ℝ)^(indigoBits x n)*(oddAdvance^[n] x:ℝ)
  let r := oddDiscount x n
  have u : t = (3:ℝ)^n*x + (kiwiBias (kiwiWord x n):ℝ) := by
    unfold t
    exact_mod_cast kiwi_bias o n
  have v : t*r = (3:ℝ)^n*x := indigo_clock o n
  have b : 0 < t := by
    have := (laurel_odd o n).pos
    unfold t
    positivity
  obtain ⟨g,i⟩ : 0 < r ∧ r ≤ 1 := odd_discount_range x n
  have h : 0 < r + X*(1-r) := add_pos_of_pos_of_nonneg g (mul_nonneg p (sub_nonneg.mpr i))
  have l : t-(1-X)*(kiwiBias (kiwiWord x n):ℝ) = t*(r+X*(1-r)) := by
    linear_combination (1-X)*u - (1-X)*v
  rw [kiwiTerm,kiwi_cost o,kiwi_target o d,l,kiwiRate]
  change ((3:ℝ)^n / (t*(r+X*(1-r))))^2 = 1/(x:ℝ)^2*(r/(r+X*(1-r)))^2
  have := o.pos
  field_simp
  nlinarith only [congrArg (fun z : ℝ => z^2) v]

theorem kiwi_energy (n : ℕ) (p : 0 ≤ X) :
    kiwiEnergy n (1-X) =
      ∑ x ∈ kiwiInputs n, 1/(x:ℝ)^2 * kiwiRate X (oddDiscount x n) := by
  rw [kiwiEnergy,kiwi_sum]
  exact sum_congr rfl fun _ a => kiwi_term_eq a p

end CollatzConjecture.Ceiling.JointOffsetEnergy

namespace CollatzConjecture.Ceiling.JointOffsetEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace RayAccounting OddTableSquare TritBandScreen OddSegmentRates ValuationListRatio JointCostOscillation IntegerCostVariation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open Fork FirstExitPredecessors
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

lemma kiwi_one : oddAdvance 1 = 1 := by
  have p := T_odd (odd_one : Odd (1:ℕ))
  rw [oddAdvance,show T 1 = 2^1*1 by omega,indigo_strip (odd_one : Odd (1:ℕ))]

lemma kiwi_stay (a : oddAdvance^[i] x = 1) (b : i ≤ n) : oddAdvance^[n] x = 1 := by
  rw [← Nat.sub_add_cancel b,Function.iterate_add_apply,a]
  exact Function.iterate_fixed kiwi_one _

lemma kiwi_pay (o : Odd x) (h : 1 < oddAdvance^[n] x) :
    ((9:ℝ)/10)^n ≤ oddDiscount x n := by
  rw [oddDiscount,show ((9:ℝ)/10)^n = ∏ _i ∈ range n, (9:ℝ)/10 by rw [prod_const,card_range]]
  refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i a => ?_
  have e := laurel_odd o i
  have g : oddAdvance^[i] x ≠ 1 := fun r => h.ne' (kiwi_stay r (mem_range.mp a).le)
  have f : (3:ℝ) ≤ oddAdvance^[i] x := by
    exact_mod_cast (show 3 ≤ oddAdvance^[i] x by rw [Nat.odd_iff] at e;omega)
  rw [factor,ite_eq_left e]
  field_simp
  linarith

lemma kiwi_bits_min (o : Odd x) (n : ℕ) : n ≤ indigoBits x n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [indigo_next]
    exact Nat.add_le_add ih (syracuseExponent_pos_of_odd (laurel_odd o n))

lemma kiwi_tiny (o : Odd x) (h : 1 < oddAdvance^[n] x) (b : (x:ℝ) ≤ ((6:ℝ)/5)^n) :
    2^(indigoBits x n)*oddAdvance^[n] x ≤ 4^n := by
  suffices v : (2:ℝ)^(indigoBits x n)*(oddAdvance^[n] x:ℝ) ≤ 4^n by exact_mod_cast v
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((9:ℝ)/10)^n)
  refine (mul_le_mul_of_nonneg_left (kiwi_pay o h) (by positivity)).trans ?_
  rw [indigo_clock o]
  refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (3:ℝ)^n)).trans_eq ?_
  rw [← mul_pow,← mul_pow]
  norm_num

end CollatzConjecture.Ceiling.JointOffsetEnergy

namespace CollatzConjecture.Ceiling.JointOffsetEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace RayAccounting OddTableSquare TritBandScreen OddSegmentRates ValuationListRatio JointCostOscillation IntegerCostVariation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open Fork FirstExitPredecessors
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

theorem kiwi_capture (o : Odd x) (h : 1 < oddAdvance^[n] x)
    (b : (x:ℝ) ≤ ((6:ℝ)/5)^n) : x ∈ kiwiInputs n := by
  have t := kiwi_tiny o h b
  have a : 2^(indigoBits x n) ≤ 2^(2*n) := calc
    _ ≤ 2^(indigoBits x n)*oddAdvance^[n] x := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ 4^n := t
    _ = _ := by rw [pow_mul];rfl
  have e : indigoBits x n ≤ 2*n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a
  have u : 2^n*oddAdvance^[n] x ≤ 2^n*2^n := calc
    _ ≤ 2^(indigoBits x n)*oddAdvance^[n] x :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (kiwi_bits_min o n))
    _ ≤ 4^n := t
    _ = _ := by rw [← mul_pow];rfl
  have d := Nat.le_of_mul_le_mul_left u (by positivity : 0 < 2^n)
  have f : n ≠ 0 := by
    intro g
    rw [g,pow_zero] at d
    rw [g] at h
    exact (not_lt_of_ge d) h
  exact kiwi_inputs.mpr ⟨o,e,d.trans_lt (Nat.pow_lt_pow_left (by decide : 2 < 3) f),h⟩

lemma kiwi_capture_late (o : Odd x) :
    ∀ᶠ n : ℕ in atTop, 1 < oddAdvance^[n] x → x ∈ kiwiInputs n := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 6/5)).eventually (eventually_ge_atTop (x:ℝ))] with n a h
  exact kiwi_capture o h a

lemma kiwi_decay (a : x ∈ kiwiInputs n) :
    1 - kiwiRate ((4/5:ℝ)^n) (oddDiscount x n) ≤ 2 * (8/9:ℝ)^n := by
  obtain ⟨o,_,_,f⟩ := kiwi_inputs.mp a
  obtain ⟨u,v⟩ := odd_discount_range x n
  refine (kiwi_rate_cost (by positivity) u v).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) (kiwi_pay o f)).trans_eq ?_
  rw [mul_div_assoc,← div_pow]
  norm_num

end CollatzConjecture.Ceiling.JointOffsetEnergy

namespace CollatzConjecture.Ceiling.JointOffsetEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace RayAccounting OddTableSquare TritBandScreen OddSegmentRates ValuationListRatio JointCostOscillation IntegerCostVariation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open Fork FirstExitPredecessors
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

noncomputable def kiwiPot (t : ℝ) (x : ℕ) := 2 / max t (x:ℝ)

lemma kiwi_pot (p : 0 < X) (x : ℕ) : kiwiPot X (x+1) ≤ kiwiPot X x := by
  unfold kiwiPot
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  exact max_le_max le_rfl (by norm_num)

lemma kiwi_point (p : 0 < X) (d : X ≤ x) :
    1/(x:ℝ)^2 ≤ kiwiPot X x - kiwiPot X (x+1) := by
  have a : 0 < x := by exact_mod_cast p.trans_le d
  have b : (1:ℝ) ≤ x := by exact_mod_cast a
  rw [kiwiPot,kiwiPot,max_eq_right d,max_eq_right (d.trans (by norm_num)),Nat.cast_succ]
  field_simp
  linarith

lemma kiwi_tail (p : 0 < X) (d : ∀ x ∈ S, X ≤ (x:ℝ)) :
    ∑ x ∈ S, 1/(x:ℝ)^2 ≤ 2/X := by
  let n := S.sup id+1
  have t : S ⊆ range n := fun x a => mem_range.mpr
    (Nat.lt_succ_of_le (le_sup (f:=id) a))
  refine (sum_le_sum (fun x a => kiwi_point p (d x a))).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg t (fun x _ _ => sub_nonneg.mpr (kiwi_pot p x))).trans ?_
  rw [sum_range_sub',kiwiPot,Nat.cast_zero,max_eq_left p.le]
  exact sub_le_self _ (by unfold kiwiPot;positivity)

noncomputable def kiwiSurvivors (M n : ℕ) :=
  (range M).filter fun x => Odd x ∧ 1 < oddAdvance^[n] x

lemma kiwi_weight (S : Finset ℕ) (p : ∀ x ∈ S, Odd x) :
    ∑ x ∈ S, 1/(x:ℝ)^2 ≤ 2 := by
  rw [← div_one (2:ℝ)]
  apply kiwi_tail (by norm_num)
  exact fun x h => by exact_mod_cast (p x h).pos

end CollatzConjecture.Ceiling.JointOffsetEnergy

namespace CollatzConjecture.Ceiling.JointOffsetEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace RayAccounting OddTableSquare TritBandScreen OddSegmentRates ValuationListRatio JointCostOscillation IntegerCostVariation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open Fork FirstExitPredecessors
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

lemma kiwi_subset (b : 2^(2*n) ≤ M) : kiwiInputs n ⊆ kiwiSurvivors M n := by
  intro x a
  obtain ⟨o,_,_,f⟩ := kiwi_inputs.mp a
  exact mem_filter.mpr ⟨mem_range.mpr
    ((mem_range.mp (mem_filter.mp a).1).trans_le b),o,f⟩

lemma kiwi_above (b : 2^(2*n) ≤ M) (p : 0 ≤ X) :
    kiwiEnergy n (1-X) ≤ ∑ x ∈ kiwiSurvivors M n, 1/(x:ℝ)^2 := by
  rw [kiwi_energy n p]
  refine (sum_le_sum (g:=fun x : ℕ => 1/(x:ℝ)^2) (fun x _ => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg (kiwi_subset b) (fun _ _ _ => by positivity))
  obtain ⟨d,f⟩ := odd_discount_range x n
  exact mul_le_of_le_one_right (by positivity) (kiwi_rate_range p d.le f).2

lemma kiwi_loss (n : ℕ) :
    (∑ x ∈ kiwiInputs n, 1/(x:ℝ)^2) - kiwiEnergy n (1-(4/5:ℝ)^n)
      ≤ 4*(8/9:ℝ)^n := by
  rw [kiwi_energy n (by positivity),← sum_sub_distrib]
  refine (sum_le_sum (g:=fun x : ℕ => 1/(x:ℝ)^2 * (2*(8/9:ℝ)^n)) (fun x a => ?_)).trans ?_
  · simpa only [mul_one,mul_sub] using mul_le_mul_of_nonneg_left (kiwi_decay a)
      (by positivity : 0 ≤ 1/(x:ℝ)^2)
  rw [← sum_mul]
  have w := kiwi_weight (kiwiInputs n) (fun _ h => (kiwi_inputs.mp h).1)
  exact (mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ 2*(8/9:ℝ)^n)).trans_eq (by ring)

lemma kiwi_outside (M n : ℕ) :
    ∑ x ∈ kiwiSurvivors M n \ kiwiInputs n, 1/(x:ℝ)^2 ≤ 2*(5/6:ℝ)^n := by
  have t : 2*(5/6:ℝ)^n = 2/((6:ℝ)/5)^n := by
    rw [div_eq_mul_inv (2:ℝ),← inv_pow]
    norm_num
  rw [t]
  refine kiwi_tail (by positivity) fun x a => ?_
  obtain ⟨h,f⟩ := mem_sdiff.mp a
  obtain ⟨_,o,d⟩ := mem_filter.mp h
  exact le_of_not_gt fun e => f (kiwi_capture o d e.le)

theorem kiwi_bound (b : 2^(2*n) ≤ M) :
    0 ≤ (∑ x ∈ kiwiSurvivors M n, 1/(x:ℝ)^2) - kiwiEnergy n (1-(4/5:ℝ)^n) ∧
    (∑ x ∈ kiwiSurvivors M n, 1/(x:ℝ)^2) - kiwiEnergy n (1-(4/5:ℝ)^n)
      ≤ 4*(8/9:ℝ)^n + 2*(5/6:ℝ)^n := by
  refine ⟨sub_nonneg.mpr (kiwi_above b (by positivity)),?_⟩
  have u := kiwi_outside M n
  rw [sum_sdiff_eq_sub (kiwi_subset b)] at u
  linarith only [kiwi_loss n,u]

end CollatzConjecture.Ceiling.JointOffsetEnergy

namespace CollatzConjecture.Ceiling.JointOffsetEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace RayAccounting OddTableSquare TritBandScreen OddSegmentRates ValuationListRatio JointCostOscillation IntegerCostVariation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open Fork FirstExitPredecessors
variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- A fixed start belongs to the filtered word table eventually
    exactly when it is an odd start which misses 1. -/
def KumquatBad (x : ℕ) := Odd x ∧ ¬reachesTarget 1 x

lemma kumquat_late (x : ℕ) :
    ∀ᶠ n in atTop, x ∈ kiwiInputs n ↔ KumquatBad x := by
  by_cases o : Odd x
  · by_cases h : reachesTarget 1 x
    · obtain ⟨t,q⟩ := (reachesOne_iff_shortcut x).mp h
      change T^[t] x = 1 at q
      obtain ⟨i,u⟩ := odd_earlier x t
      rw [stem_odd o,q,stem_odd (odd_one : Odd (1:ℕ))] at u
      filter_upwards [eventually_ge_atTop i] with n b
      exact iff_of_false (fun a => (kiwi_inputs.mp a).2.2.2.ne' (kiwi_stay u b))
        (fun a => a.2 h)
    filter_upwards [kiwi_capture_late o] with n a
    refine iff_of_true (a ?_) ⟨o,h⟩
    have e : oddAdvance^[n] x ≠ 1 := fun r => h
      (r ▸ clock_reach odd_advance_clock x n)
    have f := (laurel_odd o n).pos
    omega
  exact Eventually.of_forall fun _ => iff_of_false
    (fun a => o (kiwi_inputs.mp a).1) (fun a => o a.1)

lemma kumquat_path (o : Odd x) : Tendsto (oddDiscount x) atTop (𝓝 (kept x)) := by
  have t := weight_path_limit x
  unfold rowPath at t
  rwa [stem_odd o] at t

noncomputable def kumquatRow (n x : ℕ) (q : ℝ) :=
  if x ∈ kiwiInputs n then 1/(x:ℝ)^2 * kiwiRate q (oddDiscount x n) else 0

lemma kumquat_bound (n x : ℕ) (p : 0 ≤ X) :
    ‖kumquatRow n x X‖ ≤ 1/(x:ℝ)^2 := by
  rw [kumquatRow,Real.norm_eq_abs]
  split
  · obtain ⟨d,f⟩ := odd_discount_range x n
    obtain ⟨a,b⟩ := kiwi_rate_range p d.le f
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) b
  rw [abs_zero]
  positivity

lemma kumquat_sum (n : ℕ) (p : 0 ≤ X) :
    kiwiEnergy n (1-X) = ∑' x, kumquatRow n x X := by
  rw [kiwi_energy n p,tsum_eq_sum (s:=kiwiInputs n) (fun x a => by
    rw [kumquatRow,ite_eq_right a])]
  exact sum_congr rfl fun x h => by rw [kumquatRow,ite_eq_left h]

lemma kumquat_square : Summable fun x : ℕ => 1/(x:ℝ)^2 :=
  Real.summable_one_div_nat_pow.mpr (by decide)

end CollatzConjecture.Ceiling.JointOffsetEnergy

namespace CollatzConjecture.Ceiling.JointOffsetEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace RayAccounting OddTableSquare TritBandScreen OddSegmentRates ValuationListRatio JointCostOscillation IntegerCostVariation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open Fork FirstExitPredecessors
variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

noncomputable def kumquatAll (x : ℕ) :=
  if KumquatBad x then 1/(x:ℝ)^2 else 0

noncomputable def kumquatFixed (q : ℝ) (x : ℕ) :=
  if KumquatBad x then 1/(x:ℝ)^2 * kiwiRate q (kept x) else 0

noncomputable def kumquatMove (n : ℕ) := (4/5:ℝ)^n

lemma kumquat_move (n : ℕ) : 0 ≤ kumquatMove n := by unfold kumquatMove;positivity

lemma kumquat_decay (a : KumquatBad x) :
    Tendsto (fun n => kiwiRate (kumquatMove n) (oddDiscount x n)) atTop (𝓝 1) := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 8/9) (by norm_num)).const_mul 2
  rw [mul_zero] at t
  have d := tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))
  have b := d.sub t
  rw [sub_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' b d ?_ ?_
  · filter_upwards [kumquat_late x] with n u
    exact sub_le_comm.mp (kiwi_decay (u.mpr a))
  exact Eventually.of_forall fun n => (kiwi_rate_range (kumquat_move n)
    (odd_discount_range x n).1.le (odd_discount_range x n).2).2

lemma kumquat_moving (x : ℕ) :
    Tendsto (fun n => kumquatRow n x (kumquatMove n)) atTop (𝓝 (kumquatAll x)) := by
  rw [kumquatAll]
  split
  next a =>
    have t := (kumquat_decay a).const_mul (1/(x:ℝ)^2)
    rw [mul_one] at t
    refine t.congr' ?_
    filter_upwards [kumquat_late x] with n u
    rw [kumquatRow,ite_eq_left (u.mpr a)]
  next a =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [kumquat_late x] with n u
    rw [kumquatRow,ite_eq_right (mt u.mp a)]

lemma kumquat_den (p : 0 < X) (x : ℕ) :
    0 < kept x + X * (1-kept x) := by
  obtain ⟨a,b⟩ := kept_range x
  rcases a.eq_or_lt with e|e
  · rw [← e];simpa using p
  exact add_pos_of_pos_of_nonneg e (mul_nonneg p.le (sub_nonneg.mpr b))

lemma kumquat_fixed (p : 0 < X) (x : ℕ) :
    Tendsto (fun n => kumquatRow n x X) atTop (𝓝 (kumquatFixed X x)) := by
  rw [kumquatFixed]
  split
  next a =>
    have t := kumquat_path a.1
    have d := (t.div (t.add ((tendsto_const_nhds (x:=(1:ℝ))).sub t |>.const_mul X))
      (kumquat_den p x).ne').pow 2
    refine (d.const_mul (1/(x:ℝ)^2)).congr' ?_
    filter_upwards [kumquat_late x] with n u
    rw [kumquatRow,ite_eq_left (u.mpr a)]
    rfl
  next a =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [kumquat_late x] with n u
    rw [kumquatRow,ite_eq_right (mt u.mp a)]

end CollatzConjecture.Ceiling.JointOffsetEnergy

namespace CollatzConjecture.Ceiling.JointOffsetEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace RayAccounting OddTableSquare TritBandScreen OddSegmentRates ValuationListRatio JointCostOscillation IntegerCostVariation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open Fork FirstExitPredecessors
variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

noncomputable def kumquatEscape (x : ℕ) :=
  if Bounded x then 0 else kumquatAll x

noncomputable def kumquatCycle (x : ℕ) :=
  if Bounded x then kumquatAll x else 0

lemma kumquat_nn (x : ℕ) : 0 ≤ kumquatAll x ∧ kumquatAll x ≤ 1/(x:ℝ)^2 := by
  unfold kumquatAll
  split
  · exact ⟨by positivity,le_rfl⟩
  exact ⟨le_rfl,by positivity⟩

lemma kumquat_esc (x : ℕ) :
    0 ≤ kumquatEscape x ∧ kumquatEscape x ≤ kumquatAll x := by
  rw [kumquatEscape]
  split <;> first | exact ⟨le_rfl,(kumquat_nn x).1⟩ | exact ⟨(kumquat_nn x).1,le_rfl⟩

lemma kumquat_cyc (x : ℕ) :
    0 ≤ kumquatCycle x ∧ kumquatCycle x ≤ kumquatAll x := by
  rw [kumquatCycle]
  split <;> first | exact ⟨le_rfl,(kumquat_nn x).1⟩ | exact ⟨(kumquat_nn x).1,le_rfl⟩

lemma kumquat_all_sum : Summable kumquatAll :=
  kumquat_square.of_nonneg_of_le (fun x => (kumquat_nn x).1) (fun x => (kumquat_nn x).2)

lemma kumquat_esc_sum : Summable kumquatEscape :=
  kumquat_all_sum.of_nonneg_of_le (fun x => (kumquat_esc x).1) (fun x => (kumquat_esc x).2)

lemma kumquat_cyc_sum : Summable kumquatCycle :=
  kumquat_all_sum.of_nonneg_of_le (fun x => (kumquat_cyc x).1) (fun x => (kumquat_cyc x).2)

theorem kumquat_move_limit : Tendsto (fun n => kiwiEnergy n (1-kumquatMove n)) atTop
    (𝓝 (∑' x, kumquatAll x)) := by
  have t := tendsto_tsum_of_dominated_convergence kumquat_square kumquat_moving
    (Eventually.of_forall (fun n x => kumquat_bound n x (kumquat_move n)))
  exact t.congr' (Eventually.of_forall fun n => (kumquat_sum n (kumquat_move n)).symm)

theorem kumquat_inner_limit (p : 0 < X) : Tendsto (fun n => kiwiEnergy n (1-X)) atTop
    (𝓝 (∑' x, kumquatFixed X x)) := by
  have t := tendsto_tsum_of_dominated_convergence kumquat_square (kumquat_fixed p)
    (Eventually.of_forall (fun n x => kumquat_bound n x p.le))
  exact t.congr' (Eventually.of_forall fun n => (kumquat_sum n p.le).symm)

lemma kumquat_end (x : ℕ) :
    Tendsto (fun q => kumquatFixed q x) (𝓝[>] 0) (𝓝 (kumquatEscape x)) := by
  rw [kumquatEscape,kumquatAll]
  by_cases a : KumquatBad x
  · rw [ite_eq_left a]
    split
    next b =>
      refine tendsto_const_nhds.congr' (Eventually.of_forall ?_)
      intro q
      simp [kumquatFixed,a,kiwiRate,bounded_discount b a.1.pos]
    next e =>
      have t := kept_pos e
      have g : ContinuousAt (fun q => 1/(x:ℝ)^2 * kiwiRate q (kept x)) 0 := by
        unfold kiwiRate
        fun_prop (disch := simpa using t.ne')
      have d := g.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
      simp only [kiwiRate,zero_mul,add_zero,div_self t.ne',one_pow,mul_one] at d
      refine d.congr' (Eventually.of_forall ?_)
      intro q
      simp only [kumquatFixed,a,ite_true,kiwiRate]
  simp [kumquatFixed,a]

theorem kumquat_outer_limit :
    Tendsto (fun q => ∑' x, kumquatFixed q x) (𝓝[>] 0) (𝓝 (∑' x, kumquatEscape x)) := by
  refine tendsto_tsum_of_dominated_convergence kumquat_square kumquat_end ?_
  filter_upwards [self_mem_nhdsWithin] with q d x
  change 0 < q at d
  rw [kumquatFixed,Real.norm_eq_abs]
  split
  · obtain ⟨a,b⟩ := kiwi_rate_range d.le (kept_range x).1 (kept_range x).2
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) b
  rw [abs_zero]
  positivity

theorem kumquat_jump :
    (∑' x, kumquatAll x) - ∑' x, kumquatEscape x = ∑' x, kumquatCycle x := by
  rw [← kumquat_all_sum.tsum_sub kumquat_esc_sum]
  exact tsum_congr fun x => by
    rw [kumquatEscape,kumquatCycle]
    split <;> simp

end CollatzConjecture.Ceiling.JointOffsetEnergy

namespace CollatzConjecture.Ceiling.JointOffsetEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace RayAccounting OddTableSquare TritBandScreen OddSegmentRates ValuationListRatio JointCostOscillation IntegerCostVariation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open Fork FirstExitPredecessors
variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma kumquat_bad (x : ℕ) (h : 0 < x) (q : ¬reachesTarget 1 x) :
    KumquatBad (oddStem x) := by
  refine ⟨visits_odd_stem h,?_⟩
  have t : reachesTarget (oddStem x) x := odd_reached x 0
  rintro ⟨m,u⟩
  obtain ⟨n,v⟩ := t
  exact q ⟨m+n,by rw [Function.iterate_add_apply,v,u]⟩

lemma kumquat_zero :
    (∑' x, kumquatAll x) = 0 ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
  constructor
  · intro a x h
    change reachesTarget 1 x
    by_contra v
    have d := kumquat_bad x h v
    have t := kumquat_all_sum.sum_le_tsum {oddStem x} (fun y _ => (kumquat_nn y).1)
    rw [sum_singleton,a,kumquatAll,ite_eq_left d] at t
    have := d.1.pos
    exact (by positivity : 0 < 1 / (oddStem x:ℝ)^2).not_ge t
  intro b
  have z : kumquatAll = (fun _ => 0) := funext fun x => by
    rw [kumquatAll,ite_eq_right (fun d => d.2 (b x d.1.pos))]
  rw [z,tsum_zero]

theorem kumquat_test :
    (∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ n ≥ M, kiwiEnergy n (1-kumquatMove n) < ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
  rw [← kumquat_zero]
  have t := kumquat_move_limit
  refine ⟨fun h => ?_,fun a ε p M => ?_⟩
  · have g : 0 ≤ ∑' x, kumquatAll x := tsum_nonneg (fun x => (kumquat_nn x).1)
    by_contra v
    have e := lt_of_le_of_ne g (Ne.symm v)
    obtain ⟨M,b⟩ := eventually_atTop.mp (t.eventually
      (lt_mem_nhds (half_lt_self e)))
    obtain ⟨n,u,f⟩ := h _ (half_pos e) M
    exact f.not_ge (le_of_lt (b n u))
  rw [a] at t
  exact ((eventually_ge_atTop M).and (t.eventually (gt_mem_nhds p))).exists

end CollatzConjecture.Ceiling.JointOffsetEnergy

namespace CollatzConjecture.Ceiling.JointOffsetEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace RayAccounting OddTableSquare TritBandScreen OddSegmentRates ValuationListRatio JointCostOscillation IntegerCostVariation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open Fork FirstExitPredecessors
open Frontier CommonOrbitPower CommonOrbitTwentieth ComponentContrast FeeAgreementBounds PositiveParentTest PositiveParentLower
open CertifiedTargetMargin (Miss same_density)
variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

noncomputable def apricotLow (j : ℕ) :=
  (range (cragH j)).filter KumquatBad

lemma apricot_mass (j : ℕ) :
    ((apricotLow j).card:ℝ) ≤ ((2:ℝ)^j)^40 * ∑' x, kumquatAll x := by
  let S := apricotLow j
  have t := kumquat_all_sum.sum_le_tsum S (fun x _ => (kumquat_nn x).1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t (by positivity))
  rw [mul_sum]
  have e : (S.card:ℝ) = ∑ _x ∈ S, (1:ℝ) := by simp
  refine e.trans_le (sum_le_sum fun x h => ?_)
  obtain ⟨g,b⟩ := mem_filter.mp h
  have q : x < 2^(20*j) := mem_range.mp g
  have v : (x:ℝ) ≤ 2^(20*j) := by exact_mod_cast q.le
  have := b.1.pos
  rw [kumquatAll,ite_eq_left b,← mul_div_assoc,mul_one,one_le_div (by positivity)]
  have l := pow_le_pow_left₀ (by positivity : 0 ≤ (x:ℝ)) v 2
  rw [Nat.mul_comm 20,pow_mul,← pow_mul ((2:ℝ)^j)] at l
  exact l

lemma apricot_count (j : ℕ)
    (v : ((2:ℝ)^j)^22 * (∑' x, kumquatAll x) < 1) :
    (insert 0 (apricotLow j)).card ≤ 524272^j := by
  have t : ((apricotLow j).card:ℝ) < (2^18:ℝ)^j := calc
    _ ≤ _ := apricot_mass j
    _ = ((2:ℝ)^18)^j * (((2:ℝ)^j)^22 * ∑' x, kumquatAll x) := by
      rw [← mul_assoc,← pow_mul (2:ℝ) 18 j,Nat.mul_comm 18 j,pow_mul (2:ℝ) j 18,← pow_add]
    _ < _ := mul_lt_of_lt_one_right (by positivity) v
  have g : (apricotLow j).card < (2^18:ℕ)^j := by exact_mod_cast t
  exact (card_insert_le ..).trans (g.trans_le
    (Nat.pow_le_pow_left (by decide : 2^18 ≤ 524272) j))

end CollatzConjecture.Ceiling.JointOffsetEnergy

namespace CollatzConjecture.Ceiling.JointOffsetEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace RayAccounting OddTableSquare TritBandScreen OddSegmentRates ValuationListRatio JointCostOscillation IntegerCostVariation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open Fork FirstExitPredecessors
open Frontier CommonOrbitPower CommonOrbitTwentieth ComponentContrast FeeAgreementBounds PositiveParentTest PositiveParentLower
open CertifiedTargetMargin (Miss same_density)
variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma apricot_cover {U : Finset ℕ}
    (w : ∀ x ∈ Icc 1 N, x ∉ U → ∀ y ∈ insert 0 (apricotLow j),
        ∃ i, firstOddLanding (cragH j-1) x = some (collatzStep^[i] x) ∧
          ∀ p q : ℕ, collatzStep^[p] x = collatzStep^[q] y → i < p) :
    N ≤ (population (reachesTarget 1) N).card + U.card := by
  have t : Icc 1 N ⊆ population (reachesTarget 1) N ∪ U := by
    intro x h
    by_cases b : x ∈ U
    · exact mem_union_right _ b
    refine mem_union_left _ (mem_filter.mpr ⟨h,?_⟩)
    by_contra v
    obtain ⟨i,p,_⟩ := w x h b 0 (mem_insert_self ..)
    obtain ⟨_,_,u,o,_⟩ := cell_iff.mp p
    have d : KumquatBad (collatzStep^[i] x) := by
      refine ⟨o,?_⟩
      rintro ⟨m,e⟩
      exact v ⟨m+i,by rw [Function.iterate_add_apply,e]⟩
    have z := crag_pos j
    have a : collatzStep^[i] x ∈ apricotLow j := mem_filter.mpr ⟨mem_range.mpr (by omega),d⟩
    obtain ⟨k,q,g⟩ := w x h b _ (mem_insert_of_mem a)
    have r := Option.some.inj (p.symm.trans q)
    exact (lt_irrefl k) (g k 0 r.symm)
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using (card_le_card t).trans (card_union_le ..)

theorem apricot_cut :
    ∃ B : ℝ, 0 < B ∧ ∀ f : ℕ → ℝ, DensityList f → ∀ j : ℕ, 1 ≤ j →
      1-f 1 ≤ B/2^j ∨ 1 ≤ ((2:ℝ)^j)^22 * ∑' x, kumquatAll x := by
  obtain ⟨B,h,v⟩ := crag_table
  refine ⟨B,h,?_⟩
  intro f p j u
  by_cases a : 1 ≤ ((2:ℝ)^j)^22 * ∑' x, kumquatAll x
  · exact Or.inr a
  refine Or.inl (le_of_tendsto ((p 1).const_sub 1) ?_)
  filter_upwards [eventually_ge_atTop (cragH j)] with N l
  obtain ⟨U,d,g⟩ := v j N u l _ (apricot_count j (lt_of_not_ge a))
  have b := apricot_cover (N:=N) (j:=j) (U:=U)
    (fun x m e y k => g x m e y k _ le_rfl)
  have t := (Nat.cast_le (α:=ℝ)).mpr b
  rw [Nat.cast_add] at t
  change 1-predecessorFraction 1 N ≤ _
  rw [predecessorFraction,← population_rate,sub_le_comm,le_div_iff₀
    (by exact_mod_cast (crag_pos j).trans_le l : 0 < (N:ℝ))]
  linarith only [t,d]

end CollatzConjecture.Ceiling.JointOffsetEnergy

namespace CollatzConjecture.Ceiling.JointOffsetEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace RayAccounting OddTableSquare TritBandScreen OddSegmentRates ValuationListRatio JointCostOscillation IntegerCostVariation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open Fork FirstExitPredecessors
open Frontier CommonOrbitPower CommonOrbitTwentieth ComponentContrast FeeAgreementBounds PositiveParentTest PositiveParentLower
open CertifiedTargetMargin (Miss same_density)
variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma apricot_nn : 0 ≤ ∑' x, kumquatAll x :=
  tsum_nonneg fun x => (kumquat_nn x).1

theorem apricot_lower :
    ∃ B : ℝ, 0 < B ∧ ∀ f : ℕ → ℝ, DensityList f →
      (1-f 1)^22 ≤ B * ∑' x, kumquatAll x := by
  obtain ⟨B,h,v⟩ := apricot_cut
  refine ⟨(2*(B+1))^22,by positivity,?_⟩
  intro f p
  obtain ⟨l,u⟩ := chicory_miss p
  rcases l.eq_or_lt with g|g
  · rw [← g,zero_pow (by decide : 22 ≠ 0)]
    exact mul_nonneg (by positivity) apricot_nn
  obtain ⟨j,b,t,w⟩ := chicory_pick g u h
  have a := (v f p j b).resolve_left (not_le_of_gt ((div_lt_iff₀ (by positivity)).mpr t))
  calc
    _ ≤ (1-f 1)^22*(((2:ℝ)^j)^22 * ∑' x, kumquatAll x) :=
      le_mul_of_one_le_right (pow_nonneg l _) a
    _ = ((1-f 1)*2^j)^22 * ∑' x, kumquatAll x := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg l (by positivity)) w 22) apricot_nn

theorem apricot_sign :
    ∃ B : ℝ, 0 < B ∧ ∀ μ : (Set ℕ → Prop) → ℝ, CommonLaw μ →
      obstruction μ ^ 11 ≤ B * ∑' x, kumquatAll x := by
  obtain ⟨B,h,v⟩ := apricot_lower
  obtain ⟨f,p⟩ := density_list
  refine ⟨2^11*B,by positivity,?_⟩
  intro μ g
  have t := pow_le_pow_left₀ (obstruction_nonneg g) (chicory_defect p g) 11
  rw [mul_pow,← pow_mul,show 2*11=22 by decide] at t
  rw [mul_assoc]
  exact t.trans (mul_le_mul_of_nonneg_left (v f p) (by positivity))

theorem apricot_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ μ : (Set ℕ → Prop) → ℝ, CommonLaw μ → 0 < obstruction μ →
      ∀ᶠ n in atTop, c * obstruction μ ^ 11 ≤ kiwiEnergy n (1-kumquatMove n) := by
  obtain ⟨B,p,v⟩ := apricot_sign
  refine ⟨1/(2*B),by positivity,?_⟩
  intro μ u a
  have d : 1/(2*B) * obstruction μ ^ 11 < ∑' x, kumquatAll x := by
    rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity)]
    linarith only [v μ u,pow_pos a 11]
  exact (kumquat_move_limit.eventually (lt_mem_nhds d)).mono (fun _ f => le_of_lt f)

end CollatzConjecture.Ceiling.JointOffsetEnergy

namespace CollatzConjecture.Ceiling.JointOffsetEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace RayAccounting OddTableSquare TritBandScreen OddSegmentRates ValuationListRatio JointCostOscillation IntegerCostVariation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open Fork FirstExitPredecessors
open Frontier CommonOrbitPower CommonOrbitTwentieth ComponentContrast FeeAgreementBounds PositiveParentTest PositiveParentLower
open CertifiedTargetMargin (Miss same_density)
variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

noncomputable def apricotRank (x : ℕ) := (population Miss x).card

lemma apricot_rank (a : KumquatBad x) : 0 < apricotRank x :=
  card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_Icc.mpr ⟨a.1.pos,le_rfl⟩,a.2⟩⟩

lemma apricot_incr (a : KumquatBad y) (d : x < y) : apricotRank x < apricotRank y := by
  refine card_lt_card ⟨?_,?_⟩
  · intro z b
    obtain ⟨l,c⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨Icc_subset_Icc le_rfl d.le l,c⟩
  intro t
  have v : y ∈ population Miss y := mem_filter.mpr ⟨mem_Icc.mpr ⟨a.1.pos,le_rfl⟩,a.2⟩
  exact d.not_ge (mem_Icc.mp (mem_filter.mp (t v)).1).2

lemma apricot_sum (S : Finset ℕ) (g : ∀ x ∈ S, KumquatBad x) :
    ∑ x ∈ S, 1/(apricotRank x:ℝ)^2 ≤ 2 := by
  have u : Set.InjOn apricotRank S := by
    intro x h y k l
    rcases lt_trichotomy x y with t|t|t
    · exact ((apricot_incr (g y k) t).ne l).elim
    · exact t
    exact ((apricot_incr (g x h) t).ne l.symm).elim
  have r : ∀ j ∈ S.image apricotRank, (1:ℝ) ≤ j := by
    intro j h
    obtain ⟨x,a,rfl⟩ := mem_image.mp h
    exact_mod_cast apricot_rank (g x a)
  have w := kiwi_tail (by norm_num : (0:ℝ) < 1) r
  rwa [sum_image u,div_one] at w

lemma apricot_point (a : KumquatBad x) (b : (apricotRank x:ℝ) ≤ X*x) :
    1/(x:ℝ)^2 ≤ X^2*(1/(apricotRank x:ℝ)^2) := by
  have u := apricot_rank a
  have d := a.1.pos
  have t := pow_le_pow_left₀ (Nat.cast_nonneg _) b 2
  rw [mul_pow] at t
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact t

end CollatzConjecture.Ceiling.JointOffsetEnergy

namespace CollatzConjecture.Ceiling.JointOffsetEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace RayAccounting OddTableSquare TritBandScreen OddSegmentRates ValuationListRatio JointCostOscillation IntegerCostVariation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open Fork FirstExitPredecessors
open Frontier CommonOrbitPower CommonOrbitTwentieth ComponentContrast FeeAgreementBounds PositiveParentTest PositiveParentLower
open CertifiedTargetMargin (Miss same_density)
variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma apricot_rank_bound (v : ∀ x : ℕ, (apricotRank x:ℝ) ≤ X*x) :
    (∑' x, kumquatAll x) ≤ 2*X^2 := by
  refine le_of_tendsto kumquat_all_sum.hasSum ?_
  filter_upwards with S
  let A := S.filter KumquatBad
  have t : ∀ x ∈ A, KumquatBad x := fun _ h => (mem_filter.mp h).2
  change (∑ x ∈ S, if KumquatBad x then 1/(x:ℝ)^2 else 0) ≤ _
  rw [← sum_filter]
  refine (sum_le_sum (g:=fun x : ℕ => X^2*(1/(apricotRank x:ℝ)^2))
    (fun x h => apricot_point (t x h) (v x))).trans ?_
  rw [← mul_sum,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (apricot_sum A t) (sq_nonneg _)

theorem apricot_upper :
    ∃ B : ℝ, 0 < B ∧ ∀ f : ℕ → ℝ, DensityList f →
      (∑' x, kumquatAll x) ≤ B*(1-f 1)^2 := by
  obtain ⟨B,h,v⟩ := maximal_population
  refine ⟨2*B^2,by positivity,?_⟩
  intro f p
  have a := lime_misses p
  rw [same_density p] at a
  have c : ClosedUnderSteps Miss := fun x => not_congr (shortcut_one x 1)
  have w := v Miss c _ a
  rw [mul_assoc,← mul_pow]
  exact apricot_rank_bound (fun x => (w x).trans_eq (by ring))

theorem apricot_range :
    ∃ B : ℝ, 0 < B ∧ ∀ μ : (Set ℕ → Prop) → ℝ, CommonLaw μ →
      (∑' x, kumquatAll x)^21 ≤ B * (obstruction μ)^2 := by
  obtain ⟨B,h,v⟩ := apricot_upper
  obtain ⟨C,c,d⟩ := lime_three
  obtain ⟨f,p⟩ := density_list
  refine ⟨B^21*C^2,by positivity,?_⟩
  intro μ u
  have e := (d f μ p u).2.2
  rw [same_density p] at e
  have g : opalValue μ ≤ obstruction μ := by
    unfold opalValue obstruction
    linarith [CommonOrbitPower.event_nonneg u OtherFork]
  have z := e.trans (mul_le_mul_of_nonneg_left g c.le)
  have w := pow_le_pow_left₀ apricot_nn (v f p) 21
  rw [mul_pow,← pow_mul,Nat.mul_comm 2 21,pow_mul] at w
  rw [mul_assoc,← mul_pow]
  exact w.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg (chicory_miss p).1 _) z 2) (by positivity))

end CollatzConjecture.Ceiling.JointOffsetEnergy
