import Collatz.Community.Ledger.ExactRowRotation
import Collatz.Community.Ledger.IntegerCentralLayer
import Collatz.Community.Ledger.UniformTraceFloor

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
# Ternary distribution of actual starts, with harmonic output weight

Write X = cacaoRow k y l for the finite set of odd x with shortcut
output T^l(x) = y and exactly k odd departures. Set

  V(j,k,y,l) = 3^k/2^l * sum_a |#(x in X : 3^j divides x+a) - #X/3^j|,

summing over a full set of residues. This is pepperTV for k>0.

* pepper_uniform. Given A, some B,C>0 work for every positive m,k,
  every j with B*j <= m and every cost cutoff t. The sum of V/y on
  odd y < 2*3^k and all l<t with 2^l y >= 3^k 2^(10m) is <= C/m^A.
* pepper_layers. Given A, for 128 <= k, B*j <= k (new B) the
  sum on the same outputs and all l<t with 3l >= 5k is <= C/k^A.
* pepper_central. At any fixed odd y prime to 3, for all large k,
  the row with l=2k is nonempty and the L1 distance of its start
  distribution mod 3^j from uniform is <= C/k^A for all B*j <= k.

Key steps. The lift by b*3^k to k+j trits counts the starts with
3^j dividing x+2^l b (pepper_exact). The sum of V over any output
period is then exactly the finer oscillation times 3^k (pepper_slab).
Transport using denominator y + 3^k 2^(10m-l). The even transfer has
exact balance. The odd transfer is discounted. Each new strip costs
at most a period average, paid by TritWeightStability, and the initial
energy at m is bounded by the geometric generating function at 4/3.

The conditional theorem concerns the distribution within a row.
It does not evaluate the total mass of the basin of 1.
-/

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

/-- The extra ternary precision survives projection of a prefix. -/
lemma pepper_project {m n : ℕ} (p : m ≤ n) (k : ℕ) (w : List ℕ+) :
    taoZModThreeProjection p (taoSection7OffsetPrefix n k w) =
      taoSection7OffsetPrefix m k w := by
  unfold taoSection7OffsetPrefix
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold taoSection7OffsetSummand
  rw [map_mul,taoZModThreeProjection_three_pow,taoZModThreeProjection_inv_two_pow]

lemma pepper_gap (n k y : ℕ) (u : b < l) (w : List ℕ+) :
    taoSection7OffsetPrefix n (k+1) (oatGap l b :: w) = (y : ZMod (3^n)) ↔
      (1+3*taoSection7OffsetPrefix n k w) = (2:ZMod (3^n))^(l-b)*y := by
  rw [taoSection7OffsetPrefix_cons,oat_gap u]
  have e := taoZModThreePow_inv_two_pow_mul n (l-b)
  constructor
  · intro h
    rw [← h,← mul_assoc,mul_comm _ (((2:ZMod (3^n))^(l-b))⁻¹),e,one_mul]
  · intro h
    rw [h,← mul_assoc,e,one_mul]

lemma pepper_high (n k y : ℕ) (u : b < l) (w : List ℕ+) :
    taoSection7OffsetPrefix n (k+1) (oatGap (l+1) b :: w) =
      (y : ZMod (3^n)) ↔
    taoSection7OffsetPrefix n (k+1) (oatGap l b :: w) =
      ((2*y:ℕ) : ZMod (3^n)) := by
  rw [pepper_gap n k y (Nat.lt_succ_of_lt u),pepper_gap n k (2*y) u,
    show l+1-b=l-b+1 by omega,pow_succ (2:ZMod (3^n)),Nat.cast_mul,Nat.cast_ofNat,mul_assoc]

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma pepper_low (n k y l : ℕ) (w : List ℕ+) :
    taoSection7OffsetPrefix (n+1) (k+1) (oatGap (l+1) l :: w) =
      (y : ZMod (3^(n+1))) ↔
    y%3=2 ∧ taoSection7OffsetPrefix n k w = (inputAt y : ZMod (3^n)) := by
  rw [pepper_gap (n+1) k y (Nat.lt_succ_self _),show l.succ-l=1 by omega,
    pow_one,rye_residue,pepper_project]

noncomputable def pepperCount (j k y l : ℕ) :=
  ∑ w ∈ oatWords k l, if taoSection7OffsetPrefix (j+k) k w = (y : ZMod (3^(j+k)))
    then (1:ℝ) else 0

lemma pepper_count (j k y l : ℕ) :
    pepperCount j (k+1) y (l+1) = pepperCount j (k+1) (2*y) l +
      if y%3=2 then pepperCount j k (inputAt y) l else 0 := by
  rw [pepperCount,oat_prepend,sum_range_succ,pepperCount,oat_prepend]
  congr 1
  · refine sum_congr rfl fun b hb => sum_congr rfl fun w _ => ?_
    simp only [pepper_high _ k y (mem_range.mp hb) w]
  · have g (w : List ℕ+) :
        taoSection7OffsetPrefix (j+(k+1)) (k+1) (oatGap (l+1) l :: w) =
          (y : ZMod (3^(j+(k+1)))) ↔
        y%3=2 ∧ taoSection7OffsetPrefix (j+k) k w = (inputAt y : ZMod (3^(j+k))) :=
      pepper_low (j+k) k y l w
    by_cases h : y%3=2 <;> simp only [g,h,true_and,false_and,
      ite_true,ite_false,sum_const_zero,pepperCount]

lemma pepper_mass (j k y l : ℕ) :
    glazeMass (j+k) k l y = pepperCount j k y l / 2^l := by
  rw [oat_mass]
  rfl

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

/-- Use additive complements for the residue to avoid integer subtraction. -/
noncomputable def pepperStarts (j k y l a : ℕ) :=
  (((cacaoRow k y l).filter (fun x => 3^j ∣ x+a)).card:ℝ)

lemma pepper_starts (j k y l a : ℕ) :
    pepperStarts j (k+1) y (l+1) a = pepperStarts j (k+1) (2*y) l a +
      if y%3=2 then pepperStarts j k (inputAt y) l a else 0 := by
  rw [pepperStarts,cacao_last,filter_union]
  split
  · have d : Disjoint ((cacaoRow (k+1) (2*y) l).filter fun x => 3^j ∣ x+a)
        ((cacaoRow k (inputAt y) l).filter fun x => 3^j ∣ x+a) :=
      (cacao_separate k y l).mono (filter_subset ..) (filter_subset ..)
    rw [card_union_of_disjoint d,Nat.cast_add]
    rfl
  rw [filter_empty,union_empty,add_zero]
  rfl

lemma pepper_root (o : Odd y) (j l b : ℕ) :
    pepperCount j 0 (y+3^0*b) l = pepperStarts j 0 y l (2^l*b) := by
  cases l with
  | zero =>
    have u : oatWords 0 0 = {[]} := by
      ext w
      simp only [oat_mem,List.length_eq_zero_iff,mem_singleton]
      exact and_iff_left_of_imp (by rintro rfl;rfl)
    have v : cacaoRow 0 y 0 = {y} := by
      ext x
      rw [cacao_mem,mem_singleton]
      exact ⟨fun h => h.2.2,by rintro rfl;exact ⟨o,rfl,rfl⟩⟩
    rw [pepperCount,u,sum_singleton,pepperStarts,v,filter_singleton]
    simp only [pow_zero,one_mul,Nat.add_zero,taoSection7OffsetPrefix,range_zero,
      sum_empty,eq_comm (a:=(0:ZMod (3^j))),ZMod.natCast_eq_zero_iff]
    split <;> simp
  | succ l =>
    have u : oatWords 0 (l+1) = ∅ := by
      ext w
      simp only [oat_mem,List.length_eq_zero_iff,notMem_empty,iff_false]
      rintro ⟨rfl,g⟩
      change 0 = l+1 at g
      omega
    rw [pepperStarts,cacao_void,filter_empty,card_empty,Nat.cast_zero,
      pepperCount,u,sum_empty]

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma pepper_input (q : y%3=2) (k b : ℕ) :
    inputAt (y+3^(k+1)*b) = inputAt y + 3^k*(2*b) := by
  rw [pow_succ',mul_assoc, mul_left_comm _ 2]
  unfold inputAt
  omega

/-- At the finer modulus, every lift counts exactly one ternary
    progression in the set of actual input integers. -/
theorem pepper_exact (j k y l b : ℕ) (u : 0 < k ∨ Odd y) :
    pepperCount j k (y+3^k*b) l = pepperStarts j k y l (2^l*b) := by
  induction l generalizing k y b with
  | zero =>
    cases k with
    | zero => exact pepper_root (u.resolve_left (by omega)) ..
    | succ k =>
      simp only [pepperCount,oat_prepend,range_zero,sum_empty,pepperStarts,cacao_none,
        filter_empty,card_empty,Nat.cast_zero]
  | succ l ih =>
    cases k with
    | zero => exact pepper_root (u.resolve_left (by omega)) ..
    | succ k =>
      have g : (y+3^(k+1)*b)%3=y%3 := by rw [pow_succ',mul_assoc,Nat.add_mul_mod_self_left]
      rw [pepper_count,pepper_starts,g,
        show 2*(y+3^(k+1)*b)=2*y+3^(k+1)*(2*b) by ring,
        ih (k+1) (2*y) (2*b) (Or.inl (by omega)),pow_succ 2 l,mul_assoc (2^l)]
      split
      · next h =>
          rw [pepper_input h,ih k (inputAt y) (2*b) (Or.inr (Nat.odd_iff.mpr (by unfold inputAt;omega)))]
      rfl

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma pepper_permute (j l : ℕ) {f : ℕ → ℝ}
    (h : ∀ a, f (a%3^j) = f a) :
    ∑ a ∈ range (3^j), f (2^l*a) = ∑ a ∈ range (3^j), f a := by
  let p := fun a : ℕ => 2^l*a%3^j
  have v : Set.MapsTo p (↑(range (3^j)):Set ℕ) ↑(range (3^j)) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  have b : Set.InjOn p (↑(range (3^j)):Set ℕ) := by
    intro x u y w e
    have d : 2^l*x ≡ 2^l*y [MOD 3^j] := e
    have z := (by decide : Nat.Coprime 3 2).pow j l
    exact (Nat.ModEq.cancel_left_of_coprime z d).eq_of_lt_of_lt (mem_range.mp u) (mem_range.mp w)
  exact sum_nbij p (fun _ q => v q) b (surjOn_of_injOn_of_card_le p v b le_rfl)
    fun _ _ => (h _).symm

lemma pepper_mod (j k y l a : ℕ) :
    pepperStarts j k y l (a%3^j) = pepperStarts j k y l a := by
  have h (x : ℕ) : 3^j ∣ x+(a%3^j) ↔ 3^j ∣ x+a :=
    ((Nat.mod_modEq a (3^j)).add_left x).dvd_iff (dvd_refl _)
  simp only [pepperStarts,h]

lemma pepper_grid (f : ℕ → ℝ) (M N : ℕ) :
    ∑ x ∈ range (M*N), f x =
      ∑ y ∈ range M, ∑ b ∈ range N, f (y+M*b) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ,sum_add_distrib,add_comm (M*N)]

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma pepper_fiber (j k l : ℕ) (x : ZMod (3^(j+k))) :
    zmodPowFiberSum k (j+k) (glazeMass (j+k) k l) x =
      glazeMass k k l (taoZModThreeProjection (Nat.le_add_left k j) x) := by
  let p := taoZModThreeProjection (Nat.le_add_left k j)
  have e := glaze_words (j:=k) (le_refl l) (fun y : ZMod (3^(j+k)) =>
    if p y = p x then (1:ℝ) else 0)
  rw [oat_mass]
  refine Eq.trans ?_ (e.trans ?_)
  · unfold zmodPowFiberSum
    refine sum_congr rfl fun y _ => ?_
    simp only [zmodSameResidueModPow_iff_projection_eq (Nat.le_add_left k j),p,
      mul_ite,mul_one,mul_zero]
  · apply congrArg (fun z : ℝ => z/2^l)
    refine sum_congr rfl fun w _ => ?_
    simp only [p,pepper_project]

noncomputable def pepperPrice (j k l : ℕ) (x : ZMod (3^(j+k))) :=
  glazeMass (j+k) k l x - zmodPowFiberAverageScale k (j+k) *
    zmodPowFiberSum k (j+k) (glazeMass (j+k) k l) x

noncomputable def pepperError (j k y l a : ℕ) :=
  (3:ℝ)^k*(pepperStarts j k y l a/2^l)-oatMass k y l/3^j

noncomputable def pepperTV (j k y l : ℕ) :=
  ∑ a ∈ range (3^j), |pepperError j k y l a|

lemma pepper_nonneg (j k y l : ℕ) : 0 ≤ pepperTV j k y l :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma pepper_price (j k y l b : ℕ) (u : 0 < k ∨ Odd y) :
    (3:ℝ)^k*pepperPrice j k l (↑(y+3^k*b:ℕ)) = pepperError j k y l (2^l*b) := by
  rw [pepperPrice,pepper_fiber,map_natCast,pepper_mass,pepper_exact j k y l b u,
    pepperError,zmodPowFiberAverageScale,oatMass]
  have e : ((y+3^k*b:ℕ):ZMod (3^k)) = y := by
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]
  rw [e]
  push_cast
  field_simp
  ring

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma pepper_lift (j k y l : ℕ) (u : 0 < k ∨ Odd y) :
    pepperTV j k y l =
      (3:ℝ)^k * ∑ b ∈ range (3^j), |pepperPrice j k l (↑(y+3^k*b:ℕ))| := by
  have v (a : ℕ) : |pepperError j k y l (a%3^j)| = |pepperError j k y l a| := by
    rw [pepperError,pepper_mod]
    rfl
  rw [pepperTV,← pepper_permute j l v,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← pepper_price j k y l b u,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (3:ℝ)^k)]

/-- An entire period of the actual start discrepancy is exactly the
    finer trit oscillation, on every cost layer separately. -/
theorem pepper_slab (p : 0 < k) (j l s : ℕ) :
    (∑ y ∈ range (3^k), pepperTV j k (s+y) l) =
      (3:ℝ)^k * taoZModPowOscillation k (j+k) (glazeMass (j+k) k l) := by
  let f := fun x : ZMod (3^(j+k)) => |pepperPrice j k l x|
  have e : (∑ i ∈ range (3^(j+k)), f (s+i)) =
      taoZModPowOscillation k (j+k) (glazeMass (j+k) k l) :=
    (sum_range_zmod (j+k) (fun x => f (s+x))).trans
      (Equiv.sum_comp (Equiv.addLeft (s:ZMod (3^(j+k)))) f)
  have r : 3^(j+k)=3^k*3^j := by rw [pow_add,mul_comm]
  have g : ∀ M N : ℕ, 3^(j+k)=M*N →
      (∑ i ∈ range (3^(j+k)), f (s+i)) =
      ∑ y ∈ range M, ∑ b ∈ range N, f (s+↑(y+M*b:ℕ)) := by
    intro M N o
    exact (congrArg (fun z : ℕ => ∑ i ∈ range z, f (s+i)) o).trans
      (pepper_grid (fun i : ℕ => f (s+i)) M N)
  have h (y : ℕ) := pepper_lift j k (s+y) l (Or.inl p)
  simp_rw [h]
  rw [← mul_sum,← e,g _ _ r]
  simp only [f,Nat.cast_add,add_assoc]

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma pepper_zero (j k y : ℕ) : pepperTV j (k+1) y 0 = 0 := by
  simp [pepperTV,pepperError,pepperStarts,cacao_none,rye_empty]

lemma pepper_transfer (j k y l a : ℕ) :
    pepperError j (k+1) y (l+1) a = pepperError j (k+1) (2*y) l a / 2 +
      if y%3=2 then 3/2*pepperError j k (inputAt y) l a else 0 := by
  simp only [pepperError,pepper_starts,rye_step,pow_succ]
  split <;> ring

lemma pepper_point (j k y l a : ℕ) :
    |pepperError j (k+1) y (l+1) a| ≤ |pepperError j (k+1) (2*y) l a| / 2 +
      if y%3=2 then 3/2*|pepperError j k (inputAt y) l a| else 0 := by
  rw [pepper_transfer]
  refine (abs_add_le ..).trans_eq ?_
  split <;> simp only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),abs_zero]

lemma pepper_recurrence (j k y l : ℕ) :
    pepperTV j (k+1) y (l+1) ≤ pepperTV j (k+1) (2*y) l / 2 +
      if y%3=2 then 3/2*pepperTV j k (inputAt y) l else 0 := by
  refine (sum_le_sum (s:=range (3^j)) (fun a _ => pepper_point j k y l a)).trans_eq ?_
  split <;> simp only [sum_add_distrib,← sum_div,← mul_sum,sum_const_zero,pepperTV]

lemma pepper_crude (p : 0 < k) (j l s : ℕ) :
    (∑ y ∈ range (3^k), pepperTV j k (s+y) l) ≤ (3:ℝ)^k*(2*oatLaw k l) := by
  rw [pepper_slab p]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (taoZModPowOscillation_le_two_mul_sum_abs (Nat.le_add_left k j) _).trans_eq ?_
  have h (x : ZMod (3^(j+k))) : 0 ≤ glazeMass (j+k) k l x := taoGatedSubmass_nonneg ..
  simp only [abs_of_nonneg (h _),oat_law]

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

/-- The extra term in the denominator discounts paths issuing from
    a scale much smaller than the selected input scale. -/
noncomputable def pepperDen (m k y l : ℕ) : ℝ :=
  y+(3:ℝ)^k * 2^(10*m) / 2^l

lemma pepper_pos (m k y l : ℕ) : 0 < pepperDen m k y l := by
  unfold pepperDen
  positivity

lemma pepper_denom (m k y l : ℕ) :
    (y:ℝ) ≤ pepperDen m k y l :=
  le_add_of_nonneg_right (by positivity)

lemma pepper_even (m k y l : ℕ) :
    pepperDen m k (2*y) l = 2*pepperDen m k y (l+1) := by
  rw [pepperDen,pepperDen,pow_succ 2 l]
  push_cast
  ring

lemma pepper_odd (q : 2*y=3*x+1) (m k l : ℕ) :
    3*pepperDen m k x l ≤ 2*pepperDen m (k+1) y (l+1) := by
  have g : (2:ℝ)*y = 3*x+1 := by exact_mod_cast q
  rw [pepperDen,pepperDen,pow_succ 2 l,pow_succ 3 k]
  have e : 2*((3:ℝ)^k*3*2^(10*m)/(2^l*2)) = 3*((3:ℝ)^k*2^(10*m)/2^l) := by ring
  linarith only [g,e]

noncomputable def pepperCell (m j k y l : ℕ) :=
  pepperTV j k y l / pepperDen m k y l

lemma pepper_cell_nn (m j k y l : ℕ) : 0 ≤ pepperCell m j k y l :=
  div_nonneg (pepper_nonneg ..) (pepper_pos ..).le

lemma pepper_cell (m j k y l : ℕ) :
    pepperCell m j (k+1) y (l+1) ≤ pepperCell m j (k+1) (2*y) l +
      if y%3=2 then pepperCell m j k (inputAt y) l else 0 := by
  refine (div_le_div_of_nonneg_right (pepper_recurrence j k y l) (pepper_pos m (k+1) y (l+1)).le).trans ?_
  rw [add_div,← div_mul_eq_div_div,pepperCell,pepper_even]
  refine add_le_add le_rfl ?_
  split
  · next h =>
      have g := pepper_odd (input_relation h).1 m k l
      rw [pepperCell,div_le_div_iff₀ (pepper_pos ..) (pepper_pos ..)]
      have b := mul_le_mul_of_nonneg_left g (pepper_nonneg j k (inputAt y) l)
      linarith only [b]
  rw [zero_div]

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

noncomputable def pepperRow (m j k t y : ℕ) :=
  ∑ l ∈ range t, pepperCell m j k y l

noncomputable def pepperOdd (m j k t y : ℕ) :=
  if Odd y then pepperRow m j k t y else 0

noncomputable def pepperNet (m j k t y : ℕ) :=
  pepperRow m j k t y - pepperRow m j k t (2*y)

lemma pepper_row_nn (m j k t y : ℕ) : 0 ≤ pepperRow m j k t y :=
  sum_nonneg fun _ _ => pepper_cell_nn ..

lemma pepper_odd_nn (m j k t y : ℕ) : 0 ≤ pepperOdd m j k t y := by
  unfold pepperOdd
  split
  · exact pepper_row_nn ..
  exact le_rfl

lemma pepper_shift (m j k t y : ℕ) :
    pepperRow m j (k+1) t y ≤ ∑ l ∈ range t, pepperCell m j (k+1) y (l+1) := by
  have g := (sum_range_succ (pepperCell m j (k+1) y) t).symm.trans
    (sum_range_succ' (pepperCell m j (k+1) y) t)
  rw [show pepperCell m j (k+1) y 0 = 0 by rw [pepperCell,pepper_zero,zero_div],add_zero] at g
  exact (le_add_of_nonneg_right (pepper_cell_nn m j (k+1) y t)).trans_eq g

lemma pepper_line (m j k t y : ℕ) : pepperNet m j (k+1) t y ≤
    if y%3=2 then pepperRow m j k t (inputAt y) else 0 := by
  rw [pepperNet,sub_le_iff_le_add,add_comm _ (pepperRow m j (k+1) t (2*y))]
  refine (pepper_shift m j k t y).trans ?_
  refine le_trans (sum_le_sum (s:=range t) (fun l _ => pepper_cell m j k y l)) ?_
  rw [sum_add_distrib]
  by_cases q : y%3=2
  · simp only [ite_eq_left q,pepperRow,le_refl]
  simp only [ite_eq_right q,pepperRow,sum_const_zero,le_refl]

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma pepper_triple (m j k t b : ℕ) :
    pepperNet m j (k+1) t (3*b) + pepperNet m j (k+1) t (3*b+1) +
      pepperNet m j (k+1) t (3*b+2) ≤
      pepperOdd m j k t (2*b)+pepperOdd m j k t (2*b+1) := by
  refine (add_le_add (add_le_add (pepper_line m j k t (3*b)) (pepper_line m j k t (3*b+1)))
    (pepper_line m j k t (3*b+2))).trans_eq ?_
  have h : ¬Odd (2*b) := Nat.not_odd_iff_even.mpr ⟨b,by omega⟩
  have e : inputAt (3*b+2) = 2*b+1 := by unfold inputAt;omega
  rw [ite_eq_right (by omega : ¬3*b%3=2),ite_eq_right (by omega : ¬(3*b+1)%3=2),
    ite_eq_left (by omega : (3*b+2)%3=2),e]
  simp only [pepperOdd,ite_eq_right h,ite_eq_left (odd_two_mul_add_one b),zero_add]

noncomputable def pepperEnergy (m j k t : ℕ) :=
  ∑ y ∈ range (2*3^k), pepperOdd m j k t y

lemma pepper_advance (m j k t : ℕ) :
    (∑ y ∈ range (3^(k+1)), pepperNet m j (k+1) t y) ≤ pepperEnergy m j k t := by
  rw [pepperEnergy,pow_succ' 3 k,sum_three_mul,sum_two_mul]
  exact sum_le_sum fun b _ => pepper_triple m j k t b

lemma pepper_strip (m j k t M : ℕ) :
    (∑ y ∈ range (2*M), pepperOdd m j k t y) -
      (∑ y ∈ range M, pepperNet m j k t y) =
      ∑ y ∈ Ico M (2*M), pepperRow m j k t y := by
  have e : (∑ y ∈ range (2*M), pepperOdd m j k t y) +
      ∑ y ∈ range M, pepperRow m j k t (2*y) =
      ∑ y ∈ range (2*M), pepperRow m j k t y := by
    rw [sum_two_mul,sum_two_mul,← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    have h : ¬Odd (2*b) := Nat.not_odd_iff_even.mpr ⟨b,by omega⟩
    rw [pepperOdd,pepperOdd,ite_eq_right h,ite_eq_left (odd_two_mul_add_one b),zero_add,add_comm]
  rw [sum_Ico_eq_sub _ (by omega : M ≤ 2*M)]
  simp only [pepperNet,sum_sub_distrib]
  linarith only [e]

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma pepper_edge (p : 0 < k) (m j t : ℕ) :
    (∑ y ∈ Ico (3^k) (2*3^k), pepperRow m j k t y) ≤
      ∑ l ∈ range t, taoZModPowOscillation k (j+k) (glazeMass (j+k) k l) := by
  rw [sum_Ico_eq_sum_range,show 2*3^k-3^k=3^k by omega]
  unfold pepperRow
  rw [sum_comm]
  refine sum_le_sum fun l _ => ?_
  have h (y : ℕ) : (3:ℝ)^k ≤ pepperDen m k (3^k+y) l := by
    refine le_trans ?_ (pepper_denom ..)
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
    exact le_add_of_nonneg_right (by positivity)
  refine (sum_le_sum (s:=range (3^k)) (fun y _ =>
    div_le_div_of_nonneg_left (pepper_nonneg j k (3^k+y) l) (by positivity) (h y))).trans_eq ?_
  rw [← sum_div,pepper_slab p,mul_div_cancel_left₀ _ (by positivity)]

lemma pepper_budget (m j k t : ℕ) :
    pepperEnergy m j (k+1) t ≤ pepperEnergy m j k t +
      ∑ l ∈ range t, taoZModPowOscillation (k+1) (j+(k+1)) (glazeMass (j+(k+1)) (k+1) l) := by
  have g : pepperEnergy m j (k+1) t - (∑ y ∈ range (3^(k+1)), pepperNet m j (k+1) t y) ≤
      ∑ l ∈ range t, taoZModPowOscillation (k+1) (j+(k+1)) (glazeMass (j+(k+1)) (k+1) l) := by
    rw [pepperEnergy,pepper_strip]
    exact pepper_edge (by omega) m j t
  linarith only [g,pepper_advance m j k t]

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma pepper_seed_low (m : ℕ) (u : l ≤ 8*m) :
    (2:ℝ)^l/((3:ℝ)^m * 2^(10*m)) ≤ ((3/4:ℝ)^8)^m := by
  refine (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) u) (by positivity)).trans ?_
  rw [pow_mul,pow_mul,← mul_pow,← div_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

lemma pepper_seed (p : 0 < y) (m l : ℕ) :
    1 / pepperDen m m y l ≤ ((3/4:ℝ)^8)^m * (4/3)^l := by
  rcases le_total l (8*m) with u|u
  · have g : (3:ℝ)^m*2^(10*m)/2^l ≤ pepperDen m m y l :=
      le_add_of_nonneg_left (Nat.cast_nonneg _)
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) g).trans ?_
    rw [div_div_eq_mul_div,one_mul]
    exact (pepper_seed_low m u).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have g : 1 ≤ pepperDen m m y l := (show (1:ℝ) ≤ y by exact_mod_cast p).trans (pepper_denom ..)
  refine (one_div_le_one_div_of_le (by norm_num) g).trans ?_
  rw [div_one]
  have v : ((3/4:ℝ)^8)^m*(4/3)^(8*m) = 1 := by
    rw [pow_mul,← mul_pow,← mul_pow]
    norm_num
  exact v.ge.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) u) (by positivity))

lemma pepper_weighted (p : 0 < y) (m j l : ℕ) :
    pepperCell m j m y l ≤ ((3/4:ℝ)^8)^m * ((4/3)^l * pepperTV j m y l) := by
  rw [pepperCell,div_eq_mul_one_div,mul_comm _ (1/_),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pepper_seed p m l) (pepper_nonneg ..)

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma pepper_double (p : 0 < m) (j l : ℕ) :
    (∑ y ∈ range (2*3^m), pepperTV j m y l) ≤ 4*3^m*oatLaw m l := by
  have a := pepper_crude p j l 0
  simp only [zero_add] at a
  rw [two_mul,sum_range_add]
  exact (add_le_add a (pepper_crude p j l (3^m))).trans_eq (by ring)

lemma pepper_rough (p : 0 < m) (j t : ℕ) :
    (∑ y ∈ range (2*3^m), ∑ l ∈ range t, (4/3:ℝ)^l*pepperTV j m y l) ≤
      4*3^m*2^m := by
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (oat_moment m t) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (pepper_double p j l) (by positivity)

theorem pepper_first (p : 0 < m) (j t : ℕ) :
    pepperEnergy m j m t ≤ 4*(2/3:ℝ)^m := by
  have h (y : ℕ) : pepperOdd m j m t y ≤ ((3/4:ℝ)^8)^m *
      ∑ l ∈ range t, (4/3:ℝ)^l*pepperTV j m y l := by
    rw [pepperOdd,mul_sum]
    split
    · next a => exact sum_le_sum fun l _ => pepper_weighted a.pos m j l
    exact sum_nonneg fun l _ => mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (pepper_nonneg ..))
  refine (sum_le_sum (s:=range (2*3^m)) fun y _ => h y).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (pepper_rough p j t) (by positivity)).trans ?_
  rw [mul_assoc (4:ℝ),mul_left_comm _ (4:ℝ),← mul_pow,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by norm_num)

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma pepper_late {A B : ℕ} (p : 0 < m) (q : m ≤ k) (v : B*j ≤ m)
    (u : 0 < C)
    (h : ∀ n k l : ℕ, 1 ≤ n → k ≤ n → B*(n-k) ≤ n →
      taoZModPowOscillation k n (glazeMass n k l) ≤ C/(n:ℝ)^A) (t : ℕ) :
    (∑ l ∈ range t, taoZModPowOscillation k (j+k) (glazeMass (j+k) k l)) ≤
      t*(C/(m:ℝ)^A) := by
  refine (sum_le_sum (g:=fun _ => C/(m:ℝ)^A) ?_).trans_eq ?_
  · intro l _
    refine (h (j+k) k l (by omega) (by omega)
      (by rw [Nat.add_sub_cancel];omega)).trans ?_
    exact div_le_div_of_nonneg_left u.le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show m ≤ j+k by omega)) _)
  rw [sum_const,card_range,nsmul_eq_mul]

/-- At scale 2^(10m) the initial cost is exponentially small. Each
    subsequent period costs at most an arbitrary inverse power of m. -/
theorem pepper_power (A : ℕ) :
    ∃ B : ℕ, ∃ C : ℝ, 0 < B ∧ 0 < C ∧ ∀ m j k t : ℕ, 0 < m → m ≤ k →
      B*j ≤ m → pepperEnergy m j k t ≤ 4*(2/3:ℝ)^m + k*(t*(C/(m:ℝ)^A)) := by
  obtain ⟨B,C,b,c,h⟩ := glaze_all A
  refine ⟨B,C,b,c,?_⟩
  intro m j k t p q v
  induction k, q using Nat.le_induction with
  | base => exact (pepper_first p j t).trans (le_add_of_nonneg_right (by positivity))
  | succ k h' ih =>
    refine (pepper_budget m j k t).trans ?_
    refine (add_le_add ih (pepper_late p (Nat.le_succ_of_le h') v c h t)).trans_eq ?_
    rw [Nat.cast_succ,add_mul,one_mul,add_assoc]

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

noncomputable def pepperBill (m j k y l : ℕ) :=
  if Odd y ∧ 3^k*2^(10*m) ≤ 2^l*y then pepperTV j k y l / y else 0

noncomputable def pepperTotal (m j k t : ℕ) :=
  ∑ y ∈ range (2*3^k), ∑ l ∈ range t, pepperBill m j k y l

lemma pepper_bill_nn (m j k y l : ℕ) : 0 ≤ pepperBill m j k y l := by
  rw [pepperBill]
  split
  · exact div_nonneg (pepper_nonneg ..) (by positivity)
  exact le_rfl

lemma pepper_bill (m j k y l : ℕ) : pepperBill m j k y l ≤ 2*pepperCell m j k y l := by
  rw [pepperBill]
  split
  · next h =>
      have u : 0 < (y:ℝ) := by exact_mod_cast h.1.pos
      have g : (3:ℝ)^k*2^(10*m) ≤ 2^l*y := by exact_mod_cast h.2
      have v : pepperDen m k y l ≤ 2*y := by
        rw [pepperDen,two_mul]
        exact add_le_add le_rfl ((div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm (y:ℝ)]))
      rw [pepperCell,← mul_div_assoc,div_le_div_iff₀ u (pepper_pos ..)]
      exact (mul_le_mul_of_nonneg_left v (pepper_nonneg j k y l)).trans_eq (by ring)
  exact mul_nonneg (by norm_num) (pepper_cell_nn ..)

lemma pepper_total (m j k t : ℕ) :
    pepperTotal m j k t ≤ 2*pepperEnergy m j k t := by
  rw [pepperTotal,pepperEnergy,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [pepperOdd]
  split
  · rw [pepperRow,mul_sum]
    exact sum_le_sum fun l _ => pepper_bill ..
  next h => simp [pepperBill,h]

/-- Joint harmonic estimate, summing over every residue, odd output
    in one period and any finite cost range simultaneously. -/
theorem pepper_joint (A : ℕ) :
    ∃ B : ℕ, ∃ C : ℝ, 0 < B ∧ 0 < C ∧ ∀ m j k t : ℕ, 0 < m → m ≤ k →
      B*j ≤ m → pepperTotal m j k t ≤ 8*(2/3:ℝ)^m + 2*k*t*(C/(m:ℝ)^A) := by
  obtain ⟨B,C,b,c,h⟩ := pepper_power A
  refine ⟨B,C,b,c,?_⟩
  intro m j k t p q v
  exact (pepper_total ..).trans
    ((mul_le_mul_of_nonneg_left (h m j k t p q v) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

/-- A summable majorant independent of the cost cutoff, after
    multiplying the oscillation by any fixed power of depth. -/
noncomputable def pepperPriceAt (j k t : ℕ) :=
  ∑ l ∈ range t, taoZModPowOscillation k (j+k) (glazeMass (j+k) k l)

lemma pepper_osc_tail (j k t : ℕ) :
    (∑ l ∈ Ico (4*k) t, taoZModPowOscillation k (j+k) (glazeMass (j+k) k l)) ≤
      2*(81/128:ℝ)^k := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (oat_cost_tail k t) (by norm_num : (0:ℝ)≤2))
  rw [mul_sum]
  refine sum_le_sum fun l _ =>
    (taoZModPowOscillation_le_two_mul_sum_abs (Nat.le_add_left k j) _).trans_eq ?_
  have h (x : ZMod (3^(j+k))) : 0 ≤ glazeMass (j+k) k l x := taoGatedSubmass_nonneg ..
  simp only [abs_of_nonneg (h _),oat_law]

theorem pepper_rate (A : ℕ) :
    ∃ B : ℕ, ∃ E : ℕ → ℝ, 0 < B ∧ Summable E ∧ (∀ k, 0 ≤ E k) ∧
      ∀ j k t : ℕ, 0 < k → B*j ≤ k → (k:ℝ)^A * pepperPriceAt j k t ≤ E k := by
  obtain ⟨B,C,b,c,h⟩ := glaze_all (A+3)
  let E := fun k : ℕ => 4*C*(1/(k:ℝ)^2) + 2*((k:ℝ)^A*(81/128:ℝ)^k)
  have v : Summable E :=
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (4*C)).add
      ((summable_pow_mul_geometric_of_norm_lt_one A
        (show ‖(81/128:ℝ)‖ < 1 by norm_num)).mul_left 2)
  refine ⟨B,E,b,v,fun k => by dsimp [E];positivity,?_⟩
  intro j k t p r
  let s := min t (4*k)
  have e : Ico s t = Ico (4*k) t := by ext l;simp only [mem_Ico,s];omega
  rw [pepperPriceAt,← sum_range_add_sum_Ico _ (show s ≤ t from min_le_left ..),e,mul_add]
  refine add_le_add ?_ ?_
  · have u := pepper_late p le_rfl r c h s
    have d : (s:ℝ) ≤ 4*k := by exact_mod_cast (show s ≤ 4*k from min_le_right ..)
    refine (mul_le_mul_of_nonneg_left
      (u.trans (mul_le_mul_of_nonneg_right d (by positivity))) (by positivity)).trans_eq ?_
    have w : (k:ℝ) ≠ 0 := by positivity
    rw [pow_add]
    field_simp
  refine (mul_le_mul_of_nonneg_left (pepper_osc_tail j k t) (by positivity : 0 ≤ (k:ℝ)^A)).trans_eq ?_
  ring

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma pepper_forced (q : y < 2*3^k)
    (u : 3^k*2^(10*m) ≤ 2^l*y) : 8*m ≤ l := by
  by_contra! h
  have v : (2:ℕ)^l*2 ≤ 2^(10*m) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have f := Nat.mul_lt_mul_of_pos_left q (Nat.two_pow_pos l)
  have g : (2:ℕ)^l*(2*3^k) ≤ 3^k*2^(10*m) := by
    rw [← mul_assoc,mul_comm]
    exact Nat.mul_le_mul_left _ v
  exact f.not_ge (g.trans u)

lemma pepper_small (q : y < 2*3^k) (j l : ℕ) :
    pepperBill m j k y l ≤ ((3/4:ℝ)^8)^m * ((4/3)^l * pepperTV j k y l) := by
  rw [pepperBill]
  split
  · next a =>
      have h := pepper_forced q a.2
      have v : ((3/4:ℝ)^8)^m*(4/3)^(8*m) = 1 := by
        rw [pow_mul,← mul_pow,← mul_pow]
        norm_num
      rw [← mul_assoc]
      refine (div_le_self (pepper_nonneg ..)
        (by exact_mod_cast a.1.pos : (1:ℝ) ≤ y)).trans ?_
      exact le_mul_of_one_le_left (pepper_nonneg ..)
        (v.ge.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by positivity)))
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (pepper_nonneg ..))

lemma pepper_short (p : 0 < k) (v : k ≤ m) (j t : ℕ) :
    pepperTotal m j k t ≤ 4*(2/3:ℝ)^m := by
  have e : (4:ℝ)*3^k*2^k ≤ 4*3^m*2^m := by gcongr <;> norm_num
  have h := (pepper_rough p j t).trans e
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ ((3/4:ℝ)^8)^m)).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun y u => ?_
    rw [mul_sum]
    exact sum_le_sum fun l _ => pepper_small (mem_range.mp u) j l
  rw [mul_assoc (4:ℝ),mul_left_comm _ (4:ℝ),← mul_pow,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by norm_num)

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma pepper_price_nn (j k t : ℕ) : 0 ≤ pepperPriceAt j k t := by
  refine sum_nonneg fun l _ => ?_
  unfold taoZModPowOscillation
  exact sum_nonneg fun _ _ => abs_nonneg _

lemma pepper_rise (A : ℕ) {B : ℕ} {E : ℕ → ℝ}
    (h : ∀ j k t : ℕ, 0 < k → B*j ≤ k → (k:ℝ)^A * pepperPriceAt j k t ≤ E k)
    (p : 0 < m) (q : m ≤ k) (v : B*j ≤ m) (t : ℕ) :
    (m:ℝ)^A * pepperEnergy m j k t ≤ 4*((m:ℝ)^A*(2/3:ℝ)^m) +
      ∑ i ∈ Ico m k, E (i+1) := by
  induction k, q using Nat.le_induction with
  | base =>
    rw [Ico_self,sum_empty,add_zero,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (pepper_first p j t) (by positivity)
  | succ k q ih =>
    have e : (m:ℝ)^A*pepperPriceAt j (k+1) t ≤ E (k+1) :=
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (show (m:ℝ) ≤ ↑(k+1) by exact_mod_cast (show m ≤ k+1 by omega)) A)
        (pepper_price_nn j (k+1) t)).trans (h j (k+1) t (by omega) (by omega))
    rw [sum_Ico_succ_top q,← add_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (pepper_budget m j k t) (by positivity)) ?_
    rw [mul_add]
    exact add_le_add ih e

lemma pepper_uniform_energy (A : ℕ) :
    ∃ B : ℕ, ∃ C : ℝ, 0 < B ∧ 0 < C ∧ ∀ m j k t : ℕ, 0 < m → m ≤ k →
      B*j ≤ m → (m:ℝ)^A * pepperEnergy m j k t ≤ C := by
  obtain ⟨B,E,b,u,v,h⟩ := pepper_rate A
  let G := fun n : ℕ => (n:ℝ)^A*(2/3:ℝ)^n
  have g : Summable G := summable_pow_mul_geometric_of_norm_lt_one A
    (show ‖(2/3:ℝ)‖ < 1 by norm_num)
  have w : ∀ n : ℕ, 0 ≤ G n := fun n => by unfold G;positivity
  have s : Summable (fun k => E (k+1)) := (summable_nat_add_iff 1).mpr u
  have e : 0 ≤ ∑' n, G n := tsum_nonneg w
  have z : 0 ≤ ∑' k, E (k+1) := tsum_nonneg (fun k : ℕ => v (k+1))
  refine ⟨B,4*(∑' n, G n)+(∑' k, E (k+1))+1,b,by positivity,?_⟩
  intro m j k t p q r
  refine (pepper_rise A h p q r t).trans ((add_le_add ?_ ?_).trans
    (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)))
  · exact mul_le_mul_of_nonneg_left (g.le_tsum m (fun n _ => w n)) (by norm_num)
  exact s.sum_le_tsum _ (fun i _ => v (i+1))

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

/-- Uniform in every positive depth and every cost cutoff. The sum
    over costs and odd integer outputs in one period of the absolute
    start-residue error, divided by y, loses an arbitrary power of the
    logarithm of the starting scale. -/
theorem pepper_uniform (A : ℕ) :
    ∃ B : ℕ, ∃ C : ℝ, 0 < B ∧ 0 < C ∧ ∀ m j k t : ℕ, 0 < m → 0 < k →
      B*j ≤ m → (m:ℝ)^A * pepperTotal m j k t ≤ C := by
  obtain ⟨B,C,b,c,h⟩ := pepper_uniform_energy A
  let G := fun n : ℕ => (n:ℝ)^A*(2/3:ℝ)^n
  have g : Summable G := summable_pow_mul_geometric_of_norm_lt_one A
    (show ‖(2/3:ℝ)‖ < 1 by norm_num)
  have w : ∀ n : ℕ, 0 ≤ G n := fun n => by unfold G;positivity
  have e : 0 ≤ ∑' n, G n := tsum_nonneg w
  refine ⟨B,2*C+4*(∑' n, G n),b,by positivity,?_⟩
  intro m j k t p q r
  rcases le_total m k with v|v
  · refine (mul_le_mul_of_nonneg_left (pepper_total ..) (by positivity)).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (h m j k t p v r) (by norm_num)).trans
      (le_add_of_nonneg_right (by positivity))
  refine (mul_le_mul_of_nonneg_left (pepper_short q v j t) (by positivity)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (g.le_tsum m (fun n _ => w n)) (by norm_num : (0:ℝ) ≤ 4)).trans
    (le_add_of_nonneg_left (by positivity))

lemma pepper_one_layer (p : Odd y) (q : y < 2*3^k)
    (u : 3^k*2^(10*m) ≤ 2^l*y) (j : ℕ) :
    pepperTV j k y l / y ≤ pepperTotal m j k (l+1) := by
  have h : pepperBill m j k y l = pepperTV j k y l / y :=
    ite_eq_left (And.intro p u)
  rw [← h]
  refine (single_le_sum (f:=pepperBill m j k y) (fun _ _ => pepper_bill_nn ..)
    (mem_range.mpr (Nat.lt_succ_self _))).trans ?_
  exact single_le_sum (f:=fun a => ∑ i ∈ range (l+1), pepperBill m j k a i)
    (fun a _ => sum_nonneg fun i _ => pepper_bill_nn ..) (mem_range.mpr q)

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma pepper_cone (u : 128*m ≤ k) (v : 5*k ≤ 3*l) :
    3^k*2^(10*m) ≤ 2^l := by
  have g : (27:ℕ)^k * (2^30)^m ≤ 32^k := by
    clear v
    induction k, u using Nat.le_induction with
    | base =>
      rw [pow_mul,pow_mul,← mul_pow]
      exact Nat.pow_le_pow_left (by norm_num) _
    | succ k h ih =>
      rw [pow_succ',pow_succ' 32 k,mul_assoc]
      exact Nat.mul_le_mul (by decide) ih
  have e : (3^k*2^(10*m):ℕ)^3 ≤ (2^l)^3 := by
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm k 3,mul_comm l 3,
      show 10*m*3=30*m by omega,pow_mul 3,pow_mul 2 30]
    refine g.trans ?_
    rw [show (32:ℕ)=2^5 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) v
  exact le_of_not_gt fun h => e.not_gt (Nat.pow_lt_pow_left h (by decide))

noncomputable def pepperHigh (j k t : ℕ) :=
  ∑ y ∈ range (2*3^k), ∑ l ∈ range t,
    if Odd y ∧ 5*k ≤ 3*l then pepperTV j k y l / y else 0

lemma pepper_high_le (u : 128*m ≤ k) (j t : ℕ) :
    pepperHigh j k t ≤ pepperTotal m j k t := by
  refine sum_le_sum fun y _ => sum_le_sum fun l _ => ?_
  split
  · next h =>
      have q := (pepper_cone u h.2).trans (Nat.le_mul_of_pos_right _ h.1.pos)
      rw [pepperBill,ite_eq_left (And.intro h.1 q)]
  exact pepper_bill_nn ..

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

/-- Every upper cost simultaneously. The number of ternary digits
    may grow linearly in the depth. The bound is on the harmonic
    sum over odd outputs in a complete period. -/
theorem pepper_layers (A : ℕ) :
    ∃ B : ℕ, ∃ C : ℝ, 0 < B ∧ 0 < C ∧ ∀ j k t : ℕ,
      128 ≤ k → B*j ≤ k → (k:ℝ)^A * pepperHigh j k t ≤ C := by
  obtain ⟨B,C,b,c,h⟩ := pepper_uniform A
  refine ⟨128*B,256^A*C,by positivity,by positivity,?_⟩
  intro j k t u v
  let m := k/128
  have p : 0 < m := by unfold m;omega
  have q : 128*m ≤ k := by unfold m;omega
  rw [mul_assoc] at v
  have r : B*j ≤ m := by unfold m;omega
  have d : (k:ℝ) ≤ 256*m := by exact_mod_cast (show k ≤ 256*m by unfold m;omega)
  have f : 0 ≤ pepperTotal m j k t :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => pepper_bill_nn ..
  refine (mul_le_mul_of_nonneg_left (pepper_high_le q j t) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) d A) f).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h m j k t p (by omega) r) (by positivity)

lemma pepper_item (j k y l : ℕ) (o : Odd y) (q : y < 2*3^k) (v : 5*k ≤ 3*l) :
    pepperTV j k y l / y ≤ pepperHigh j k (l+1) := by
  let f := fun y l : ℕ => if Odd y ∧ 5*k ≤ 3*l then pepperTV j k y l / y else 0
  have p (a b : ℕ) : 0 ≤ f a b := by
    unfold f
    split
    · exact div_nonneg (pepper_nonneg ..) (by positivity)
    exact le_rfl
  have e : f y l = pepperTV j k y l / y := ite_eq_left (And.intro o v)
  rw [← e]
  refine (single_le_sum (f:=f y) (fun _ _ => p ..) (mem_range.mpr (Nat.lt_succ_self _))).trans ?_
  exact single_le_sum (f:=fun a => ∑ i ∈ range (l+1), f a i)
    (fun a _ => sum_nonneg fun i _ => p a i) (mem_range.mpr q)

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

/-- L1 distance from the uniform residue law when the exact layer
    is nonempty. -/
noncomputable def pepperDistance (j k y l : ℕ) :=
  ∑ a ∈ range (3^j),
    |pepperStarts j k y l a / ryeCount k y l - 1/(3:ℝ)^j|

lemma pepper_distance_nn (j k y l : ℕ) : 0 ≤ pepperDistance j k y l :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma pepper_scale (p : 0 < oatMass k y l) (j : ℕ) :
    pepperTV j k y l = oatMass k y l * pepperDistance j k y l := by
  have g : ryeCount k y l ≠ 0 := by
    intro e
    rw [rye_probability,e,zero_div,mul_zero] at p
    exact p.false
  rw [pepperTV,pepperDistance,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← abs_of_pos p,← abs_mul]
  congr 1
  rw [pepperError,rye_probability]
  field_simp

lemma pepper_floor (o : Odd y) (u : ¬3 ∣ y) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ (n:ℝ)*oatMass n y (2*n) := by
  obtain ⟨C,c,d⟩ := unit_trace_floor
  have h := (anise_trace o.pos).eventually (lt_mem_nhds ((half_lt_self c).trans_le (d y u)))
  refine ⟨C/256,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n a v
  rw [← anise_identity,lt_div_iff₀ (fir_center_pos n)] at a
  have r := fir_center_bound (a:=n) v (by nlinarith)
  have f := mul_le_mul_of_nonneg_left r c.le
  have g := mul_le_mul_of_nonneg_left a.le (Nat.cast_nonneg (α:=ℝ) n)
  linarith only [f,g]

end CollatzConjecture.Ceiling.ExactRowResidues

namespace CollatzConjecture.Ceiling.ExactRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma pepper_inside (y : ℕ) : ∀ᶠ n : ℕ in atTop, y < 2*3^n := by
  filter_upwards [eventually_ge_atTop y] with n q
  have t := Nat.lt_pow_self (n:=n) (by decide : 1 < 3)
  omega

/-- At each fixed positive odd unit, uniformly for j up to a
    positive multiple of k, the conditional starting law on the
    exact central layer is flat to arbitrary polynomial order. -/
theorem pepper_central (A : ℕ) (o : Odd y) (u : ¬3 ∣ y) :
    ∃ B : ℕ, ∃ C : ℝ, 0 < B ∧ 0 < C ∧
      ∀ᶠ k : ℕ in atTop, 0 < oatMass k y (2*k) ∧
        ∀ j : ℕ, B*j ≤ k → (k:ℝ)^A * pepperDistance j k y (2*k) ≤ C := by
  obtain ⟨B,C,b,c,h⟩ := pepper_layers (A+1)
  obtain ⟨d,v,g⟩ := pepper_floor o u
  have p : 0 < (y:ℝ) := by exact_mod_cast o.pos
  refine ⟨B,C*y/d,b,by positivity,?_⟩
  filter_upwards [g,pepper_inside y,eventually_ge_atTop 128] with k r q a
  have t : 0 < oatMass k y (2*k) :=
    pos_of_mul_pos_right (v.trans_le r) (Nat.cast_nonneg _)
  refine ⟨t,?_⟩
  intro j w
  have l := (mul_le_mul_of_nonneg_left (pepper_item j k y (2*k) o q (by omega))
    (by positivity : 0 ≤ (k:ℝ)^(A+1))).trans (h j k (2*k+1) a w)
  rw [pepper_scale t,pow_succ,← mul_div_assoc,div_le_iff₀ p] at l
  rw [le_div_iff₀ v]
  have e := mul_le_mul_of_nonneg_left r (mul_nonneg
    (by positivity : 0 ≤ (k:ℝ)^A) (pepper_distance_nn j k y (2*k)))
  exact e.trans ((le_of_eq (by ring)).trans l)

end CollatzConjecture.Ceiling.ExactRowResidues
