import Collatz.Community.Ledger.ExactRowResidues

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
# Relative trit equidistribution in the exact central row

Fix an odd y coprime to 3. Let X be all odd x whose first 2k
shortcut inputs include exactly k odd ones and with T^(2k)x = y.

* sage_central. For any A, some B,C>0 work for all sufficiently
  large k and all j with B*j <= k. X is nonempty and
    |3^j * #(x in X : 3^j divides x+a)/#X - 1| <= C/k^A
  for every a. In particular every class occurs (sage_all_classes).
* sage_layers. Before dividing by the layer mass, this relative
  discrepancy times the mass has a harmonic bound over all odd y
  below 2*3^(k+j) and every cost layer 3l >= 5k together. The
  bound is uniform over the chosen initial class.

The L1 theorem ExactRowResidues permits exceptional individual
classes when j is a positive multiple of k. Instead fix one class and
work over the longer output period 3^(k+j). A change of class simply
translates this longer period, with no loss of 3^j in the strip
average. The extra initial cost is harmless at j <= m using the
regularizing scale 2^(20m). For the central relative result use
IntegerCentralLayer and UniformTraceFloor to bound the denominator.

The theorem does not determine the density of the basin at 1.
-/

namespace CollatzConjecture.Ceiling.RelativeRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation ExactRowResidues TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma sage_pick (j l a : ℕ) :
    ∃ b : ℕ, 2^l*b ≡ a [MOD 3^j] := by
  let p := fun b : ℕ => 2^l*b%3^j
  have v : Set.MapsTo p (↑(range (3^j)):Set ℕ) ↑(range (3^j)) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  have d : Set.InjOn p (↑(range (3^j)):Set ℕ) := by
    intro x u y w e
    have r : 2^l*x ≡ 2^l*y [MOD 3^j] := e
    have z := (by decide : Nat.Coprime 3 2).pow j l
    exact (Nat.ModEq.cancel_left_of_coprime z r).eq_of_lt_of_lt (mem_range.mp u) (mem_range.mp w)
  obtain ⟨b,_,h⟩ := surjOn_of_injOn_of_card_le p v d le_rfl
    (show a%3^j ∈ (↑(range (3^j)):Set ℕ) from mem_range.mpr (Nat.mod_lt _ (by positivity)))
  exact ⟨b,h⟩

lemma sage_error (v : b ≡ a [MOD 3^j]) (k y l : ℕ) :
    pepperError j k y l b = pepperError j k y l a := by
  change b%3^j = a%3^j at v
  rw [pepperError,pepperError,← pepper_mod j k y l b,v,pepper_mod]

/-- Relative error in one class, on its own full period. -/
noncomputable def sageTV (a j k y l : ℕ) :=
  (3:ℝ)^j * |pepperError j k y l a|

lemma sage_nn (a j k y l : ℕ) : 0 ≤ sageTV a j k y l := by
  unfold sageTV
  positivity

lemma sage_lift (p : 0 < k) (v : 2^l*b ≡ a [MOD 3^j]) (y : ℕ) :
    sageTV a j k y l =
      (3:ℝ)^(j+k)*|pepperPrice j k l (↑(y+3^k*b:ℕ))| := by
  rw [sageTV,← sage_error v,← pepper_price j k y l b (Or.inl p),abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (3:ℝ)^k),pow_add (3:ℝ),mul_assoc]

end CollatzConjecture.Ceiling.RelativeRowResidues

namespace CollatzConjecture.Ceiling.RelativeRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation ExactRowResidues TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

/-- Changing the residue translates the entire longer output period.
    Taking that longer period avoids a factor of 3^j on the error. -/
theorem sage_slab (p : 0 < k) (a j l s : ℕ) :
    (∑ y ∈ range (3^(j+k)), sageTV a j k (s+y) l) =
      (3:ℝ)^(j+k) * taoZModPowOscillation k (j+k) (glazeMass (j+k) k l) := by
  obtain ⟨b,v⟩ := sage_pick j l a
  let f := fun x : ZMod (3^(j+k)) => |pepperPrice j k l x|
  let d := ((s+3^k*b:ℕ):ZMod (3^(j+k)))
  have e : (∑ i ∈ range (3^(j+k)), f (d+i)) =
      taoZModPowOscillation k (j+k) (glazeMass (j+k) k l) :=
    (sum_range_zmod (j+k) (fun x => f (d+x))).trans
      (Equiv.sum_comp (Equiv.addLeft d) f)
  rw [← e,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sage_lift p v,add_right_comm s y]
  simp only [f,d,Nat.cast_add]

lemma sage_crude (p : 0 < k) (a j l s : ℕ) :
    (∑ y ∈ range (3^(j+k)), sageTV a j k (s+y) l) ≤
      (3:ℝ)^(j+k)*(2*oatLaw k l) := by
  rw [sage_slab p]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (taoZModPowOscillation_le_two_mul_sum_abs (Nat.le_add_left k j) _).trans_eq ?_
  have h (x : ZMod (3^(j+k))) : 0 ≤ glazeMass (j+k) k l x := taoGatedSubmass_nonneg ..
  simp only [abs_of_nonneg (h _),oat_law]

lemma sage_zero (a j k y : ℕ) : sageTV a j (k+1) y 0 = 0 := by
  simp [sageTV,pepperError,pepperStarts,cacao_none,rye_empty]

lemma sage_recurrence (a j k y l : ℕ) :
    sageTV a j (k+1) y (l+1) ≤ sageTV a j (k+1) (2*y) l / 2 +
      if y%3=2 then 3/2*sageTV a j k (inputAt y) l else 0 := by
  refine (mul_le_mul_of_nonneg_left (pepper_point j k y l a)
    (by positivity : 0 ≤ (3:ℝ)^j)).trans_eq ?_
  unfold sageTV
  split <;> ring

end CollatzConjecture.Ceiling.RelativeRowResidues

namespace CollatzConjecture.Ceiling.RelativeRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation ExactRowResidues TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

noncomputable def sageCell (a m j k y l : ℕ) :=
  sageTV a j k y l / pepperDen (2*m) (j+k) y l

lemma sage_cell_nn (a m j k y l : ℕ) : 0 ≤ sageCell a m j k y l :=
  div_nonneg (sage_nn ..) (pepper_pos ..).le

lemma sage_cell (a m j k y l : ℕ) :
    sageCell a m j (k+1) y (l+1) ≤ sageCell a m j (k+1) (2*y) l +
      if y%3=2 then sageCell a m j k (inputAt y) l else 0 := by
  refine (div_le_div_of_nonneg_right (sage_recurrence a j k y l)
    (pepper_pos (2*m) (j+(k+1)) y (l+1)).le).trans ?_
  rw [add_div,← div_mul_eq_div_div,sageCell,pepper_even]
  refine add_le_add le_rfl ?_
  split
  · next h =>
      have g : 3*pepperDen (2*m) (j+k) (inputAt y) l ≤
          2*pepperDen (2*m) (j+(k+1)) y (l+1) := pepper_odd (input_relation h).1 (2*m) (j+k) l
      rw [sageCell,div_le_div_iff₀ (pepper_pos ..) (pepper_pos ..)]
      have b := mul_le_mul_of_nonneg_left g (sage_nn a j k (inputAt y) l)
      linarith only [b]
  rw [zero_div]

end CollatzConjecture.Ceiling.RelativeRowResidues

namespace CollatzConjecture.Ceiling.RelativeRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation ExactRowResidues TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

noncomputable def sageRow (a m j k t y : ℕ) :=
  ∑ l ∈ range t, sageCell a m j k y l

noncomputable def sageOdd (a m j k t y : ℕ) :=
  if Odd y then sageRow a m j k t y else 0

noncomputable def sageNet (a m j k t y : ℕ) :=
  sageRow a m j k t y - sageRow a m j k t (2*y)

lemma sage_row_nn (a m j k t y : ℕ) : 0 ≤ sageRow a m j k t y :=
  sum_nonneg fun _ _ => sage_cell_nn ..

lemma sage_odd_nn (a m j k t y : ℕ) : 0 ≤ sageOdd a m j k t y := by
  unfold sageOdd
  split
  · exact sage_row_nn ..
  exact le_rfl

lemma sage_shift (a m j k t y : ℕ) :
    sageRow a m j (k+1) t y ≤ ∑ l ∈ range t, sageCell a m j (k+1) y (l+1) := by
  have g := (sum_range_succ (sageCell a m j (k+1) y) t).symm.trans
    (sum_range_succ' (sageCell a m j (k+1) y) t)
  rw [show sageCell a m j (k+1) y 0 = 0 by rw [sageCell,sage_zero,zero_div],add_zero] at g
  exact (le_add_of_nonneg_right (sage_cell_nn a m j (k+1) y t)).trans_eq g

lemma sage_line (a m j k t y : ℕ) : sageNet a m j (k+1) t y ≤
    if y%3=2 then sageRow a m j k t (inputAt y) else 0 := by
  rw [sageNet,sub_le_iff_le_add,add_comm _ (sageRow a m j (k+1) t (2*y))]
  refine (sage_shift a m j k t y).trans ?_
  refine le_trans (sum_le_sum (s:=range t) (fun l _ => sage_cell a m j k y l)) ?_
  rw [sum_add_distrib]
  by_cases q : y%3=2
  · simp only [ite_eq_left q,sageRow,le_refl]
  simp only [ite_eq_right q,sageRow,sum_const_zero,le_refl]

end CollatzConjecture.Ceiling.RelativeRowResidues

namespace CollatzConjecture.Ceiling.RelativeRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation ExactRowResidues TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma sage_triple (a m j k t b : ℕ) :
    sageNet a m j (k+1) t (3*b) + sageNet a m j (k+1) t (3*b+1) +
      sageNet a m j (k+1) t (3*b+2) ≤
      sageOdd a m j k t (2*b)+sageOdd a m j k t (2*b+1) := by
  refine (add_le_add (add_le_add (sage_line a m j k t (3*b)) (sage_line a m j k t (3*b+1)))
    (sage_line a m j k t (3*b+2))).trans_eq ?_
  have h : ¬Odd (2*b) := Nat.not_odd_iff_even.mpr ⟨b,by omega⟩
  have e : inputAt (3*b+2) = 2*b+1 := by unfold inputAt;omega
  rw [ite_eq_right (by omega : ¬3*b%3=2),ite_eq_right (by omega : ¬(3*b+1)%3=2),
    ite_eq_left (by omega : (3*b+2)%3=2),e]
  simp only [sageOdd,ite_eq_right h,ite_eq_left (odd_two_mul_add_one b),zero_add]

noncomputable def sageEnergy (a m j k t : ℕ) :=
  ∑ y ∈ range (2*3^(j+k)), sageOdd a m j k t y

lemma sage_advance (a m j k t : ℕ) :
    (∑ y ∈ range (3^(j+(k+1))), sageNet a m j (k+1) t y) ≤ sageEnergy a m j k t := by
  rw [sageEnergy,← Nat.add_assoc j k 1,pow_succ' 3 (j+k),sum_three_mul,sum_two_mul]
  exact sum_le_sum fun b _ => sage_triple a m j k t b

lemma sage_strip (a m j k t M : ℕ) :
    (∑ y ∈ range (2*M), sageOdd a m j k t y) -
      (∑ y ∈ range M, sageNet a m j k t y) =
      ∑ y ∈ Ico M (2*M), sageRow a m j k t y := by
  have e : (∑ y ∈ range (2*M), sageOdd a m j k t y) +
      ∑ y ∈ range M, sageRow a m j k t (2*y) =
      ∑ y ∈ range (2*M), sageRow a m j k t y := by
    rw [sum_two_mul,sum_two_mul,← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    have h : ¬Odd (2*b) := Nat.not_odd_iff_even.mpr ⟨b,by omega⟩
    rw [sageOdd,sageOdd,ite_eq_right h,ite_eq_left (odd_two_mul_add_one b),zero_add,add_comm]
  rw [sum_Ico_eq_sub _ (by omega : M ≤ 2*M)]
  simp only [sageNet,sum_sub_distrib]
  linarith only [e]

end CollatzConjecture.Ceiling.RelativeRowResidues

namespace CollatzConjecture.Ceiling.RelativeRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation ExactRowResidues TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma sage_edge (p : 0 < k) (a m j t : ℕ) :
    (∑ y ∈ Ico (3^(j+k)) (2*3^(j+k)), sageRow a m j k t y) ≤
      ∑ l ∈ range t, taoZModPowOscillation k (j+k) (glazeMass (j+k) k l) := by
  rw [sum_Ico_eq_sum_range,show 2*3^(j+k)-3^(j+k)=3^(j+k) by omega]
  unfold sageRow
  rw [sum_comm]
  refine sum_le_sum fun l _ => ?_
  have h (y : ℕ) : (3:ℝ)^(j+k) ≤ pepperDen (2*m) (j+k) (3^(j+k)+y) l := by
    refine le_trans ?_ (pepper_denom ..)
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
    exact le_add_of_nonneg_right (by positivity)
  refine (sum_le_sum (s:=range (3^(j+k))) (fun y _ =>
    div_le_div_of_nonneg_left (sage_nn a j k (3^(j+k)+y) l) (by positivity) (h y))).trans_eq ?_
  rw [← sum_div,sage_slab p,mul_div_cancel_left₀ _ (by positivity)]

lemma sage_budget (a m j k t : ℕ) :
    sageEnergy a m j (k+1) t ≤ sageEnergy a m j k t +
      ∑ l ∈ range t, taoZModPowOscillation (k+1) (j+(k+1)) (glazeMass (j+(k+1)) (k+1) l) := by
  have g : sageEnergy a m j (k+1) t - (∑ y ∈ range (3^(j+(k+1))), sageNet a m j (k+1) t y) ≤
      ∑ l ∈ range t, taoZModPowOscillation (k+1) (j+(k+1)) (glazeMass (j+(k+1)) (k+1) l) := by
    rw [sageEnergy,sage_strip]
    exact sage_edge (by omega) a m j t
  linarith only [g,sage_advance a m j k t]

end CollatzConjecture.Ceiling.RelativeRowResidues

namespace CollatzConjecture.Ceiling.RelativeRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation ExactRowResidues TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma sage_seed_low (m j : ℕ) (u : l ≤ 12*m) :
    (2:ℝ)^l/((3:ℝ)^(j+m)*2^(10*(2*m))) ≤ ((3/4:ℝ)^12)^m := by
  refine (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) u) (by positivity)).trans ?_
  have h : (2:ℝ)^(10*(2*m)) ≤ 3^(j+m)*2^(10*(2*m)) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h).trans ?_
  rw [show 10*(2*m)=20*m by omega,pow_mul,pow_mul,← div_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

lemma sage_seed (p : 0 < y) (m j l : ℕ) :
    1 / pepperDen (2*m) (j+m) y l ≤ ((3/4:ℝ)^12)^m * (4/3)^l := by
  rcases le_total l (12*m) with u|u
  · have g : (3:ℝ)^(j+m)*2^(10*(2*m))/2^l ≤ pepperDen (2*m) (j+m) y l :=
      le_add_of_nonneg_left (Nat.cast_nonneg _)
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) g).trans ?_
    rw [div_div_eq_mul_div,one_mul]
    exact (sage_seed_low m j u).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have g : 1 ≤ pepperDen (2*m) (j+m) y l :=
    (show (1:ℝ) ≤ y by exact_mod_cast p).trans (pepper_denom ..)
  refine (one_div_le_one_div_of_le (by norm_num) g).trans ?_
  rw [div_one]
  have v : ((3/4:ℝ)^12)^m*(4/3)^(12*m) = 1 := by
    rw [pow_mul,← mul_pow,← mul_pow]
    norm_num
  exact v.ge.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) u) (by positivity))

lemma sage_weighted (p : 0 < y) (a m j l : ℕ) :
    sageCell a m j m y l ≤ ((3/4:ℝ)^12)^m * ((4/3)^l * sageTV a j m y l) := by
  rw [sageCell,div_eq_mul_one_div,mul_comm _ (1/_),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sage_seed p m j l) (sage_nn ..)

end CollatzConjecture.Ceiling.RelativeRowResidues

namespace CollatzConjecture.Ceiling.RelativeRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation ExactRowResidues TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma sage_double (p : 0 < m) (a j l : ℕ) :
    (∑ y ∈ range (2*3^(j+m)), sageTV a j m y l) ≤ 4*3^(j+m)*oatLaw m l := by
  have g := sage_crude p a j l 0
  simp only [zero_add] at g
  rw [two_mul,sum_range_add]
  exact (add_le_add g (sage_crude p a j l (3^(j+m)))).trans_eq (by ring)

lemma sage_rough (p : 0 < m) (w : j ≤ m) (a t : ℕ) :
    (∑ y ∈ range (2*3^(j+m)), ∑ l ∈ range t, (4/3:ℝ)^l*sageTV a j m y l) ≤
      4*9^m*2^m := by
  rw [sum_comm]
  have h : (3:ℝ)^(j+m) ≤ 9^m := by
    rw [show (9:ℝ)=3^2 by norm_num,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (oat_moment m t) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((sage_double p a j l).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num)) (oat_law_nonneg ..))) (by positivity)

theorem sage_first (p : 0 < m) (w : j ≤ m) (a t : ℕ) :
    sageEnergy a m j m t ≤ 4*(2/3:ℝ)^m := by
  have h (y : ℕ) : sageOdd a m j m t y ≤ ((3/4:ℝ)^12)^m *
      ∑ l ∈ range t, (4/3:ℝ)^l*sageTV a j m y l := by
    rw [sageOdd,mul_sum]
    split
    · next q => exact sum_le_sum fun l _ => sage_weighted q.pos a m j l
    exact sum_nonneg fun l _ => mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (sage_nn ..))
  refine (sum_le_sum (s:=range (2*3^(j+m))) fun y _ => h y).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sage_rough p w a t) (by positivity)).trans ?_
  rw [mul_assoc (4:ℝ),mul_left_comm _ (4:ℝ),← mul_pow,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by norm_num)

end CollatzConjecture.Ceiling.RelativeRowResidues

namespace CollatzConjecture.Ceiling.RelativeRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation ExactRowResidues TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma sage_rise (A : ℕ) {B : ℕ} {E : ℕ → ℝ}
    (h : ∀ j k t : ℕ, 0 < k → B*j ≤ k → (k:ℝ)^A * pepperPriceAt j k t ≤ E k)
    (p : 0 < m) (q : m ≤ k) (v : B*j ≤ m) (w : j ≤ m) (a t : ℕ) :
    (m:ℝ)^A * sageEnergy a m j k t ≤ 4*((m:ℝ)^A*(2/3:ℝ)^m) +
      ∑ i ∈ Ico m k, E (i+1) := by
  induction k, q using Nat.le_induction with
  | base =>
    rw [Ico_self,sum_empty,add_zero,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (sage_first p w a t) (by positivity)
  | succ k q ih =>
    have e : (m:ℝ)^A*pepperPriceAt j (k+1) t ≤ E (k+1) :=
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (show (m:ℝ) ≤ ↑(k+1) by exact_mod_cast (show m ≤ k+1 by omega)) A)
        (pepper_price_nn j (k+1) t)).trans (h j (k+1) t (by omega) (by omega))
    rw [sum_Ico_succ_top q,← add_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (sage_budget a m j k t) (by positivity)) ?_
    rw [mul_add]
    exact add_le_add ih e

lemma sage_uniform_energy (A : ℕ) :
    ∃ B : ℕ, ∃ C : ℝ, 0 < B ∧ 0 < C ∧ ∀ a m j k t : ℕ, 0 < m → m ≤ k →
      B*j ≤ m → (m:ℝ)^A * sageEnergy a m j k t ≤ C := by
  obtain ⟨B,E,b,u,v,h⟩ := pepper_rate A
  let G := fun n : ℕ => (n:ℝ)^A*(2/3:ℝ)^n
  have g : Summable G := summable_pow_mul_geometric_of_norm_lt_one A
    (show ‖(2/3:ℝ)‖ < 1 by norm_num)
  have w : ∀ n : ℕ, 0 ≤ G n := fun n => by unfold G;positivity
  have s : Summable (fun k => E (k+1)) := (summable_nat_add_iff 1).mpr u
  have e : 0 ≤ ∑' n, G n := tsum_nonneg w
  have z : 0 ≤ ∑' k, E (k+1) := tsum_nonneg (fun k : ℕ => v (k+1))
  refine ⟨B,4*(∑' n, G n)+(∑' k, E (k+1))+1,b,by positivity,?_⟩
  intro a m j k t p q r
  refine (sage_rise A h p q r ((Nat.le_mul_of_pos_left j b).trans r) a t).trans ((add_le_add ?_ ?_).trans
    (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)))
  · exact mul_le_mul_of_nonneg_left (g.le_tsum m (fun n _ => w n)) (by norm_num)
  exact s.sum_le_tsum _ (fun i _ => v (i+1))

end CollatzConjecture.Ceiling.RelativeRowResidues

namespace CollatzConjecture.Ceiling.RelativeRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation ExactRowResidues TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma sage_cone (u : 384*m ≤ k) (v : 5*k ≤ 3*l) (r : j ≤ m) :
    3^(j+k)*2^(10*(2*m)) ≤ 2^l := by
  refine le_trans ?_ (pepper_cone (m:=3*m) (by omega) v)
  rw [add_comm j k,pow_add,mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  have h : (3:ℕ)^j ≤ 2^(2*m) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 3) r).trans (Nat.pow_le_pow_left (by decide) _)
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

noncomputable def sageHigh (a j k t : ℕ) :=
  ∑ y ∈ range (2*3^(j+k)), ∑ l ∈ range t,
    if Odd y ∧ 5*k ≤ 3*l then sageTV a j k y l / y else 0

lemma sage_high_le (u : 384*m ≤ k) (r : j ≤ m) (a t : ℕ) :
    sageHigh a j k t ≤ 2*sageEnergy a m j k t := by
  rw [sageHigh,sageEnergy,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [sageOdd]
  split
  · next o =>
      rw [sageRow,mul_sum]
      refine sum_le_sum fun l _ => ?_
      split
      · next h =>
          have w : 0 < (y:ℝ) := by exact_mod_cast o.pos
          have b : (3:ℝ)^(j+k)*2^(10*(2*m)) ≤ 2^l*y := by
            exact_mod_cast (sage_cone u h.2 r).trans (Nat.le_mul_of_pos_right _ o.pos)
          have v : pepperDen (2*m) (j+k) y l ≤ 2*y := by
            rw [pepperDen,two_mul (y:ℝ)]
            exact add_le_add le_rfl ((div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm (y:ℝ)]))
          rw [sageCell,← mul_div_assoc,div_le_div_iff₀ w (pepper_pos ..)]
          exact (mul_le_mul_of_nonneg_left v (sage_nn a j k y l)).trans_eq (by ring)
      exact mul_nonneg (by norm_num) (sage_cell_nn ..)
  next h => simp [h]

end CollatzConjecture.Ceiling.RelativeRowResidues

namespace CollatzConjecture.Ceiling.RelativeRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation ExactRowResidues TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma sage_high_nn (a j k t : ℕ) : 0 ≤ sageHigh a j k t := by
  refine sum_nonneg fun y _ => sum_nonneg fun l _ => ?_
  split
  · exact div_nonneg (sage_nn ..) (by positivity)
  exact le_rfl

/-- After multiplying the discrepancy in a single class by 3^j,
    the harmonic bound still holds to any fixed polynomial order. -/
theorem sage_layers (A : ℕ) :
    ∃ B : ℕ, ∃ C : ℝ, 0 < B ∧ 0 < C ∧ ∀ a j k t : ℕ,
      384 ≤ k → B*j ≤ k → (k:ℝ)^A * sageHigh a j k t ≤ C := by
  obtain ⟨B,C,b,c,h⟩ := sage_uniform_energy A
  refine ⟨384*B,768^A*(2*C),by positivity,by positivity,?_⟩
  intro a j k t u v
  let m := k/384
  have p : 0 < m := by unfold m;omega
  have q : 384*m ≤ k := by unfold m;omega
  rw [mul_assoc] at v
  have r : B*j ≤ m := by unfold m;omega
  have d : (k:ℝ) ≤ 768*m := by exact_mod_cast (show k ≤ 768*m by unfold m;omega)
  have f : j ≤ m := (Nat.le_mul_of_pos_left j b).trans r
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) d A) (sage_high_nn ..)).trans ?_
  rw [mul_pow,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left (sage_high_le q f a t) (by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h a m j k t p (by omega) r) (by norm_num)

lemma sage_item (a j k y l : ℕ) (o : Odd y) (q : y < 2*3^(j+k)) (v : 5*k ≤ 3*l) :
    sageTV a j k y l / y ≤ sageHigh a j k (l+1) := by
  let f := fun y l : ℕ => if Odd y ∧ 5*k ≤ 3*l then sageTV a j k y l / y else 0
  have p (s b : ℕ) : 0 ≤ f s b := by
    unfold f
    split
    · exact div_nonneg (sage_nn ..) (by positivity)
    exact le_rfl
  have e : f y l = sageTV a j k y l / y := ite_eq_left (And.intro o v)
  rw [← e]
  refine (single_le_sum (f:=f y) (fun _ _ => p ..) (mem_range.mpr (Nat.lt_succ_self _))).trans ?_
  exact single_le_sum (f:=fun s => ∑ i ∈ range (l+1), f s i)
    (fun s _ => sum_nonneg fun i _ => p s i) (mem_range.mpr q)

end CollatzConjecture.Ceiling.RelativeRowResidues

namespace CollatzConjecture.Ceiling.RelativeRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation ExactRowResidues TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

noncomputable def sageRatio (a j k y l : ℕ) :=
  (3:ℝ)^j * pepperStarts j k y l a / ryeCount k y l

lemma sage_scale (p : 0 < oatMass k y l) (a j : ℕ) :
    sageTV a j k y l = oatMass k y l * |sageRatio a j k y l - 1| := by
  have g : ryeCount k y l ≠ 0 := by
    intro e
    rw [rye_probability,e,zero_div,mul_zero] at p
    exact p.false
  rw [sageTV,← abs_of_pos p,← abs_mul,← abs_of_pos (by positivity : 0 < (3:ℝ)^j),← abs_mul]
  congr 1
  rw [pepperError,rye_probability,sageRatio]
  field_simp

lemma sage_positive (r : |sageRatio a j k y l - 1| < 1) :
    0 < pepperStarts j k y l a := by
  by_contra! h
  have e : pepperStarts j k y l a = 0 := le_antisymm h (Nat.cast_nonneg _)
  rw [sageRatio,e,mul_zero,zero_div,zero_sub,abs_neg,abs_one] at r
  exact r.false

end CollatzConjecture.Ceiling.RelativeRowResidues

namespace CollatzConjecture.Ceiling.RelativeRowResidues
open Finset Filter Topology InvariantDensity TaoDensity JointCostOscillation IntegerCostVariation IntegerTritTrace ExactRowRotation ExactRowResidues TritWeightStability IntegerCentralLayer UniformTraceFloor HarmonicCentral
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

lemma sage_inside (q : y < 2*3^k) (j : ℕ) : y < 2*3^(j+k) :=
  q.trans_le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)))

/-- Relative error, valid in every starting residue even for
    linearly many ternary digits, with polynomially small error
    of any prescribed order. -/
theorem sage_central (A : ℕ) (o : Odd y) (u : ¬3 ∣ y) :
    ∃ B : ℕ, ∃ C : ℝ, 0 < B ∧ 0 < C ∧
      ∀ᶠ k : ℕ in atTop, 0 < oatMass k y (2*k) ∧
        ∀ a j : ℕ, B*j ≤ k → (k:ℝ)^A * |sageRatio a j k y (2*k) - 1| ≤ C := by
  obtain ⟨B,C,b,c,h⟩ := sage_layers (A+1)
  obtain ⟨d,v,g⟩ := pepper_floor o u
  have p : 0 < (y:ℝ) := by exact_mod_cast o.pos
  refine ⟨B,C*y/d,b,by positivity,?_⟩
  filter_upwards [g,pepper_inside y,eventually_ge_atTop 384] with k r q a
  have t : 0 < oatMass k y (2*k) :=
    pos_of_mul_pos_right (v.trans_le r) (Nat.cast_nonneg _)
  refine ⟨t,?_⟩
  intro i j w
  have l := (mul_le_mul_of_nonneg_left (sage_item i j k y (2*k) o
    (sage_inside q j) (by omega)) (by positivity : 0 ≤ (k:ℝ)^(A+1))).trans (h i j k (2*k+1) a w)
  rw [sage_scale t,pow_succ,← mul_div_assoc,div_le_iff₀ p] at l
  rw [le_div_iff₀ v]
  have e := mul_le_mul_of_nonneg_left r (mul_nonneg
    (by positivity : 0 ≤ (k:ℝ)^A) (abs_nonneg (sageRatio i j k y (2*k)-1)))
  exact e.trans ((le_of_eq (by ring)).trans l)

theorem sage_all_classes (o : Odd y) (u : ¬3 ∣ y) :
    ∃ B : ℕ, 0 < B ∧ ∀ᶠ k : ℕ in atTop,
      ∀ a j : ℕ, B*j ≤ k → ∃ x ∈ cacaoRow k y (2*k), 3^j ∣ x+a := by
  obtain ⟨B,C,b,_,h⟩ := sage_central 1 o u
  refine ⟨B,b,?_⟩
  filter_upwards [h,tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop C)] with k r q
  intro a j w
  have t : C < (k:ℝ) := q
  have h := r.2 a j w
  rw [pow_one] at h
  have v := sage_positive (a:=a) (j:=j) (y:=y) (k:=k) (l:=2*k)
    (lt_of_mul_lt_mul_left ((h.trans_lt t).trans_eq (mul_one _).symm) (by positivity))
  rw [pepperStarts,Nat.cast_pos,card_pos] at v
  obtain ⟨x,g⟩ := v
  exact ⟨x,(mem_filter.mp g).1,(mem_filter.mp g).2⟩

end CollatzConjecture.Ceiling.RelativeRowResidues
