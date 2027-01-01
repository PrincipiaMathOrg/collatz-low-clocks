import Collatz.Community.Ledger.AdaptiveProgressionErasure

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
# Keeping the ordinary peak tests before selecting origin classes

This is the binary prefix reduction of n-8dce2e2c66. Take the positive
constants H,L,Z of AdaptiveProgressionErasure.shantung_law. From the
starts 1 through R retain exactly those where every ordinary peak in
the first j shortcuts stays below or equal to N. Then use any label
read from the odd count and endpoint of the NEXT L*k shortcuts. For
each label z, select a class mod 3^p(z) with H*(j+p(z)+1) <= k.

ottoman_prefix bounds the sum over labels of the absolute discrepancies
between 3^p(z) times the selected count and the original count by

    4 Z (R + 4*2^(j+(3L+4)*k)) / k^2.

If 2^(j+(3L+4)*k) <= R then ottoman_bound gives 20 Z R / k^2.
On each binary progression the early peak tests determine an interval.
The selected and unselected counts transfer to two depths of the same
ternary progression. This handles the early peaks exactly. Early cycle
entrances and later peaks are separate estimates.
-/

namespace CollatzConjecture.Ceiling.AdaptivePrefixLabels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LongRecordResidues AdaptiveProgressionErasure
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {P₁ P₂ f : ℕ → ℕ} {o : ℕ}
variable {W₀ : ℕ → ℕ → Prop}

/-- The state after fixing the low binary word is a ternary
progression in the remaining free coordinate. -/
def ottomanInput (u j x : ℕ) := u+2^j*x
def ottomanOutput (v o x : ℕ) := v+3^o*x

lemma ottoman_exists (u j p : ℕ) (b : s < 3^p) :
    ∃ x : ℕ, ottomanInput u j x%3^p=s := by
  let c := (show Nat.Coprime 2 3 by decide).pow j p
  let e := ZMod.unitOfCoprime (2^j) c
  let w : ZMod (3^p) := (↑e⁻¹ : ZMod (3^p)) * (s-u)
  refine ⟨w.val,?_⟩
  have v : ottomanInput u j w.val ≡ s [MOD 3^p] := by
    rw [← ZMod.natCast_eq_natCast_iff,ottomanInput,Nat.cast_add,Nat.cast_mul,
      ZMod.natCast_zmod_val]
    change (u:ZMod (3^p)) + (e : ZMod (3^p)) * ((↑e⁻¹ : ZMod (3^p)) * (s-u)) = _
    rw [← mul_assoc,Units.mul_inv,one_mul,add_sub_cancel]
  change ottomanInput u j w.val%3^p=s%3^p at v
  exact v.trans (Nat.mod_eq_of_lt b)

lemma ottoman_input (u j x y p : ℕ) :
    ottomanInput u j x ≡ ottomanInput u j y [MOD 3^p] ↔ x ≡ y [MOD 3^p] := by
  unfold ottomanInput
  have c := (show Nat.Coprime 3 2 by decide).pow p j
  exact ⟨fun h => (Nat.ModEq.add_left_cancel' _ h).cancel_left_of_coprime c,
    fun h => (h.mul_left _).add_left _⟩

lemma ottoman_output (v o x y p : ℕ) :
    ottomanOutput v o x ≡ ottomanOutput v o y [MOD 3^(o+p)] ↔ x ≡ y [MOD 3^p] := by
  unfold ottomanOutput
  rw [pow_add]
  exact ⟨fun h => Nat.ModEq.mul_left_cancel' (by positivity) (Nat.ModEq.add_left_cancel' _ h),
    fun h => (h.mul_left' _).add_left _⟩

end CollatzConjecture.Ceiling.AdaptivePrefixLabels

namespace CollatzConjecture.Ceiling.AdaptivePrefixLabels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LongRecordResidues AdaptiveProgressionErasure
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {P₁ P₂ f : ℕ → ℕ} {o : ℕ}
variable {W₀ : ℕ → ℕ → Prop}

structure OttomanDigits (u j v o p s r : ℕ) : Prop where
  bound : r < 3^(o+p)
  parent : r%3^o=v%3^o
  read : ∀ x, ottomanOutput v o x%3^(o+p)=r ↔ ottomanInput u j x%3^p=s

lemma ottoman_parent (v o x : ℕ) : ottomanOutput v o x%3^o=v%3^o := by
  rw [ottomanOutput,Nat.add_mul_mod_self_left]

lemma ottoman_digits (u j v o : ℕ) (b : s < 3^p) :
    ∃ r : ℕ, OttomanDigits u j v o p s r := by
  obtain ⟨y,d⟩ := ottoman_exists u j p b
  refine ⟨ottomanOutput v o y%3^(o+p),Nat.mod_lt _ (by positivity),?_,?_⟩
  · rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_add_right o p)),ottoman_parent]
  intro x
  rw [← d]
  exact (ottoman_output ..).trans (ottoman_input ..).symm

lemma OttomanDigits.restrict (d : OttomanDigits u j v o p s r) (h : x%3^(o+p)=r) :
    x%3^o=v%3^o := by
  rw [← d.parent,← h,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_add_right o p))]

lemma ottoman_inj (e : ottomanOutput v o x = ottomanOutput v o y) : x=y :=
  Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel e)

lemma ottoman_mem :
    ottomanOutput v o x ∈ Ico (ottomanOutput v o U) (ottomanOutput v o V) ↔ x ∈ Ico U V := by
  simp only [mem_Ico,ottomanOutput,add_le_add_iff_left,add_lt_add_iff_left]
  rw [Nat.mul_le_mul_left_iff (by positivity),Nat.mul_lt_mul_left (by positivity)]

lemma ottoman_source (a : x ∈ Ico (ottomanOutput v o U) (ottomanOutput v o V))
    (h : x%3^o=v%3^o) : ∃ j ∈ Ico U V, ottomanOutput v o j=x := by
  have b : v ≤ x := (Nat.le_add_right _ _).trans (mem_Ico.mp a).1
  obtain ⟨j,l⟩ := (Nat.modEq_iff_dvd' b).mp h.symm
  have r : ottomanOutput v o j=x := by unfold ottomanOutput;omega
  exact ⟨j,ottoman_mem.mp (r.symm ▸ a),r⟩

end CollatzConjecture.Ceiling.AdaptivePrefixLabels

namespace CollatzConjecture.Ceiling.AdaptivePrefixLabels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LongRecordResidues AdaptiveProgressionErasure
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {P₁ P₂ f : ℕ → ℕ} {o : ℕ}
variable {W₀ : ℕ → ℕ → Prop}

noncomputable def ottomanIndices (U V v o : ℕ) (f : ℕ → ℕ) (z : ℕ) :=
  (Ico U V).filter fun x => f (ottomanOutput v o x)=z

noncomputable def ottomanColumn (U V u j v o : ℕ) (f : ℕ → ℕ) (z : ℕ) :=
  (ottomanIndices U V v o f z).image (ottomanInput u j)

noncomputable def ottomanRange (U V v o : ℕ) (f : ℕ → ℕ) (z : ℕ) :=
  (Ico (ottomanOutput v o U) (ottomanOutput v o V)).filter fun x => f x=z

lemma ottoman_injective (u j : ℕ) : Function.Injective (ottomanInput u j) :=
  fun _ _ e => Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel e)

lemma ottoman_base (U V u j v o : ℕ) (f : ℕ → ℕ) (z : ℕ) :
    (ottomanColumn U V u j v o f z).card =
      (ninonSlice o (v%3^o) (ottomanRange U V v o f z)).card := by
  rw [ottomanColumn,card_image_of_injective _ (ottoman_injective u j)]
  refine card_bij (fun x _ => ottomanOutput v o x) ?_ ?_ ?_
  · intro x l
    obtain ⟨m,e⟩ := mem_filter.mp l
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ottoman_mem.mpr m,e⟩,ottoman_parent ..⟩
  · intro x _ y _ h
    exact ottoman_inj h
  intro x l
  obtain ⟨m,h⟩ := mem_filter.mp l
  obtain ⟨k,e⟩ := mem_filter.mp m
  obtain ⟨i,b,rfl⟩ := ottoman_source k h
  exact ⟨i,mem_filter.mpr ⟨b,e⟩,rfl⟩

lemma ottoman_fine (d : OttomanDigits u j v o p s r) (U V : ℕ) (f : ℕ → ℕ) (z : ℕ) :
    (ninonSlice p s (ottomanColumn U V u j v o f z)).card =
      (ninonSlice (o+p) r (ottomanRange U V v o f z)).card := by
  rw [ninonSlice,ottomanColumn,filter_image,card_image_of_injective _ (ottoman_injective u j)]
  refine card_bij (fun x _ => ottomanOutput v o x) ?_ ?_ ?_
  · intro x l
    obtain ⟨k,h⟩ := mem_filter.mp l
    obtain ⟨m,e⟩ := mem_filter.mp k
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ottoman_mem.mpr m,e⟩,(d.read x).mpr h⟩
  · intro x _ y _ h
    exact ottoman_inj h
  intro x l
  obtain ⟨m,h⟩ := mem_filter.mp l
  obtain ⟨k,e⟩ := mem_filter.mp m
  obtain ⟨i,b,rfl⟩ := ottoman_source k (d.restrict h)
  exact ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨b,e⟩,(d.read i).mp h⟩,rfl⟩

end CollatzConjecture.Ceiling.AdaptivePrefixLabels

namespace CollatzConjecture.Ceiling.AdaptivePrefixLabels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LongRecordResidues AdaptiveProgressionErasure
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {P₁ P₂ f : ℕ → ℕ} {o : ℕ}
variable {W₀ : ℕ → ℕ → Prop}

lemma ottoman_difference (d : OttomanDigits u j v o p s r) (U V : ℕ) (f : ℕ → ℕ) (z : ℕ) :
    3^o*shantungDifference (ottomanColumn U V u j v o f z) p s =
      shantungDifference (ottomanRange U V v o f z) (o+p) r -
      shantungDifference (ottomanRange U V v o f z) o (v%3^o) := by
  unfold shantungDifference
  rw [ottoman_base,ottoman_fine d,pow_add]
  ring

lemma ottoman_price (a : ShantungLaw H L Z)
    (l : 0 < k) (t : U ≤ V) (b : ShantungRead (L*k) f)
    (e : ∀ z, H*(o+P₁ z+1) ≤ k) (d : ∀ z, P₂ z < 3^(P₁ z)) (G : Finset ℕ) (u j v : ℕ) :
    3^o*(∑ z ∈ G, |shantungDifference (ottomanColumn U V u j v o f z) (P₁ z) (P₂ z)|) ≤
      4*Z*(ottomanOutput v o V+2^((3*L+4)*k))/(k:ℝ)^2 := by
  choose r h using fun z => ottoman_digits u j v o (d z)
  have m : ottomanOutput v o U ≤ ottomanOutput v o V :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ t) _
  have g : H*(o+1) ≤ k := (Nat.mul_le_mul_left H (by omega : o+1 ≤ o+P₁ 0+1)).trans (e 0)
  rw [mul_sum]
  refine le_trans ?_ ((add_le_add
    (ShantungLaw.adaptive a l m b (P₁:=fun z => o+P₁ z) (P₂:=r) e (fun z => (h z).bound) G)
    (ShantungLaw.adaptive a l m b (P₁:=fun _ => o) (P₂:=fun _ => v%3^o)
      (fun _ => g) (fun _ => Nat.mod_lt v (by positivity)) G)).trans_eq (by ring))
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [← abs_of_pos (by positivity : 0 < (3:ℝ)^o),← abs_mul,ottoman_difference (h z)]
  exact abs_sub ..

end CollatzConjecture.Ceiling.AdaptivePrefixLabels

namespace CollatzConjecture.Ceiling.AdaptivePrefixLabels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LongRecordResidues AdaptiveProgressionErasure
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {P₁ P₂ f : ℕ → ℕ} {o : ℕ}
variable {W₀ : ℕ → ℕ → Prop}

lemma ottoman_start (u₀ : u < 2^j) :
    T^[j] u ≤ 3^shortcutOddCount j u*2 := by
  have d := (shortcut_affine_bounds u j).2
  rw [odds_count] at d
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^j)
  refine d.trans ?_
  rw [mul_left_comm (2^j)]
  exact Nat.mul_le_mul_left _ (by omega)

lemma ottoman_column (a : ShantungLaw H L Z)
    (l : 0 < k) (t : U ≤ V) (b : ShantungRead (L*k) f)
    (e : ∀ z, H*(j+P₁ z+1) ≤ k) (d : ∀ z, P₂ z < 3^(P₁ z)) (G : Finset ℕ)
    (u₀ : u < 2^j) :
    (∑ z ∈ G, |shantungDifference
      (ottomanColumn U V u j (T^[j] u) (shortcutOddCount j u) f z) (P₁ z) (P₂ z)|) ≤
      4*Z*(V+2+2^((3*L+4)*k))/(k:ℝ)^2 := by
  let o := shortcutOddCount j u
  let v := T^[j] u
  have m : ∀ z, H*(o+P₁ z+1) ≤ k := fun z =>
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right
      (shortcutOddCount_le j u) _) _)).trans (e z)
  have g : (v:ℝ) ≤ 3^o*2 := by exact_mod_cast ottoman_start u₀
  have c := a.cost
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 3^o by positivity)
  refine (ottoman_price a l t b m d G u j v).trans ?_
  rw [← mul_div_assoc, mul_left_comm ((3:ℝ)^o) (4*Z)]
  gcongr
  unfold ottomanOutput
  push_cast
  have h : (1:ℝ) ≤ 3^o := one_le_pow₀ (by norm_num)
  nlinarith only [g,mul_le_mul_of_nonneg_right h
    (by positivity : (0:ℝ) ≤ 2^((3*L+4)*k))]

end CollatzConjecture.Ceiling.AdaptivePrefixLabels

namespace CollatzConjecture.Ceiling.AdaptivePrefixLabels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LongRecordResidues AdaptiveProgressionErasure
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {P₁ P₂ f : ℕ → ℕ} {o : ℕ}
variable {W₀ : ℕ → ℕ → Prop}

/-- Every ordinary peak in the first j shortcut steps stays inside.
The start is separately required to lie in the sample. -/
def OttomanSafe (N j x : ℕ) : Prop :=
  ∀ i < j, collatzStep (T^[i] x) ≤ N

lemma ottoman_shift (u x : ℕ) (g : i < j) :
    T^[i] (ottomanInput u j x) =
      T^[i] u + 2*(3^shortcutOddCount i u*2^(j-i-1)*x) := by
  have b : 2^j = (2:ℕ)^i*(2*2^(j-i-1)) := by
    conv => lhs;rw [show j=i+(1+(j-i-1)) by omega,pow_add,pow_add,pow_one]
  rw [ottomanInput,b,mul_assoc]
  change shortcutStep^[i] _ = shortcutStep^[i] _ + _
  rw [shortcutIterate_add_two_pow_mul]
  ring

lemma ottoman_peak (u : ℕ) (g : i < j) (e : x ≤ y) :
    collatzStep (T^[i] (ottomanInput u j x)) ≤ collatzStep (T^[i] (ottomanInput u j y)) := by
  rw [ottoman_shift u x g,ottoman_shift u y g]
  have r : ∀ a b : ℕ, Even (a+2*b) ↔ Even a := by
    intro a b
    rw [Nat.even_iff,Nat.even_iff,Nat.add_mul_mod_self_left]
  simp only [collatzStep,r]
  split <;> gcongr

lemma OttomanSafe.down (a : OttomanSafe N j (ottomanInput u j y)) (e : x ≤ y) :
    OttomanSafe N j (ottomanInput u j x) :=
  fun i b => (ottoman_peak u b e).trans (a i b)

lemma ottoman_end (u j x : ℕ) :
    T^[j] (ottomanInput u j x) = ottomanOutput (T^[j] u) (shortcutOddCount j u) x :=
  shortcutIterate_add_two_pow_mul j u x

lemma ottoman_mod (h : u < 2^j) (x : ℕ) : ottomanInput u j x%2^j=u := by
  rw [ottomanInput,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

end CollatzConjecture.Ceiling.AdaptivePrefixLabels

namespace CollatzConjecture.Ceiling.AdaptivePrefixLabels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LongRecordResidues AdaptiveProgressionErasure
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {P₁ P₂ f : ℕ → ℕ} {o : ℕ}
variable {W₀ : ℕ → ℕ → Prop}

lemma ottoman_interval (N R j u : ℕ) :
    ∃ U V : ℕ, U ≤ V ∧ V ≤ R/2^j+1 ∧ ∀ x : ℕ, x ∈ Ico U V ↔
      ottomanInput u j x ∈ Icc 1 R ∧ OttomanSafe N j (ottomanInput u j x) := by
  let P := fun x => ottomanInput u j x ≤ R ∧ OttomanSafe N j (ottomanInput u j x)
  have f : ¬ P (R/2^j+1) := by
    rintro ⟨l,_⟩
    have d := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^j)).mpr
      (show (R/2^j+1)*2^j ≤ R by rw [mul_comm];exact (Nat.le_add_left _ _).trans l)
    omega
  have e : ∃ x, ¬ P x := ⟨_,f⟩
  let V := Nat.find e
  have h : ∀ x, x < V ↔ P x := by
    intro x
    refine ⟨fun b => not_not.mp (Nat.find_min e b),?_⟩
    rintro ⟨l,r⟩
    by_contra! a
    refine Nat.find_spec e ⟨le_trans ?_ l,r.down a⟩
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ a) _
  let U := if u=0 then 1 else 0
  refine ⟨min U V,V,min_le_right ..,Nat.find_min' e f,?_⟩
  intro x
  have d : 1 ≤ ottomanInput u j x ↔ U ≤ x := by
    unfold ottomanInput U
    have : 0 < 2^j := by positivity
    split
    · next a =>
      rw [a,zero_add]
      exact Nat.mul_pos_iff_of_pos_left this
    omega
  rw [mem_Ico,mem_Icc,d,and_assoc]
  change _ ↔ U ≤ x ∧ P x
  rw [← h]
  omega

end CollatzConjecture.Ceiling.AdaptivePrefixLabels

namespace CollatzConjecture.Ceiling.AdaptivePrefixLabels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LongRecordResidues AdaptiveProgressionErasure
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {P₁ P₂ f : ℕ → ℕ} {o : ℕ}
variable {W₀ : ℕ → ℕ → Prop}

noncomputable def ottomanSample (N R j : ℕ) (f : ℕ → ℕ) (z : ℕ) :=
  (Icc 1 R).filter fun x => OttomanSafe N j x ∧ f (T^[j] x)=z

noncomputable def ottomanFiber (N R j : ℕ) (f : ℕ → ℕ) (u z : ℕ) :=
  (ottomanSample N R j f z).filter fun x => x%2^j=u

lemma ottoman_fiber (u₀ : u < 2^j) (N R : ℕ) (f : ℕ → ℕ) :
    ∃ U V : ℕ, U ≤ V ∧ V ≤ R/2^j+1 ∧ ∀ z, ottomanFiber N R j f u z =
      ottomanColumn U V u j (T^[j] u) (shortcutOddCount j u) f z := by
  obtain ⟨U,V,a,b,c⟩ := ottoman_interval N R j u
  refine ⟨U,V,a,b,?_⟩
  intro z
  ext x
  simp only [ottomanFiber,ottomanSample,ottomanColumn,ottomanIndices,
    mem_filter,mem_image,c,← ottoman_end]
  refine ⟨?_,?_⟩
  · rintro ⟨⟨d,h,e⟩,m⟩
    have r : ottomanInput u j (x/2^j)=x := by rw [ottomanInput,← m,Nat.mod_add_div]
    exact ⟨_,by rw [r];exact ⟨⟨d,h⟩,e⟩,r⟩
  rintro ⟨y,⟨⟨d,h⟩,e⟩,rfl⟩
  exact ⟨⟨d,h,e⟩,ottoman_mod u₀ _⟩

lemma ottoman_partition (N R j : ℕ) (f : ℕ → ℕ) (z p s : ℕ) :
    shantungDifference (ottomanSample N R j f z) p s =
      ∑ u ∈ range (2^j), shantungDifference (ottomanFiber N R j f u z) p s := by
  simp only [shantungDifference,← shantung_flags]
  exact (sum_fiberwise_of_maps_to (g:=fun x => x%2^j)
    (fun x _ => mem_range.mpr (Nat.mod_lt x (by positivity))) _).symm

end CollatzConjecture.Ceiling.AdaptivePrefixLabels

namespace CollatzConjecture.Ceiling.AdaptivePrefixLabels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LongRecordResidues AdaptiveProgressionErasure
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {P₁ P₂ f : ℕ → ℕ} {o : ℕ}
variable {W₀ : ℕ → ℕ → Prop}

lemma ottoman_sum (a : ShantungLaw H L Z)
    (l : 0 < k) (b : ShantungRead (L*k) f)
    (e : ∀ z, H*(j+P₁ z+1) ≤ k) (d : ∀ z, P₂ z < 3^(P₁ z)) (G : Finset ℕ) (N R : ℕ) :
    (∑ z ∈ G, |shantungDifference (ottomanSample N R j f z) (P₁ z) (P₂ z)|) ≤
      2^j*(4*Z*(((R/2^j:ℕ):ℝ)+3+2^((3*L+4)*k))/(k:ℝ)^2) := by
  simp_rw [ottoman_partition]
  refine (sum_le_sum (fun z (_ : z ∈ G) => abs_sum_le_sum_abs _ (range (2^j)))).trans ?_
  rw [sum_comm]
  set M := 4*Z*(((R/2^j:ℕ):ℝ)+3+2^((3*L+4)*k))/(k:ℝ)^2
  have g : 2^j*M=∑ _u ∈ range (2^j), M := by rw [sum_const,card_range,nsmul_eq_mul];norm_cast
  rw [g]
  refine sum_le_sum fun u m => ?_
  obtain ⟨U,V,t,h,c⟩ := ottoman_fiber (mem_range.mp m) N R f
  simp_rw [c]
  refine (ottoman_column a l t b e d G (mem_range.mp m)).trans ?_
  have z := a.cost
  unfold M
  have r : (V:ℝ) ≤ ((R/2^j:ℕ):ℝ)+1 := by exact_mod_cast h
  gcongr 4*Z*(?_+_)/(k:ℝ)^2
  linarith only [r]

lemma ottoman_error (R j t : ℕ) :
    2^j*(((R/2^j:ℕ):ℝ)+3+2^t) ≤ R + 4*(2:ℝ)^(j+t) := by
  have h : (2:ℝ)^j*((R/2^j:ℕ):ℝ) ≤ R := by exact_mod_cast Nat.mul_div_le R (2^j)
  have g : (1:ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
  rw [pow_add]
  nlinarith only [h,mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (2:ℝ)^j)]

end CollatzConjecture.Ceiling.AdaptivePrefixLabels

namespace CollatzConjecture.Ceiling.AdaptivePrefixLabels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LongRecordResidues AdaptiveProgressionErasure
open SquareRootClock (shortcut_affine_bounds)
open JointGridLaw (odds_count)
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

variable {P₁ P₂ f : ℕ → ℕ} {o : ℕ}
variable {W₀ : ℕ → ℕ → Prop}

/-- Keep all ordinary peak tests through j shortcuts. Afterwards each
label may be read from the odd count and endpoint of the next L*k
shortcuts. The loss of origin digits pays for both parts of the word. -/
theorem ottoman_prefix (a : ShantungLaw H L Z)
    (l : 0 < k) (b : ShantungRead (L*k) f)
    (e : ∀ z, H*(j+P₁ z+1) ≤ k) (d : ∀ z, P₂ z < 3^(P₁ z)) (G : Finset ℕ) (N R : ℕ) :
    (∑ z ∈ G, |shantungDifference (ottomanSample N R j f z) (P₁ z) (P₂ z)|) ≤
      4*Z*(R+4*2^(j+(3*L+4)*k))/(k:ℝ)^2 := by
  refine (ottoman_sum a l b e d G N R).trans ?_
  rw [← mul_div_assoc,mul_left_comm ((2:ℝ)^j) (4*Z)]
  have g := a.cost
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ottoman_error R j _) (by positivity)) (by positivity)

theorem ottoman_bound (a : ShantungLaw H L Z)
    (l : 0 < k) (b : ShantungRead (L*k) f)
    (e : ∀ z, H*(j+P₁ z+1) ≤ k) (d : ∀ z, P₂ z < 3^(P₁ z))
    (h : 2^(j+(3*L+4)*k) ≤ R) (G : Finset ℕ) (N : ℕ) :
    (∑ z ∈ G, |shantungDifference (ottomanSample N R j f z) (P₁ z) (P₂ z)|) ≤
      20*Z*R/(k:ℝ)^2 := by
  have g := a.cost
  have m : (2:ℝ)^(j+(3*L+4)*k) ≤ R := by exact_mod_cast h
  refine (ottoman_prefix a l b e d G N R).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left m g.le]

end CollatzConjecture.Ceiling.AdaptivePrefixLabels
