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
# Actual shortcut starts and rotation of an exact cost row

Let X(k,y,l) contain all odd positive x such that T^l(x) = y and
exactly k of the first l shortcut inputs are odd. No congruence
in the terminal condition.

* cacao_exact. For k positive or y odd, the cardinality of X(k,y,l)
  is ryeCount k y l, the number of positive gap lists of length k,
  total l, with offset y mod 3^k. All x satisfy 3^k x <= 2^l y.
* cacao_prefix. Take z odd, u = T^m z odd and r odd departures on
  this segment. Filtering X(r+k,y,m+l) by x = z mod 2^(m+1)
  gives exactly as many starts as filtering X(k,y,l) by x = u
  mod 2*3^r. The segment may grow with the parameters.
* cacao_rotation, cacao_inject. For z=y the cut-out set moves
  into the original exact layer at target T^m y. Its image is
  specified by the residue, the shortened count and the intermediate
  value y.

Use the project's shortcut affine identities and the integer recurrence
in IntegerCostVariation. There is no assumption of uniform distribution
inside either progression.
-/

namespace CollatzConjecture.Ceiling.ExactRowRotation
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

/-- Odd starts of an exact trit layer. The start cutoff follows
    from the affine lower bound and makes the list finite. -/
noncomputable def cacaoRow (k y l : ℕ) :=
  (range (2^l*y/3^k+1)).filter fun x =>
    Odd x ∧ shortcutOddCount l x = k ∧ T^[l] x = y

lemma cacao_range (h : shortcutOddCount l x = k) (v : T^[l] x = y) :
    x ≤ 2^l*y/3^k := by
  rw [Nat.le_div_iff_mul_le (by positivity),← h,← v,mul_comm x,← shortcutSlope_eq_three_pow]
  exact shortcutSlope_mul_le_shortcutIterate _ _

lemma cacao_mem :
    x ∈ cacaoRow k y l ↔ Odd x ∧ shortcutOddCount l x = k ∧ T^[l] x = y := by
  rw [cacaoRow,mem_filter,mem_range,Nat.lt_succ_iff]
  exact and_iff_right_of_imp fun h => cacao_range h.2.1 h.2.2

lemma cacao_none (k y : ℕ) :
    cacaoRow (k+1) y 0 = ∅ := by
  ext x
  simp only [cacao_mem,notMem_empty,iff_false]
  intro p
  have h : (0:ℕ) = k+1 := p.2.1
  omega

lemma cacao_void (y l : ℕ) :
    cacaoRow 0 y (l+1) = ∅ := by
  ext x
  simp only [cacao_mem,notMem_empty,iff_false]
  rintro ⟨o,q,_⟩
  rw [shortcutOddCount_succ_mod,Nat.odd_iff.mp o] at q
  omega

end CollatzConjecture.Ceiling.ExactRowRotation

namespace CollatzConjecture.Ceiling.ExactRowRotation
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

lemma cacao_even (e : z%2 = 0) : T z = y ↔ z = 2*y := by
  have q : z = 2*(z/2) := by omega
  have j := congrArg T q
  rw [T_even] at j
  omega

lemma cacao_odd (o : z%2 = 1) : T z = y ↔ y%3=2 ∧ z = inputAt y := by
  have j := T_odd (Nat.odd_iff.mpr o)
  unfold inputAt
  omega

lemma cacao_last (k y l : ℕ) :
    cacaoRow (k+1) y (l+1) =
      cacaoRow (k+1) (2*y) l ∪
        if y%3=2 then cacaoRow k (inputAt y) l else ∅ := by
  ext x
  rw [mem_union,cacao_mem,cacao_mem,shortcutOddCount_succ_last,Function.iterate_succ_apply']
  change Odd x ∧ shortcutOddCount l x + T^[l] x%2 = k+1 ∧ T (T^[l] x) = y ↔ _
  have g : (x ∈ if y%3=2 then cacaoRow k (inputAt y) l else ∅) ↔
      y%3=2 ∧ Odd x ∧ shortcutOddCount l x = k ∧ T^[l] x = inputAt y := by
    split <;> simp_all only [cacao_mem,notMem_empty,true_and,false_and]
  rw [g]
  rcases Nat.even_or_odd (T^[l] x) with e|o
  · have h := Nat.even_iff.mp e
    rw [cacao_even h,h,add_zero]
    have v : y%3=2 → T^[l] x ≠ inputAt y := by unfold inputAt;omega
    tauto
  have h := Nat.odd_iff.mp o
  rw [cacao_odd h,h,Nat.add_right_cancel_iff]
  have v : T^[l] x ≠ 2*y := by omega
  tauto

end CollatzConjecture.Ceiling.ExactRowRotation

namespace CollatzConjecture.Ceiling.ExactRowRotation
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

lemma cacao_empty (k y : ℕ) :
    ryeCount (k+1) y 0 = 0 := by
  simp only [ryeCount,oat_prepend,range_zero,sum_empty]

lemma cacao_zero (o : Odd y) (l : ℕ) :
    ryeCount 0 y l = ((cacaoRow 0 y l).card:ℝ) := by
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
    rw [ryeCount,u,v,sum_singleton,card_singleton,Nat.cast_one]
    exact ite_eq_left (Subsingleton.elim (α:=ZMod 1) _ _)
  | succ l =>
    have u : oatWords 0 (l+1) = ∅ := by
      ext w
      simp only [oat_mem,List.length_eq_zero_iff,notMem_empty,iff_false]
      rintro ⟨rfl,g⟩
      change 0 = l+1 at g
      omega
    rw [cacao_void,ryeCount,u,sum_empty,card_empty,Nat.cast_zero]

lemma cacao_separate (k y l : ℕ) :
    Disjoint (cacaoRow (k+1) (2*y) l) (cacaoRow k (inputAt y) l) := by
  rw [disjoint_left]
  intro x a b
  rw [cacao_mem] at a b
  exact Nat.succ_ne_self k (a.2.1.symm.trans b.2.1)

end CollatzConjecture.Ceiling.ExactRowRotation

namespace CollatzConjecture.Ceiling.ExactRowRotation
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

/-- The project residue multiplicity counts actual odd input integers,
    with no reduction on the terminal value of the shortcut orbit. -/
theorem cacao_exact (k y l : ℕ) (u : 0 < k ∨ Odd y) :
    ryeCount k y l = ((cacaoRow k y l).card:ℝ) := by
  induction l generalizing k y with
  | zero =>
    cases k with
    | zero => exact cacao_zero (u.resolve_left (by omega)) _
    | succ k => rw [cacao_none,cacao_empty,card_empty,Nat.cast_zero]
  | succ l ih =>
    cases k with
    | zero => exact cacao_zero (u.resolve_left (by omega)) _
    | succ k =>
      rw [rye_count,cacao_last,ih (k+1) (2*y) (Or.inl (by omega))]
      split
      · next h =>
          have o : Odd (inputAt y) := Nat.odd_iff.mpr (by unfold inputAt;omega)
          rw [ih k (inputAt y) (Or.inr o),card_union_of_disjoint (cacao_separate ..),Nat.cast_add]
      rw [union_empty,add_zero]

theorem cacao_layer (p : 0 < n) (y : ℕ) :
    ryeCount n y (2*n) = ((cacaoRow n y (2*n)).card:ℝ) :=
  cacao_exact n y (2*n) (Or.inl p)

end CollatzConjecture.Ceiling.ExactRowRotation

namespace CollatzConjecture.Ceiling.ExactRowRotation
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

/-- A whole shortcut branch sends its least binary representative
    to the least ternary representative. -/
lemma cacao_small (p : z < 2^m * H) :
    T^[m] z < 3^shortcutOddCount m z * H := by
  induction m generalizing z H with
  | zero =>
    change z < 3^0*H
    simpa only [pow_zero,one_mul] using p
  | succ m ih =>
    rw [Function.iterate_succ_apply,shortcutOddCount_succ_mod,pow_add,mul_assoc]
    rw [pow_succ',mul_assoc] at p
    have e : T z < 2^m*(3^(z%2)*H) := by
      rcases Nat.even_or_odd z with u|u
      · rw [Nat.even_iff.mp u,pow_zero,one_mul]
        obtain ⟨j,rfl⟩ := u
        rw [show j+j=2*j by omega,T_even]
        omega
      rw [Nat.odd_iff.mp u,pow_one,mul_left_comm _ 3]
      have h := T_odd u
      omega
    exact ih e

lemma cacao_lift (z m j : ℕ) :
    shortcutOddCount m (z+2^(m+1)*j) = shortcutOddCount m z ∧
    T^[m] (z+2^(m+1)*j) = T^[m] z+2*3^shortcutOddCount m z*j := by
  rw [pow_succ,mul_assoc,shortcutOddCount_add_pow]
  refine ⟨rfl,?_⟩
  have h : T^[m] (z+2^m*(2*j)) = T^[m] z + 3^shortcutOddCount m z*(2*j) :=
    shortcutIterate_add_two_pow_mul ..
  rw [h,mul_left_comm _ 2,mul_assoc 2]

lemma cacao_odd_lift (o : Odd z) (m j : ℕ) : Odd (z+2^(m+1)*j) := by
  rw [pow_succ',mul_assoc]
  exact o.add_even (even_two_mul _)

lemma cacao_low (p : z < 2^(m+1)) :
    T^[m] z < 2*3^shortcutOddCount m z := by
  rw [pow_succ] at p
  rw [mul_comm]
  exact cacao_small p

end CollatzConjecture.Ceiling.ExactRowRotation

namespace CollatzConjecture.Ceiling.ExactRowRotation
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

lemma cacao_split (m l x : ℕ) :
    shortcutOddCount (m+l) x = shortcutOddCount m x+shortcutOddCount l (T^[m] x) ∧
    T^[m+l] x = T^[l] (T^[m] x) :=
  ⟨shortcutOddCount_iterate_add ..,by rw [add_comm,Function.iterate_add_apply]⟩

lemma cacao_match (o : Odd z) (v : Odd (T^[m] z)) (j : ℕ) :
    z+2^(m+1)*j ∈ cacaoRow (shortcutOddCount m z + k) y (m+l) ↔
      T^[m] z + 2*3^shortcutOddCount m z*j ∈ cacaoRow k y l := by
  obtain ⟨h,t⟩ := cacao_split m l (z+2^(m+1)*j)
  obtain ⟨b,e⟩ := cacao_lift z m j
  have a : Odd (T^[m] z + 2*3^shortcutOddCount m z*j) := by
    rw [mul_assoc]
    exact v.add_even (even_two_mul _)
  rw [cacao_mem,cacao_mem,h,t,b,e,Nat.add_left_cancel_iff,
    and_iff_right (cacao_odd_lift o ..),and_iff_right a]

lemma cacao_param {A B : Finset ℕ} {M N z u : ℕ} (a : z < M) (b : u < N)
    (e : ∀ j, z+M*j ∈ A ↔ u+N*j ∈ B) :
    (A.filter fun x => x%M=z).card = (B.filter fun x => x%N=u).card := by
  apply card_bij (fun x _ => u+N*(x/M))
  · intro x h
    obtain ⟨v,q⟩ := mem_filter.mp h
    have r := Nat.mod_add_div x M
    rw [q] at r
    rw [mem_filter,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b,← e,r]
    exact ⟨v,rfl⟩
  · intro x hx y hy d
    have f := Nat.mul_left_cancel (Nat.zero_lt_of_lt b) (Nat.add_left_cancel d)
    have i := Nat.mod_add_div x M
    rw [(mem_filter.mp hx).2,f,← (mem_filter.mp hy).2,Nat.mod_add_div] at i
    exact i.symm
  intro x h
  obtain ⟨v,q⟩ := mem_filter.mp h
  have r := Nat.mod_add_div x N
  rw [q] at r
  refine ⟨z+M*(x/N),?_,?_⟩
  · rw [mem_filter,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,e,r]
    exact ⟨v,rfl⟩
  simp only [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt a),Nat.div_eq_of_lt a,zero_add,r]

end CollatzConjecture.Ceiling.ExactRowRotation

namespace CollatzConjecture.Ceiling.ExactRowRotation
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

/-- Prefix conditioning in an exact row exchanges a binary progression
    for a ternary one in the shorter row. -/
theorem cacao_prefix (o : Odd z) (v : Odd (T^[m] z)) (k y l : ℕ) :
    ((cacaoRow (shortcutOddCount m z + k) y (m+l)).filter
        fun x => x%2^(m+1)=z%2^(m+1)).card =
    ((cacaoRow k y l).filter fun x =>
        x%(2*3^shortcutOddCount m z) = T^[m] z%(2*3^shortcutOddCount m z)).card := by
  let r := z%2^(m+1)
  have f : r < 2^(m+1) := Nat.mod_lt _ (by positivity)
  have w : Odd r := by
    rw [Nat.odd_iff]
    exact (Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (Nat.succ_ne_zero m))).trans
      (Nat.odd_iff.mp o)
  have h := cacao_lift r m (z/2^(m+1))
  have g : r+2^(m+1)*(z/2^(m+1))=z := Nat.mod_add_div ..
  rw [g] at h
  have b := h.2
  have c : Odd (T^[m] r) := by
    rw [b,mul_assoc,Nat.odd_iff,Nat.add_mul_mod_self_left] at v
    exact Nat.odd_iff.mpr v
  rw [h.1,b,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (cacao_low f)]
  exact cacao_param f (cacao_low f) (cacao_match w c)

/-- If the binary prefix belongs to the terminal integer, move
    that prefix from the beginning of the path to the end. -/
lemma cacao_rotate_one
    (h : x ∈ cacaoRow k y l) (d : x%(2*3^shortcutOddCount m y)=T^[m] y%(2*3^shortcutOddCount m y)) :
    x ∈ (cacaoRow (shortcutOddCount m y+k) (T^[m] y) (m+l)).filter
      fun t => T^[l] t = y ∧ shortcutOddCount l t = k ∧
        t%(2*3^shortcutOddCount m y)=T^[m] y%(2*3^shortcutOddCount m y) := by
  obtain ⟨a,b,c⟩ := cacao_mem.mp h
  rw [mem_filter,cacao_mem,add_comm m l,(cacao_split l m x).1,(cacao_split l m x).2,
    b,c,add_comm k]
  exact ⟨⟨a,rfl,rfl⟩,rfl,rfl,d⟩

end CollatzConjecture.Ceiling.ExactRowRotation

namespace CollatzConjecture.Ceiling.ExactRowRotation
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

/-- The matching prefix can be rotated to the end without reducing
    the terminal itself modulo a period. The image is specified exactly. -/
theorem cacao_rotation (o : Odd y) (v : Odd (T^[m] y)) (k l : ℕ) :
    ((cacaoRow (shortcutOddCount m y+k) y (m+l)).filter
        fun x => x%2^(m+1)=y%2^(m+1)).card =
    ((cacaoRow (shortcutOddCount m y+k) (T^[m] y) (m+l)).filter
      fun t => T^[l] t = y ∧ shortcutOddCount l t = k ∧
        t%(2*3^shortcutOddCount m y)=T^[m] y%(2*3^shortcutOddCount m y)).card := by
  rw [cacao_prefix o v]
  apply congrArg Finset.card
  ext x
  constructor
  · intro p
    exact cacao_rotate_one (mem_filter.mp p).1 (mem_filter.mp p).2
  intro p
  obtain ⟨a,b,c,d⟩ := mem_filter.mp p
  exact mem_filter.mpr ⟨cacao_mem.mpr ⟨(cacao_mem.mp a).1,c,b⟩,d⟩

theorem cacao_inject (o : Odd y) (v : Odd (T^[m] y)) (k l : ℕ) :
    (((cacaoRow (shortcutOddCount m y+k) y (m+l)).filter
        fun x => x%2^(m+1)=y%2^(m+1)).card:ℝ) ≤
      ryeCount (shortcutOddCount m y+k) (T^[m] y) (m+l) := by
  rw [cacao_rotation o v, cacao_exact _ _ _ (Or.inr v)]
  exact Nat.cast_le.mpr (card_filter_le ..)

end CollatzConjecture.Ceiling.ExactRowRotation
