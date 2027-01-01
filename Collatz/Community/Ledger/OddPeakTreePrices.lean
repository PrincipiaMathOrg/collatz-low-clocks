import Collatz.Community.Ledger.DyadicClassTwoBalance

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
# Prices of the inverse tree at the second odd successor

Checks the nine integers in n-59dec96517 by minimizing over jump
bits. Actual positive edges admit such a labeling, via the normalized
square. The tree is constructed from the odd sites, including the
four-step residue dependence. The interpretation of the arithmetic
capacities as asymptotic lower bounds for distinct marked launches
and the sign at large heights are separate questions.
-/

namespace CollatzConjecture.Ceiling.OddPeakTreePrices
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance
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

/-- Children are earlier vertices, flowing forward into the root. -/
inductive PaletotForest where
  | empty
  | root (capacity : ℕ) (children : PaletotForest)
  | join (left right : PaletotForest)

/-- At the root, s is the number of consecutive zeroes downstream.
One adds three times the capacity to the base payment. -/
inductive PaletotPrice : PaletotForest → ℕ → ℕ → Prop where
  | empty (s : ℕ) : PaletotPrice .empty s 0
  | join {f g : PaletotForest} {s a b : ℕ} : PaletotPrice f s a → PaletotPrice g s b →
      PaletotPrice (.join f g) s (a+b)
  | one {f : PaletotForest} {t : ℕ} (s c : ℕ) : PaletotPrice f 0 t → PaletotPrice (.root c f) s (4*c+t)
  | zero {f : PaletotForest} {s t : ℕ} (c : ℕ) : s < 5 → PaletotPrice f (s+1) t →
      PaletotPrice (.root c f) s (c+t)

def paletotFloor : PaletotForest → ℕ → ℕ
  | .empty, _ => 0
  | .join f g, s => paletotFloor f s + paletotFloor g s
  | .root c f, s =>
    if s < 5 then min (4*c+paletotFloor f 0) (c+paletotFloor f (s+1))
    else 4*c+paletotFloor f 0

theorem paletot_le {G : PaletotForest} (h : PaletotPrice G s t) :
    paletotFloor G s ≤ t := by
  induction h with
  | empty => exact le_rfl
  | join _ _ a b => exact Nat.add_le_add a b
  | one s c _ h =>
    simp only [paletotFloor]
    split
    · exact (min_le_left _ _).trans (Nat.add_le_add_left h _)
    · exact Nat.add_le_add_left h _
  | zero c h _ g =>
    rw [paletotFloor,ite_eq_left h]
    exact (min_le_right _ _).trans (Nat.add_le_add_left g _)

theorem paletot_exact (G : PaletotForest) (s : ℕ) :
    PaletotPrice G s (paletotFloor G s) := by
  induction G generalizing s with
  | empty => exact .empty s
  | join f g u v => exact .join (u s) (v s)
  | root c f u =>
    rw [paletotFloor]
    split
    · rename_i h
      rcases le_total (4*c+paletotFloor f 0) (c+paletotFloor f (s+1)) with a|a
      · rw [min_eq_left a]
        exact .one s c (u 0)
      rw [min_eq_right a]
      exact .zero c h (u _)
    exact .one s c (u 0)

end CollatzConjecture.Ceiling.OddPeakTreePrices

namespace CollatzConjecture.Ceiling.OddPeakTreePrices
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance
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

/-- Index i equals q+2 in the paper. All prices are multiplied by D. -/
def paletotD : ℕ := 9^10 * 4^7
def paletotCap (i f : ℕ) := 4^(i+6-f)*9^(11-i)

def paletotTree : ℕ → ℕ → ℕ → PaletotForest
  | 0, _, f => .root (paletotCap 0 f) .empty
  | i+1, y, f =>
    .root (paletotCap (i+1) f)
      ((List.range (7-f)).foldr (fun g R =>
        if 2^(g+1)*y % 3 = 1 then
          .join (paletotTree i ((2^(g+1)*y-1)/3) (f+g)) R
        else R) .empty)

/-- Append the three odd siblings of the current spine vertex. -/
def paletotFamily (i : ℕ) (u : PaletotForest) : PaletotForest :=
  .join u (.join (.root (paletotCap i 2) .empty)
    (.join (.root (paletotCap i 4) .empty) (.root (paletotCap i 6) .empty)))

def paletotSpine (y : ℕ) : ℕ → PaletotForest
  | 0 => paletotFamily 4 (paletotTree 4 y 0)
  | j+1 => paletotFamily (j+5) (.root (paletotCap (j+5) 0) (paletotSpine y j))

def paletotResidue (a : ℕ) := (63*(a+1)+80)%81

theorem paletot_residue (e : 4*(y+1)=9*(x+1)) :
    paletotResidue (x%9) = y%81 := by
  unfold paletotResidue
  omega

def paletotSample (a : ℕ) := paletotSpine (paletotResidue a) 7

theorem paletot_first : paletotFloor (paletotSample 0) 0 = 55381827476674 := by
  decide +kernel

end CollatzConjecture.Ceiling.OddPeakTreePrices

namespace CollatzConjecture.Ceiling.OddPeakTreePrices
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance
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

def paletotTable : ℕ → ℕ
  | 0 => 55381827476674
  | 1 => 85508426165851
  | 2 => 159438715820254
  | 3 => 57233309993605
  | 4 => 117485725907422
  | 5 => 119396483759170
  | 6 => 53728918801474
  | 7 => 77945590800082
  | 8 => 253832943124126
  | _ => 0

theorem paletot_table (h : a < 9) :
    paletotFloor (paletotSample a) 0 = paletotTable a := by
  interval_cases a <;> decide +kernel

theorem paletot_bound (h : a < 9) (p : PaletotPrice (paletotSample a) 0 t) :
    (if a = 6 then 9405 else 9694)*paletotD < 10000*t := by
  have b := paletot_le p
  rw [paletot_table h] at b
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 10000 b)
  interval_cases a <;> decide +kernel

end CollatzConjecture.Ceiling.OddPeakTreePrices

namespace CollatzConjecture.Ceiling.OddPeakTreePrices
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance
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

noncomputable def paletotPhase (x : ℕ) := (x:ℝ)^2/2^petershamLevel x

lemma paletot_phase (l : 0 < x) :
    1 ≤ paletotPhase x ∧ paletotPhase x < 2 := by
  unfold paletotPhase petershamLevel
  constructor
  · rw [one_le_div (by positivity)]
    exact_mod_cast Nat.pow_log_le_self 2 (show x^2 ≠ 0 by positivity)
  rw [div_lt_iff₀ (by positivity),← pow_succ']
  exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x^2)

lemma paletot_halves (l : 0 < y) (k : ℕ) :
    paletotPhase (2^k*y) = paletotPhase y := by
  induction k with
  | zero => simp
  | succ k h =>
    rw [pow_succ',mul_assoc]
    refine Eq.trans ?_ h
    unfold paletotPhase
    rw [petersham_even (by positivity),pow_add]
    push_cast
    ring

def PaletotEdge (x y k : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 2*(2^k*y) = 3*x+1

def paletotBit (x y k : ℕ) := petershamLevel (2^k*y) - (petershamLevel x + 1)

lemma paletot_bit (e : PaletotEdge x y k) : paletotBit x y k ≤ 1 := by
  have := petersham_jump e.1 e.2.2
  unfold paletotBit
  omega

lemma paletot_growth (e : PaletotEdge x y k) (v : paletotBit x y k = 0) :
    paletotPhase x * (9/8) ≤ paletotPhase y := by
  have m := petersham_jump e.1 e.2.2
  unfold paletotBit at v
  have d : petershamLevel (2^k*y) = petershamLevel x + 1 := by omega
  rw [← paletot_halves e.2.1 k]
  unfold paletotPhase
  rw [d,pow_succ]
  have e₁ := e.2.2
  have z : 3*(x:ℝ) ≤ 2*↑(2^k*y) := by
    exact_mod_cast (show 3*x ≤ 2*(2^k*y) by omega)
  field_simp
  rw [pow_succ (2:ℝ) (petershamLevel x)]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) z 2)
    (show (0:ℝ) ≤ 2^petershamLevel x by positivity)]

end CollatzConjecture.Ceiling.OddPeakTreePrices

namespace CollatzConjecture.Ceiling.OddPeakTreePrices
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance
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

/-- Actual positive edges, with the jump in the rounded logarithm
determining the bit. The argument y is the downstream endpoint. -/
inductive PaletotLift : PaletotForest → ℕ → ℕ → Prop where
  | empty (y : ℕ) : PaletotLift .empty y 0
  | join {f g : PaletotForest} {y a b : ℕ} : PaletotLift f y a → PaletotLift g y b →
      PaletotLift (.join f g) y (a+b)
  | root {f : PaletotForest} {x y k a : ℕ} (c : ℕ) : PaletotEdge x y k →
      PaletotLift f x a →
      PaletotLift (.root c f) y ((1+3*paletotBit x y k)*c+a)

def PaletotRoom (s y : ℕ) := paletotPhase y * (9/8)^s < 2

lemma paletot_room (l : 0 < y) : PaletotRoom 0 y := by
  simpa only [PaletotRoom,pow_zero,mul_one] using (paletot_phase l).2

lemma paletot_six (l : 0 < y) (a : PaletotRoom s y) : s < 6 := by
  by_contra! h
  have v : (2:ℝ) ≤ (9/8)^s := le_trans (by norm_num : (2:ℝ) ≤ (9/8)^6)
    (pow_le_pow_right₀ (by norm_num) h)
  exact a.not_ge (v.trans (le_mul_of_one_le_left (by positivity) (paletot_phase l).1))

theorem paletot_lift {G : PaletotForest} (p : PaletotLift G y t) (u : PaletotRoom s y) :
    PaletotPrice G s t := by
  induction p generalizing s with
  | empty => exact .empty s
  | join _ _ a b => exact .join (a u) (b u)
  | @root f x y k a c e p ih =>
    rcases Nat.eq_zero_or_pos (paletotBit x y k) with v|v
    · have w : PaletotRoom (s+1) x := by
        unfold PaletotRoom
        rw [pow_succ',← mul_assoc]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (paletot_growth e v) (by positivity)) u
      rw [v,show 1+3*(0:ℕ)=1 by rfl,one_mul]
      exact .zero c (by have := paletot_six e.1 w; omega) (ih w)
    have b := paletot_bit e
    rw [show paletotBit x y k=1 by omega,show 1+3*(1:ℕ)=4 by rfl]
    exact .one s c (ih (paletot_room e.1))

theorem paletot_nine (h : a < 9) (l : 0 < y) (p : PaletotLift (paletotSample a) y t) :
    (if a = 6 then 9405 else 9694)*paletotD < 10000*t :=
  paletot_bound h (paletot_lift p (paletot_room l))

end CollatzConjecture.Ceiling.OddPeakTreePrices

namespace CollatzConjecture.Ceiling.OddPeakTreePrices
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance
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

lemma paletot_digit (h : x ≡ y [MOD 3^(i+1)]) (g : ℕ) :
    2^(g+1)*x % 3 = 2^(g+1)*y % 3 ∧
    (2^(g+1)*y % 3 = 1 →
    (2^(g+1)*x-1)/3 ≡ (2^(g+1)*y-1)/3 [MOD 3^i]) := by
  have v := h.mul_left (2^(g+1))
  rw [pow_succ'] at v
  have z : 2^(g+1)*x % 3 = 2^(g+1)*y % 3 :=
    Nat.ModEq.of_dvd (dvd_mul_right _ _) v
  refine ⟨z,?_⟩
  intro b
  have E (u : ℕ) (p : u % 3 = 1) : (u-1)/3 = u/3 := by omega
  rw [E _ (z.trans b),E _ b]
  unfold Nat.ModEq
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self]
  exact congrArg (· / 3) v

lemma paletot_period (i : ℕ) (h : x ≡ y [MOD 3^i]) (f : ℕ) :
    paletotTree i x f = paletotTree i y f := by
  induction i generalizing x y f with
  | zero => rfl
  | succ i ih =>
    rw [paletotTree,paletotTree]
    congr 1
    generalize List.range (7-f) = L
    induction L with
    | nil => rfl
    | cons g L rec =>
      simp only [List.foldr_cons]
      obtain ⟨a,b⟩ := paletot_digit h g
      rw [a,rec]
      split
      · rename_i e
        rw [ih (b e)]
      rfl

end CollatzConjecture.Ceiling.OddPeakTreePrices

namespace CollatzConjecture.Ceiling.OddPeakTreePrices
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance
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

lemma paletot_edge {g : ℕ} (l : 0 < x) (h : 2^(g+1)*x%3=1) :
    PaletotEdge ((2^(g+1)*x-1)/3) x g := by
  have b : 2 ≤ 2^(g+1)*x := by
    rw [pow_succ',mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have f := Nat.mod_add_div (2^(g+1)*x) 3
  refine ⟨by omega,l,?_⟩
  rw [← mul_assoc,← pow_succ']
  omega

lemma paletot_children (i f : ℕ) (e : PaletotEdge x y k) :
    ∃ t, PaletotLift (paletotTree i x f) y t := by
  induction i generalizing x y k f with
  | zero =>
    exact ⟨_,.root _ e (.empty _)⟩
  | succ i ih =>
    rw [paletotTree]
    suffices h : ∃ t, PaletotLift ((List.range (7-f)).foldr (fun g (R : PaletotForest) =>
        if 2^(g+1)*x % 3 = 1 then
          .join (paletotTree i ((2^(g+1)*x-1)/3) (f+g)) R
        else R) .empty) x t by
      obtain ⟨t,z⟩ := h
      exact ⟨_,.root _ e z⟩
    generalize List.range (7-f) = L
    induction L with
    | nil => exact ⟨_,.empty _⟩
    | cons g L rec =>
      simp only [List.foldr_cons]
      split
      · rename_i h
        obtain ⟨t,z⟩ := ih (f+g) (paletot_edge e.1 h)
        obtain ⟨r,d⟩ := rec
        exact ⟨_,.join z d⟩
      exact rec

lemma paletot_sibling (e : PaletotEdge x y k) :
    PaletotEdge (4*x+1) y (k+2) := by
  obtain ⟨l,m,h⟩ := e
  refine ⟨by omega,m,?_⟩
  rw [pow_add]
  linarith

lemma paletot_family (e : PaletotEdge x y k) {G : PaletotForest}
    (b : PaletotLift G y t) (i : ℕ) :
    ∃ a, PaletotLift (paletotFamily i G) y a := by
  have e₁ := paletot_sibling e
  have e₂ := paletot_sibling e₁
  have e₃ := paletot_sibling e₂
  exact ⟨_,.join b (.join (.root _ e₁ (.empty _))
    (.join (.root _ e₂ (.empty _)) (.root _ e₃ (.empty _))))⟩

end CollatzConjecture.Ceiling.OddPeakTreePrices

namespace CollatzConjecture.Ceiling.OddPeakTreePrices
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance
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

lemma paletot_attach {v k : ℕ → ℕ} (a : ∀ i ≤ j, PaletotEdge (v i) (v (i+1)) (k i)) :
    ∃ t, PaletotLift (paletotSpine (v 0) j) (v (j+1)) t := by
  induction j with
  | zero =>
    have e := a 0 le_rfl
    obtain ⟨t,z⟩ := paletot_children 4 0 e
    exact paletot_family e z 4
  | succ j ih =>
    obtain ⟨t,z⟩ := ih (fun i l => a i (by omega))
    have e := a (j+1) le_rfl
    exact paletot_family e (.root (paletotCap (j+5) 0) e z) (j+5)

/-- The first two odd gaps are one. The next eight gaps are arbitrary.
Use y = v 0 for the second odd successor of x. -/
theorem paletot_actual {v k : ℕ → ℕ} (d : 4*(v 0+1)=9*(x+1))
    (a : ∀ i ≤ 7, PaletotEdge (v i) (v (i+1)) (k i)) :
    ∃ t, PaletotLift (paletotSpine (v 0) 7) (v 8) t ∧
      (if x%9 = 6 then 9405 else 9694)*paletotD < 10000*t := by
  have b : paletotSpine (v 0) 7 = paletotSample (x%9) := by
    have e : v 0 ≡ paletotResidue (x%9) [MOD 3^4] := by
      rw [paletot_residue d]
      exact (Nat.mod_modEq _ 81).symm
    have g (i : ℕ) : paletotSpine (v 0) i = paletotSpine (paletotResidue (x%9)) i := by
      induction i with
      | zero => rw [paletotSpine,paletotSpine,paletot_period 4 e 0]
      | succ i ih => rw [paletotSpine,paletotSpine,ih]
    exact g 7
  obtain ⟨t,p⟩ := paletot_attach a
  refine ⟨t,p,?_⟩
  rw [b] at p
  exact paletot_nine (Nat.mod_lt _ (by decide)) (a 7 le_rfl).2.1 p

end CollatzConjecture.Ceiling.OddPeakTreePrices

namespace CollatzConjecture.Ceiling.OddPeakTreePrices
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance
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

/-- Four additional base charges for a gap longer than one. -/
def paletotExtra := 3*(paletotCap 8 0 + paletotCap 9 0 + paletotCap 10 0 + paletotCap 11 0)

def PaletotEarly (k : ℕ → ℕ) := ∀ i < 4, k i = 0

def paletotBonus (k : ℕ → ℕ) [Decidable (PaletotEarly k)] :=
  if PaletotEarly k then 0 else paletotExtra

lemma paletot_opening {v k : ℕ → ℕ} (d : 4*(v 0+1)=9*(x+1))
    (a : ∀ i ≤ 7, PaletotEdge (v i) (v (i+1)) (k i)) (h : PaletotEarly k)
    (b : x % 9 = 6) : x % 1152 = 1023 := by
  have E (i : ℕ) (u : i < 4) : 2*v (i+1)=3*v i+1 := by
    simpa only [h _ u,pow_zero,one_mul] using (a i (by omega)).2.2
  have e₀ : 2*v 1=3*v 0+1 := E 0 (by decide)
  have e₁ : 2*v 2=3*v 1+1 := E 1 (by decide)
  have e₂ : 2*v 3=3*v 2+1 := E 2 (by decide)
  have e₃ : 2*v 4=3*v 3+1 := E 3 (by decide)
  have e₄ := (a 4 (by decide)).2.2
  have E' : 128*(2^(k 4)*v 5+1) = 2187*(x+1) := by
    change 2*(2^(k 4)*v 5)=3*v 4+1 at e₄
    linarith only [e₀,e₁,e₂,e₃,e₄,d]
  have F : 128 ∣ x+1 := by
    apply (by decide : Nat.Coprime 128 2187).dvd_of_dvd_mul_left
    exact ⟨_,E'.symm⟩
  obtain ⟨m,M⟩ := F
  clear * - M b
  have Z : m%9=8 := by
    have H := congrArg (fun z : ℕ => z % 9) M
    change (x+1)%9=(128*m)%9 at H
    rw [Nat.add_mod,b,Nat.mul_mod] at H
    norm_num at H
    have L := Nat.mod_lt m (by decide : 0 < 9)
    omega
  have Y : x=1023+1152*(m/9) := by omega
  rw [Y,Nat.add_mul_mod_self_left]

theorem paletot_total {v k : ℕ → ℕ} (d : 4*(v 0+1)=9*(x+1))
    (a : ∀ i ≤ 7, PaletotEdge (v i) (v (i+1)) (k i)) :
    ∃ t, PaletotLift (paletotSpine (v 0) 7) (v 8) t ∧
      (if x%1152 = 1023 then 9405 else 9582)*paletotD < 10000*(t+paletotBonus k) := by
  obtain ⟨t,p,z⟩ := paletot_actual d a
  refine ⟨t,p,?_⟩
  have q : 177*paletotD < 10000*paletotExtra := by decide +kernel
  unfold paletotBonus
  by_cases h : PaletotEarly k
  · rw [ite_eq_left h]
    by_cases b : x%9=6
    · rw [ite_eq_left (paletot_opening d a h b)]
      rwa [ite_eq_left b] at z
    rw [ite_eq_right b] at z
    split <;> omega
  rw [ite_eq_right h]
  split at z <;> split <;> omega

end CollatzConjecture.Ceiling.OddPeakTreePrices
