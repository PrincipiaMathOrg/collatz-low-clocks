import Collatz.Community.Ledger.SignedClassTwoSeed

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
# A quadratic bound for the inverse-square class-2 excess

Finite version of the exponent-two cancellation in the Dirichlet
identity of DreamingOfClouds, n-3c27129898. Use the local marks
of SignedClassTwoSeed. Omit an initial interval including the
first mark at r but ending at most at 3 r / 2.

* mousseline_identity. Interior mass cancels. There are two
  boundary terms and a correction of fixed sign on the odd inputs.
* mousseline_paid. Use the gaps of two between odd integers to
  telescope the entire correction.
* mousseline_box. At every L >= r^2, r >= 9, the signed excess
  from b to 3L is within factors 1/2 and 6/5 of the inverse-square
  mass below b. Only edges inside the box are used.

This proves no upper bound for the least failing start.
-/

namespace CollatzConjecture.Ceiling.QuadraticClassTwoSeed
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed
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

variable {W₀ : ℕ → ℕ → Prop}

noncomputable def mousselineW (f : ℕ → ℝ) (b n : ℕ) :=
  ∑ y ∈ Ico b n, f y / (y:ℝ)^2

noncomputable def mousselineE (f : ℕ → ℝ) (b n : ℕ) :=
  mousselineW (ripstopTrit f) b n - mousselineW f b n

lemma mousseline_add (f : ℕ → ℝ) (a : b ≤ n) (c : n ≤ L) :
    mousselineW f b n + mousselineW f n L = mousselineW f b L :=
  sum_Ico_consecutive _ a c

lemma mousseline_next (f : ℕ → ℝ) (i : ℕ) :
    mousselineW f 0 (i+1) = mousselineW f 0 i + f i / (i:ℝ)^2 := by
  simp only [mousselineW,Nat.Ico_zero_eq_range,sum_range_succ]

lemma mousseline_seed (h : RipstopMark f r N) (u : r < b) :
    1/(r:ℝ)^2 ≤ mousselineW f 0 b := by
  calc
    _ = f r/(r:ℝ)^2 := by rw [h.hit]
    _ ≤ _ := single_le_sum (f:=fun i => f i/(i:ℝ)^2)
      (fun i _ => div_nonneg (h.pos _) (by positivity)) (mem_Ico.mpr ⟨Nat.zero_le _,u⟩)

lemma mousseline_interval (h : RipstopMark f r N) (v : 2*b ≤ 3*r) (e : b ≤ n) (g : n ≤ N) :
    mousselineE f b n = mousselineE f 0 n + mousselineW f 0 b := by
  have a : mousselineW (ripstopTrit f) 0 b = 0 := by
    refine sum_eq_zero fun y m => ?_
    have d := (mem_Ico.mp m).2
    rw [ripstop_zero h (d.trans_le (e.trans g)) (by omega),zero_div]
  unfold mousselineE
  linarith only [mousseline_add f (Nat.zero_le b) e,
    mousseline_add (ripstopTrit f) (Nat.zero_le b) e,a]

noncomputable def mousselineCost (f : ℕ → ℝ) (i : ℕ) :=
  4 * (6*(2*(i:ℝ)+1)+1) * f (2*i+1) /
  (3 * (2*(i:ℝ)+1)^2 * (3*(2*(i:ℝ)+1)+1)^2)

end CollatzConjecture.Ceiling.QuadraticClassTwoSeed

namespace CollatzConjecture.Ceiling.QuadraticClassTwoSeed
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed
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

variable {W₀ : ℕ → ℕ → Prop}
lemma mousseline_odd (h : RipstopMark f r N) (v : 3*(L+1) ≤ N) :
    mousselineW (ripstopTrit f) 0 (3*(L+1)) =
      mousselineW (ripstopTrit f) 0 (3*L) + 3*f (2*L+1)/(3*(L:ℝ)+2)^2 := by
  have d : 2*T (2*L+1) = 3*(2*L+1)+1 := T_odd (Nat.odd_iff.mpr (by omega))
  have g : T (2*L+1) = 3*L+1+1 := by omega
  have p := h.stable (2*L+1) (by omega) (by omega)
  rw [g] at p
  rw [show 3*(L+1) = 3*L+1+1+1 by omega,mousseline_next,mousseline_next,mousseline_next]
  simp only [ripstopTrit,ite_eq_right (show ¬(3*L)%3 = 2 by omega),
    ite_eq_right (show ¬(3*L+1)%3 = 2 by omega),ite_eq_left (show (3*L+1+1)%3 = 2 by omega),p,
    zero_div,add_zero]
  push_cast
  ring

lemma mousseline_even (h : RipstopMark f r N) (v : 3*(L+1) ≤ N) :
    4*(mousselineW f 0 (2*(L+1)) - mousselineW f 0 (2*L)) =
      mousselineW f 0 (L+1) - mousselineW f 0 L + 4*f (2*L+1)/(2*(L:ℝ)+1)^2 := by
  have e : f L = f (2*L) := by
    simpa only [T_even] using h.stable (2*L) (by omega) (by rw [T_even]; omega)
  rw [show 2*(L+1) = 2*L+1+1 by omega,mousseline_next,mousseline_next,mousseline_next f L,e]
  push_cast
  rw [mul_pow,div_mul_eq_div_div]
  ring


lemma mousseline_cost (i : ℕ) (f : ℕ → ℝ) :
    (4*f (2*i+1)/(2*(i:ℝ)+1)^2)/3 - 3*f (2*i+1)/(3*(i:ℝ)+2)^2 =
      mousselineCost f i := by
  unfold mousselineCost
  field_simp
  ring

end CollatzConjecture.Ceiling.QuadraticClassTwoSeed

namespace CollatzConjecture.Ceiling.QuadraticClassTwoSeed
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed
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

variable {W₀ : ℕ → ℕ → Prop}

lemma mousseline_prefix (h : RipstopMark f r N) (v : 3*L ≤ N) :
    mousselineW (ripstopTrit f) 0 (3*L) =
      (4*mousselineW f 0 (2*L) - mousselineW f 0 L)/3 -
        ∑ i ∈ range L, mousselineCost f i := by
  induction L with
  | zero => simp [mousselineW]
  | succ L ih =>
    rw [sum_range_succ,mousseline_odd h v,ih (by omega)]
    linarith only [mousseline_even h v,mousseline_cost L f]

/-- At exponent two the interior coefficient vanishes, leaving
the omitted seed, two boundary bands and a nonnegative correction. -/
theorem mousseline_identity (h : RipstopMark f r N) (u : 2*b ≤ 3*r)
    (e : b ≤ 3*L) (v : 3*L ≤ N) :
    mousselineE f b (3*L) = mousselineW f 0 b + mousselineW f L (2*L)/3 -
      mousselineW f (2*L) (3*L) - ∑ i ∈ range L, mousselineCost f i := by
  rw [mousseline_interval h u e v,mousselineE,mousseline_prefix h v]
  linarith only [mousseline_add f (Nat.zero_le L) (show L ≤ 2*L by omega),
    mousseline_add f (Nat.zero_le (2*L)) (show 2*L ≤ 3*L by omega)]

lemma mousseline_zero (h : RipstopMark f r N) (L : ℕ) :
    0 ≤ ∑ i ∈ range L, mousselineCost f i := by
  refine sum_nonneg fun i _ => ?_
  unfold mousselineCost
  have a := h.pos (2*i+1)
  positivity

end CollatzConjecture.Ceiling.QuadraticClassTwoSeed

namespace CollatzConjecture.Ceiling.QuadraticClassTwoSeed
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed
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

variable {W₀ : ℕ → ℕ → Prop}

lemma mousseline_local (q : Y ≤ 1) (a : (3:ℝ) ≤ X) :
    4*(6*X+1)*Y/(3*X^2*(3*X+1)^2) ≤ 8/(9*X^3) := by
  have x : (0:ℝ) < X := by linarith
  have b : 0 ≤ 4*(6*X+1) := by positivity
  have h := mul_le_mul_of_nonneg_left q b
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  field_simp
  nlinarith

lemma mousseline_telescoping (a : (3:ℝ) ≤ X) :
    8/(9*X^3) ≤ 2/(9*(X-1)^2) - 2/(9*(X+1)^2) := by
  have x : (0:ℝ) < X := by linarith
  have u : (0:ℝ) < X-1 := by linarith
  field_simp
  nlinarith

lemma mousseline_decrease (a : (3:ℝ) ≤ X) (b : X ≤ Y) :
    2/(9*(Y-1)^2) ≤ 2/(9*(X-1)^2) := by
  have u : (0:ℝ) < X-1 := by linarith
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  gcongr

noncomputable def mousselineTail (r i : ℕ) :=
  (2:ℝ)/(9*(((max r (2*i+1) : ℕ) : ℝ)-1)^2)

end CollatzConjecture.Ceiling.QuadraticClassTwoSeed

namespace CollatzConjecture.Ceiling.QuadraticClassTwoSeed
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed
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

variable {W₀ : ℕ → ℕ → Prop}

lemma mousseline_save (h : RipstopMark f r N) (i : ℕ) :
    mousselineCost f i + mousselineTail r (i+1) ≤ mousselineTail r i := by
  have r₀ := h.high
  unfold mousselineCost mousselineTail
  by_cases e : 2*i+1 < r
  · rw [h.off _ e,mul_zero,zero_div,zero_add]
    apply mousseline_decrease
    · exact_mod_cast (show 3 ≤ max r (2*i+1) by omega)
    · exact_mod_cast (show max r (2*i+1) ≤ max r (2*(i+1)+1) by omega)
  rw [max_eq_right (by omega : r ≤ 2*i+1),max_eq_right (by omega : r ≤ 2*(i+1)+1)]
  push_cast
  have hi : (3:ℝ) ≤ 2*i+1 := by exact_mod_cast (show 3 ≤ 2*i+1 by omega)
  rw [show (2:ℝ)*(i+1)+1-1 = 2*i+1+1 by ring]
  exact (le_sub_iff_add_le.mp ((mousseline_local (h.cap (2*i+1)) hi).trans
    (mousseline_telescoping hi)))

lemma mousseline_all (h : RipstopMark f r N) (L : ℕ) :
    (∑ i ∈ range L, mousselineCost f i) ≤ 2/(9*((r:ℝ)-1)^2) := by
  have r₀ := h.high
  have g : (∑ i ∈ range L, mousselineCost f i) + mousselineTail r L ≤
      2/(9*((r:ℝ)-1)^2) := by
    induction L with
    | zero => rw [sum_range_zero,zero_add,mousselineTail,max_eq_left (by omega)]
    | succ L ih =>
      rw [sum_range_succ]
      linarith only [ih,mousseline_save h L]
  exact (le_add_of_nonneg_right (show 0 ≤ mousselineTail r L by
    unfold mousselineTail; positivity)).trans g

lemma mousseline_paid (h : RipstopMark f r N) (p : 9 ≤ r) (L : ℕ) :
    (∑ i ∈ range L, mousselineCost f i) ≤ 9/32*(1/(r:ℝ)^2) := by
  refine (mousseline_all h L).trans ?_
  have hi : (9:ℝ) ≤ r := by exact_mod_cast p
  have v : (0:ℝ) < r-1 := by linarith
  field_simp
  nlinarith

end CollatzConjecture.Ceiling.QuadraticClassTwoSeed

namespace CollatzConjecture.Ceiling.QuadraticClassTwoSeed
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed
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

variable {W₀ : ℕ → ℕ → Prop}

lemma mousseline_rim (h : RipstopMark f r N) (p : 2 ≤ b) (q : b ≤ n) :
    mousselineW f b n ≤ 1/((b:ℝ)-1) - 1/((n:ℝ)-1) := by
  induction n, q using Nat.le_induction with
  | base => simp [mousselineW]
  | succ n q ih =>
    have e : (2:ℝ) ≤ n := by exact_mod_cast p.trans q
    have d : 0 < (n:ℝ)-1 := by linarith
    have pn : (0:ℝ) < n := by linarith
    have a : f n/(n:ℝ)^2 ≤ 1/((n:ℝ)-1) - 1/(n:ℝ) := by
      refine (div_le_div_of_nonneg_right (h.cap _) (by positivity)).trans ?_
      field_simp
      linarith
    unfold mousselineW at *
    rw [sum_Ico_succ_top q,Nat.cast_succ,add_sub_cancel_right]
    linarith only [ih,a]

lemma mousseline_inside (h : RipstopMark f r N) (p : 81 ≤ L) :
    mousselineW f L (2*L)/3 ≤ 1/5*(1/(L:ℝ)) := by
  have t : (81:ℝ) ≤ L := by exact_mod_cast p
  have a : 0 < (L:ℝ)-1 := by linarith
  have d : (0:ℝ) < 2*L-1 := by linarith
  refine (div_le_div_of_nonneg_right
    (mousseline_rim h (by omega : 2 ≤ L) (by omega : L ≤ 2*L)) (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  push_cast
  have d₂ : (0:ℝ) < L*2-1 := by linarith
  have d₃ : (0:ℝ) < L*3-1 := by linarith
  field_simp
  nlinarith

lemma mousseline_outside (h : RipstopMark f r N) (p : 81 ≤ L) :
    mousselineW f (2*L) (3*L) ≤ 1/5*(1/(L:ℝ)) := by
  have t : (81:ℝ) ≤ L := by exact_mod_cast p
  have a : (0:ℝ) < 3*L-1 := by linarith
  have d : (0:ℝ) < 2*L-1 := by linarith
  refine (mousseline_rim h (by omega : 2 ≤ 2*L) (by omega : 2*L ≤ 3*L)).trans ?_
  push_cast
  have d₂ : (0:ℝ) < L*2-1 := by linarith
  have d₃ : (0:ℝ) < L*3-1 := by linarith
  field_simp
  nlinarith

end CollatzConjecture.Ceiling.QuadraticClassTwoSeed

namespace CollatzConjecture.Ceiling.QuadraticClassTwoSeed
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed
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

variable {W₀ : ℕ → ℕ → Prop}

lemma mousseline_nonneg (h : RipstopMark f r N) (b n : ℕ) :
    0 ≤ mousselineW f b n :=
  sum_nonneg fun _ _ => div_nonneg (h.pos _) (by positivity)

/-- The signed value on a quadratic box recovers the omitted
inverse-square mass up to absolute factors. -/
theorem mousseline_box (h : RipstopMark f r N) (p : 9 ≤ r)
    (u : r < b) (v : 2*b ≤ 3*r) (d : r^2 ≤ L) (g : 3*L ≤ N) :
    mousselineW f 0 b/2 ≤ mousselineE f b (3*L) ∧
    mousselineE f b (3*L) ≤ 6/5*mousselineW f 0 b := by
  have t : 81 ≤ L := (Nat.pow_le_pow_left p 2).trans d
  have e : b ≤ 3*L := by nlinarith
  have w : 1/(L:ℝ) ≤ 1/(r:ℝ)^2 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast d)
  have a := mousseline_seed h u
  have i := mousseline_identity h v e g
  constructor
  · linarith only [i,a,w,mousseline_paid h p L,mousseline_outside h t,
      mousseline_nonneg h L (2*L),mousseline_nonneg h 0 b]
  · linarith only [i,a,w,mousseline_inside h t,mousseline_zero h L,
      mousseline_nonneg h (2*L) (3*L)]

theorem mousseline_quadratic (h : RipstopMark f r N) (p : 9 ≤ r)
    (u : r < b) (v : 2*b ≤ 3*r) (g : 3*r^2 ≤ N) :
    1/(2*(r:ℝ)^2) ≤ mousselineE f b (3*r^2) := by
  rw [div_mul_eq_div_div,div_right_comm]
  exact (div_le_div_of_nonneg_right (mousseline_seed h u) (by norm_num : (0:ℝ) ≤ 2)).trans
    (mousseline_box h p u v le_rfl g).1

end CollatzConjecture.Ceiling.QuadraticClassTwoSeed
