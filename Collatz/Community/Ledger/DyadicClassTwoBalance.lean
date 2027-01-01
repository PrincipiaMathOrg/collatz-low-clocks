import Collatz.Community.Ledger.QuadraticClassTwoSeed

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
# A signed trit test using the dyadic level of the square

Inequality (1) of n-8be38715a5. Compare the second root of
DreamingOfClouds in n-3c27129898. Use an arbitrary test h
between zero and one, vanishing on x < 64 and constant on
internal shortcut edges below 3L.

* petersham_sandwich. The signed class-2 excess with weights
  floor(log_2(y^2))/y^2, less three explicit boundary terms,
  lies between 2/9 and 16/9 times the sum of h(x)/x^2 over
  positive odd x below 2L.
* petersham_certify. If the raw score is nonpositive at L >= 81,
  this excludes marks of value one at odd inputs x < 2L with
  9 x^2 floor(log_2((3L)^2)) < 10 L.

No estimate proving that such signs persist is assumed or proved.
-/

namespace CollatzConjecture.Ceiling.DyadicClassTwoBalance
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed QuadraticClassTwoSeed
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

/-- The dyadic level of the square, requiring only integer arithmetic. -/
def petershamLevel (x : ℕ) := Nat.log 2 (x^2)

lemma petersham_even (p : 0 < x) :
    petershamLevel (2*x) = petershamLevel x + 2 := by
  unfold petershamLevel
  rw [show (2*x)^2 = x^2*2*2 by ring,Nat.log_mul_base (by decide) (by positivity),
    Nat.log_mul_base (by decide) (by positivity),Nat.add_assoc]

lemma petersham_jump (p : 0 < x) (q : 2*y = 3*x+1) :
    petershamLevel x + 1 ≤ petershamLevel y ∧
    petershamLevel y ≤ petershamLevel x + 2 := by
  constructor
  · have c := congrArg (fun a : ℕ => a^2) q
    have d : x^2*2 ≤ y^2 := by nlinarith
    unfold petershamLevel
    rw [← Nat.log_mul_base (by decide : 1 < 2) (by positivity : x^2 ≠ 0)]
    exact Nat.log_mono_right d
  rw [← petersham_even p]
  exact Nat.log_mono_right (Nat.pow_le_pow_left (by omega : y ≤ 2*x) 2)

lemma petersham_exp (p : 6 ≤ j) : 4*(2*j+3) ≤ (2:ℕ)^j := by
  induction j,p using Nat.le_induction with
  | base => decide
  | succ j _ ih => rw [pow_succ]; omega

lemma petersham_log (p : 0 < x) :
    petershamLevel x ≤ 2*Nat.log 2 x + 1 := by
  have t := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  have a : x^2 < 2^(2*Nat.log 2 x+2) := by
    rw [show 2*Nat.log 2 x+2=(Nat.log 2 x+1)*2 by ring,pow_mul]
    exact Nat.pow_lt_pow_left t (by decide)
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity) a)

lemma petersham_small (p : 64 ≤ x) (q : 2*y = 3*x+1) :
    4*petershamLevel y ≤ x := by
  have e : 6 ≤ Nat.log 2 x := by
    simpa only [Nat.log_pow (by decide : 1 < 2)] using
      (Nat.log_mono_right (b:=2) (show 2^6 ≤ x by exact p))
  have g := (petersham_exp e).trans (Nat.pow_log_le_self _ (by omega))
  have a := (petersham_jump (by omega : 0 < x) q).2
  have d := petersham_log (by omega : 0 < x)
  omega

end CollatzConjecture.Ceiling.DyadicClassTwoBalance

namespace CollatzConjecture.Ceiling.DyadicClassTwoBalance
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed QuadraticClassTwoSeed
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

lemma petersham_loss (a : (0:ℝ) < X) :
    0 ≤ 1 - (3*X/(3*X+1))^2 ∧ 1 - (3*X/(3*X+1))^2 ≤ 2/(3*X) := by
  constructor
  · field_simp
    linarith
  field_simp
  nlinarith

lemma petersham_slack (p : 64 ≤ x) (q : 2*y = 3*x+1) :
    (1:ℝ)/6 ≤ (3*(x:ℝ)/(3*x+1))^2 * petershamLevel y - petershamLevel x - 2/3 ∧
    (3*(x:ℝ)/(3*x+1))^2 * petershamLevel y - petershamLevel x - 2/3 ≤ 4/3 := by
  have a : (0:ℝ) < x := by positivity
  obtain ⟨i,j⟩ := petersham_jump (by omega : 0 < x) q
  have v : (petershamLevel x:ℝ)+1 ≤ petershamLevel y := by exact_mod_cast i
  have w : (petershamLevel y:ℝ) ≤ petershamLevel x+2 := by exact_mod_cast j
  have g : (4:ℝ)*petershamLevel y ≤ x := by exact_mod_cast petersham_small p q
  obtain ⟨e,l⟩ := petersham_loss a
  have b := mul_nonneg e (Nat.cast_nonneg (petershamLevel y) : (0:ℝ) ≤ _)
  have c := mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (petershamLevel y) : (0:ℝ) ≤ _)
  have z : 2/(3*(x:ℝ)) * petershamLevel y ≤ 1/6 := by field_simp; linarith
  constructor <;> linarith only [v,w,b,c,z]

lemma petersham_scalar (p : 64 ≤ x) (q : 2*y = 3*x+1) :
    (2:ℝ)/9*(1/(x:ℝ)^2) ≤ 3*petershamLevel y/(y:ℝ)^2 -
        4/3*((petershamLevel x:ℝ)+2/3)/(x:ℝ)^2 ∧
    3*petershamLevel y/(y:ℝ)^2 - 4/3*((petershamLevel x:ℝ)+2/3)/(x:ℝ)^2 ≤
        16/9*(1/(x:ℝ)^2) := by
  have a : (0:ℝ) < x := by positivity
  have e : (y:ℝ) = (3*x+1)/2 := by
    have d : 2*(y:ℝ) = 3*x+1 := by exact_mod_cast q
    linarith
  have d : 3*petershamLevel y/(y:ℝ)^2 - 4/3*((petershamLevel x:ℝ)+2/3)/(x:ℝ)^2 =
      (4/3*(1/(x:ℝ)^2)) * ((3*(x:ℝ)/(3*x+1))^2 * petershamLevel y -
        petershamLevel x - 2/3) := by
    rw [e]
    field_simp
    ring
  rw [d]
  obtain ⟨v,w⟩ := petersham_slack p q
  have u : 0 ≤ (4:ℝ)/3*(1/(x:ℝ)^2) := by positivity
  constructor <;> linarith only [mul_le_mul_of_nonneg_left v u,mul_le_mul_of_nonneg_left w u]

end CollatzConjecture.Ceiling.DyadicClassTwoBalance

namespace CollatzConjecture.Ceiling.DyadicClassTwoBalance
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed QuadraticClassTwoSeed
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

structure PetershamTest (f : ℕ → ℝ) (N : ℕ) : Prop where
  pos : ∀ x, 0 ≤ f x
  cap : ∀ x, f x ≤ 1
  off : ∀ x < 64, f x = 0
  stable : ∀ x, x < N → T x < N → f (T x) = f x

noncomputable def petershamMark (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  petershamLevel y * f y

noncomputable def petershamRaw (f : ℕ → ℝ) (L : ℕ) :=
  mousselineE (petershamMark f) 0 (3*L)

noncomputable def petershamEdge (f : ℕ → ℝ) (L : ℕ) :=
  mousselineW (petershamMark f) L (2*L)/3 -
  mousselineW (petershamMark f) (2*L) (3*L) + 8/9*mousselineW f L (2*L)

noncomputable def petershamOdd (f : ℕ → ℝ) (L : ℕ) :=
  ∑ i ∈ range L, f (2*i+1)/(2*(i:ℝ)+1)^2

lemma petersham_edge (f : ℕ → ℝ) (L : ℕ) :
    petershamRaw f L - petershamEdge f L =
      mousselineW (ripstopTrit (petershamMark f)) 0 (3*L) -
        4/3*mousselineW (petershamMark f) 0 (2*L) +
        1/3*mousselineW (petershamMark f) 0 L -
        8/9*(mousselineW f 0 (2*L) - mousselineW f 0 L) := by
  unfold petershamRaw petershamEdge mousselineE
  linarith only [mousseline_add (petershamMark f) (Nat.zero_le L) (show L ≤ 2*L by omega),
    mousseline_add (petershamMark f) (Nat.zero_le (2*L)) (show 2*L ≤ 3*L by omega),
    mousseline_add f (Nat.zero_le L) (show L ≤ 2*L by omega)]

lemma petersham_trit (f : ℕ → ℝ) (L : ℕ) :
    mousselineW (ripstopTrit f) 0 (3*(L+1)) =
      mousselineW (ripstopTrit f) 0 (3*L) + 3*f (3*L+2)/((3*L+2:ℕ):ℝ)^2 := by
  rw [show 3*(L+1) = 3*L+1+1+1 by omega,mousseline_next,mousseline_next,mousseline_next]
  simp only [ripstopTrit,ite_eq_right (show ¬(3*L)%3 = 2 by omega),
    ite_eq_right (show ¬(3*L+1)%3 = 2 by omega),ite_eq_left (show (3*L+1+1)%3 = 2 by omega),
    zero_div,add_zero]

end CollatzConjecture.Ceiling.DyadicClassTwoBalance

namespace CollatzConjecture.Ceiling.DyadicClassTwoBalance
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed QuadraticClassTwoSeed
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

lemma petersham_split (f : ℕ → ℝ) (i : ℕ) :
    mousselineW f 0 (2*(i+1)) - mousselineW f 0 (2*i) =
      (f (2*i)/(i:ℝ)^2)/4 + f (2*i+1)/((2*i+1:ℕ):ℝ)^2 := by
  rw [show 2*(i+1) = 2*i+1+1 by omega,mousseline_next,mousseline_next]
  push_cast
  rw [mul_pow,div_mul_eq_div_div]
  ring

lemma petersham_double (h : PetershamTest f N) (p : 3*(L+1) ≤ N) :
    (4/3)* (petershamMark f (2*L)/(L:ℝ)^2/4) -
      1/3*(petershamMark f L/(L:ℝ)^2) +
      8/9*(f (2*L)/(L:ℝ)^2/4 - f L/(L:ℝ)^2) = 0 := by
  by_cases a : L = 0
  · simp [a]
  have e : f L = f (2*L) := by
    simpa only [T_even] using h.stable (2*L) (by omega) (by rw [T_even]; omega)
  unfold petershamMark
  rw [petersham_even (by omega : 0 < L),e]
  push_cast
  ring

noncomputable def petershamGap (x y : ℕ) :=
  (3:ℝ)*petershamLevel y/(y:ℝ)^2 - 4/3*((petershamLevel x:ℝ)+2/3)/(x:ℝ)^2

lemma petersham_step (h : PetershamTest f N) (p : 3*(L+1) ≤ N) :
    petershamRaw f (L+1) - petershamEdge f (L+1) =
      petershamRaw f L - petershamEdge f L + f (2*L+1)*petershamGap (2*L+1) (3*L+2) := by
  have d : 2*T (2*L+1) = 3*(2*L+1)+1 := T_odd (Nat.odd_iff.mpr (by omega))
  have g : T (2*L+1) = 3*L+2 := by omega
  have a : f (3*L+2) = f (2*L+1) := by
    rw [← g,h.stable _ (by omega) (by omega)]
  have w := petersham_split (petershamMark f) L
  have v := petersham_split f L
  have b := petersham_double h p
  have c := petersham_trit (petershamMark f) L
  rw [show petershamMark f (3*L+2) = petershamLevel (3*L+2)*f (2*L+1) by
    rw [petershamMark,a]] at c
  rw [show petershamMark f (2*L+1) = petershamLevel (2*L+1)*f (2*L+1) from rfl] at w
  rw [petersham_edge,petersham_edge,petershamGap]
  linear_combination c - 4/3*w + 1/3*(mousseline_next (petershamMark f) L) -
    8/9*v + 8/9*(mousseline_next f L) - b

end CollatzConjecture.Ceiling.DyadicClassTwoBalance

namespace CollatzConjecture.Ceiling.DyadicClassTwoBalance
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed QuadraticClassTwoSeed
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

lemma petersham_value (h : PetershamTest f N) (i : ℕ) :
    2/9*(f (2*i+1)/(2*(i:ℝ)+1)^2) ≤ f (2*i+1)*petershamGap (2*i+1) (3*i+2) ∧
    f (2*i+1)*petershamGap (2*i+1) (3*i+2) ≤ 16/9*(f (2*i+1)/(2*(i:ℝ)+1)^2) := by
  by_cases a : 2*i+1 < 64
  · simp [h.off _ a]
  have low : 64 ≤ 2*i+1 := by omega
  have t : 2*(3*i+2) = 3*(2*i+1)+1 := by omega
  have e : 2/9*(1/((2*i+1:ℕ):ℝ)^2) ≤ petershamGap (2*i+1) (3*i+2) ∧
      petershamGap (2*i+1) (3*i+2) ≤ 16/9*(1/((2*i+1:ℕ):ℝ)^2) :=
    petersham_scalar low t
  push_cast at e
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left e.1 (h.pos _))
    ring
  · refine (mul_le_mul_of_nonneg_left e.2 (h.pos _)).trans_eq ?_
    ring

/-- A signed test with no unknown cutoff on the low side. -/
theorem petersham_sandwich (h : PetershamTest f N) (p : 3*L ≤ N) :
    2/9*petershamOdd f L ≤ petershamRaw f L - petershamEdge f L ∧
    petershamRaw f L - petershamEdge f L ≤ 16/9*petershamOdd f L := by
  induction L with
  | zero => simp [petershamRaw,petershamEdge,petershamOdd,mousselineE,mousselineW]
  | succ L ih =>
    rw [petersham_step h p,petershamOdd,sum_range_succ,← petershamOdd]
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨c,d⟩ := petersham_value h L
    constructor <;> linarith only [a,b,c,d]

end CollatzConjecture.Ceiling.DyadicClassTwoBalance

namespace CollatzConjecture.Ceiling.DyadicClassTwoBalance
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed QuadraticClassTwoSeed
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
lemma petersham_rim (h : PetershamTest f N) (p : 2 ≤ b) (q : b ≤ n) :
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

lemma petersham_outside (h : PetershamTest f N) (p : 81 ≤ L) :
    mousselineW f (2*L) (3*L) ≤ 1/5*(1/(L:ℝ)) := by
  have t : (81:ℝ) ≤ L := by exact_mod_cast p
  have a : (0:ℝ) < 3*L-1 := by linarith
  have d : (0:ℝ) < 2*L-1 := by linarith
  refine (petersham_rim h (by omega : 2 ≤ 2*L) (by omega : 2*L ≤ 3*L)).trans ?_
  push_cast
  have d₂ : (0:ℝ) < L*2-1 := by linarith
  have d₃ : (0:ℝ) < L*3-1 := by linarith
  field_simp
  nlinarith



lemma petersham_cost (h : PetershamTest f N) (p : 81 ≤ L) :
    -(petershamEdge f L) ≤ petershamLevel (3*L)/(5*(L:ℝ)) := by
  have a : 0 ≤ mousselineW f L (2*L) :=
    sum_nonneg fun _ _ => div_nonneg (h.pos _) (by positivity)
  have b : 0 ≤ mousselineW (petershamMark f) L (2*L) := by
    refine sum_nonneg fun x _ => div_nonneg ?_ (by positivity)
    exact mul_nonneg (Nat.cast_nonneg _) (h.pos _)
  have c : mousselineW (petershamMark f) (2*L) (3*L) ≤
      petershamLevel (3*L)*mousselineW f (2*L) (3*L) := by
    unfold mousselineW
    rw [mul_sum]
    refine sum_le_sum fun x v => ?_
    have i : petershamLevel x ≤ petershamLevel (3*L) :=
      Nat.log_mono_right (Nat.pow_le_pow_left (mem_Ico.mp v).2.le 2)
    rw [petershamMark,← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i) (h.pos _)) (by positivity)
  have d := mul_le_mul_of_nonneg_left (petersham_outside h p)
      (Nat.cast_nonneg (petershamLevel (3*L)) : (0:ℝ) ≤ _)
  unfold petershamEdge
  refine le_trans ?_ ((c.trans d).trans_eq ?_)
  · linarith only [a,b]
  · rw [div_mul_eq_div_div]; ring

end CollatzConjecture.Ceiling.DyadicClassTwoBalance

namespace CollatzConjecture.Ceiling.DyadicClassTwoBalance
open Finset Filter Topology InvariantDensity TaoDensity SignedClassTwoSeed QuadraticClassTwoSeed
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

theorem petersham_bill (h : PetershamTest f N) (p : 3*L ≤ N) (t : 81 ≤ L)
    (o : Odd x) (q : x < 2*L) :
    2/9*(f x/(x:ℝ)^2) ≤ petershamRaw f L + petershamLevel (3*L)/(5*(L:ℝ)) := by
  have a : f x/(x:ℝ)^2 ≤ petershamOdd f L := by
    obtain ⟨i,rfl⟩ := o
    have e : i < L := by omega
    unfold petershamOdd
    push_cast
    exact single_le_sum (f:=fun i => f (2*i+1)/(2*(i:ℝ)+1)^2)
      (fun i _ => div_nonneg (h.pos _) (by positivity)) (mem_range.mpr e)
  linarith only [a,(petersham_sandwich h p).1,petersham_cost h t]

/-- At one nonpositive reading this entire initial interval is clear
of marks having value one. -/
theorem petersham_certify (h : PetershamTest f N) (p : 3*L ≤ N) (t : 81 ≤ L)
    (w : petershamRaw f L ≤ 0) (o : Odd x) (q : x < 2*L)
    (u : 9*x^2*petershamLevel (3*L) < 10*L) : f x ≠ 1 := by
  intro c
  have xp : 0 < x := by rw [Nat.odd_iff] at o; omega
  have a := petersham_bill h p t o q
  rw [c] at a
  have v : (2:ℝ)/9*(1/(x:ℝ)^2) ≤ petershamLevel (3*L)/(5*(L:ℝ)) := by
    linarith only [a,w]
  field_simp at v
  have b : (9:ℝ)*x^2*petershamLevel (3*L) < 10*L := by exact_mod_cast u
  linarith

end CollatzConjecture.Ceiling.DyadicClassTwoBalance
