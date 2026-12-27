import Collatz.Community.Ledger.SharedArrowComplete
import Collatz.Community.Ledger.PositiveParentLower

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
# Compare unmarked mass with the recorded square at every size

Let U be the number unmarked at 8 on [N,2*N), after pooling n ordinary
arrows per start. Let W be basaltPrice, the sum of squares of terminal
and gate counts with a singleton for each bare cycle input.

One absolute integer K >= 1 works in
    U^(p+1) <= 16*K^p * W * N^(p-1)
for every N > 0, p >= 20, 2*N <= 5*2^n, N <= 3*2^(p*n/33).
At the opening depth take p = 33. At the longer depth take p = 20.
The opposite bound W <= U^2 holds without any depth restriction.

Use the finite estimate of SharedArrowComplete at the first scale j
with 2^j U/N large enough. If either the sample or the clock is too
small, the singleton lower bound already suffices. The power bound
has no additive error, but K is existential. No upper estimate forcing
the price to vanish is claimed.
-/

namespace CollatzConjecture.Ceiling.SharedArrowInverse
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth SharedArrowThreshold SharedArrowComplete PositiveParentLower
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

/-- The extra sample condition is automatic at p = 33. At p = 20
it is enough to record a longer initial path from every input. -/
def LoamDepth (N n p : ℕ) :=
  20 ≤ p ∧ 2*N ≤ 5*2^n ∧ N ≤ 3*2^(p*n/33)

lemma loam_depth (q : 2*N ≤ 5*2^n) : LoamDepth N n 33 := by
  refine ⟨by decide,q,?_⟩
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 33)]
  omega

lemma loam_small (h : LoamDepth N n p) (b : 1 ≤ j) (v : ¬BasaltClock N n j) :
    (N:ℝ) ≤ 16*((2:ℝ)^j)^p := by
  have t : N ≤ 16*(2^j)^p := by
    rw [← pow_mul]
    have w := Nat.one_le_pow (j*p) 2 (by decide)
    by_cases g : 16 < N
    · by_cases q : 3*cragH j ≤ 2*N
      · have d : n < 33*j := lt_of_not_ge (fun r => v ⟨g,b,q,h.2.1,r⟩)
        have u : p*n/33 ≤ j*p := by
          have a := Nat.mul_le_mul_left p d.le
          rw [show p*(33*j)=j*p*33 by ring] at a
          omega
        exact h.2.2.trans (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by decide) u))
      have c : cragH j ≤ 2^(j*p) := by
        unfold cragH
        rw [mul_comm j p]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h.1)
      omega
    omega
  exact_mod_cast t

end CollatzConjecture.Ceiling.SharedArrowInverse

namespace CollatzConjecture.Ceiling.SharedArrowInverse
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth SharedArrowThreshold SharedArrowComplete PositiveParentLower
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

noncomputable def loamRate (N n : ℕ) := 1-(onyxScan N n:ℝ)/N
noncomputable def loamValue (N n : ℕ) := (basaltPrice N n:ℝ)/(N:ℝ)^2

lemma loam_rate (g : 0 < N) (n : ℕ) :
    loamRate N n = ((N-onyxScan N n : ℕ):ℝ)/N := by
  rw [loamRate,onyx_scan,Nat.cast_sub (onyx_count ..),sub_div,div_self (by positivity : (N:ℝ) ≠ 0)]

lemma loam_unit (g : 0 < N) (n : ℕ) : 0 ≤ loamRate N n ∧ loamRate N n ≤ 1 := by
  constructor
  · rw [loam_rate g];positivity
  exact sub_le_self _ (by positivity)

lemma loam_value (g : 0 < N) (n : ℕ) :
    loamRate N n / N ≤ loamValue N n ∧ loamValue N n ≤ loamRate N n ^ 2 := by
  obtain ⟨p,q⟩ := basalt_upper N n
  rw [loam_rate g,loamValue,div_pow,div_div,← sq]
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast p) (sq_nonneg _),
    div_le_div_of_nonneg_right (by exact_mod_cast q) (sq_nonneg _)⟩

lemma loam_low (a : 0 < X) (d : X*2^j ≤ U₁) (g : 0 < N)
    (w : (N:ℝ) ≤ 16*((2:ℝ)^j)^p) (r : X/N ≤ Y) : X^(p+1) ≤ 16*U₁^p*Y := by
  have t : 0 ≤ U₁ := le_trans (by positivity) d
  refine le_trans ?_ (mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ 16*U₁^p))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < N)]
  calc
    _ ≤ X^(p+1)*(16*(2^j)^p) := mul_le_mul_of_nonneg_left w (by positivity)
    _ = 16*(X*2^j)^p*X := by rw [pow_succ X,mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) d p) (by norm_num)) a.le

end CollatzConjecture.Ceiling.SharedArrowInverse

namespace CollatzConjecture.Ceiling.SharedArrowInverse
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth SharedArrowThreshold SharedArrowComplete PositiveParentLower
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

lemma loam_high (a : 0 < X) (b : X ≤ 1) (d : X*2^j ≤ U₁) (u : 1 ≤ U₁)
    (w : 20 ≤ p) (t : B/2^j ≤ X/2)
    (r : max 0 (X-B/2^j)^2 ≤ 2^(19*j)*Y) (v : 0 ≤ Y) :
    X^(p+1) ≤ 16*U₁^p*Y := by
  have g : X^(p+1) ≤ X^21 := pow_le_pow_of_le_one a.le b (by omega)
  have f : U₁^19 ≤ U₁^p := pow_le_pow_right₀ u (by omega)
  have e := lime_main a d t r v
  have l : 0 ≤ U₁ := zero_le_one.trans u
  exact g.trans (e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (by norm_num) f (by positivity) (by norm_num)) v))

lemma loam_compare (N n : ℕ) :
    (basaltSquare N n:ℝ)/(N:ℝ)^2 ≤ loamValue N n := by
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  exact_mod_cast (basalt_credit N n).1

end CollatzConjecture.Ceiling.SharedArrowInverse

namespace CollatzConjecture.Ceiling.SharedArrowInverse
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth SharedArrowThreshold SharedArrowComplete PositiveParentLower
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

/-- The comparison interpolates between exponents 34 and 21.
There is just one constant for all p, recording depths and sizes. -/
theorem loam_power :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p N n : ℕ, 0 < N → LoamDepth N n p →
      loamRate N n ^ (p+1) ≤ 16*C^p*loamValue N n := by
  obtain ⟨B,h,v⟩ := basalt_inverse
  obtain ⟨k,w⟩ := eventually_atTop.1 (v.and (eventually_ge_atTop 1))
  let C := (2:ℝ)^k+4*B
  have b : 1 ≤ C := le_add_of_le_of_nonneg (one_le_pow₀ (by norm_num)) (by positivity)
  have f : 0 ≤ C := zero_le_one.trans b
  refine ⟨C,b,?_⟩
  intro p N n g q
  obtain ⟨a,l⟩ := loam_unit g n
  have z : 0 ≤ loamValue N n := by unfold loamValue;positivity
  rcases a.eq_or_lt with r|r
  · rw [← r,zero_pow (by omega : p+1 ≠ 0)]
    positivity
  obtain ⟨j,l₀,t,d⟩ := lime_scale r l h k
  obtain ⟨c,m⟩ := w j l₀
  by_cases e : BasaltClock N n j
  · have s := (c N n e).trans
      (mul_le_mul_of_nonneg_left (loam_compare N n) (by positivity))
    exact loam_high r l d b q.1 t s z
  exact loam_low r d g (loam_small q m e) (loam_value g n).1

end CollatzConjecture.Ceiling.SharedArrowInverse

namespace CollatzConjecture.Ceiling.SharedArrowInverse
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth SharedArrowThreshold SharedArrowComplete PositiveParentLower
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

lemma loam_cast (g : 0 < N) (s : 1 ≤ p)
    (r : loamRate N n ^ (p+1) ≤ 16*(K:ℝ)^p*loamValue N n) :
    (N-onyxScan N n)^(p+1) ≤ 16*K^p*basaltPrice N n*N^(p-1) := by
  rw [loam_rate g,div_pow,loamValue,div_le_iff₀ (by positivity)] at r
  have t : ((↑(N-onyxScan N n):ℝ))^(p+1) ≤
      16*(K:ℝ)^p*(basaltPrice N n:ℝ)*(N:ℝ)^(p-1) := by
    refine r.trans_eq ?_
    have e : (N:ℝ)^(p+1) = (N:ℝ)^2*(N:ℝ)^(p-1) := by
      rw [← pow_add,show 2+(p-1)=p+1 by omega]
    rw [e,← mul_assoc,mul_assoc (16*(K:ℝ)^p),div_mul_cancel₀ _ (by positivity)]
  exact_mod_cast t

/-- All quantities in the inequality are finite integer functions of
N, n and p. The constant K is existential. -/
theorem loam_integer :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ p N n : ℕ, 0 < N → LoamDepth N n p →
      (N-onyxScan N n)^(p+1) ≤ 16*K^p*basaltPrice N n*N^(p-1) := by
  obtain ⟨C,h,f⟩ := loam_power
  obtain ⟨K,k⟩ := exists_nat_gt C
  have u := h.trans k.le
  refine ⟨K,by exact_mod_cast u,?_⟩
  intro p N n g q
  refine loam_cast g ((by decide : 1 ≤ 20).trans q.1) ((f p N n g q).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h) k.le _) (by norm_num))
    (by unfold loamValue;positivity)

end CollatzConjecture.Ceiling.SharedArrowInverse

namespace CollatzConjecture.Ceiling.SharedArrowInverse
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth SharedArrowThreshold SharedArrowComplete PositiveParentLower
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

/-- The opening clock has no extra depth hypothesis. -/
theorem loam_open :
    ∃ C : ℝ, 0 < C ∧ ∀ N n : ℕ, 0 < N → 2*N ≤ 5*2^n →
      loamRate N n ^ 34 ≤ C*loamValue N n ∧ loamValue N n ≤ loamRate N n ^ 2 := by
  obtain ⟨C,h,f⟩ := loam_power
  have v : 0 < C := lt_of_lt_of_le zero_lt_one h
  exact ⟨16*C^33,by positivity,fun N n g q => ⟨f _ N n g (loam_depth q),(loam_value g n).2⟩⟩

theorem loam_deep :
    ∃ C : ℝ, 0 < C ∧ ∀ N n : ℕ, 0 < N → 2*N ≤ 5*2^n → N ≤ 3*2^(20*n/33) →
      loamRate N n ^ 21 ≤ C*loamValue N n ∧ loamValue N n ≤ loamRate N n ^ 2 := by
  obtain ⟨C,h,f⟩ := loam_power
  have v : 0 < C := lt_of_lt_of_le zero_lt_one h
  exact ⟨16*C^20,by positivity,fun N n g q s =>
    ⟨f 20 N n g ⟨le_rfl,q,s⟩,(loam_value g n).2⟩⟩

end CollatzConjecture.Ceiling.SharedArrowInverse
