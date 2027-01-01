import Collatz.Community.Ledger.SparseNonperiodicCover
import Collatz.Community.Ledger.PositiveParentTest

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
# A power lower bound for both terms of the positive parent sum

Write X for the fraction of a set of starts among 1,...,N. Give a
nonnegative payoff Q for the common set of two paths. Assume a
payoff of at least one whenever two selected starts have any
nonperiodic common point.

* lime_square gives [X - B/2^j]_+^2 <= 2^(19*j) E Q for all large
  j and N >= 2^(20*j). The set and payoff may vary arbitrarily.
* lime_power gives X^21 <= C max(E Q, X/N) for every N > 0.
* lime_three uses the common-set law to lower-bound escape agreement,
  agreement on an incoming stem to another cycle and their sum.
  The last is at least c (1-b_8)^21, with b_8 the target density.
  The powers and constants are not claimed to be optimal.

This uses SparseNonperiodicCover to avoid counting a bare periodic
orbit as a common stem. No assumption on which cycles exist or on
boundedness of any unobserved trajectory.
-/

namespace CollatzConjecture.Ceiling.PositiveParentLower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → ℝ}

/-- Only use pairs whose meeting is before any periodic part. -/
def LimeCharge (P : ℕ → Prop) (Q : Set ℕ → ℝ) :=
  (∀ x y, 0 ≤ Q (Common x y)) ∧ ∀ x y a, P x → P y → ¬Cyclic a →
    a ∈ Common x y → 1 ≤ Q (Common x y)

noncomputable def limeTag (j x : ℕ) :=
  if p : ValeLow j x then Classical.choose (vale_eligible p) else 0

def LimeSite (j : ℕ) (P : ℕ → Prop) (a x : ℕ) :=
  P x ∧ ValeLow j x ∧ limeTag j x = a

lemma lime_tag (h : ValeLow j x) :
    limeTag j x ∈ valeCover j ∧ reachesTarget (limeTag j x) x := by
  rw [limeTag,dite_eq_left h]
  exact Classical.choose_spec (vale_eligible h)

lemma lime_reach (g : LimeSite j P a x) : reachesTarget a x :=
  g.2.2 ▸ (lime_tag g.2.1).2

lemma lime_one (j : ℕ) (P : ℕ → Prop) (x : ℕ) :
    flag (P x) - flag (¬ValeLow j x) ≤
      ∑ a ∈ valeCover j, flag (LimeSite j P a x) := by
  by_cases h : P x ∧ ValeLow j x
  · have g : LimeSite j P (limeTag j x) x := ⟨h.1,h.2,rfl⟩
    rw [flag_yes h.1,flag_no (not_not.mpr h.2),sub_zero,← flag_yes g]
    exact single_le_sum (f:=fun a => flag (LimeSite j P a x))
      (fun a _ => (flag_bounds _).1) (lime_tag h.2).1
  refine le_trans ?_ (sum_nonneg fun _ _ => (flag_bounds _).1)
  apply sub_nonpos.mpr
  by_cases p : P x
  · rw [flag_yes (show ¬ValeLow j x from fun s => h ⟨p,s⟩)]
    exact (flag_bounds _).2
  rw [flag_no p]
  exact (flag_bounds _).1

end CollatzConjecture.Ceiling.PositiveParentLower

namespace CollatzConjecture.Ceiling.PositiveParentLower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → ℝ}

noncomputable def limeMass (j N : ℕ) (P : ℕ → Prop) (a : ℕ) :=
  positiveStartsFraction (LimeSite j P a) N

lemma lime_mass (j N : ℕ) (P : ℕ → Prop)
    (u : positiveStartsFraction (fun x => ¬ ValeLow j x) N ≤ B) :
    max 0 (positiveStartsFraction P N - B) ≤ ∑ a ∈ valeCover j, limeMass j N P a := by
  refine max_le ?_ ((sub_le_sub_left u _).trans ?_)
  · refine sum_nonneg fun a _ => ?_
    rw [limeMass,← total_norm]
    exact div_nonneg (sum_nonneg fun _ _ => (flag_bounds _).1) (by positivity)
  simp only [limeMass,← total_norm,total,← sub_div,← sum_div,← sum_sub_distrib]
  rw [sum_comm (s:=valeCover j)]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => lime_one j P x) (by positivity)

lemma lime_joint (c : LimeCharge P Q) (j x y : ℕ) :
    (∑ a ∈ valeCover j, flag (LimeSite j P a x) * flag (LimeSite j P a y)) ≤
      Q (Common x y) := by
  by_cases e : ∃ a ∈ valeCover j, LimeSite j P a x ∧ LimeSite j P a y
  · obtain ⟨a,u,s,t⟩ := e
    rw [sum_eq_single_of_mem a u]
    · rw [flag_yes s,flag_yes t,mul_one]
      exact c.2 x y a s.1 t.1 (vale_clean u) ⟨lime_reach s,lime_reach t⟩
    intro i _ q
    have h : ¬LimeSite j P i x := fun v => q (v.2.2.symm.trans s.2.2)
    rw [flag_no h,zero_mul]
  refine le_trans (le_of_eq (sum_eq_zero ?_)) (c.1 x y)
  intro i p
  by_cases h : LimeSite j P i x
  · have g : ¬LimeSite j P i y := fun v => e ⟨i,p,h,v⟩
    rw [flag_no g,mul_zero]
  rw [flag_no h,zero_mul]

end CollatzConjecture.Ceiling.PositiveParentLower

namespace CollatzConjecture.Ceiling.PositiveParentLower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → ℝ}

lemma lime_sum (c : LimeCharge P Q) (j N : ℕ) :
    (∑ a ∈ valeCover j, limeMass j N P a ^ 2) ≤ mean N Q := by
  let G (t : ℕ × ℕ) (a : ℕ) := flag (LimeSite j P a t.1) * flag (LimeSite j P a t.2)
  calc
    _ = (∑ t ∈ square N, ∑ a ∈ valeCover j, G t a)/(N:ℝ)^2 := by
      rw [sum_comm,sum_div]
      refine sum_congr rfl fun a _ => ?_
      unfold G
      rw [← square_product (fun x => flag (LimeSite j P a x)) (fun x => flag (LimeSite j P a x)),
        ← sq,← div_pow,limeMass,← total_norm]
      rfl
    _ ≤ _ := div_le_div_of_nonneg_right (sum_le_sum fun t _ => lime_joint c j t.1 t.2) (sq_nonneg _)

lemma lime_cauchy (c : LimeCharge P Q)
    (u : positiveStartsFraction (fun x => ¬ ValeLow j x) N ≤ B)
    (z : ((valeCover j).card:ℝ) ≤ (2:ℝ)^(19*j)) :
    max 0 (positiveStartsFraction P N - B) ^ 2 ≤ 2^(19*j) * mean N Q := by
  let g := limeMass j N P
  have v := lime_mass j N P u
  have h : (0:ℝ) ≤ max 0 (positiveStartsFraction P N - B) := le_max_left ..
  have a : (∑ a ∈ valeCover j, g a)^2 ≤ ((valeCover j).card:ℝ) *
      ∑ a ∈ valeCover j, g a ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (valeCover j) (fun _ => (1:ℝ)) g
  exact ((sq_le_sq₀ h (h.trans v)).mpr v).trans
    (a.trans (mul_le_mul z (lime_sum c j N) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))

/-- Uniform in the set of starts and in the nonnegative payoff on
shared states. Both can be chosen after fixing j and N. -/
theorem lime_square :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ N ≥ cragH j,
      ∀ P Q, LimeCharge P Q →
        max 0 (positiveStartsFraction P N - B/2^j) ^ 2 ≤ 2^(19*j) * mean N Q := by
  obtain ⟨B,h,v⟩ := vale_access
  refine ⟨B,h,?_⟩
  filter_upwards [vale_rank,eventually_ge_atTop 1] with j z u
  exact fun N p _ _ c => lime_cauchy c (v j N u p) z

end CollatzConjecture.Ceiling.PositiveParentLower

namespace CollatzConjecture.Ceiling.PositiveParentLower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → ℝ}

lemma lime_bounds (N : ℕ) (P : ℕ → Prop) :
    0 ≤ positiveStartsFraction P N ∧ positiveStartsFraction P N ≤ 1 := by
  refine ⟨?_,prob_le ..⟩
  rw [← total_norm]
  exact div_nonneg (sum_nonneg fun _ _ => (flag_bounds _).1) (by positivity)

/-- Choose a scale from the mass, independently of the sample size. -/
lemma lime_scale (a : 0 < X) (b : X ≤ 1) (h : 0 < B) (k : ℕ) :
    ∃ j ≥ k, B/2^j ≤ X/2 ∧ X*2^j ≤ 2^k + 4*B := by
  have t := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop (2*B/X))
  have g : ∃ j ≥ k, 2*B ≤ X*2^j := by
    obtain ⟨j,l,w⟩ := ((eventually_ge_atTop k).and t).exists
    exact ⟨j,l,(div_le_iff₀' a).mp w⟩
  let j := Nat.find g
  obtain ⟨l,w⟩ := Nat.find_spec g
  refine ⟨j,l,(div_le_iff₀ (by positivity)).mpr (by change 2*B ≤ X*2^j at w;linarith only [w]),?_⟩
  have d : k ≤ j := l
  rcases d.eq_or_lt with r|r
  · rw [← r]
    linarith only [mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ 2^k by positivity),h]
  have u : ¬(k ≤ j-1 ∧ 2*B ≤ X*2^(j-1)) := Nat.find_min g (show j-1 < j by omega)
  have f : X*2^(j-1) < 2*B := lt_of_not_ge (fun e => u ⟨by omega,e⟩)
  have v : (2:ℝ)^j = 2^(j-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [v]
  linarith only [f,show (0:ℝ) ≤ 2^k by positivity]

end CollatzConjecture.Ceiling.PositiveParentLower

namespace CollatzConjecture.Ceiling.PositiveParentLower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → ℝ}

lemma lime_main (a : 0 < X) (v : X * 2^j ≤ U₁) (t : B/2^j ≤ X/2)
    (g : max 0 (X-B/2^j)^2 ≤ 2^(19*j)*Y) (p : 0 ≤ Y) :
    X^21 ≤ 4*U₁^19*Y := by
  have b : X/2 ≤ max 0 (X-B/2^j) := le_max_of_le_right (by linarith only [t])
  have d := ((sq_le_sq₀ (by positivity) (le_max_left ..)).mpr b).trans g
  calc
    _ = 4*(X/2)^2*X^19 := by ring
    _ ≤ 4*(2^(19*j)*Y)*X^19 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d (by norm_num)) (by positivity)
    _ = 4*(X*2^j)^19*Y := by rw [mul_comm 19 j,pow_mul];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) v 19) (by norm_num)) p

lemma lime_small (l : N < cragH j) (n : 0 < N) (a : 0 < X) (v : X*2^j ≤ U₁) :
    X^21 ≤ U₁^20*(X/N) := by
  have t : (N:ℝ) ≤ (2:ℝ)^(20*j) := by exact_mod_cast l.le
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (N:ℝ))]
  calc
    _ ≤ X^21*2^(20*j) := mul_le_mul_of_nonneg_left t (by positivity)
    _ = (X*2^j)^20*X := by rw [mul_comm 20 j,pow_mul];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) v 20) a.le

end CollatzConjecture.Ceiling.PositiveParentLower

namespace CollatzConjecture.Ceiling.PositiveParentLower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → ℝ}

/-- A universal finite inverse bound. The diagonal price U/N is
needed only at scales larger than the sample. -/
theorem lime_power :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℕ → Prop) (Q : Set ℕ → ℝ), LimeCharge P Q →
      ∀ N > 0, (positiveStartsFraction P N)^21 ≤
        C*max (mean N Q) (positiveStartsFraction P N/N) := by
  obtain ⟨B,h,v⟩ := lime_square
  obtain ⟨k,w⟩ := eventually_atTop.1 v
  let U := (2:ℝ)^k + 4*B
  have g : 0 < U := by unfold U; positivity
  obtain ⟨C,s,d₁,d₂⟩ : ∃ C : ℝ, 0 < C ∧ 4*U^19 ≤ C ∧ U^20 ≤ C :=
    ⟨max (4*U^19) (U^20),by positivity,le_max_left _ _,le_max_right _ _⟩
  refine ⟨C,s,?_⟩
  intro P Q c N n
  obtain ⟨a,b⟩ := lime_bounds N P
  have p : 0 ≤ mean N Q := div_nonneg
    (sum_nonneg fun t _ => c.1 t.1 t.2) (sq_nonneg _)
  rcases a.eq_or_lt with r|r
  · rw [← r,zero_pow (by decide : 21 ≠ 0)]
    positivity
  obtain ⟨j,l,t,d⟩ := lime_scale r b h k
  rcases le_or_gt (cragH j) N with i|i
  · have z := lime_main r d t (w j l N i P Q c) p
    have e := mul_le_mul d₁ (le_max_left (mean N Q) (positiveStartsFraction P N/N)) p s.le
    exact z.trans e
  have z := lime_small i n r d
  have y : 0 ≤ positiveStartsFraction P N / N := div_nonneg r.le (by positivity)
  have e := mul_le_mul d₂ (le_max_right (mean N Q) (positiveStartsFraction P N/N)) y s.le
  exact z.trans e

theorem lime_limit :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℕ → Prop) (Q : Set ℕ → ℝ), LimeCharge P Q →
      ∀ X Y : ℝ, Tendsto (positiveStartsFraction P) atTop (𝓝 X) →
        Tendsto (fun N => mean N Q) atTop (𝓝 Y) → X^21 ≤ C*Y := by
  obtain ⟨C,g,f⟩ := lime_power
  refine ⟨C,g,?_⟩
  intro P Q c X Y a b
  have p : 0 ≤ Y := ge_of_tendsto' b fun N => div_nonneg
    (sum_nonneg fun t _ => c.1 t.1 t.2) (sq_nonneg _)
  have z := (b.max (a.div_atTop tendsto_natCast_atTop_atTop)).const_mul C
  rw [max_eq_left p] at z
  exact le_of_tendsto_of_tendsto (a.pow 21) z
    ((eventually_gt_atTop 0).mono fun N n => f P Q c N n)

end CollatzConjecture.Ceiling.PositiveParentLower

namespace CollatzConjecture.Ceiling.PositiveParentLower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → ℝ}

lemma lime_escape : LimeCharge (fun x => ¬Bounded x) (fun s => flag s.Infinite) := by
  refine ⟨fun _ _ => (flag_bounds _).1,?_⟩
  intro x y a p _ _ r
  exact le_of_eq (flag_yes (common_infinite.mpr ⟨common_nonempty.mp ⟨a,r⟩,p⟩)).symm

lemma lime_other : LimeCharge Other (fun s => flag (OtherFork s)) := by
  refine ⟨fun _ _ => (flag_bounds _).1,?_⟩
  intro x y a p _ u r
  apply le_of_eq
  symm
  apply flag_yes
  have b : 8 ∉ Common x y := fun v => p.2 (follows v.1 ⟨3,by decide⟩)
  rcases transient_common r u with t|t
  · exact ((common_infinite.mp t).2 p.1).elim
  exact ⟨t,b⟩

lemma lime_miss : LimeCharge Miss opalTotal := by
  refine ⟨fun _ _ => add_nonneg (flag_bounds _).1 (flag_bounds _).1,?_⟩
  intro x y a p _ u r
  have b : 8 ∉ Common x y := fun v => p (follows v.1 ⟨3,by decide⟩)
  unfold opalTotal
  rcases transient_common r u with t|t
  · rw [flag_yes t]
    exact le_add_of_nonneg_right (flag_bounds _).1
  rw [flag_yes (show OtherFork (Common x y) from ⟨t,b⟩)]
  exact le_add_of_nonneg_left (flag_bounds _).1

lemma lime_total (N : ℕ) :
    mean N opalTotal = observation N Set.Infinite + observation N OtherFork := by
  unfold opalTotal
  rw [mean_add,mean_event,mean_event]

lemma lime_misses (p : DensityList f) :
    Tendsto (positiveStartsFraction Miss) atTop (𝓝 (1 - f 8)) := by
  rw [same_density p]
  apply ((p 1).const_sub 1).congr'
  filter_upwards [eventually_gt_atTop 0] with N n
  exact (miss_sample n).symm.trans (total_norm N Miss)

end CollatzConjecture.Ceiling.PositiveParentLower

namespace CollatzConjecture.Ceiling.PositiveParentLower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth SparseNonperiodicCover InwardBalance PositiveParentTest
open CertifiedTargetMargin (Miss same_density prob_le total_norm miss_sample total)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → ℝ}

/-- The three inverse estimates. The first is for escape alone, the
second for all foreign cycles and the third for the positive parent
sum with the contribution at 8 removed. -/
theorem lime_three :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℕ → ℝ) (μ : (Set ℕ → Prop) → ℝ),
      DensityList f → CommonLaw μ →
        escapeRate^21 ≤ C*μ Set.Infinite ∧ otherRate^21 ≤ C*μ OtherFork ∧
        (1-f 8)^21 ≤ C*opalValue μ := by
  obtain ⟨C,g,v⟩ := lime_limit
  refine ⟨C,g,?_⟩
  intro f μ p h
  refine ⟨v _ _ lime_escape _ _ escape_law (event_limit h Set.Infinite),
    v _ _ lime_other _ _ other_fraction (event_limit h OtherFork),
    v _ _ lime_miss _ _ (lime_misses p) ?_⟩
  exact ((event_limit h Set.Infinite).add (event_limit h OtherFork)).congr fun N =>
    (mean_add N (fun s => flag s.Infinite) (fun s => flag (OtherFork s))).symm

theorem lime_finite :
    ∃ C : ℝ, 0 < C ∧ ∀ N > 0,
      (1 - densitiesAt N 1)^21 ≤ C *
        max (observation N Set.Infinite + observation N OtherFork)
          ((1 - densitiesAt N 1)/N) := by
  obtain ⟨C,g,v⟩ := lime_power
  refine ⟨C,g,?_⟩
  intro N n
  rw [← miss_sample n,total_norm,← lime_total]
  exact v _ _ lime_miss N n

end CollatzConjecture.Ceiling.PositiveParentLower
