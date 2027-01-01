import Collatz.Community.Ledger.ArithmeticOpening
import Collatz.Community.Ledger.ComponentSavings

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
# Harmonic contraction for the actual arithmetic survivor sum

For Anton's a0748df7. Use the complete old-start arithmetic sum
with all resets, high runs and the 16*i timeout, as defined in
ArithmeticOpening. This is the forward implication of O5 under
Reading A in n-32c9349f13 by DreamingOfClouds.

* dimity_summable. Savings are summable for blocks of bounded
  overlap, including every schedule with fixed width.
* dimity_of_savings. At each positive threshold, any nonsummable
  lower bound on active savings gives the two official steps.
* dimity_harmonic. The exact harmonic contraction with width two
  and squared errors implies the two official steps.

The existence of the schedule remains open.
-/

namespace CollatzConjecture.Ceiling.ArithmeticHarmonic
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge PermanentComponentFees ArithmeticOpening ComponentSavings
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

noncomputable def dimityBalance (k : ℕ) := dimityA k k + 600*cassiaRatio^k

lemma dimity_balance (k : ℕ) : 0 ≤ dimityBalance k :=
  add_nonneg (dimity_A_pos _ _) (mul_nonneg (by norm_num) (pow_nonneg cassia_pos.le _))

lemma dimity_save (s : k ≤ j) :
    dimityA k k - dimityA k j ≤ dimityBalance k - dimityBalance j := by
  unfold dimityBalance
  linarith only [dimity_tail s le_rfl]

lemma dimity_anti : Antitone dimityBalance := by
  intro k j s
  exact sub_nonneg.mp ((sub_nonneg.mpr (dimity_decrease s)).trans (dimity_save s))

theorem dimity_summable {a b : ℕ → ℕ} (l : StrictMono a)
    (u : ∀ i, a i ≤ b i) (t : ∀ i, b i ≤ a (i+r)) :
    Summable (fun i => dimityA (a i) (a i) - dimityA (a i) (b i)) :=
  (bounded_overlap_sum dimity_balance dimity_anti l u t).of_nonneg_of_le
    (fun i => sub_nonneg.mpr (dimity_decrease (u i))) (fun i => dimity_save (u i))

theorem dimity_of_savings
    (h : ∀ ε : ℝ, 0 < ε → ∃ (a b : ℕ → ℕ) (r : ℕ) (v : ℕ → ℝ),
      StrictMono a ∧ (∀ i, a i ≤ b i) ∧ (∀ i, b i ≤ a (i+r)) ∧
      (∀ i, 0 ≤ v i) ∧ ¬Summable v ∧
      ∀ᶠ i in atTop, ε < dimityA (a i) (a i) →
        v i ≤ dimityA (a i) (a i) - dimityA (a i) (b i)) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply steps_of_zero
  by_contra v
  have p := lt_of_le_of_ne caper_positive (Ne.symm v)
  obtain ⟨a,b,r,w,l,u,t,f,d,s⟩ := h (caperLimit/2) (by linarith)
  have lim : Tendsto (fun i => cardamomC (a i) (a i)) atTop (𝓝 caperLimit) :=
    caper_diagonal.comp l.tendsto_atTop
  obtain ⟨K,z⟩ := eventually_atTop.1 ((lim.eventually (lt_mem_nhds (half_lt_self p))).and s)
  apply d
  apply (summable_nat_add_iff K).mp
  have g := (summable_nat_add_iff K).mpr (dimity_summable l u t)
  exact g.of_nonneg_of_le (fun _ => f _) fun i =>
    (z (i+K) (by omega)).2 ((z (i+K) (by omega)).1.trans_le (dimity_compare le_rfl))

end CollatzConjecture.Ceiling.ArithmeticHarmonic

namespace CollatzConjecture.Ceiling.ArithmeticHarmonic
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge PermanentComponentFees ArithmeticOpening ComponentSavings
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

/-- The arithmetic contraction in Anton's message a0748df7.
Eligibility stays at the opening. The reset checks continue at
the closing resolution. -/
def DimityHarmonic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (a : ℕ → ℕ) (c : ℝ), StrictMono a ∧ 0 ≤ c ∧
    ∀ i, ε < dimityA (a i) (a i) →
      dimityA (a i) (a i+2) ≤ (1-1/((i:ℝ)+2))*dimityA (a i) (a i) + c/((i:ℝ)+2)^2

theorem dimity_harmonic (h : DimityHarmonic) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply dimity_of_savings
  intro ε p
  obtain ⟨a,c,l,_,d⟩ := h ε p
  have n : ∀ i : ℕ, (0:ℝ) ≤ 1/((i:ℝ)+2) := fun i => by positivity
  have v := net_not_summable p n budget_harmonic (budget_error c)
  refine ⟨a,fun i => a i+2,2,_,l,fun i => Nat.le_add_right _ _,fun i => budget_space l i 2,
    fun _ => le_max_left _ _,v,Eventually.of_forall ?_⟩
  intro i e
  apply max_le (sub_nonneg.mpr (dimity_decrease (Nat.le_add_right _ _)))
  linarith only [d i e,mul_le_mul_of_nonneg_right e.le (n i)]

end CollatzConjecture.Ceiling.ArithmeticHarmonic
