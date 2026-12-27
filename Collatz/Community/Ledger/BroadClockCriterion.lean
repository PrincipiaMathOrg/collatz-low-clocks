import Collatz.Community.Ledger.BroadClockOrientation
import Collatz.Community.Ledger.HartSqrtSavingRoute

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
# The two broad-clock score criteria imply both open steps via Hart

For Ryan Sandford n-5d936fa00b and n-0f15084d1a. Applies Pandoro343's
HartSqrtSavingRoute (Matthew Hart's Part IV with the community
transfer) to the broad launch variant of Anton Shakov n-a9bd8a5d1a.

* broad_match identifies the actual orientation in HartRoute.
* broad_open_steps and broad_log_steps specialize to the fourth
  root upper height exponent and ceiling cube root observation time.
* broad_linear_steps uses immediate restart and just k dates.
* broad_linear_sign connects the last bound to every test
  of the ordinary visit-density inequality of LocalVisitTests.

These are implications only. No bound on the signed scores is assumed
outside the statements, and none is proved here.
-/

namespace CollatzConjecture.Ceiling.BroadClockCriterion
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux BroadClockOrientation WholeOctaveBlocks
open Frontier (DensityList targetExcess target_test)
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.OrientAdjPower

lemma broad_true (x : ℕ) : reachesOneBool x = true ↔ ReachesOne x := by
  by_cases a : ReachesOne x <;> simp [reachesOneBool,a]

lemma broad_false (x : ℕ) : reachesOneBool x = false ↔ ¬ReachesOne x := by
  by_cases a : ReachesOne x <;> simp [reachesOneBool,a]

lemma broad_match (k : ℕ) :
    orientCount reachesOneBool formX form3x2 true false (2^k) = (broadViolations k).card := by
  rw [orientCount,broadViolations,inputRow,pow_succ']
  simp_rw [formX_evalNat,form3x2_evalNat,broad_true,broad_false]

/-- At the broad clock, no merger, launch, restart or drift input
is left to assume. A single bound on finite signed sums suffices. -/
theorem broad_open_steps (C : ℝ) (k₀ : ℕ)
    (h : ∀ k ≥ k₀, (k:ℝ)^(1/2+1/4:ℝ)*broadBrief k ≤ C*2^k*broadM k) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  obtain ⟨L,D,_,d⟩ := broad_brief C
  apply HartRoute.collatz_of_orient_x_3x2_sqrt_saving_uncond (1/4) (by norm_num) D (L+k₀)
  intro k p
  rw [broad_match]
  exact d k (by omega) (h k (by omega))

theorem broad_log_steps (C : ℝ) (u : 0 < C) (k₀ : ℕ)
    (h : ∀ k ≥ k₀, Real.sqrt k*broadBrief k ≤ C*2^k*kk k) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  obtain ⟨L,D,_,d⟩ := broad_logarithmic C u
  apply HartRoute.collatz_of_orient_x_3x2_sqrt_saving_uncond (1/4) (by norm_num) D (L+k₀)
  intro k p
  rw [broad_match]
  exact d k (by omega) (h k (by omega))

/-- The immediate-restart score only has to be bounded from above
after division by the size of the full starting octave. -/
theorem broad_linear_steps (C : ℝ) (k₀ : ℕ)
    (h : ∀ k ≥ k₀, broadLinear k ≤ C*2^k) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  obtain ⟨L,D,_,d⟩ := broad_linear C
  apply HartRoute.collatz_of_orient_x_3x2_sqrt_saving_uncond (1/2) (by norm_num) D (L+k₀+1)
  intro k p
  have t : 0 < k := by omega
  rw [broad_match,show (1/2+1/2:ℝ)=1 by norm_num,Real.rpow_one,le_div_iff₀ (by positivity),mul_comm]
  exact d k (by omega) (h k (by omega))

theorem broad_linear_sign (C : ℝ) (k₀ : ℕ)
    (h : ∀ k ≥ k₀, broadLinear k ≤ C*2^k) (p : DensityList f) (K : ℕ) :
    targetExcess K f ≤ 0 := by
  obtain ⟨u,v⟩ := broad_linear_steps C k₀ h
  exact sub_nonpos.mpr ((target_test p).mpr (collatz_of_open_steps u v) K)

end CollatzConjecture.Ceiling.BroadClockCriterion
