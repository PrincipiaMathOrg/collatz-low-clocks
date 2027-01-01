import Collatz.Community.Ledger.UniformForwardLabels
import Collatz.Community.Ledger.CentralForwardScore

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
# A fixed-list signed score at the sharp pointwise scale

For Anton Shakov n-a9bd8a5d1a and n-012906d32a. Use the same
broad launch, 64-block score and clocks as CriticalForwardScore.
Put Q = 2^k / sqrt(k). For any set S of genuine forward violations,
abs(P)/(M Q) <= 62 |S| / Q and
|S| / Q <= 10 P/(M Q) + O(k^(-1/4)).
Here P only scores the original rows in S and in the broad sample.

teak_sharp. The count of permanent forward violations divided by Q
has positive lower limit iff for some fixed H and delta > 0, on
every sufficiently large octave P >= delta M Q for all admissible
clocks when S consists of the finite central-to-foreign rows
with both free minima < H. The common resolution on a row can
vary arbitrarily above 150*(k+3). The proof uses eventual exactness
of each fixed list in UniformForwardLabels.

No assertion that either open step fails or that failure implies
the sharp lower bound. The latter is a separate paper argument.
-/

namespace CollatzConjecture.Ceiling.FixedForwardScore
open Finset Filter Topology UniformForwardLabels CentralForwardScore CriticalForwardScore BroadClockOrientation WholeOctaveBlocks SelectedBlockTime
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


/-- The normalized raw score on an arbitrary subset of broad rows
in one octave, at the square-root scale. -/
noncomputable def teakScore (k U M : ℕ) (S : Finset ℕ) :=
  (k:ℝ) * chestnutScore k U M S

lemma teak_arm (k U M x : ℕ) :
    |armScore k U M x| ≤ 62*(M:ℝ) := by
  have v : 64*(blockNumber k U M x:ℝ) ≤ M := by exact_mod_cast number_le k U M x
  unfold armScore blockScore
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g:=fun _ => (3968:ℝ)) (fun _ _ => (cost_limits _).2)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  linarith only [v]

lemma teak_sum (k U M : ℕ) (S : Finset ℕ) :
    |tideScore k U M (broadRows k U ∩ S)| ≤ S.card*(62*(M:ℝ)) := by
  unfold tideScore
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g:=fun _ => 62*(M:ℝ)) (fun _ _ => teak_arm ..)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) (by positivity)

lemma teak_score (k U M : ℕ) (S : Finset ℕ) :
    teakScore k U M S = Real.sqrt k * tideScore k U M (broadRows k U ∩ S) / (2^k * M) := by
  by_cases z : k = 0
  · simp [teakScore,z]
  by_cases w : M = 0
  · simp [teakScore,chestnutScore,w]
  have e : 0 < (k:ℝ) := by positivity
  unfold teakScore chestnutScore
  field_simp
  rw [Real.sq_sqrt e.le,mul_comm]

end CollatzConjecture.Ceiling.FixedForwardScore

namespace CollatzConjecture.Ceiling.FixedForwardScore
open Finset Filter Topology UniformForwardLabels CentralForwardScore CriticalForwardScore BroadClockOrientation WholeOctaveBlocks SelectedBlockTime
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


lemma teak_abs (k U M : ℕ) (S : Finset ℕ) :
    |teakScore k U M S| ≤ 62*laburnumMass k S := by
  by_cases w : M = 0
  · rw [teak_score,w]
    simp only [Nat.cast_zero,mul_zero,div_zero,abs_zero]
    unfold laburnumMass
    positivity
  rw [teak_score,abs_div,abs_of_pos (show 0 < (2:ℝ)^k * M by positivity),
    abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (teak_sum k U M S) (Real.sqrt_nonneg _)) (by positivity)).trans_eq ?_
  unfold laburnumMass
  field_simp

lemma teak_units (p : 0 < k) (S : Finset ℕ) :
    (k:ℝ)*((S.card:ℝ) / 2^k / Real.sqrt k) = laburnumMass k S := by
  have e : 0 < (k:ℝ) := by positivity
  unfold laburnumMass
  field_simp
  rw [Real.sq_sqrt e.le,mul_comm]

theorem teak_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ k U M : ℕ, 1032 ≤ k → SpruceClock k U M →
      ∀ S : Finset ℕ, S ⊆ broadViolations k →
      laburnumMass k S ≤ C/(k:ℝ)^(1/4:ℝ) + 10*teakScore k U M S := by
  obtain ⟨C,c,d⟩ := chestnut_bound
  refine ⟨C,c,fun k U M j h S p => ?_⟩
  have e : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have f := mul_le_mul_of_nonneg_left (d k U M j h S) e.le
  rw [Finset.inter_eq_right.mpr p,teak_units (by omega),mul_add,
    Real.rpow_add e,Real.rpow_one] at f
  refine f.trans_eq ?_
  rw [teakScore,mul_left_comm (k:ℝ) 10]
  congr 1
  field_simp

end CollatzConjecture.Ceiling.FixedForwardScore

namespace CollatzConjecture.Ceiling.FixedForwardScore
open Finset Filter Topology UniformForwardLabels CentralForwardScore CriticalForwardScore BroadClockOrientation WholeOctaveBlocks SelectedBlockTime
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


lemma teak_eventually {C : ℝ} (p : 0 < C) (d : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, C/(k:ℝ)^(1/4:ℝ) < δ := by
  have t := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [t.eventually (eventually_gt_atTop (C/δ))] with k l
  change C/δ < (k:ℝ)^(1/4:ℝ) at l
  have h := (div_pos p d).trans l
  exact (div_lt_iff₀ h).mpr (by rw [mul_comm];exact (div_lt_iff₀ d).mp l)

lemma teak_sample : ∀ᶠ k in atTop, SpruceClock k (broadU k) (broadM k) := by
  obtain ⟨L,h⟩ := broad_calendar
  filter_upwards [eventually_ge_atTop L] with k j
  obtain ⟨_,u,v,t,y⟩ := h k j
  have w := (broad_cube (show 0 < k by have := (h k j).1;omega)).2
  exact ⟨u,v,t,Or.inl y,by omega⟩

/-- An equivalence about the sharp lower bound. No claim is made
that failure implies the sharp lower bound. -/
theorem teak_sharp :
    LaburnumLower ↔ ∃ (H : ℕ) (δ : ℝ), 0 < δ ∧ ∀ᶠ k in atTop,
      ∀ U M : ℕ, SpruceClock k U M →
      ∀ u : ℕ → ℕ, (∀ x ∈ inputRow k, 150*(k+3) ≤ u x) →
      δ ≤ teakScore k U M (laburnumForward k H u) := by
  rw [laburnum_sharp]
  constructor
  · rintro ⟨H,d,p,t⟩
    obtain ⟨C,c,h⟩ := teak_lower
    refine ⟨H,d/20,by positivity,?_⟩
    filter_upwards [t,laburnum_subset H,eventually_ge_atTop 1032,
      teak_eventually c (by positivity : 0 < d/2)] with k b l j v U M z u e
    linarith only [v,(b u e).trans (h k U M j z _ (l u e))]
  rintro ⟨H,d,p,t⟩
  refine ⟨H,d/62,by positivity,?_⟩
  filter_upwards [t,teak_sample] with k b l u v
  have z := (b _ _ l u v).trans (le_abs_self _)
  linarith only [z.trans (teak_abs ..)]

end CollatzConjecture.Ceiling.FixedForwardScore
