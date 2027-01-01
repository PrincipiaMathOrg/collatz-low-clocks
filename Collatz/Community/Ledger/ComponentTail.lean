import Collatz.Community.Ledger.PermanentComponentFees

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
# Arrival allowance for the component method

Hosted derivation of section 3 of Anton's Findings n-9dee0c0f3f,
for m-f1ff178b9a74. Uses the rank-free charge equality of
CallerMinimumCharge and the sharper tilted increment of
PermanentComponentFees. Independently written from the statement.

* component_tail. Every coefficient a >= 1152 suffices for
  R(k) = a*(63/64)^k. This includes 4536 and 2520.
* component_close, componentF_anti, component_save. The nonnegative
  opening charge plus reserve decreases. Any saving on old callers
  is bounded by the decrease from opening to closing.
* componentF_limit. This balance tends to the permanent charge.
  An upper bound forcing that limit to vanish remains open.
-/

namespace CollatzConjecture.Ceiling.ComponentTail
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge PermanentComponentFees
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

/-- Rank-free charge for the opening n versus 9n-1 on the free
classes of the closing ceiling. See CallerMinimumCharge. -/
noncomputable abbrev componentC (k j : ℕ) := cardamomC k j

noncomputable def componentD (k : ℕ) := componentC k k
noncomputable def componentReserve (a : ℝ) (k : ℕ) := a*(63/64:ℝ)^k
noncomputable def componentF (a : ℝ) (k : ℕ) := componentD k + componentReserve a k

lemma componentReserve_step (h : 1152 ≤ α) (s : L+1 ≤ j) :
    componentC (L+1) j + componentReserve α (L+1) ≤ componentC L j + componentReserve α L := by
  have b := pow_le_pow_left₀ cassia_pos.le (cassia_le.trans
    (by norm_num : (96593/100000:ℝ) ≤ 63/64)) L
  have l := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (63/64:ℝ)^L)
  unfold componentC componentReserve
  rw [pow_succ]
  linarith only [cassia_increment s,b,l]

/-- At fixed closing scale new eligible callers are paid for by
the decrease of the geometric reserve. -/
theorem component_tail (h : 1152 ≤ α) (s : L ≤ k) (t : k ≤ j) :
    componentC k j + componentReserve α k ≤ componentC L j + componentReserve α L := by
  induction k, s using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (componentReserve_step h t).trans (ih (by omega))

theorem component_tail_4536 (s : L ≤ k) (t : k ≤ j) :
    componentC k j + 4536*(63/64:ℝ)^k ≤ componentC L j + 4536*(63/64:ℝ)^L :=
  component_tail (by norm_num : (1152:ℝ) ≤ 4536) s t

theorem component_tail_2520 (s : L ≤ k) (t : k ≤ j) :
    componentC k j + 2520*(63/64:ℝ)^k ≤ componentC L j + 2520*(63/64:ℝ)^L :=
  component_tail (by norm_num : (1152:ℝ) ≤ 2520) s t

end CollatzConjecture.Ceiling.ComponentTail

namespace CollatzConjecture.Ceiling.ComponentTail
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge PermanentComponentFees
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

lemma componentC_nonneg (t : k ≤ j) : 0 ≤ componentC k j := by
  rw [componentC,cardamom_sum t]
  apply sum_nonneg
  intro i _
  unfold cardamomFee
  positivity

lemma componentC_closing (s : L ≤ k) (t : k ≤ j) : componentC L j ≤ componentC L k := by
  apply sub_nonneg.mp
  rw [componentC,componentC,cardamom_saving s t]
  apply sum_nonneg
  intro i _
  unfold cardamomFee
  positivity

lemma componentF_nonneg (h : 0 ≤ α) (k : ℕ) : 0 ≤ componentF α k :=
  add_nonneg (componentC_nonneg le_rfl) (by unfold componentReserve; positivity)

theorem component_close (h : 1152 ≤ α) (s : k ≤ j) :
    componentF α j ≤ componentC k j + componentReserve α k :=
  component_tail h s le_rfl

theorem componentF_anti (h : 1152 ≤ α) : Antitone (componentF α) :=
  fun _ _ s => (component_close h s).trans
    (add_le_add_left (componentC_closing le_rfl s) _)

/-- Any realised saving spends at least that much of a
nonnegative decreasing balance. -/
theorem component_save (h : 1152 ≤ α) (s : k ≤ j) :
    componentD k - componentC k j ≤ componentF α k - componentF α j := by
  have v := component_close h s
  rw [show componentF α k = componentD k + componentReserve α k from rfl]
  linarith only [v]

theorem componentF_limit (α : ℝ) :
    Tendsto (componentF α) atTop (𝓝 caperLimit) := by
  have v := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 63/64) (by norm_num : (63/64:ℝ) < 1)).const_mul α
  have t := caper_diagonal.add v
  rw [mul_zero,add_zero] at t
  exact t

end CollatzConjecture.Ceiling.ComponentTail
