import Collatz.Community.Ledger.TiltedRecordUpper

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
Tapering the cost of the trit estimate on record paths.

This formalizes the summation in n-2988dae386, using the record cells
of TiltedRecordUpper and the two inverse branches in Plasma AI L16028.
The piecewise linear ramp multiplies a decreasing potential. Only the
odd branch incurs the origin residue error, and only while active.

* warp_choose selects a maximum in each cell over any nonempty finite
  target list. The selected target may depend on both indices.
* WarpSelection.flow proves the transition inequality for these actual
  Collatz cells with any supplied one-sided trit bounds.
* WarpFlow.taper works on any nonnegative triangular array satisfying
  this transition inequality and WarpSelection.taper specializes it.
* warpSlope_ramp prices the two strips touching the lower cutoff and
  uses the mean slope in the interior.
* WarpSelection.payoff combines the three numerical aggregate inputs
  into the strict bound 2^34 times the multiplier cutoff on the
  unnormalized sum through any finite date.

The clock estimate of n-36c1d0078a and the entropy estimate and strip
totals of n-2988dae386 are separate paper arguments. The numerical
conclusion here is conditional on the displayed bounds. No assertion
of either open Collatz step.
-/

namespace CollatzConjecture.Ceiling.TaperedRecordPrice
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper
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


/-- Potential for summing the normalized record counts below one ceiling. -/
noncomputable def warpCap (x : ℝ) : ℝ :=
  if x ≤ 2 then 12-3*x else 12/x

lemma warpCap_range (h : 0 < X) : 0 ≤ warpCap X ∧ warpCap X ≤ 12 := by
  unfold warpCap
  split
  · constructor <;> linarith
  · constructor
    · positivity
    · rw [div_le_iff₀ h]
      linarith

lemma warpCap_anti (h : 0 < X) (p : X ≤ Y) : warpCap Y ≤ warpCap X := by
  have v := h.trans_le p
  unfold warpCap
  split <;> split
  · linarith
  · linarith
  · apply (div_le_iff₀ v).2
    nlinarith
  · exact div_le_div_of_nonneg_left (by norm_num) h p

lemma warpCap_low (h : X ≤ 1) :
    (warpCap (2*X) + warpCap (2*X/3))/2 + X = warpCap X := by
  rw [warpCap, ite_eq_left (by linarith), warpCap, ite_eq_left (by linarith), warpCap,
    ite_eq_left (by linarith)]
  ring

end CollatzConjecture.Ceiling.TaperedRecordPrice

namespace CollatzConjecture.Ceiling.TaperedRecordPrice
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper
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


lemma warpCap_step (h : 0 < X) :
    (warpCap (2*X) + warpCap (2*X/3))/2 + (if X ≤ 1 then X else 0) ≤ warpCap X := by
  by_cases a : X ≤ 1
  · rw [ite_eq_left a, warpCap_low a]
  rw [ite_eq_right a, add_zero, warpCap, ite_eq_right (by linarith)]
  by_cases b : X ≤ 2
  · rw [warpCap, ite_eq_left (by linarith), warpCap, ite_eq_left b]
    field_simp
    nlinarith
  by_cases c : X ≤ 3
  · rw [warpCap, ite_eq_left (by linarith), warpCap, ite_eq_right b]
    field_simp
    nlinarith [sq_nonneg (X-3)]
  rw [warpCap, ite_eq_right (by linarith), warpCap, ite_eq_right b]
  apply le_of_eq
  field_simp
  ring

/-- Two ordered multipliers and a third multiplier at the parent. -/
lemma warpCap_multiply (h : 0 < X) (p : 0 ≤ Y) (q : 0 ≤ B)
    (ord : W ≤ Z) (cost : (Z+W)/2 ≤ Y+B) :
    (Z*warpCap (2*X)+W*warpCap (2*X/3))/2 +
      Y*(if X ≤ 1 then X else 0) ≤ Y*warpCap X + 12*B := by
  have a := warpCap_range (show 0 < 2*X by positivity)
  have b := warpCap_range (show 0 < 2*X/3 by positivity)
  have c := warpCap_anti (show 0 < 2*X/3 by positivity) (show 2*X/3 ≤ 2*X by linarith)
  have r := mul_le_mul_of_nonneg_right cost (add_nonneg a.1 b.1)
  have s := mul_le_mul_of_nonneg_left c (sub_nonneg.mpr ord)
  have t := mul_le_mul_of_nonneg_left (warpCap_step h) p
  have e := mul_le_mul_of_nonneg_left (add_le_add a.2 b.2) q
  linarith only [r,s,t,e]

end CollatzConjecture.Ceiling.TaperedRecordPrice

namespace CollatzConjecture.Ceiling.TaperedRecordPrice
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper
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


/-- Mass and error in normalized units.  The error comes with the odd successor. -/
def WarpFlow (M₀ E₀ : ℕ → ℕ → ℝ) : Prop :=
  ∀ (t : ℕ) (f : ℕ → ℝ), (∀ j, 0 ≤ f j) →
    ∑ j ∈ range (t+2), f j*M₀ (t+1) j ≤
      ∑ j ∈ range (t+1), ((f j+f (j+1))/2 * M₀ t j + f (j+1)*E₀ t j)

/-- An increasing cutoff with a budget for its expected change. -/
structure WarpRamp (p₀ B₀ : ℕ → ℕ → ℝ) : Prop where
  start : p₀ 0 0 = 0
  nonneg : ∀ t j, 0 ≤ p₀ t j
  limit : ∀ t j, p₀ t j ≤ 1
  price : ∀ t j, 0 ≤ B₀ t j
  order : ∀ t j, p₀ (t+1) (j+1) ≤ p₀ (t+1) j
  growth : ∀ t j, (p₀ (t+1) j + p₀ (t+1) (j+1))/2 ≤ p₀ t j+B₀ t j

noncomputable def warpDue (U₀ : ℝ) (t j : ℕ) : ℝ :=
  if coutilR t j ≤ U₀ then coutilR t j / U₀ else 0

noncomputable def warpBalance (p₀ : ℕ → ℕ → ℝ) (U₀ : ℝ) (t j : ℕ) :=
  p₀ t j * warpCap (coutilR t j / U₀)

variable {M₀ E₀ p₀ B₀ : ℕ → ℕ → ℝ}

lemma WarpRamp.bounds (p : WarpRamp p₀ B₀) (h : 0 < U₀) (t j : ℕ) :
    0 ≤ warpBalance p₀ U₀ t j ∧ warpBalance p₀ U₀ t j ≤ 12 := by
  obtain ⟨a,b⟩ := warpCap_range (div_pos (coutil_pos t j) h)
  exact ⟨mul_nonneg (p.nonneg t j) a,
    (mul_le_of_le_one_left a (p.limit t j)).trans b⟩

lemma WarpRamp.step (p : WarpRamp p₀ B₀) (h : 0 < U₀) (t j : ℕ) :
    (warpBalance p₀ U₀ (t+1) j + warpBalance p₀ U₀ (t+1) (j+1))/2 +
      p₀ t j * warpDue U₀ t j ≤ warpBalance p₀ U₀ t j + 12*B₀ t j := by
  have a := warpCap_multiply (div_pos (coutil_pos t j) h) (p.nonneg t j)
    (p.price t j) (p.order t j) (p.growth t j)
  simp only [div_le_one h] at a
  unfold warpBalance warpDue
  rw [coutil_even, coutil_odd, mul_div_assoc, div_right_comm _ 3 U₀, mul_div_assoc]
  exact a

end CollatzConjecture.Ceiling.TaperedRecordPrice

namespace CollatzConjecture.Ceiling.TaperedRecordPrice
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper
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


variable {M₀ E₀ p₀ B₀ : ℕ → ℕ → ℝ}

/-- The error is needed only at cells whose odd continuation is active. -/
noncomputable def warpAct (p₀ E₀ : ℕ → ℕ → ℝ) (t j : ℕ) :=
  if 0 < p₀ (t+1) (j+1) then E₀ t j else 0

noncomputable def warpRow (p₀ M₀ : ℕ → ℕ → ℝ) (U₀ : ℝ) (t : ℕ) :=
  ∑ j ∈ range (t+1), warpBalance p₀ U₀ t j * M₀ t j

lemma WarpRamp.spend (p : WarpRamp p₀ B₀) (h : 0 < U₀)
    (e : 0 ≤ E₀ t j) : warpBalance p₀ U₀ (t+1) (j+1) * E₀ t j ≤
      12*warpAct p₀ E₀ t j := by
  unfold warpAct
  split
  · exact mul_le_mul_of_nonneg_right (p.bounds h _ _).2 e
  · rename_i v
    have a := le_antisymm (not_lt.mp v) (p.nonneg _ _)
    simp only [warpBalance, a, zero_mul, mul_zero, le_refl]

lemma WarpFlow.step (v : WarpFlow M₀ E₀) (p : WarpRamp p₀ B₀) (h : 0 < U₀)
    (m₁ : ∀ t j, 0 ≤ M₀ t j) (e₁ : ∀ t j, 0 ≤ E₀ t j) (t : ℕ) :
    warpRow p₀ M₀ U₀ (t+1) +
      (∑ j ∈ range (t+1), p₀ t j * warpDue U₀ t j * M₀ t j) ≤
    warpRow p₀ M₀ U₀ t +
      12*((∑ j ∈ range (t+1), B₀ t j * M₀ t j) +
         (∑ j ∈ range (t+1), warpAct p₀ E₀ t j)) := by
  unfold warpRow
  refine le_trans (add_le_add_left (v t (warpBalance p₀ U₀ (t+1))
    (fun j => (p.bounds h _ _).1)) _) ?_
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have a := mul_le_mul_of_nonneg_right (p.step h t j) (m₁ t j)
  have b := p.spend h (e₁ t j)
  linarith only [a,b]

end CollatzConjecture.Ceiling.TaperedRecordPrice

namespace CollatzConjecture.Ceiling.TaperedRecordPrice
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper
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


variable {M₀ E₀ p₀ B₀ : ℕ → ℕ → ℝ}

/-- Finite horizon, with exactly t+1 cells in row t. -/
noncomputable def warpSum (N : ℕ) (g : ℕ → ℕ → ℝ) :=
  ∑ t ∈ range N, ∑ j ∈ range (t+1), g t j

lemma WarpFlow.ledger (v : WarpFlow M₀ E₀) (p : WarpRamp p₀ B₀) (h : 0 < U₀)
    (m₁ : ∀ t j, 0 ≤ M₀ t j) (e₁ : ∀ t j, 0 ≤ E₀ t j) (N : ℕ) :
    warpRow p₀ M₀ U₀ N +
      warpSum N (fun t j => p₀ t j * warpDue U₀ t j * M₀ t j) ≤
    12*(warpSum N (fun t j => B₀ t j * M₀ t j) + warpSum N (warpAct p₀ E₀)) := by
  unfold warpSum
  induction N with
  | zero => simp [warpRow, warpBalance, p.start]
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ (fun t => ∑ j ∈ range (t+1), B₀ t j*M₀ t j),
      sum_range_succ (fun t => ∑ j ∈ range (t+1), warpAct p₀ E₀ t j)]
    linarith only [ih,v.step p h m₁ e₁ N]

theorem WarpFlow.taper (v : WarpFlow M₀ E₀) (p : WarpRamp p₀ B₀) (h : 0 < U₀)
    (m₁ : ∀ t j, 0 ≤ M₀ t j) (e₁ : ∀ t j, 0 ≤ E₀ t j) (N : ℕ) :
    warpSum N (fun t j => warpDue U₀ t j*M₀ t j) ≤
      warpSum N (fun t j => (1-p₀ t j)*warpDue U₀ t j*M₀ t j) +
      12*(warpSum N (fun t j => B₀ t j*M₀ t j) + warpSum N (warpAct p₀ E₀)) := by
  have a : 0 ≤ warpRow p₀ M₀ U₀ N :=
    sum_nonneg fun j _ => mul_nonneg (p.bounds h _ _).1 (m₁ N j)
  have f : ∀ t j, (1-p₀ t j)*warpDue U₀ t j*M₀ t j =
      warpDue U₀ t j*M₀ t j - p₀ t j*warpDue U₀ t j*M₀ t j := by
    intro t j
    ring
  have w := v.ledger p h m₁ e₁ N
  simp only [warpSum,f,sum_sub_distrib] at w ⊢
  linarith only [w,a]

end CollatzConjecture.Ceiling.TaperedRecordPrice

namespace CollatzConjecture.Ceiling.TaperedRecordPrice
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper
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


/-- Linear ramp over the logarithms between α and β. -/
noncomputable def warpRamp (α β X : ℝ) :=
  max 0 (min 1 ((X-α)/(β-α)))

lemma warpRamp_range (α β X : ℝ) : 0 ≤ warpRamp α β X ∧ warpRamp α β X ≤ 1 :=
  ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩

lemma warpRamp_mono (h : α < β) (p : X ≤ Y) : warpRamp α β X ≤ warpRamp α β Y :=
  max_le_max le_rfl (min_le_min le_rfl
    (div_le_div_of_nonneg_right (by linarith) (by linarith)))

lemma warpRamp_low (h : α < β) (p : X ≤ α) : warpRamp α β X = 0 := by
  apply max_eq_left
  exact (min_le_right ..).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr p) (sub_nonneg.mpr h.le))

lemma warpRamp_high (h : α < β) (p : β ≤ X) : warpRamp α β X = 1 := by
  have a : 1 ≤ (X-α)/(β-α) := (one_le_div (sub_pos.mpr h)).2 (by linarith)
  unfold warpRamp
  rw [min_eq_left a, max_eq_right (by norm_num)]

lemma warpRamp_inside (h : α < β) (p : α ≤ X) (q : X ≤ β) :
    warpRamp α β X = (X-α)/(β-α) := by
  have u := sub_pos.mpr h
  have a : (X-α)/(β-α) ≤ 1 := (div_le_one u).mpr (by linarith)
  unfold warpRamp
  rw [min_eq_right a, max_eq_right (div_nonneg (by linarith) u.le)]

lemma warpRamp_line (h : α < β) (p : α ≤ X) :
    warpRamp α β X ≤ (X-α)/(β-α) :=
  max_le (div_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr h.le)) (min_le_right ..)

end CollatzConjecture.Ceiling.TaperedRecordPrice

namespace CollatzConjecture.Ceiling.TaperedRecordPrice
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper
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


lemma warpRamp_one (h : α < β) (X : ℝ) :
    warpRamp α β (X+1) ≤ warpRamp α β X + 1/(β-α) := by
  have a := sub_pos.mpr h
  by_cases b : β ≤ X
  · rw [warpRamp_high h b]
    exact (warpRamp_range ..).2.trans (le_add_of_nonneg_right (by positivity))
  by_cases c : X+1 ≤ α
  · rw [warpRamp_low h c]
    exact add_nonneg (warpRamp_range ..).1 (by positivity)
  have f := warpRamp_line h (le_of_not_ge c)
  by_cases d : α ≤ X
  · rw [warpRamp_inside h d (le_of_not_ge b), ← add_div]
    simpa only [add_sub_right_comm] using f
  rw [warpRamp_low h (le_of_not_ge d), zero_add]
  exact f.trans (div_le_div_of_nonneg_right (by linarith) a.le)

lemma warpRamp_linear (h : α < β) (p : α+1 ≤ X) (q : X ≤ β) (d : θ ≤ 2) :
    (warpRamp α β (X+1)+warpRamp α β (X+1-θ))/2 ≤
      warpRamp α β X+(1-θ/2)/(β-α) := by
  rw [warpRamp_inside h (by linarith) q]
  have v := add_le_add (warpRamp_line h (show α ≤ X+1 by linarith))
    (warpRamp_line h (show α ≤ X+1-θ by linarith))
  refine (div_le_div_of_nonneg_right v (show (0:ℝ) ≤ 2 by norm_num)).trans ?_
  apply le_of_eq
  ring

/-- Only the two strips touching α need the larger cost. -/
noncomputable def warpSlope (α β θ X : ℝ) :=
  if X < α-1 then 0 else
  if X < α+1 then 1/(β-α) else
  if X < β then (1-θ/2)/(β-α) else 0

lemma warpSlope_nonneg (h : α < β) (d : θ ≤ 2) (X : ℝ) :
    0 ≤ warpSlope α β θ X := by
  have v := sub_pos.mpr h
  unfold warpSlope
  split_ifs
  · exact le_rfl
  · positivity
  · exact div_nonneg (by linarith) v.le
  · exact le_rfl

end CollatzConjecture.Ceiling.TaperedRecordPrice

namespace CollatzConjecture.Ceiling.TaperedRecordPrice
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper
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


lemma warpSlope_step (h : α < β) (c : 0 ≤ θ) (d : θ ≤ 2) (X : ℝ) :
    (warpRamp α β (X+1)+warpRamp α β (X+1-θ))/2 ≤
      warpRamp α β X+warpSlope α β θ X := by
  have a := warpRamp_mono h (show X+1-θ ≤ X+1 by linarith)
  unfold warpSlope
  split
  · rw [warpRamp_low h (show X+1 ≤ α by linarith)] at a ⊢
    linarith only [a,(warpRamp_range α β X).1]
  split
  · linarith only [a,warpRamp_one h X]
  split
  · exact warpRamp_linear h (by linarith) (by linarith) d
  rw [warpRamp_high h (show β ≤ X by linarith)]
  linarith only [a,(warpRamp_range α β (X+1)).2]

noncomputable def warpLevel (θ : ℝ) (t j : ℕ) := (t:ℝ)-θ*j

lemma warpLevel_even (θ : ℝ) (t j : ℕ) :
    warpLevel θ (t+1) j = warpLevel θ t j + 1 := by
  unfold warpLevel
  push_cast
  ring

lemma warpLevel_odd (θ : ℝ) (t j : ℕ) :
    warpLevel θ (t+1) (j+1) = warpLevel θ t j + 1 - θ := by
  unfold warpLevel
  push_cast
  ring

theorem warpSlope_ramp (a : 0 ≤ α) (h : α < β) (c : 0 ≤ θ) (d : θ ≤ 2) :
    WarpRamp (fun t j => warpRamp α β (warpLevel θ t j))
      (fun t j => warpSlope α β θ (warpLevel θ t j)) where
  start := warpRamp_low h (by simpa [warpLevel] using a)
  nonneg := fun _ _ => (warpRamp_range ..).1
  limit := fun _ _ => (warpRamp_range ..).2
  price := fun _ _ => warpSlope_nonneg h d _
  order := by
    intro t j
    rw [warpLevel_odd, warpLevel_even]
    exact warpRamp_mono h (by linarith)
  growth := by
    intro t j
    rw [warpLevel_odd, warpLevel_even]
    exact warpSlope_step h c d _

end CollatzConjecture.Ceiling.TaperedRecordPrice

namespace CollatzConjecture.Ceiling.TaperedRecordPrice
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper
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


/-- The selected target can depend on the date and the odd count. -/
noncomputable def warpMass (C : ℝ) (g : ℕ → ℕ → ℕ) (t j : ℕ) :=
  ((coutilCell C t j (g t j)).card:ℝ) / coutilR t j

variable {g₀ : ℕ → ℕ → ℕ}

/-- The chosen target dominates both choices one step later.
Only the odd choice uses the origin residue. -/
structure WarpSelection (C : ℝ) (g₀ : ℕ → ℕ → ℕ) (E₀ : ℕ → ℕ → ℝ) : Prop where
  even : ∀ t j, (coutilCell C t j (g₀ (t+1) j)).card ≤
    (coutilCell C t j (g₀ t j)).card
  odd : ∀ t j, (coutilCell C t j (g₀ (t+1) (j+1))).card ≤
    (coutilCell C t j (g₀ t j)).card
  residue : ∀ t j, let s := coutilCell C t j (g₀ (t+1) (j+1))
    3*((coutilTwo s).card:ℝ) ≤ s.card + 2*coutilR t j*E₀ t j

lemma warpMass_nonneg (C : ℝ) (g₀ : ℕ → ℕ → ℕ) (t j : ℕ) :
    0 ≤ warpMass C g₀ t j :=
  div_nonneg (by positivity) (coutil_pos ..).le

variable {E₀ : ℕ → ℕ → ℝ}

lemma WarpSelection.left (v : WarpSelection C g₀ E₀) (t j : ℕ) :
    ((coutilEven C t j (g₀ (t+1) j)).card:ℝ)/coutilR (t+1) j ≤
      warpMass C g₀ t j / 2 := by
  have a := coutil_pos t j
  have b := Nat.cast_le (α:=ℝ) |>.mpr ((coutil_even_card ..).trans (v.even t j))
  rw [warpMass, coutil_even]
  field_simp
  exact b

lemma WarpSelection.right (v : WarpSelection C g₀ E₀) (t j : ℕ) :
    ((coutilOdd C t (j+1) (g₀ (t+1) (j+1))).card:ℝ)/coutilR (t+1) (j+1) ≤
      warpMass C g₀ t j / 2 + E₀ t j := by
  have a := coutil_pos t j
  have b := v.residue t j
  dsimp only at b
  have c := Nat.cast_le (α:=ℝ) |>.mpr (v.odd t j)
  have f := Nat.cast_le (α:=ℝ) |>.mpr (coutil_odd_card C t j (g₀ (t+1) (j+1)))
  rw [warpMass, coutil_odd]
  field_simp
  linarith only [b,c,f]

end CollatzConjecture.Ceiling.TaperedRecordPrice

namespace CollatzConjecture.Ceiling.TaperedRecordPrice
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper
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


variable {g₀ : ℕ → ℕ → ℕ} {E₀ : ℕ → ℕ → ℝ}

theorem WarpSelection.flow (v : WarpSelection C g₀ E₀) :
    WarpFlow (warpMass C g₀) E₀ := by
  intro t f hf
  let L (j : ℕ) := ((coutilEven C t j (g₀ (t+1) j)).card:ℝ)/coutilR (t+1) j
  let R (j : ℕ) := ((coutilOdd C t j (g₀ (t+1) j)).card:ℝ)/coutilR (t+1) j
  have a (j : ℕ) : warpMass C g₀ (t+1) j = L j + R j := by
    have d := card_filter_add_card_filter_not (s:=coutilCell C (t+1) j (g₀ (t+1) j))
      (fun x => x%2=0)
    unfold warpMass
    dsimp only [L, R]
    rw [← add_div, ← Nat.cast_add]
    exact congrArg (fun n : ℕ => (n:ℝ) / coutilR (t+1) j) d.symm
  have b : L (t+1) = 0 := by simp [L, coutil_even_top]
  have c : R 0 = 0 := by simp [R, coutil_odd_zero]
  simp only [a,mul_add,sum_add_distrib]
  rw [sum_range_succ (fun j => f j*L j),
    sum_range_succ' (fun j => f j*R j),b,c,mul_zero,mul_zero,add_zero,add_zero,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have l : f j*L j ≤ f j*(warpMass C g₀ t j/2) :=
    mul_le_mul_of_nonneg_left (v.left t j) (hf j)
  have r : f (j+1)*R (j+1) ≤ f (j+1)*(warpMass C g₀ t j/2+E₀ t j) :=
    mul_le_mul_of_nonneg_left (v.right t j) (hf (j+1))
  linarith only [l,r]

end CollatzConjecture.Ceiling.TaperedRecordPrice

namespace CollatzConjecture.Ceiling.TaperedRecordPrice
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper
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


variable {g₀ : ℕ → ℕ → ℕ} {E₀ : ℕ → ℕ → ℝ}

/-- Count all selected cells in the triangle through date N-1, subject to R ≤ U. -/
noncomputable def warpCount (C : ℝ) (g₀ : ℕ → ℕ → ℕ) (U₀ : ℝ) (N : ℕ) : ℝ :=
  warpSum N (fun t j => if coutilR t j ≤ U₀ then
    ((coutilCell C t j (g₀ t j)).card:ℝ) else 0)

lemma warpCount_normalize (C : ℝ) (g₀ : ℕ → ℕ → ℕ) (h : 0 < U₀) (N : ℕ) :
    warpCount C g₀ U₀ N / U₀ =
      warpSum N (fun t j => warpDue U₀ t j*warpMass C g₀ t j) := by
  unfold warpCount warpSum
  rw [sum_div]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun j _ => ?_
  unfold warpDue warpMass
  dsimp only
  split
  · have a := coutil_pos t j
    field_simp
  · simp

lemma warpCount_mono {g₁ : ℕ → ℕ → ℕ}
    (a : ∀ t j, (coutilCell C t j (g₀ t j)).card ≤ (coutilCell C t j (g₁ t j)).card)
    (U₀ : ℝ) (N : ℕ) : warpCount C g₀ U₀ N ≤ warpCount C g₁ U₀ N := by
  unfold warpCount warpSum
  refine sum_le_sum fun t _ => sum_le_sum fun j _ => ?_
  dsimp only
  split
  · exact Nat.cast_le.mpr (a t j)
  · exact le_rfl

theorem WarpSelection.taper (v : WarpSelection C g₀ E₀) (h : 0 < U₀)
    (m : ∀ t j, 0 ≤ E₀ t j) {p₀ B₀ : ℕ → ℕ → ℝ} (p : WarpRamp p₀ B₀) (N : ℕ) :
    warpCount C g₀ U₀ N / U₀ ≤
      warpSum N (fun t j => (1-p₀ t j)*warpDue U₀ t j*warpMass C g₀ t j) +
      12*(warpSum N (fun t j => B₀ t j*warpMass C g₀ t j) + warpSum N (warpAct p₀ E₀)) := by
  rw [warpCount_normalize _ _ h]
  exact v.flow.taper p h (warpMass_nonneg _ _) m N

end CollatzConjecture.Ceiling.TaperedRecordPrice

namespace CollatzConjecture.Ceiling.TaperedRecordPrice
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper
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


variable {g₀ : ℕ → ℕ → ℕ} {E₀ : ℕ → ℕ → ℝ}

/-- The margins in part 2.  This uses three aggregate inputs. -/
theorem WarpSelection.payoff (v : WarpSelection C g₀ E₀) (h : 0 < U₀)
    (m : ∀ t j, 0 ≤ E₀ t j) (c : 0 ≤ θ) (d : θ ≤ 2)
    (small : warpSum N (fun t j => (1-warpRamp (2^31) (2^32-8) (warpLevel θ t j))*
      warpDue U₀ t j*warpMass C g₀ t j) ≤ 3400000000/2)
    (slope : warpSum N (fun t j => warpSlope (2^31) (2^32-8) θ (warpLevel θ t j)*
      warpMass C g₀ t j) ≤ (209/1000)*3400000000)
    (err : (∑ t ∈ range N, ∑ j ∈ range (t+1),
      if 2^31 ≤ warpLevel θ t j then E₀ t j else 0) ≤ 510000000)
    (δ₁ : 1 ≤ θ) : warpCount C g₀ U₀ N < 2^34*U₀ := by
  let f := fun t j => warpRamp (2^31) (2^32-8) (warpLevel θ t j)
  have p := warpSlope_ramp (α:=2^31) (β:=2^32-8) (by norm_num) (by norm_num) c d
  have a : warpSum N (warpAct f E₀) ≤ 510000000 := by
    refine le_trans ?_ err
    unfold warpSum
    refine sum_le_sum fun t _ => sum_le_sum fun j _ => ?_
    unfold warpAct
    split
    · rename_i q
      have u : 2^31 ≤ warpLevel θ t j := by
        by_contra! h'
        have e : f (t+1) (j+1) = 0 := by
          apply warpRamp_low (by norm_num)
          rw [warpLevel_odd]
          linarith
        linarith only [q,e]
      rw [ite_eq_left u]
    split
    · exact m t j
    · exact le_rfl
  have b := v.taper h m p N
  change warpSum N (warpAct (fun t j => warpRamp (2^31) (2^32-8)
    (warpLevel θ t j)) E₀) ≤ 510000000 at a
  apply (div_lt_iff₀ h).mp
  refine lt_of_le_of_lt (b.trans (add_le_add small
    (mul_le_mul_of_nonneg_left (add_le_add slope a) (by norm_num)))) ?_
  norm_num

end CollatzConjecture.Ceiling.TaperedRecordPrice

namespace CollatzConjecture.Ceiling.TaperedRecordPrice
open Finset Filter Topology InvariantDensity TaoDensity TiltedRecordUpper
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


/-- Selecting maxima of any fixed, nonempty finite target set gives
one choice in every cell. Each subsequent choice may be different. -/
theorem warp_choose (C : ℝ) (s : S.Nonempty) :
    ∃ g₀ : ℕ → ℕ → ℕ, (∀ t j, g₀ t j ∈ S) ∧
      (∀ t j y, y ∈ S → (coutilCell C t j y).card ≤ (coutilCell C t j (g₀ t j)).card) ∧
      (∀ E₀ : ℕ → ℕ → ℝ, (∀ t j y, y ∈ S → let D := coutilCell C t j y
        3*((coutilTwo D).card:ℝ) ≤ D.card + 2*coutilR t j*E₀ t j) →
        WarpSelection C g₀ E₀) := by
  have a (t j : ℕ) := exists_max_image S (fun y => (coutilCell C t j y).card) s
  choose g₀ hm hq using a
  refine ⟨g₀,hm,hq,fun E₀ e => ?_⟩
  exact ⟨fun t j => hq t j _ (hm _ _),fun t j => hq t j _ (hm _ _),
    fun t j => e t j _ (hm _ _)⟩

end CollatzConjecture.Ceiling.TaperedRecordPrice
