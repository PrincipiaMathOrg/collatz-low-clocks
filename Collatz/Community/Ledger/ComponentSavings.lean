import Collatz.Community.Ledger.ComponentTail
import Collatz.Community.Ledger.FeeAgreementBounds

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
# Opportunity and harmonic credits for old components

For m-f1ff178b9a74 and Anton's n-9dee0c0f3f section 5. Derived
from the public statements using ComponentTail and the permanent
fee comparison. Both conclusions use the official ordinary map.
These are conditional theorems.

* collatz_of_opportunity. At each positive threshold, either the
  diagonal falls below the threshold or a fixed positive saving
  is available, at arbitrarily late openings.
* component_savings_summable. Gains at bounded overlap are
  summable even when block lengths grow without bound.
* collatz_of_net_savings. It suffices to beat a nonsummable
  positive part after subtracting the errors at each opening.
* collatz_of_harmonic_errors, collatz_of_harmonic. A loss fraction
  1/(i+2) with summable errors works. Squared errors c/(i+2)^2
  and fixed width, including 2 or 3, are special cases.

The opening charge and the later charge use the same old caller
cutoff. Neither is the larger arithmetic survivor bound A_0.
-/

namespace CollatzConjecture.Ceiling.ComponentSavings
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees FeeAgreementBounds ComponentTail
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

/-- Anton's opportunity, with eligibility at the opening stage in
both terms. The gain is fixed after choosing the threshold. -/
def Opportunity : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧
    ∀ K : ℕ, ∃ k ≥ K, ∃ j > k,
      componentD k ≤ ε ∨ componentC k j + d ≤ componentD k

theorem steps_of_zero (h : caperLimit = 0) : NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply open_steps_of_collatz
  apply chicory_test.mp
  rw [← h]
  exact caper_diagonal

theorem collatz_of_opportunity (h : Opportunity) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply steps_of_zero
  by_contra v
  have p := lt_of_le_of_ne caper_positive (Ne.symm v)
  obtain ⟨d,a,f⟩ := h (caperLimit/2) (by linarith)
  have w := caper_diagonal.eventually (lt_mem_nhds (half_lt_self p))
  obtain ⟨K,b⟩ := eventually_atTop.1 (w.and (caper_no_savings a))
  obtain ⟨k,s,j,t,r⟩ := f K
  obtain ⟨l,u⟩ := b k s
  change caperLimit/2 < componentD k at l
  have q : componentD k - componentC k j < d := u j t.le
  linarith only [q,r.resolve_left l.not_ge]

theorem opportunity_of_collatz (h : NoNontrivialCycle ∧ NoDivergentOrbit) : Opportunity := by
  intro ε e
  refine ⟨1,by norm_num,fun K => ?_⟩
  have s := chicory_test.mpr (collatz_of_open_steps h.1 h.2)
  obtain ⟨k,a,b⟩ := ((eventually_ge_atTop K).and (s.eventually (gt_mem_nhds e))).exists
  exact ⟨k,a,k+1,lt_add_one _,Or.inl (le_of_lt b)⟩

end CollatzConjecture.Ceiling.ComponentSavings

namespace CollatzConjecture.Ceiling.ComponentSavings
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees FeeAgreementBounds ComponentTail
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

/-- Bounded overlap by number of openings. Widths in physical
time can be unbounded. -/
theorem bounded_overlap_sum {G : ℕ → ℝ} {a b : ℕ → ℕ}
    (p : ∀ i, 0 ≤ G i) (h : Antitone G) (l : StrictMono a)
    (u : ∀ i, a i ≤ b i) (t : ∀ i, b i ≤ a (i+r)) :
    Summable (fun i => G (a i) - G (b i)) := by
  let V (i : ℕ) := ∑ m ∈ range r, G (a (i+m))
  have vv : ∀ i, 0 ≤ V i := fun _ => sum_nonneg fun _ _ => p _
  have sub (i : ℕ) : V i - V (i+1) = G (a i) - G (a (i+r)) := by
    have d := sum_range_succ (fun m => G (a (i+m))) r
    rw [sum_range_succ'] at d
    unfold V
    simp only [← Nat.add_assoc, add_zero, show ∀ m : ℕ, i + m + 1 = i + 1 + m by
      intro m; omega] at d
    linarith only [d]
  have z : Summable (fun i => V i - V (i+1)) := by
    apply summable_of_sum_range_le _ (c:=V 0)
    · intro n
      rw [sum_range_sub']
      exact sub_le_self _ (vv _)
    · intro i
      rw [sub]
      exact sub_nonneg.mpr (h (l.monotone (Nat.le_add_right _ _)))
  exact z.of_nonneg_of_le (fun i => sub_nonneg.mpr (h (u i)))
    fun i => (sub_le_sub_left (h (t i)) _).trans_eq (sub i).symm

theorem component_savings_summable {a b : ℕ → ℕ} (l : StrictMono a)
    (u : ∀ i, a i ≤ b i) (t : ∀ i, b i ≤ a (i+r)) :
    Summable (fun i => componentD (a i) - componentC (a i) (b i)) :=
  (bounded_overlap_sum (componentF_nonneg (by norm_num : (0:ℝ) ≤ 2520))
      (componentF_anti (by norm_num)) l u t).of_nonneg_of_le
    (fun i => sub_nonneg.mpr (componentC_closing le_rfl (u i)))
    (fun i => component_save (by norm_num) (u i))

end CollatzConjecture.Ceiling.ComponentSavings

namespace CollatzConjecture.Ceiling.ComponentSavings
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees FeeAgreementBounds ComponentTail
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

/-- Weighted credit on the same old callers. The openings, the
bound on overlap, the credit and even the size of the errors
may all be chosen afresh at each threshold. -/
def CumulativeSaving : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (a b : ℕ → ℕ) (r : ℕ) (v : ℕ → ℝ),
    StrictMono a ∧ (∀ i, a i ≤ b i) ∧ (∀ i, b i ≤ a (i+r)) ∧
    (∀ i, 0 ≤ v i) ∧ ¬Summable v ∧
    ∀ᶠ i in atTop, ε < componentD (a i) → v i ≤ componentD (a i) - componentC (a i) (b i)

theorem collatz_of_cumulative (h : CumulativeSaving) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply steps_of_zero
  by_contra v
  have p := lt_of_le_of_ne caper_positive (Ne.symm v)
  obtain ⟨a,b,r,w,l,u,t,f,d,s⟩ := h (caperLimit/2) (by linarith)
  have lim : Tendsto (fun i => componentD (a i)) atTop (𝓝 caperLimit) :=
    caper_diagonal.comp l.tendsto_atTop
  obtain ⟨K,z⟩ := eventually_atTop.1 ((lim.eventually (lt_mem_nhds (half_lt_self p))).and s)
  apply d
  apply (summable_nat_add_iff K).mp
  have g := (summable_nat_add_iff K).mpr (component_savings_summable l u t)
  exact g.of_nonneg_of_le (fun _ => f _) fun i =>
    (z (i+K) (by omega)).2 (z (i+K) (by omega)).1

end CollatzConjecture.Ceiling.ComponentSavings

namespace CollatzConjecture.Ceiling.ComponentSavings
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees FeeAgreementBounds ComponentTail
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

/-- The positive part is essential if errors are allowed to
cancel whole candidate gains. -/
theorem collatz_of_net_savings
    (h : ∀ ε : ℝ, 0 < ε → ∃ (a b : ℕ → ℕ) (r : ℕ) (q e : ℕ → ℝ),
      StrictMono a ∧ (∀ i, a i ≤ b i) ∧ (∀ i, b i ≤ a (i+r)) ∧
      (∀ i, 0 ≤ q i) ∧ ¬Summable (fun i => max 0 (ε*q i - e i)) ∧
      ∀ᶠ i in atTop, ε < componentD (a i) →
        componentC (a i) (b i) ≤ (1-q i)*componentD (a i) + e i) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply collatz_of_cumulative
  intro ε p
  obtain ⟨a,b,r,q,e,l,u,t,f,d,s⟩ := h ε p
  refine ⟨a,b,r,fun i => max 0 (ε*q i - e i),l,u,t,fun i => le_max_left _ _,d,?_⟩
  filter_upwards [s] with i v w
  exact max_le (sub_nonneg.mpr (componentC_closing le_rfl (u i))) (by
    linarith only [v w,mul_le_mul_of_nonneg_right w.le (f i)])

lemma net_not_summable {q e : ℕ → ℝ} (p : 0 < ε)
    (n : ∀ i, 0 ≤ q i) (h : ¬Summable q) (s : Summable e) :
    ¬Summable (fun i => max 0 (ε*q i - e i)) := by
  intro t
  apply h
  have v := (t.add s).mul_left ε⁻¹
  apply v.of_nonneg_of_le n
  intro i
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ p).mpr (by linarith only [le_max_right (0:ℝ) (ε*q i - e i)])

end CollatzConjecture.Ceiling.ComponentSavings

namespace CollatzConjecture.Ceiling.ComponentSavings
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees FeeAgreementBounds ComponentTail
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

lemma budget_harmonic :
    ¬Summable (fun i : ℕ => 1/((i:ℝ)+2)) := by
  intro t
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 2).mp
  push_cast
  exact t

lemma budget_error (c : ℝ) :
    Summable (fun i : ℕ => c/((i:ℝ)+2)^2) := by
  have v := (summable_nat_add_iff 2).mpr
    ((Real.summable_one_div_nat_pow (p:=2)).mpr (by decide))
  push_cast at v
  simpa only [mul_one_div] using v.mul_left c

theorem collatz_of_harmonic_errors
    (h : ∀ ε : ℝ, 0 < ε → ∃ (a b : ℕ → ℕ) (r : ℕ) (e : ℕ → ℝ),
      StrictMono a ∧ (∀ i, a i ≤ b i) ∧ (∀ i, b i ≤ a (i+r)) ∧ Summable e ∧
      ∀ᶠ i in atTop, ε < componentD (a i) →
        componentC (a i) (b i) ≤ (1-1/((i:ℝ)+2))*componentD (a i) + e i) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply collatz_of_net_savings
  intro ε p
  obtain ⟨a,b,r,e,l,u,t,f,d⟩ := h ε p
  have n : ∀ i : ℕ, (0:ℝ) ≤ 1/((i:ℝ)+2) := fun i => by positivity
  exact ⟨a,b,r,_,e,l,u,t,n,net_not_summable p n budget_harmonic f,d⟩

/-- Fixed width, in particular two or three, and squared errors. -/
def HarmonicSaving (r : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (a : ℕ → ℕ) (c : ℝ), StrictMono a ∧ 0 ≤ c ∧
    ∀ i, ε < componentD (a i) →
      componentC (a i) (a i+r) ≤ (1-1/((i:ℝ)+2))*componentD (a i) + c/((i:ℝ)+2)^2

lemma budget_space {a : ℕ → ℕ} (l : StrictMono a) (i r : ℕ) : a i + r ≤ a (i+r) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    have v := l (Nat.lt_succ_self (i+r))
    exact (Nat.succ_le_succ ih).trans v

theorem collatz_of_harmonic (h : HarmonicSaving r) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply collatz_of_harmonic_errors
  intro ε p
  obtain ⟨a,c,l,_,d⟩ := h ε p
  exact ⟨a,fun i => a i+r,r,_,l,fun i => Nat.le_add_right _ _,
    fun i => budget_space l i r,budget_error c,Eventually.of_forall d⟩

end CollatzConjecture.Ceiling.ComponentSavings
