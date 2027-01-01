import Collatz.Community.Ledger.FiniteHarmonicTest
import Collatz.Community.Ledger.CumulativeSquareRoot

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
# Discounted finite tests and their robust witnesses

Use the community reduction, the two basin densities under failure,
CumulativeSquareRoot and FiniteHarmonicTest.

* lavender_witness. Discount one-sided comparisons by the p-th power
  of one plus the binary log, 0 <= p < 1/2. Under failure of either
  open step, every fixed budget on every tail is exceeded by a fixed
  finite witness. This persists in all finite supersets and with all
  choices of deadlines once the individual source times on the witness
  are sufficiently large. No requirement at all on target times.
* lavender_nine. On the ordinary Collatz clock, compare n reaching 1
  by time K with 9n-1 not reaching 1 by its own finite deadline. A
  bounded discounted sum on a cofinal subsequence suffices for both
  open steps. Obtaining the bound remains open.
-/

namespace CollatzConjecture.Ceiling.DiscountedCallerTest
open Finset Filter Topology OrientedHarmonicMass FiniteHarmonicTest CumulativeSquareRoot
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

/-- Even after the discount the permanent comparisons on every tail
escape any fixed bound. -/
theorem lavender_tail {D₀ : ℕ} (hg : FinDefect χ D₀)
    (u : HasPosUpperDensity χ true) (v : HasPosUpperDensity χ false)
    (h : P₁.norm ≠ Q₁.norm) {p : ℝ} (a : 0 ≤ p) (b : p < 1/2) (J : ℕ) :
    Tendsto (fun N => ∑ n ∈ Ico J N, chiveWeight χ P₁ Q₁ p n) atTop atTop := by
  have t := (not_summable_iff_tendsto_nat_atTop_of_nonneg (chive_weight χ P₁ Q₁ p)).mp
    (chive_diverges hg u v h a b)
  refine tendsto_atTop.mpr fun B => ?_
  filter_upwards [eventually_ge_atTop J,t.eventually
    (eventually_ge_atTop (B + ∑ n ∈ range J, chiveWeight χ P₁ Q₁ p n))] with N h v
  rw [sum_Ico_eq_sub _ h]
  exact le_sub_iff_add_le.mpr v

noncomputable def lavenderDue (P Q : AffineForm) (p : ℝ) (u v n : ℕ) :=
  borageDue P Q u v n / ((Nat.log 2 n:ℝ)+1)^p

lemma lavender_nonneg (P Q : AffineForm) (p : ℝ) (u v n : ℕ) :
    0 ≤ lavenderDue P Q p u v n :=
  div_nonneg (borage_nonneg ..) (by positivity)

lemma lavender_one (P Q : AffineForm) (p : ℝ) (n : ℕ) :
    ∀ᶠ u in atTop, ∀ v, chiveWeight reachesOneBool P Q p n ≤ lavenderDue P Q p u v n := by
  filter_upwards [borage_one P Q n] with u w v
  exact div_le_div_of_nonneg_right (w v) (by positivity)

end CollatzConjecture.Ceiling.DiscountedCallerTest

namespace CollatzConjecture.Ceiling.DiscountedCallerTest
open Finset Filter Topology OrientedHarmonicMass FiniteHarmonicTest CumulativeSquareRoot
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

/-- A fixed finite witness survives arbitrary changes of sample and
of both deadlines once each of its source certificates is visible. -/
theorem lavender_witness (h : P₁.norm ≠ Q₁.norm)
    (bad : ¬(NoNontrivialCycle ∧ NoDivergentOrbit))
    {p : ℝ} (a : 0 ≤ p) (b : p < 1/2) (J : ℕ) (B : ℝ) :
    ∃ K ≥ J, ∀ S : Finset ℕ, Ico J K ⊆ S → ∀ u v : ℕ → ℕ,
      (∀ n ∈ Ico J K, K ≤ u n) →
      B < ∑ n ∈ S, lavenderDue P₁ Q₁ p (u n) (v n) n := by
  obtain ⟨z,q⟩ := reachesOneBool_both_pos_upper_density_of_not_collatz bad
  obtain ⟨R,t⟩ := ((lavender_tail reachesOneBool_finDefect z q h a b J).eventually
    (eventually_gt_atTop B)).exists
  have v : ∀ᶠ u in atTop, ∀ n ∈ Ico J R, ∀ l,
      chiveWeight reachesOneBool P₁ Q₁ p n ≤ lavenderDue P₁ Q₁ p u l n :=
    (eventually_all_finset _).mpr fun n _ => lavender_one _ _ p n
  obtain ⟨M,w⟩ := eventually_atTop.mp v
  refine ⟨J+R+M,by omega,?_⟩
  intro S c u f d
  have m : Ico J R ⊆ Ico J (J+R+M) := by
    intro n e
    simp only [mem_Ico] at e ⊢
    omega
  refine lt_of_lt_of_le t (le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (m.trans c) (fun _ _ _ => lavender_nonneg ..)))
  apply sum_le_sum
  intro n e
  have := d n (m e)
  exact w (u n) (by omega) n e (f n)

end CollatzConjecture.Ceiling.DiscountedCallerTest

namespace CollatzConjecture.Ceiling.DiscountedCallerTest
open Finset Filter Topology OrientedHarmonicMass FiniteHarmonicTest CumulativeSquareRoot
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

/-- A single test on a cofinal subsequence suffices. Target clocks
can depend arbitrarily on the parameter and on the chosen sample. -/
theorem lavender_test (h : P₁.norm ≠ Q₁.norm) {p : ℝ} (a : 0 ≤ p) (b : p < 1/2)
    (J : ℕ) (g : ∀ n ≥ J, 0 < Q₁.evalNat n) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∃ B : ℝ, ∀ T : ℕ, ∃ K ≥ T, ∃ v : ℕ → ℕ,
        (∑ n ∈ Ico J K, lavenderDue P₁ Q₁ p K (v n) n) ≤ B := by
  constructor
  · intro d
    refine ⟨0,fun K => ?_⟩
    obtain ⟨V,_,t⟩ := borage_zero d P₁ Q₁ J g K
    refine ⟨K,le_rfl,fun _ => V,?_⟩
    rw [← t K (fun _ => V) (fun _ _ => le_rfl)]
    apply sum_le_sum
    intro n _
    have c := Real.one_le_rpow (show 1 ≤ (Nat.log 2 n:ℝ)+1 by simp) a
    exact div_le_self (borage_nonneg ..) c
  rintro ⟨B,e⟩
  by_contra f
  obtain ⟨M,_,z⟩ := lavender_witness h f a b J B
  obtain ⟨K,l,v,u⟩ := e M
  have x : Ico J M ⊆ Ico J K := by
    intro n i
    simp only [mem_Ico] at i ⊢
    omega
  exact (z _ x (fun _ => K) v (fun _ _ => l)).not_ge u

end CollatzConjecture.Ceiling.DiscountedCallerTest

namespace CollatzConjecture.Ceiling.DiscountedCallerTest
open Finset Filter Topology OrientedHarmonicMass FiniteHarmonicTest CumulativeSquareRoot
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

/-- The project caller with ordinary clocks. A discount close to the
square root is allowed. -/
theorem lavender_nine {p : ℝ} (a : 0 ≤ p) (b : p < 1/2) (J : ℕ) (j : 1 ≤ J) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∃ B : ℝ, ∀ T : ℕ, ∃ K ≥ T, ∃ v : ℕ → ℕ,
        (∑ n ∈ Ico J K, if BorageDone n K ∧ ¬BorageDone (9*n-1) (v n)
          then (1/(n:ℝ)) / ((Nat.log 2 n:ℝ)+1)^p else 0) ≤ B := by
  let P := marjLeft 1 0 (by decide)
  let Q := marjRight 1 0 (by decide)
  have f (n : ℕ) : P.evalNat n = n := by
    change ((1:ℤ)*n+0).toNat = n
    simp
  have g (n : ℕ) : Q.evalNat n = 9*n-1 := by
    change ((9:ℤ)*n+(-1)).toNat = 9*n-1
    omega
  have z (n : ℕ) (v : J ≤ n) : 0 < Q.evalNat n := by rw [g];omega
  have w : P.norm ≠ Q.norm := marj_odd_pair 1 0 (by decide) (by decide)
  rw [lavender_test w a b J z]
  simp only [lavenderDue,borageDue,f,g,ite_div,zero_div]

end CollatzConjecture.Ceiling.DiscountedCallerTest
