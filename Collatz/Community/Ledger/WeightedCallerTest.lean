import Collatz.Community.Ledger.WeightedSquareRoot
import Collatz.Community.Ledger.SwitchingCallerTest
import Collatz.Community.Ledger.DiscountedCallerTest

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
# Finite comparisons at the square-root discount

Combines WeightedSquareRoot with SwitchingCallerTest and DiscountedCallerTest.
Use the community AffineCriterionBasin and the two open steps in Reduction.

* ginseng_switch. For a Boolean label invariant above a cutoff with both
  upper densities positive, compare two affine forms of distinct normalization.
  Choose the orientation with smaller harmonic crossing mass separately on
  each octave. Even divided by sqrt(k+1), the series diverges.
* ginseng_witness and ginseng_nine. On ordinary Collatz time use
  finite source certificates and arbitrary target deadlines. The fixed
  orientation test for n and 9n-1 now includes p = 1/2.
* ginseng_change and ginseng_both. On (2^k, 2^(k+1)] select the smaller
  of the two finite tests after seeing all the deadlines. A bounded
  subsequence with the source time equal to the number of octaves now
  suffices for both open steps even at p = 1/2.

Obtaining the upper bound remains open.
-/

namespace CollatzConjecture.Ceiling.WeightedCallerTest
open Finset Filter Topology WeightedSquareRoot SwitchingCallerTest DiscountedCallerTest SwitchingCrossings FiniteHarmonicTest CumulativeSquareRoot OrientedHarmonicMass AffineOctaveSums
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


/-- The cheaper orientation can be selected on every octave, after
seeing the colours, at the exact square-root discount. -/
theorem ginseng_switch {D₀ : ℕ} (hg : FinDefect χ D₀)
    (u : HasPosUpperDensity χ true) (v : HasPosUpperDensity χ false)
    (h : P₁.norm ≠ Q₁.norm) :
    ¬Summable (shisoWeight χ P₁ Q₁ (1/2)) := by
  obtain ⟨B,_,t⟩ := shiso_cost ⟨_,hg⟩ P₁ Q₁
  intro s
  obtain ⟨n,d⟩ := tulip_transfer hg u v h (by norm_num) t
    (∑' i, shisoWeight χ P₁ Q₁ (1/2) i)
  have e (i : ℕ) : tulipWeight (shisoMin χ P₁ Q₁) i = shisoWeight χ P₁ Q₁ (1/2) i := by
    exact congrArg (fun z : ℝ => shisoMin χ P₁ Q₁ i / z) (Real.sqrt_eq_rpow ((i:ℝ)+1))
  simp_rw [e] at d
  exact d.not_ge (s.sum_le_tsum (range n) (fun _ _ => shiso_weight ..))

end CollatzConjecture.Ceiling.WeightedCallerTest

namespace CollatzConjecture.Ceiling.WeightedCallerTest
open Finset Filter Topology WeightedSquareRoot SwitchingCallerTest DiscountedCallerTest SwitchingCrossings FiniteHarmonicTest CumulativeSquareRoot OrientedHarmonicMass AffineOctaveSums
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


/-- Every positive tail still gives unbounded mass at the critical discount. -/
theorem ginseng_tail {D₀ : ℕ} (hg : FinDefect χ D₀)
    (u : HasPosUpperDensity χ true) (v : HasPosUpperDensity χ false)
    (h : P₁.norm ≠ Q₁.norm) {p : ℝ} (a : 0 ≤ p) (b : p ≤ 1/2) (J : ℕ) :
    Tendsto (fun N => ∑ n ∈ Ico J N, chiveWeight χ P₁ Q₁ p n) atTop atTop := by
  have t := (not_summable_iff_tendsto_nat_atTop_of_nonneg (chive_weight χ P₁ Q₁ p)).mp
    (show ¬Summable (chiveWeight χ P₁ Q₁ p) by
      rcases b.eq_or_lt with rfl|e
      · exact tulip_oriented hg u v h
      · exact chive_diverges hg u v h a e)
  refine tendsto_atTop.mpr fun B => ?_
  filter_upwards [eventually_ge_atTop J,t.eventually
    (eventually_ge_atTop (B + ∑ n ∈ range J, chiveWeight χ P₁ Q₁ p n))] with N h v
  rw [sum_Ico_eq_sub _ h]
  exact le_sub_iff_add_le.mpr v

end CollatzConjecture.Ceiling.WeightedCallerTest

namespace CollatzConjecture.Ceiling.WeightedCallerTest
open Finset Filter Topology WeightedSquareRoot SwitchingCallerTest DiscountedCallerTest SwitchingCrossings FiniteHarmonicTest CumulativeSquareRoot OrientedHarmonicMass AffineOctaveSums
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


/-- A fixed finite witness for every source certificate above its deadline. -/
theorem ginseng_witness (h : P₁.norm ≠ Q₁.norm)
    (bad : ¬(NoNontrivialCycle ∧ NoDivergentOrbit))
    {p : ℝ} (a : 0 ≤ p) (b : p ≤ 1/2) (J : ℕ) (B : ℝ) :
    ∃ K ≥ J, ∀ S : Finset ℕ, Ico J K ⊆ S → ∀ u v : ℕ → ℕ,
      (∀ n ∈ Ico J K, K ≤ u n) →
      B < ∑ n ∈ S, lavenderDue P₁ Q₁ p (u n) (v n) n := by
  obtain ⟨z,q⟩ := reachesOneBool_both_pos_upper_density_of_not_collatz bad
  obtain ⟨R,t⟩ := ((ginseng_tail reachesOneBool_finDefect z q h a b J).eventually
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

end CollatzConjecture.Ceiling.WeightedCallerTest

namespace CollatzConjecture.Ceiling.WeightedCallerTest
open Finset Filter Topology WeightedSquareRoot SwitchingCallerTest DiscountedCallerTest SwitchingCrossings FiniteHarmonicTest CumulativeSquareRoot OrientedHarmonicMass AffineOctaveSums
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


/-- An arbitrary cofinal sequence and arbitrary target deadlines are allowed. -/
theorem ginseng_test (h : P₁.norm ≠ Q₁.norm) {p : ℝ} (a : 0 ≤ p) (b : p ≤ 1/2)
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
  obtain ⟨M,_,z⟩ := ginseng_witness h f a b J B
  obtain ⟨K,l,v,u⟩ := e M
  have x : Ico J M ⊆ Ico J K := by
    intro n i
    simp only [mem_Ico] at i ⊢
    omega
  exact (z _ x (fun _ => K) v (fun _ _ => l)).not_ge u

end CollatzConjecture.Ceiling.WeightedCallerTest

namespace CollatzConjecture.Ceiling.WeightedCallerTest
open Finset Filter Topology WeightedSquareRoot SwitchingCallerTest DiscountedCallerTest SwitchingCrossings FiniteHarmonicTest CumulativeSquareRoot OrientedHarmonicMass AffineOctaveSums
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


/-- The n versus 9*n-1 version in ordinary time. -/
theorem ginseng_nine {p : ℝ} (a : 0 ≤ p) (b : p ≤ 1/2) (J : ℕ) (j : 1 ≤ J) :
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
  rw [ginseng_test w a b J z]
  simp only [lavenderDue,borageDue,f,g,ite_div,zero_div]

end CollatzConjecture.Ceiling.WeightedCallerTest

namespace CollatzConjecture.Ceiling.WeightedCallerTest
open Finset Filter Topology WeightedSquareRoot SwitchingCallerTest DiscountedCallerTest SwitchingCrossings FiniteHarmonicTest CumulativeSquareRoot OrientedHarmonicMass AffineOctaveSums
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


/-- The cheaper direction may change independently on each octave. -/
theorem ginseng_change {P Q : AffineForm} (h : P.norm ≠ Q.norm)
    (bad : ¬(NoNontrivialCycle ∧ NoDivergentOrbit))
    {p : ℝ} (a : 0 ≤ p) (b : p ≤ 1/2) (J : ℕ) (B : ℝ) :
    ∃ K ≥ J, ∀ N ≥ K, ∀ u ≥ K, ∀ v w : ℕ → ℕ,
      B < ∑ k ∈ Ico J N, rueMin P Q p u v w k := by
  obtain ⟨z,q⟩ := reachesOneBool_both_pos_upper_density_of_not_collatz bad
  have t := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (shiso_weight reachesOneBool P Q p)).mp (show ¬Summable (shisoWeight reachesOneBool P Q p) by
      rcases b.eq_or_lt with rfl|e
      · exact ginseng_switch reachesOneBool_finDefect z q h
      · exact shiso_diverges reachesOneBool_finDefect z q h a e)
  obtain ⟨R,r,g⟩ := ((eventually_ge_atTop J).and (t.eventually
    (eventually_gt_atTop (B + ∑ i ∈ range J, shisoWeight reachesOneBool P Q p i)))).exists
  have d : B < ∑ k ∈ Ico J R, shisoWeight reachesOneBool P Q p k := by
    rw [sum_Ico_eq_sub _ r]
    exact lt_sub_iff_add_lt.mpr g
  have v : ∀ᶠ u in atTop, ∀ k ∈ Ico J R, ∀ v w,
      shisoWeight reachesOneBool P Q p k ≤ rueMin P Q p u v w k :=
    (eventually_all_finset _).mpr fun k _ => rue_minimum _ _ p k
  obtain ⟨M,l⟩ := eventually_atTop.mp v
  refine ⟨J+R+M,by omega,?_⟩
  intro N c u e f w
  refine lt_of_lt_of_le d (le_trans
    (sum_le_sum (s:=Ico J R) (fun k i => l u (by omega) k i f w)) ?_)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => rue_nonneg ..)
  intro k i
  simp only [mem_Ico] at i ⊢
  omega

end CollatzConjecture.Ceiling.WeightedCallerTest

namespace CollatzConjecture.Ceiling.WeightedCallerTest
open Finset Filter Topology WeightedSquareRoot SwitchingCallerTest DiscountedCallerTest SwitchingCrossings FiniteHarmonicTest CumulativeSquareRoot OrientedHarmonicMass AffineOctaveSums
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


/-- Finite equivalence with both choices and the endpoint discount. -/
theorem ginseng_both {P Q : AffineForm} (h : P.norm ≠ Q.norm)
    {p : ℝ} (a : 0 ≤ p) (b : p ≤ 1/2) (J : ℕ) (g : ∀ n > 2^J, 0 < Q.evalNat n) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∃ B : ℝ, ∀ T : ℕ, ∃ K ≥ T, ∃ v w : ℕ → ℕ,
        (∑ k ∈ Ico J K, rueMin P Q p K v w k) ≤ B := by
  constructor
  · intro d
    refine ⟨0,fun K => ?_⟩
    have t : ∀ᶠ l in atTop, ∀ n ∈ Ioc (2^J) (2^K), BorageDone (Q.evalNat n) l :=
      (eventually_all_finset _).mpr fun n e => borage_eventually
        (collatz_of_open_steps d.1 d.2 _ (g n (mem_Ioc.mp e).1))
    obtain ⟨V,l⟩ := t.exists
    refine ⟨K,le_rfl,fun _ => V,fun _ => 0,sum_nonpos (fun k i => ?_)⟩
    have e : ruePay P Q K (fun _ => V) k = 0 := by
      refine sum_eq_zero fun n r => ?_
      have z := l n (mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.pow_le_pow_right (by decide)
        (mem_Ico.mp i).1) (mem_Ioc.mp r).1,(mem_Ioc.mp r).2.trans
        (Nat.pow_le_pow_right (by decide) (mem_Ico.mp i).2)⟩)
      simp [borageDue,z]
    exact div_nonpos_of_nonpos_of_nonneg ((min_le_left _ _).trans e.le) (by positivity)
  rintro ⟨B,e⟩
  by_contra f
  obtain ⟨M,_,z⟩ := ginseng_change h f a b J B
  obtain ⟨K,l,v,w,u⟩ := e M
  exact (z K l K l v w).not_ge u

end CollatzConjecture.Ceiling.WeightedCallerTest
