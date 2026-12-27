import Collatz.Community.Ledger.FiniteHarmonicTest
import Collatz.Community.Ledger.SwitchingCrossings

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
# Finite comparison with a direction chosen per octave

Combine SwitchingCrossings with FiniteHarmonicTest and the community
density of both colours under failure in AffineCriterionBasin.

* rue_witness. Pay 1/n if the source in a pair of affine images has
  reached 1 by time u and the target has no certificate by its assigned
  time. Use ordinary steps. Take the smaller of the two totals over
  each individual (2^k, 2^(k+1)] before discounting by (k+1)^p.
  If either open step fails, the sum goes to infinity for every p
  in [0,1/2), uniformly over all target times for both directions.
* rue_test. On any positive target tail, take a single pair with
  distinct normalizations. One bounded subsequence with the source
  time equal to the number of octaves suffices for both open steps.

Obtaining the upper bound remains open.
-/

namespace CollatzConjecture.Ceiling.SwitchingCallerTest
open Finset Filter Topology OrientedHarmonicMass FiniteHarmonicTest SwitchingCrossings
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
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

/-- Visible one-sided charge on (2^k,2^(k+1)] on ordinary clocks. -/
noncomputable def ruePay (P Q : AffineForm) (u : ℕ) (v : ℕ → ℕ) (k : ℕ) :=
  ∑ n ∈ Ioc (2^k) (2^(k+1)), borageDue P Q u (v n) n

noncomputable def rueMin (P Q : AffineForm) (p : ℝ) (u : ℕ) (v w : ℕ → ℕ) (k : ℕ) :=
  min (ruePay P Q u v k) (ruePay Q P u w k) / ((k:ℝ)+1)^p

lemma rue_nonneg (P Q : AffineForm) (p : ℝ) (u : ℕ) (v w : ℕ → ℕ) (k : ℕ) :
    0 ≤ rueMin P Q p u v w k := by
  apply div_nonneg _ (by positivity)
  exact le_min (sum_nonneg fun _ _ => borage_nonneg ..)
    (sum_nonneg fun _ _ => borage_nonneg ..)

lemma rue_pay (P Q : AffineForm) (k : ℕ) :
    ∀ᶠ u in atTop, ∀ v, shisoPay reachesOneBool P Q k ≤ ruePay P Q u v k := by
  have t : ∀ᶠ u in atTop, ∀ n ∈ Ioc (2^k) (2^(k+1)), ∀ l,
      marjPay reachesOneBool P Q n ≤ borageDue P Q u l n :=
    (eventually_all_finset _).mpr fun n _ => borage_one _ _ n
  filter_upwards [t] with u r v
  exact sum_le_sum (fun n h => r n h (v n))

lemma rue_minimum (P Q : AffineForm) (p : ℝ) (k : ℕ) :
    ∀ᶠ u in atTop, ∀ v w, shisoWeight reachesOneBool P Q p k ≤ rueMin P Q p u v w k := by
  filter_upwards [rue_pay P Q k,rue_pay Q P k] with u t z v w
  exact div_le_div_of_nonneg_right (min_le_min (t v) (z w)) (by positivity)

end CollatzConjecture.Ceiling.SwitchingCallerTest

namespace CollatzConjecture.Ceiling.SwitchingCallerTest
open Finset Filter Topology OrientedHarmonicMass FiniteHarmonicTest SwitchingCrossings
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
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

/-- Even picking the cheaper finite direction afresh on each octave
cannot keep the discounted sum bounded under failure. The target times
can depend on the direction and the parameter. -/
theorem rue_witness {P Q : AffineForm} (h : P.norm ≠ Q.norm)
    (bad : ¬(NoNontrivialCycle ∧ NoDivergentOrbit))
    {p : ℝ} (a : 0 ≤ p) (b : p < 1/2) (J : ℕ) (B : ℝ) :
    ∃ K ≥ J, ∀ N ≥ K, ∀ u ≥ K, ∀ v w : ℕ → ℕ,
      B < ∑ k ∈ Ico J N, rueMin P Q p u v w k := by
  obtain ⟨z,q⟩ := reachesOneBool_both_pos_upper_density_of_not_collatz bad
  have t := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (shiso_weight reachesOneBool P Q p)).mp (shiso_diverges reachesOneBool_finDefect z q h a b)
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

end CollatzConjecture.Ceiling.SwitchingCallerTest

namespace CollatzConjecture.Ceiling.SwitchingCallerTest
open Finset Filter Topology OrientedHarmonicMass FiniteHarmonicTest SwitchingCrossings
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
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

/-- For the reverse implication the deadlines for the targets in the
first direction suffice. The second direction may get no extra time. -/
theorem rue_test {P Q : AffineForm} (h : P.norm ≠ Q.norm)
    {p : ℝ} (a : 0 ≤ p) (b : p < 1/2) (J : ℕ) (g : ∀ n > 2^J, 0 < Q.evalNat n) :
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
  obtain ⟨M,_,z⟩ := rue_witness h f a b J B
  obtain ⟨K,l,v,w,u⟩ := e M
  exact (z K l K l v w).not_ge u

end CollatzConjecture.Ceiling.SwitchingCallerTest
