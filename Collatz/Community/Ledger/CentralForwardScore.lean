import Collatz.Community.Ledger.LogarithmicRootCuts
import Collatz.Community.Ledger.CriticalForwardScore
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
# Score only rows with a finite source certificate and a small target minimum

For Anton Shakov n-a9bd8a5d1a and n-9dee0c0f3f. Follows the community
64-block calculation in BroadClockOrientation and CriticalForwardScore,
with the new large-minimum saving of LogarithmicRootCuts.

On J <= k < N use the same broad sample, restart, scores and factors
as in CriticalForwardScore. In addition require

* A, the start x, has free minimum 1 at source resolution u >= N.
* B, the start 3*x+2, does not have free minimum 1 at a chosen
  target resolution v.
* B has free minimum below the threshold of rowan_tail at resolution
  150*(k+3), with a any fixed positive integer.

The first two resolutions can differ from row to row.

chestnut_bound applies to any mask, counting just the violations
inside it. This gives a summable allowance for negative scores.
chestnut_window permits completely arbitrary masks outside a finite
witness window. On that window it costs a summable total to omit
the high minima, and eventually every genuine violation that remains
has its source certificate. No target resolution can certify B there.
chestnut_signed proves uniform divergence under either failure.
chestnut_test gives an equivalence with a cofinal signed upper bound.

The resulting upper bound is open.
-/

namespace CollatzConjecture.Ceiling.CentralForwardScore
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux LogarithmicRootCuts CriticalForwardScore BroadClockOrientation SelectedBlockTime WholeOctaveBlocks SelectedScoreAtFour RelativeMergerCost FreeDeletionReserve FeeAgreementBounds CommonOrbitTwentieth CallerMinimumCharge PermanentComponentFees BulkComponentLaw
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

lemma chestnut_count (S : Finset ℕ) (t : 0 < k) (p : 252 ≤ M) (q : 150*U ≤ M/2 ∨ 2^U ≤ k^100) :
    (M:ℝ)*(broadViolations k ∩ S).card ≤
      M*(↑(broadLoss k U).card:ℝ) + 4*tideUsed k U M (broadRows k U ∩ S) := by
  let V := (broadViolations k ∩ S) \ broadLoss k U
  have b : V ⊆ broadRows k U ∩ S := by
    intro x h
    obtain ⟨v,e⟩ := mem_sdiff.mp h
    exact mem_inter.mpr ⟨(broad_kept (mem_inter.mp v).1 e).1,(mem_inter.mp v).2⟩
  have a (x : ℕ) (u : x ∈ V) :
      (M:ℝ) ≤ 4*(64*(blockNumber k U M (3*x+2):ℝ)) := by
    obtain ⟨v,e⟩ := mem_sdiff.mp u
    exact_mod_cast broad_long t p q (mem_inter.mp v).1 e
  have y := sum_le_sum a
  rw [sum_const,nsmul_eq_mul,← mul_sum] at y
  have w : (↑(broadViolations k ∩ S).card:ℝ) ≤ (broadLoss k U).card+V.card := by
    have d := card_sdiff_add_card_inter (broadViolations k ∩ S) (broadLoss k U)
    have g := card_le_card (show (broadViolations k ∩ S) ∩ broadLoss k U ⊆ broadLoss k U from inter_subset_right)
    have z : (broadViolations k ∩ S).card ≤ (broadLoss k U).card+V.card := by unfold V;omega
    exact_mod_cast z
  have k₀ : (M:ℝ)*V.card ≤ 4*tideUsed k U M (broadRows k U ∩ S) := by
    rw [mul_comm]
    exact y.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg b
      (fun x _ _ => by positivity)) (by norm_num))
  exact (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ (M:ℝ))).trans
    (by rw [mul_add];exact add_le_add le_rfl k₀)

end CollatzConjecture.Ceiling.CentralForwardScore

namespace CollatzConjecture.Ceiling.CentralForwardScore
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux LogarithmicRootCuts CriticalForwardScore BroadClockOrientation SelectedBlockTime WholeOctaveBlocks SelectedScoreAtFour RelativeMergerCost FreeDeletionReserve FeeAgreementBounds CommonOrbitTwentieth CallerMinimumCharge PermanentComponentFees BulkComponentLaw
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

lemma chestnut_toll (k U M : ℕ) (D : Finset ℕ) :
    4*tideUsed k U M (broadRows k U ∩ D) ≤ 10*tideScore k U M (broadRows k U ∩ D) +
      48000*(↑(broadRows k U).card:ℝ)*kk k := by
  let S := broadRows k U ∩ D
  have t : 0 ≤ tideUsed k U M S := sum_nonneg fun _ _ => by positivity
  have y := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (channel_digits k))
    (Nat.cast_nonneg (α:=ℝ) S.card)
  push_cast at y
  have l := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr
    (card_le_card (show S ⊆ broadRows k U from inter_subset_left))) (Nat.cast_nonneg (α:=ℝ) (kk k))
  linarith only [t,y,l,(channel_sandwich k U M S).1]

/-- The broad estimate with an arbitrary mask on the original rows. -/
theorem chestnut_estimate :
    ∃ B : ℝ, 0 < B ∧ ∀ k U M : ℕ, 1032 ≤ k → broadHeight k ≤ U → U ≤ k/2 →
    252 ≤ M → (150*U ≤ M/2 ∨ 2^U ≤ k^100) → ∀ S : Finset ℕ,
      M * Real.sqrt k * (broadViolations k ∩ S).card ≤
        B * 2^k * ((kk k:ℝ)+M/Real.sqrt k) + 10*Real.sqrt k*tideScore k U M (broadRows k U ∩ S) := by
  obtain ⟨A,u,a⟩ := broad_loss
  obtain ⟨C,c,d⟩ := broad_rows
  refine ⟨A+48000*C,by positivity,?_⟩
  intro k U M t l y p q S
  have h : 0 < k := by omega
  have i := mul_le_mul_of_nonneg_left (broad_root h (a k U l)) (Nat.cast_nonneg (α:=ℝ) M)
  have f := mul_le_mul_of_nonneg_right (d k U t y) (Nat.cast_nonneg (α:=ℝ) (kk k))
  have g := mul_le_mul_of_nonneg_left ((chestnut_count S h p q).trans
    (add_le_add le_rfl (chestnut_toll k U M S))) (Real.sqrt_nonneg (k:ℝ))
  have e : 0 ≤ A * 2^k * (kk k:ℝ) := by positivity
  have w : 0 ≤ C * 2^k * ((M:ℝ)/Real.sqrt k) := by positivity
  simp only [div_eq_mul_inv] at i w ⊢
  linarith only [i,f,g,e,w]

end CollatzConjecture.Ceiling.CentralForwardScore

namespace CollatzConjecture.Ceiling.CentralForwardScore
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux LogarithmicRootCuts CriticalForwardScore BroadClockOrientation SelectedBlockTime WholeOctaveBlocks SelectedScoreAtFour RelativeMergerCost FreeDeletionReserve FeeAgreementBounds CommonOrbitTwentieth CallerMinimumCharge PermanentComponentFees BulkComponentLaw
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

noncomputable def chestnutScore (k U M : ℕ) (S : Finset ℕ) : ℝ :=
  tideScore k U M (broadRows k U ∩ S) / ((2:ℝ)^k * M * Real.sqrt k)

/-- All launch and restart choices have the same summable error term. -/
theorem chestnut_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ k U M : ℕ, 1032 ≤ k → SpruceClock k U M → ∀ S : Finset ℕ,
      ((broadViolations k ∩ S).card:ℝ) / 2^k / Real.sqrt k ≤ C*(1/(k:ℝ)^(1+1/4:ℝ)) + 10*chestnutScore k U M S := by
  obtain ⟨A,a,z⟩ := chestnut_estimate
  obtain ⟨B,b,e⟩ := broad_budget
  refine ⟨A*(B+1),by positivity,?_⟩
  rintro k U M j ⟨f,g,h,d,c⟩ S
  have t : 0 < k := by omega
  have m : 0 < M := by omega
  have l : (k:ℝ)^(1/4:ℝ) ≤ Real.sqrt k := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast t) (by norm_num)
  have w := spruce_budget a (by positivity) (by positivity) (by positivity) (by positivity)
    l (e k M t c) (z k U M j f g h d S)
  rw [Real.mul_self_sqrt (by positivity)] at w
  rw [Real.rpow_add (by positivity),Real.rpow_one,mul_one_div]
  exact w

end CollatzConjecture.Ceiling.CentralForwardScore

namespace CollatzConjecture.Ceiling.CentralForwardScore
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux LogarithmicRootCuts CriticalForwardScore BroadClockOrientation SelectedBlockTime WholeOctaveBlocks SelectedScoreAtFour RelativeMergerCost FreeDeletionReserve FeeAgreementBounds CommonOrbitTwentieth CallerMinimumCharge PermanentComponentFees BulkComponentLaw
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


/-- The mask H may be arbitrary. The proof pays for all violations
outside H, even those for which no score is computed. -/
noncomputable def chestnutRate (k : ℕ) (H : Finset ℕ) :=
  ((broadViolations k ∩ H).card:ℝ) / 2^k / Real.sqrt k

lemma chestnut_keep {H T : Finset ℕ}
    (l : broadViolations k \ T ⊆ H) :
    spruceRate k / Real.sqrt k ≤
      chestnutRate k H + (T.card:ℝ)/(2^k * Real.sqrt k) := by
  have v : broadViolations k ⊆ (broadViolations k ∩ H) ∪ T := by
    intro x h
    by_cases q : x ∈ T
    · exact mem_union_right _ q
    exact mem_union_left _ (mem_inter.mpr ⟨h,l (mem_sdiff.mpr ⟨h,q⟩)⟩)
  have w := (card_le_card v).trans (card_union_le ..)
  rw [chestnutRate,div_div,← add_div]
  unfold spruceRate
  rw [div_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast w) (by positivity)

end CollatzConjecture.Ceiling.CentralForwardScore

namespace CollatzConjecture.Ceiling.CentralForwardScore
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux LogarithmicRootCuts CriticalForwardScore BroadClockOrientation SelectedBlockTime WholeOctaveBlocks SelectedScoreAtFour RelativeMergerCost FreeDeletionReserve FeeAgreementBounds CommonOrbitTwentieth CallerMinimumCharge PermanentComponentFees BulkComponentLaw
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


/-- Arbitrary masks outside a single finite witness window. Even
within that window the mask need only cover the permanent forward
violations except for a summably priced family of rows. -/
theorem chestnut_window (bad : ¬ (NoNontrivialCycle ∧ NoDivergentOrbit))
    (J : ℕ) (j : 1032 ≤ J) (B : ℝ) (T : ℕ → Finset ℕ)
    (w : Summable fun k : ℕ => ((T k).card:ℝ)/(2^k * Real.sqrt k)) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ U M : ℕ → ℕ, (∀ k ∈ Ico J N, SpruceClock k (U k) (M k)) →
      ∀ S : ℕ → Finset ℕ, (∀ k ∈ Ico J K, broadViolations k \ T k ⊆ S k) →
      B < ∑ k ∈ Ico J N, chestnutScore k (U k) (M k) (S k) := by
  obtain ⟨C,c,d⟩ := chestnut_bound
  let f (k : ℕ) := C*(1/(k:ℝ)^(1+1/4:ℝ))
  have s : Summable f :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 1+1/4)).mul_left C
  let g (k : ℕ) := ((T k).card:ℝ)/(2^k * Real.sqrt k)
  obtain ⟨K,t⟩ := spruce_tail bad J (by omega) ((∑' i, f i)+(∑' i, g i)+10*B)
  refine ⟨K,fun N e U M h S l => ?_⟩
  have b := (t K le_rfl).trans_le (sum_le_sum fun k i => chestnut_keep (l k i))
  rw [sum_add_distrib] at b
  have r : Ico J K ⊆ Ico J N :=
    fun k i => mem_Ico.mpr ⟨(mem_Ico.mp i).1,(mem_Ico.mp i).2.trans_le e⟩
  have p := sum_le_sum_of_subset_of_nonneg (f:=fun k => chestnutRate k (S k))
    r (fun _ _ _ => by unfold chestnutRate; positivity)
  have z := p.trans (sum_le_sum fun k i =>
    d k (U k) (M k) (j.trans (mem_Ico.mp i).1) (h k i) (S k))
  rw [sum_add_distrib,← mul_sum _ _ (10:ℝ)] at z
  have y := s.sum_le_tsum (Ico J N) (fun i _ => by unfold f; positivity)
  have u := w.sum_le_tsum (Ico J K) (fun i _ => by positivity)
  change _ ≤ (∑ i ∈ Ico J N, f i) + _ at z
  change (∑ i ∈ Ico J K, g i) ≤ ∑' i, g i at u
  change _ < _ + (∑ i ∈ Ico J K, g i) at b
  linarith only [b,z,y,u]

end CollatzConjecture.Ceiling.CentralForwardScore

namespace CollatzConjecture.Ceiling.CentralForwardScore
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux LogarithmicRootCuts CriticalForwardScore BroadClockOrientation SelectedBlockTime WholeOctaveBlocks SelectedScoreAtFour RelativeMergerCost FreeDeletionReserve FeeAgreementBounds CommonOrbitTwentieth CallerMinimumCharge PermanentComponentFees BulkComponentLaw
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


/-- Only use rows with a finite certificate on A, no certificate
yet on B and a small free minimum on B at the opening resolution. -/
noncomputable def chestnutRows (a k : ℕ) (u v : ℕ → ℕ) :=
  (inputRow k).filter (fun x =>
    cardamomRoot (u x) x = 1 ∧ cardamomRoot (v x) (3*x+2) ≠ 1 ∧
    cardamomRoot (150*(k+3)) (3*x+2) < cragH (rowanLevel a k))

noncomputable def chestnutLoss (a k : ℕ) :=
  rowanHigh k (150*(k+3)) (rowanLevel a k)

lemma chestnut_different (e : x ∈ broadViolations k) (s : ℕ) :
    cardamomRoot s x ≠ cardamomRoot s (3*x+2) := by
  obtain ⟨_,u,v⟩ := mem_filter.mp e
  intro t
  exact v ((chicory_central _).mp ((endive_final t).symm.trans ((chicory_central _).mpr u)))

lemma chestnut_exclude (e : x ∈ broadViolations k) (f : x ∉ rowanHigh k s j) :
    cardamomRoot s (3*x+2) < cragH j := by
  obtain ⟨p,_⟩ := mem_filter.mp e
  simp only [rowanHigh,rowanSelect,mem_filter] at f
  apply lt_of_not_ge
  intro w
  exact f ⟨p,chestnut_different e s,Or.inr w⟩

lemma chestnut_foreign (e : ¬ ReachesOne x) (t : ℕ) :
    cardamomRoot t x ≠ 1 := by
  intro l
  have m : ridgeRoot x = ridgeRoot 1 :=
    endive_final (l.trans (cardamom_one t).symm)
  exact e ((chicory_central x).mp (m.trans ((chicory_central 1).mpr ⟨0,rfl⟩)))

lemma chestnut_cover (a k : ℕ) :
    ∀ᶠ n in atTop, ∀ u v : ℕ → ℕ, (∀ x ∈ inputRow k, n ≤ u x) →
      broadViolations k \ chestnutLoss a k ⊆ chestnutRows a k u v := by
  have t : ∀ᶠ j in atTop, ∀ x ∈ inputRow k, cardamomRoot j x = ridgeRoot x :=
    (eventually_all_finset _).mpr fun x _ => caper_stable x
  obtain ⟨L,h⟩ := eventually_atTop.mp t
  refine eventually_atTop.mpr ⟨L,?_⟩
  intro n b u v d x i
  obtain ⟨e,g⟩ := mem_sdiff.mp i
  obtain ⟨p,q,z⟩ := mem_filter.mp e
  have r := (h (u x) (b.trans (d x p)) x p).trans ((chicory_central x).mpr q)
  have f := chestnut_exclude (s:=150*(k+3)) (j:=rowanLevel a k) e g
  simp only [chestnutRows,mem_filter]
  exact ⟨p,r,chestnut_foreign z (v x),f⟩

end CollatzConjecture.Ceiling.CentralForwardScore

namespace CollatzConjecture.Ceiling.CentralForwardScore
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux LogarithmicRootCuts CriticalForwardScore BroadClockOrientation SelectedBlockTime WholeOctaveBlocks SelectedScoreAtFour RelativeMergerCost FreeDeletionReserve FeeAgreementBounds CommonOrbitTwentieth CallerMinimumCharge PermanentComponentFees BulkComponentLaw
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


/-- Only one finite window has to have its certificates sufficiently
advanced. Source resolutions on that window may be personalized,
and there is no restriction on the target resolutions. -/
theorem chestnut_signed (bad : ¬ (NoNontrivialCycle ∧ NoDivergentOrbit))
    (p : 0 < a) (J : ℕ) (j : 1032 ≤ J) (B : ℝ) :
    ∃ L : ℕ, ∀ N ≥ L, ∀ U M : ℕ → ℕ, (∀ k ∈ Ico J N, SpruceClock k (U k) (M k)) →
      ∀ u v : ℕ → ℕ → ℕ, (∀ k ∈ Ico J N, ∀ x ∈ inputRow k, N ≤ u k x) →
      B < ∑ k ∈ Ico J N, chestnutScore k (U k) (M k) (chestnutRows a k (u k) (v k)) := by
  have f := rowan_tail (s:=fun k => 150*(k+3)) p (Eventually.of_forall (fun _ => le_rfl))
  obtain ⟨K,t⟩ := chestnut_window bad J j B (chestnutLoss a) f
  have w := (eventually_all_finset (Ico J K)).mpr (fun k _ => chestnut_cover a k)
  obtain ⟨R,d⟩ := eventually_atTop.mp w
  refine ⟨K+R,fun N e U M h u v z => t N (by omega) U M h _ ?_⟩
  intro k i
  exact d N (by omega) k i _ _ (z k (mem_Ico.mpr
    ⟨(mem_Ico.mp i).1,(mem_Ico.mp i).2.trans_le (by omega)⟩))

end CollatzConjecture.Ceiling.CentralForwardScore

namespace CollatzConjecture.Ceiling.CentralForwardScore
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux LogarithmicRootCuts CriticalForwardScore BroadClockOrientation SelectedBlockTime WholeOctaveBlocks SelectedScoreAtFour RelativeMergerCost FreeDeletionReserve FeeAgreementBounds CommonOrbitTwentieth CallerMinimumCharge PermanentComponentFees BulkComponentLaw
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


lemma chestnut_zero (g : NoNontrivialCycle ∧ NoDivergentOrbit)
    (a J N : ℕ) :
    ∃ t : ℕ, ∀ k ∈ Ico J N, ∀ u, chestnutRows a k u (fun _ => t) = ∅ := by
  have p (k : ℕ) : ∀ᶠ t in atTop, ∀ x ∈ inputRow k, cardamomRoot t (3*x+2) = 1 :=
    (eventually_all_finset _).mpr fun x _ => (caper_stable _).mono fun _ i =>
      i.trans ((chicory_central _).mpr (collatz_of_open_steps g.1 g.2 _ (by omega)))
  obtain ⟨t,d⟩ := ((eventually_all_finset (Ico J N)).mpr fun k _ => p k).exists
  refine ⟨t,fun k h u => ?_⟩
  apply filter_eq_empty_iff.mpr
  exact fun x e z => z.2.1 (d k h x e)

/-- A finite signed test for just the forward sample with its three
free-class conditions. The source deadline grows with the number
of octaves. Target deadlines may be chosen separately on each row. -/
theorem chestnut_test (p : 0 < a) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∃ J ≥ 1032, ∃ B : ℝ, ∀ R : ℕ, ∃ N ≥ R, ∃ U M : ℕ → ℕ,
        (∀ k ∈ Ico J N, SpruceClock k (U k) (M k)) ∧
        ∃ u v : ℕ → ℕ → ℕ, (∀ k ∈ Ico J N, ∀ x ∈ inputRow k, N ≤ u k x) ∧
          (∑ k ∈ Ico J N, chestnutScore k (U k) (M k) (chestnutRows a k (u k) (v k))) ≤ B := by
  constructor
  · intro g
    obtain ⟨J,j,_,t⟩ := spruce_test.mp g
    refine ⟨J,j,0,fun R => ?_⟩
    obtain ⟨N,h,U,M,c,_⟩ := t R
    obtain ⟨l,w⟩ := chestnut_zero g a J N
    refine ⟨N,h,U,M,c,fun _ _ => N,fun _ _ => l,fun _ _ _ _ => le_rfl,le_of_eq ?_⟩
    refine sum_eq_zero fun k e => ?_
    have z (A : Finset ℕ) : tideScore k (U k) (M k) A = ∑ x ∈ A, armScore k (U k) (M k) (3*x+2) := rfl
    simp [w k e,chestnutScore,z]
  rintro ⟨J,j,B,d⟩
  by_contra r
  obtain ⟨K,t⟩ := chestnut_signed r p J j B
  obtain ⟨N,e,U,M,h,u,v,c,q⟩ := d K
  exact (t N e U M h u v c).not_ge q

end CollatzConjecture.Ceiling.CentralForwardScore
