import Collatz.Community.Ledger.OddEndpointLocalization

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
# Prefix gains on the two sorted odd histograms, up to linear rank

At m=n+2 use the full central sample of OddEndpointTest. Omit row 1.
WeltRank n d means that for every k the sum of the k largest later
masses is at most the sum of the k largest earlier masses plus d.
WeltFirst n K d imposes this only through rank K.

* welt_iff. Exact threshold duality in n-152fead524. Allow ties and
  zero padding. The witnesses are subsets of the same cardinality.
* welt_scalar. Use exact trapezoid sums on consecutive hinge knots.
  Twice the uniform excess bound controls the sum of feltScore and
  the threshold-one gain. Their limits are both nonnegative.
* welt_test. Arbitrarily small cofinal upper bounds on all sorted
  prefixes are equivalent to Collatz.
* welt_bound. The total positive change by label is eventually
  bounded by an absolute constant using OddBoundaryTransfer.
* welt_head. The same scalar comparison uses only ranks up to K
  above threshold x if K*x >= 4*(n+1). The error below x costs at
  most twice x times the total positive change.
* welt_linear and welt_force. Failure forces a fixed positive
  gap on some prefix through q*(n+1) for one fixed q on every
  sufficiently late date.

The cofinal upper remains open. This proves the equivalence. The
evaluation of the exact limit in n-152fead524 is separate.
-/

namespace CollatzConjecture.Ceiling.OddRankCriterion
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier OddGenerationRows MedianGenerationBalance OddThresholdGain OddEndpointTest OddBoundaryTransfer OddEndpointLocalization
open FourthLevelFlux (scale scale_pos)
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
variable {J : Finset ℕ} {u₁ v₁ : ℕ → ℝ} {a₃ b₃ : ℝ}

/-- The sum of the k largest later rows is at most the sum of the k
largest earlier rows plus d. Equal cardinality lets the two labels differ. -/
def WeltPrefix (S : Finset ℕ) (u v : ℕ → ℝ) (d : ℝ) :=
  ∀ A ⊆ S, ∃ J ⊆ S, #J = #A ∧ (∑ i ∈ A, u i) ≤ (∑ i ∈ J, v i) + d

noncomputable def weltExcess (S : Finset ℕ) (u : ℕ → ℝ) (t : ℝ) :=
  ∑ i ∈ S, warpRise t (u i)

def WeltTest (S : Finset ℕ) (u v : ℕ → ℝ) (d : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → weltExcess S u t ≤ weltExcess S v t + d

lemma welt_partial (l : A ⊆ S) (u₁ : ℕ → ℝ) (t : ℝ) :
    (∑ i ∈ A, u₁ i) - #A*t ≤ weltExcess S u₁ t := by
  have b : (∑ i ∈ A, u₁ i) - #A*t = ∑ i ∈ A, (u₁ i-t) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [b]
  refine le_trans (sum_le_sum (g:=fun i => warpRise t (u₁ i))
    (fun i _ => sub_le_sub_left (min_le_left ..) _)) ?_
  exact sum_le_sum_of_subset_of_nonneg l
    (fun i _ _ => sub_nonneg.mpr (min_le_right ..))

lemma welt_exact (l : A ⊆ S) (e : ∀ i ∈ A, X ≤ u₁ i) (g : ∀ i ∈ S, i ∉ A → u₁ i ≤ X) :
    weltExcess S u₁ X = (∑ i ∈ A, u₁ i) - #A*X := by
  have a : ∑ i ∈ A, warpRise X (u₁ i) = weltExcess S u₁ X :=
    sum_subset l fun i m d => by rw [warpRise,min_eq_right (g i m d),sub_self]
  rw [← a]
  have z : ∑ i ∈ A, warpRise X (u₁ i) = ∑ i ∈ A, (u₁ i-X) :=
    sum_congr rfl fun i m => by rw [warpRise,min_eq_left (e i m)]
  rw [z,sum_sub_distrib,sum_const,nsmul_eq_mul]

theorem welt_threshold (h : WeltPrefix S u₁ v₁ ε) : WeltTest S u₁ v₁ ε := by
  intro t _
  let A := S.filter fun i => t < u₁ i
  have l : A ⊆ S := filter_subset _ _
  obtain ⟨J,g,w,e⟩ := h A l
  have a := welt_exact (u₁:=u₁) (X:=t) l (fun i m => (mem_filter.mp m).2.le)
    (fun i m d => le_of_not_gt fun q => d (mem_filter.mpr ⟨m,q⟩))
  have b := welt_partial g v₁ t
  rw [w] at b
  rw [a]
  linarith only [e,b]

end CollatzConjecture.Ceiling.OddRankCriterion

namespace CollatzConjecture.Ceiling.OddRankCriterion
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier OddGenerationRows MedianGenerationBalance OddThresholdGain OddEndpointTest OddBoundaryTransfer OddEndpointLocalization
open FourthLevelFlux (scale scale_pos)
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
variable {J : Finset ℕ} {u₁ v₁ : ℕ → ℝ} {a₃ b₃ : ℝ}

lemma welt_choose (l : A ⊆ S) (v₁ : ℕ → ℝ) :
    ∃ J ⊆ S, #J = #A ∧ ∀ x ∈ J, ∀ y ∈ S, y ∉ J → v₁ y ≤ v₁ x := by
  have b : (S.powersetCard #A).Nonempty := ⟨A,mem_powersetCard.mpr ⟨l,rfl⟩⟩
  obtain ⟨J,g,w⟩ := Finset.exists_max_image (S.powersetCard #A)
    (fun V => ∑ i ∈ V, v₁ i) b
  obtain ⟨u,h⟩ := mem_powersetCard.mp g
  refine ⟨J,u,h,fun x a y t q => ?_⟩
  have d : y ∉ J.erase x := fun k => q (erase_subset _ _ k)
  have e : insert y (J.erase x) ∈ S.powersetCard #A := by
    refine mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨t,(erase_subset _ _).trans u⟩,?_⟩
    rw [card_insert_of_notMem d,card_erase_add_one a,h]
  have z := w _ e
  rw [sum_insert d,← sum_erase_add J v₁ a,add_comm (v₁ y)] at z
  exact le_of_add_le_add_left z

theorem welt_prefix (v : ∀ i ∈ S, 0 ≤ v₁ i) (e : 0 ≤ ε)
    (h : WeltTest S u₁ v₁ ε) : WeltPrefix S u₁ v₁ ε := by
  intro A l
  obtain ⟨J,g,w,t⟩ := welt_choose l v₁
  refine ⟨J,g,w,?_⟩
  rcases J.eq_empty_or_nonempty with z|z
  · have a : A=∅ := card_eq_zero.mp (w.symm.trans (by simp [z]))
    simpa only [a,z,sum_empty,zero_add] using e
  obtain ⟨x,b,c⟩ := J.exists_min_image v₁ z
  have q := h _ (v x (g b))
  rw [welt_exact g c (t x b),w] at q
  linarith only [q,welt_partial l u₁ (v₁ x)]

theorem welt_iff (v : ∀ i ∈ S, 0 ≤ v₁ i) (e : 0 ≤ ε) :
    WeltPrefix S u₁ v₁ ε ↔ WeltTest S u₁ v₁ ε :=
  ⟨welt_threshold,welt_prefix v e⟩

end CollatzConjecture.Ceiling.OddRankCriterion

namespace CollatzConjecture.Ceiling.OddRankCriterion
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier OddGenerationRows MedianGenerationBalance OddThresholdGain OddEndpointTest OddBoundaryTransfer OddEndpointLocalization
open FourthLevelFlux (scale scale_pos)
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
variable {J : Finset ℕ} {u₁ v₁ : ℕ → ℝ} {a₃ b₃ : ℝ}

lemma welt_chop (L : Finset ℝ) (F : ℝ → ℝ) (c : ℝ) (v : X ≤ Y)
    (h : ∀ a b, X ≤ a → a ≤ b → b ≤ Y →
      (∀ t ∈ L, t ≤ a ∨ b ≤ t) → F a - F b ≤ c*(b-a)) :
    F X - F Y ≤ c*(Y-X) := by
  induction L using Finset.induction_on generalizing X Y with
  | empty => exact h X Y le_rfl v le_rfl (fun t m => (notMem_empty t m).elim)
  | @insert t L _ ih =>
    have w (x y : ℝ) (l : X ≤ x) (q : x ≤ y) (r : y ≤ Y) (u : t ≤ x ∨ y ≤ t) :
        F x - F y ≤ c*(y-x) := by
      refine ih q (fun a b f g s j => h a b (l.trans f) g (s.trans r) ?_)
      intro z m
      rcases mem_insert.mp m with e|e
      · subst z
        exact u.imp (fun d => d.trans f) (fun d => s.trans d)
      exact j z e
    by_cases b : t ≤ X ∨ Y ≤ t
    · exact w X Y le_rfl v le_rfl b
    push Not at b
    have l := w X t le_rfl b.1.le b.2.le (Or.inr le_rfl)
    have r := w t Y b.1.le b.2.le le_rfl (Or.inl le_rfl)
    linarith only [l,r]

noncomputable def weltSquare (S : Finset ℕ) (u : ℕ → ℝ) (t : ℝ) :=
  ∑ i ∈ S, (warpRise t (u i))^2

lemma welt_trap (l : X ≤ Y) (b : Z ≤ X ∨ Y ≤ Z) :
    (warpRise X Z)^2 - (warpRise Y Z)^2 =
      (Y-X) * (warpRise X Z + warpRise Y Z) := by
  unfold warpRise
  rcases b with b|b
  · rw [min_eq_right b,min_eq_right (b.trans l)]
    ring
  rw [min_eq_left b,min_eq_left (l.trans b)]
  ring

lemma welt_cell (l : X ≤ Y) (b : ∀ i ∈ S, u₁ i ≤ X ∨ Y ≤ u₁ i) :
    weltSquare S u₁ X - weltSquare S u₁ Y =
      (Y-X) * (weltExcess S u₁ X + weltExcess S u₁ Y) := by
  rw [weltSquare,weltSquare,← sum_sub_distrib,weltExcess,weltExcess,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun i m => welt_trap l (b i m)

end CollatzConjecture.Ceiling.OddRankCriterion

namespace CollatzConjecture.Ceiling.OddRankCriterion
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier OddGenerationRows MedianGenerationBalance OddThresholdGain OddEndpointTest OddBoundaryTransfer OddEndpointLocalization
open FourthLevelFlux (scale scale_pos)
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
variable {J : Finset ℕ} {u₁ v₁ : ℕ → ℝ} {a₃ b₃ : ℝ}

lemma welt_integral (l : X ≤ Y)
    (h : ∀ t, X ≤ t → t ≤ Y → weltExcess S u₁ t ≤ weltExcess S v₁ t + ε) :
    (weltSquare S u₁ X - weltSquare S v₁ X) - (weltSquare S u₁ Y - weltSquare S v₁ Y)
      ≤ (2*ε)*(Y-X) := by
  refine welt_chop (S.image u₁ ∪ S.image v₁)
    (fun t => weltSquare S u₁ t - weltSquare S v₁ t) _ l ?_
  intro a b r w j d
  rw [sub_sub_sub_comm,welt_cell w
      (fun i m => d _ (mem_union.mpr (Or.inl (mem_image_of_mem u₁ m)))),
    welt_cell w (fun i m => d _ (mem_union.mpr (Or.inr (mem_image_of_mem v₁ m)))),
    ← mul_sub,mul_comm (2*ε)]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr w)
  linarith only [h a r (w.trans j),h b (r.trans w) j]

lemma welt_value (l : 0 ≤ X) :
    (warpRise 0 X)^2 - (warpRise 1 X)^2 = warpH X + warpRise 1 X := by
  unfold warpH warpRise
  rw [min_eq_left l]
  rcases le_total X 1 with q|q
  · rw [min_eq_right q]
    ring
  rw [min_eq_left q]
  ring

lemma welt_read (h : ∀ i ∈ S, 0 ≤ u₁ i) :
    weltSquare S u₁ 0 - weltSquare S u₁ 1 =
      (∑ i ∈ S, warpH (u₁ i)) + weltExcess S u₁ 1 := by
  rw [weltSquare,weltSquare,← sum_sub_distrib,weltExcess,← sum_add_distrib]
  exact sum_congr rfl fun i m => welt_value (h i m)

theorem welt_scalar (a : ∀ i ∈ S, 0 ≤ u₁ i) (b : ∀ i ∈ S, 0 ≤ v₁ i)
    (h : ∀ t, 0 ≤ t → t ≤ 1 → weltExcess S u₁ t ≤ weltExcess S v₁ t + ε) :
    (∑ i ∈ S, (warpH (u₁ i)-warpH (v₁ i))) +
      (∑ i ∈ S, (warpRise 1 (u₁ i)-warpRise 1 (v₁ i))) ≤ 2*ε := by
  have t := welt_integral zero_le_one h
  rw [sub_sub_sub_comm,welt_read a,welt_read b,sub_zero,mul_one] at t
  rw [sum_sub_distrib,sum_sub_distrib,← add_sub_add_comm]
  exact t

end CollatzConjecture.Ceiling.OddRankCriterion

namespace CollatzConjecture.Ceiling.OddRankCriterion
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier OddGenerationRows MedianGenerationBalance OddThresholdGain OddEndpointTest OddBoundaryTransfer OddEndpointLocalization
open FourthLevelFlux (scale scale_pos)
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
variable {J : Finset ℕ} {u₁ v₁ : ℕ → ℝ} {a₃ b₃ : ℝ}

def WeltRank (n : ℕ) (d : ℝ) :=
  WeltPrefix (reelRows n) (spoolRow (silkSample n) (n+1)) (spoolRow (silkSample n) n) d

def WeltBand (n : ℕ) (d : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → warpGain (warpRise t) (silkSample n) n ≤ d

theorem welt_rank (n : ℕ) (e : 0 ≤ ε) :
    WeltRank n ε ↔ ∀ t : ℝ, 0 ≤ t → warpGain (warpRise t) (silkSample n) n ≤ ε := by
  rw [WeltRank,welt_iff (fun _ _ => spool_row_nn ..) e,WeltTest]
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  rw [warpGain,sum_sub_distrib,sub_le_iff_le_add',weltExcess,weltExcess,reelRows]

theorem welt_band (h : WeltBand n ε) :
    feltScore n + warpGain (warpRise 1) (silkSample n) n ≤ 2*ε := by
  rw [feltScore,warpGain,warpGain]
  refine welt_scalar (fun _ _ => spool_row_nn ..) (fun _ _ => spool_row_nn ..) ?_
  intro t a b
  have g := h t a b
  rwa [warpGain,sum_sub_distrib,sub_le_iff_le_add'] at g

lemma welt_one (e : 0 < ε) : ∀ᶠ n in atTop, -ε < warpGain (warpRise 1) (silkSample n) n := by
  obtain ⟨f,p⟩ := density_list
  have t := warp_plateau p (silk_first p) (half_pos scale_pos) silk_small
  exact t.eventually (lt_mem_nhds ((neg_neg_of_pos e).trans_le
    (mul_nonneg (half_pos scale_pos).le (felt_foreign_nn p))))

theorem welt_labels (n : ℕ) : WeltRank n (reelPositive n) := by
  intro A l
  refine ⟨A,l,rfl,?_⟩
  rw [← sub_le_iff_le_add',← sum_sub_distrib]
  refine le_trans (sum_le_sum (g:=fun z => max 0 (reelDelta n z))
    (fun z _ => le_max_right _ (reelDelta n z))) ?_
  exact sum_le_sum_of_subset_of_nonneg l (fun _ _ _ => le_max_left _ _)

end CollatzConjecture.Ceiling.OddRankCriterion

namespace CollatzConjecture.Ceiling.OddRankCriterion
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier OddGenerationRows MedianGenerationBalance OddThresholdGain OddEndpointTest OddBoundaryTransfer OddEndpointLocalization
open FourthLevelFlux (scale scale_pos)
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
variable {J : Finset ℕ} {u₁ v₁ : ℕ → ℝ} {a₃ b₃ : ℝ}

lemma welt_larger (h : WeltPrefix S u₁ v₁ ε) (l : ε ≤ η) : WeltPrefix S u₁ v₁ η := by
  intro A g
  obtain ⟨J,c,k,b⟩ := h A g
  exact ⟨J,c,k,b.trans (add_le_add_right l _)⟩

theorem welt_full (h : ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1) (e : 0 < ε) :
    ∀ᶠ n in atTop, WeltRank n ε := by
  filter_upwards [reel_total h e] with n b
  exact welt_larger (welt_labels n) b

lemma welt_price {x y t : ℝ} (e : 0 < t) (u : x+y ≤ 2*(t/4)) (g : -(t/4) < y) : x < t := by
  linarith

theorem welt_enough (h : ∀ ε : ℝ, 0 < ε → ∀ N, ∃ n ≥ N, WeltBand n ε) :
    ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  apply felt_upper.mp
  intro ε e N
  have t : 0 < ε/4 := by positivity
  obtain ⟨M,w⟩ := eventually_atTop.1 (welt_one t)
  obtain ⟨n,l,g⟩ := h _ t (max M N)
  exact ⟨n,(le_max_right ..).trans l,welt_price e (welt_band g)
    (w n ((le_max_left ..).trans l))⟩

theorem welt_test :
    (∀ ε : ℝ, 0 < ε → ∀ N, ∃ n ≥ N, WeltRank n ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  constructor
  · intro h
    apply welt_enough
    intro ε e N
    obtain ⟨n,g,w⟩ := h _ e N
    exact ⟨n,g,fun t a _ => (welt_rank n e.le).mp w t a⟩
  intro h ε e N
  exact ((eventually_ge_atTop N).and (welt_full h e)).exists

end CollatzConjecture.Ceiling.OddRankCriterion

namespace CollatzConjecture.Ceiling.OddRankCriterion
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier OddGenerationRows MedianGenerationBalance OddThresholdGain OddEndpointTest OddBoundaryTransfer OddEndpointLocalization
open FourthLevelFlux (scale scale_pos)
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
variable {J : Finset ℕ} {u₁ v₁ : ℕ → ℝ} {a₃ b₃ : ℝ}

lemma welt_dyadic (v : ∀ i, |f i| ≤ 1) (r k : ℕ) : skeinOdd f r (2^k) ≤ (k:ℝ) := by
  induction k with
  | zero => simp [skeinOdd]
  | succ k ih =>
    rw [pow_succ',Nat.cast_succ]
    have a := (abs_le.mp (skein_odd_bound v r (by positivity : 0 < 2^k)
      (by omega : 2^k ≤ 2*2^k))).2
    rw [show 2*2^k-2^k=2^k by omega,div_self (by positivity)] at a
    exact (sub_le_iff_le_add'.mp a).trans (add_le_add_left ih _)

lemma welt_size (v : ∀ i, 0 ≤ f i) (b : ∀ i, f i ≤ 1) (r H : ℕ) :
    skeinOdd f r H ≤ (H:ℝ) := by
  have a : ∀ i, |f i| ≤ 1 := fun i => (abs_of_nonneg (v i)).trans_le (b i)
  exact (skein_odd_mono v r (Nat.lt_two_pow_self (n:=H)).le).trans (welt_dyadic a r H)

theorem welt_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, reelPositive n ≤ C := by
  obtain ⟨H,k,w⟩ := skein_fixed (by norm_num : (0:ℝ)<1)
  refine ⟨H+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop k,reel_late H] with n a z
  apply reel_from
  intro f _ p q
  refine (w (n+1) _ (by omega) z (reel_ceiling n) f p q).trans ?_
  exact add_le_add_left ((sub_le_self _ (reel_nn p _ _)).trans (welt_size p q _ H)) _

end CollatzConjecture.Ceiling.OddRankCriterion

namespace CollatzConjecture.Ceiling.OddRankCriterion
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier OddGenerationRows MedianGenerationBalance OddThresholdGain OddEndpointTest OddBoundaryTransfer OddEndpointLocalization
open FourthLevelFlux (scale scale_pos)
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
variable {J : Finset ℕ} {u₁ v₁ : ℕ → ℝ} {a₃ b₃ : ℝ}

lemma welt_total (n : ℕ) :
    (∑ z ∈ reelRows n, spoolRow (silkSample n) (n+1) z) ≤ 4*((n:ℝ)+1) := by
  let L := spoolEnd (silkSample n) n
  let f : ℕ → ℝ := fun _ => 1
  have a : spoolBound (range (reelCut n)) (n+1) ≤ L := by
    rw [← reel_sample]
    unfold L spoolEnd spoolStop
    omega
  have u := reel_rows f (n+1) L _ a
  simp only [f,one_mul,← reel_sample n] at u
  have b : reelCut n ≤ 2^(4*(n+1)) := by
    rw [pow_mul]
    exact reel_ceiling _
  have g : skeinOdd f (n+2) (reelCut n) ≤ 4*((n:ℝ)+1) := by
    refine (skein_odd_mono (f:=f) (fun _ => zero_le_one) _ b).trans ?_
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_succ] using
      welt_dyadic (f:=f) (by intro i;simp [f]) (n+2) (4*(n+1))
  refine le_trans ?_ (u.trans_le g)
  exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => spool_row_nn ..

lemma welt_count (b : ∀ i ∈ S, 0 ≤ u₁ i) (t : ℝ) :
    (#(S.filter (fun i => t < u₁ i)):ℝ) * t ≤ ∑ i ∈ S, u₁ i := by
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum (g:=u₁) (fun _ m => (mem_filter.mp m).2.le)) ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i m _ => b i m)

def WeltTop (S : Finset ℕ) (u v : ℕ → ℝ) (K : ℕ) (d : ℝ) :=
  ∀ A ⊆ S, #A ≤ K → ∃ J ⊆ S, #J = #A ∧ (∑ i ∈ A, u i) ≤ (∑ i ∈ J, v i) + d

def WeltFirst (n K : ℕ) (d : ℝ) :=
  WeltTop (reelRows n) (spoolRow (silkSample n) (n+1)) (spoolRow (silkSample n) n) K d

lemma welt_partial_test (b : ∀ i ∈ S, 0 ≤ u₁ i) (p : 0 < X)
    (t : (∑ i ∈ S, u₁ i) ≤ K*X) (h : WeltTop S u₁ v₁ K ε) :
    weltExcess S u₁ X ≤ weltExcess S v₁ X + ε := by
  let A := S.filter fun i => X < u₁ i
  have l : A ⊆ S := filter_subset _ _
  have j : #A ≤ K := Nat.cast_le.mp (le_of_mul_le_mul_right ((welt_count b X).trans t) p)
  obtain ⟨J,g,w,e⟩ := h A l j
  have a := welt_exact (u₁:=u₁) (X:=X) l (fun i m => (mem_filter.mp m).2.le)
    (fun i m d => le_of_not_gt fun q => d (mem_filter.mpr ⟨m,q⟩))
  have v := welt_partial g v₁ X
  rw [w] at v
  rw [a]
  linarith only [e,v]

end CollatzConjecture.Ceiling.OddRankCriterion

namespace CollatzConjecture.Ceiling.OddRankCriterion
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier OddGenerationRows MedianGenerationBalance OddThresholdGain OddEndpointTest OddBoundaryTransfer OddEndpointLocalization
open FourthLevelFlux (scale scale_pos)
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
variable {J : Finset ℕ} {u₁ v₁ : ℕ → ℝ} {a₃ b₃ : ℝ}

theorem welt_budget (b : ∀ i ∈ S, 0 ≤ u₁ i) (a : ∀ i ∈ S, 0 ≤ v₁ i)
    (p : 0 < X) (v : X ≤ 1) (t : (∑ i ∈ S, u₁ i) ≤ K*X)
    (h : WeltTop S u₁ v₁ K ε) (l : WeltPrefix S u₁ v₁ C) :
    (∑ i ∈ S, (warpH (u₁ i)-warpH (v₁ i))) +
      (∑ i ∈ S, (warpRise 1 (u₁ i)-warpRise 1 (v₁ i))) ≤ 2*C*X + 2*ε*(1-X) := by
  have g : ∀ y, X ≤ y → y ≤ 1 → weltExcess S u₁ y ≤ weltExcess S v₁ y + ε :=
    fun y x _ => welt_partial_test b (p.trans_le x)
      (t.trans (mul_le_mul_of_nonneg_left x (by positivity))) h
  have d := welt_integral v g
  have z := welt_integral p.le (fun y w _ => welt_threshold l y w)
  rw [sub_zero] at z
  have q := add_le_add z d
  rw [sub_add_sub_cancel,sub_sub_sub_comm,welt_read b,welt_read a] at q
  rw [sum_sub_distrib,sum_sub_distrib,← add_sub_add_comm]
  exact q

theorem welt_head (p : 0 < X) (v : X ≤ 1) (w : 4*((n:ℝ)+1) ≤ K*X)
    (h : WeltFirst n K ε) (l : reelPositive n ≤ C) :
    feltScore n + warpGain (warpRise 1) (silkSample n) n ≤ 2*C*X + 2*ε*(1-X) := by
  rw [feltScore,warpGain,warpGain]
  exact welt_budget (fun _ _ => spool_row_nn ..) (fun _ _ => spool_row_nn ..)
    p v ((welt_total n).trans w) h (welt_larger (welt_labels n) l)

lemma welt_tolerance (c : 0 < C) (p : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ 2*C*x ≤ ε/4 := by
  let x := min 1 (ε/4/(2*C))
  refine ⟨x,by unfold x;positivity,min_le_left _ _,?_⟩
  rw [mul_comm _ x]
  exact (le_div_iff₀ (by positivity)).mp (min_le_right ..)

end CollatzConjecture.Ceiling.OddRankCriterion

namespace CollatzConjecture.Ceiling.OddRankCriterion
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier OddGenerationRows MedianGenerationBalance OddThresholdGain OddEndpointTest OddBoundaryTransfer OddEndpointLocalization
open FourthLevelFlux (scale scale_pos)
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
variable {J : Finset ℕ} {u₁ v₁ : ℕ → ℝ} {a₃ b₃ : ℝ}

lemma welt_choose_size (p : 0 < X) : ∃ q : ℕ, ∀ n : ℕ,
    4*((n:ℝ)+1) ≤ (↑(q*(n+1)):ℝ)*X := by
  obtain ⟨q,b⟩ := exists_nat_gt (4/X)
  refine ⟨q,fun n => ?_⟩
  rw [Nat.cast_mul,Nat.cast_succ,mul_right_comm (q:ℝ)]
  exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ p).mp b).le (by positivity)

lemma welt_left {x y : ℝ} (p : 0 < X) (e : 0 < ε)
    (u : 2*C*X ≤ ε/4) (q : x+y ≤ 2*C*X + 2*(ε/8)*(1-X))
    (l : -(ε/4) < y) : x < ε := by
  nlinarith only [p,e,u,q,l]

def WeltLinear := ∀ q : ℕ, ∀ ε : ℝ, 0 < ε → ∀ N,
  ∃ n ≥ N, WeltFirst n (q*(n+1)) ε

theorem welt_linear : WeltLinear ↔ ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  constructor
  · intro h
    apply felt_upper.mp
    intro ε e N
    obtain ⟨C,c,w⟩ := welt_bound
    obtain ⟨x,p,v,t⟩ := welt_tolerance c e
    obtain ⟨q,l⟩ := welt_choose_size p
    obtain ⟨L,d⟩ := eventually_atTop.1
      (w.and (welt_one (show 0 < ε/4 by positivity)))
    obtain ⟨n,k,r⟩ := h q _ (show 0 < ε/8 by positivity) (max L N)
    obtain ⟨a,b⟩ := d n ((le_max_left ..).trans k)
    exact ⟨n,(le_max_right ..).trans k,welt_left p e t (welt_head p v (l n) r a) b⟩
  intro h q ε e N
  obtain ⟨n,k,r⟩ := ((eventually_ge_atTop N).and (welt_full h e)).exists
  exact ⟨n,k,fun A l _ => r A l⟩

theorem welt_force (h : ¬ ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1) :
    ∃ (q : ℕ) (ε : ℝ), 0 < ε ∧ ∃ N, ∀ n ≥ N, ¬ WeltFirst n (q*(n+1)) ε := by
  have t := mt welt_linear.mp h
  unfold WeltLinear at t
  push Not at t
  exact t

end CollatzConjecture.Ceiling.OddRankCriterion
