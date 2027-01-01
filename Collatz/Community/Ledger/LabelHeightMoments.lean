import Collatz.Community.Ledger.HeightRateEquivalence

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
# Label-size moments and height bounds at the same scale

Extends the peak comparison n-dcd4518e54. Use all payments at
any depth on silesiaSites, either exits only or also entrances
from outside a retained foreign cycle at each entrance site.

For a nonnegative nondecreasing function ψ on nonnegative
reals, suppose ψ(1) <= 1, ψ(t)/t is nonincreasing above 1
and ψ is unbounded. Then the following two conditions agree.

* For some real δ > 0, the sum over labels of L ψ(L)^δ
  is O(N), with L the number of payments to that label.
* On every positive orbit the value of ψ at every ordinary
  iterate is bounded by a fixed polynomial in the start.
  In the full version require also NoNontrivialCycle.

chiffon_heights is the general statement. In particular:

* chiffon_polynomial uses the ordinary p moment for some p > 1.
* chiffon_logarithmic uses a positive power of 1 + log(max 1 L).
  It corresponds to heights bounded by exp(B x^a).
* chiffon_schedule covers any monotone scale T via the infimum
  of the affine functions m + L/(1+T m) for natural indices m.
  The height bound becomes t(1+T t), t = b x^a.
* chiffon_qualitative allows the scale to vary and recovers
  exactly the open steps in Collatz.Reduction.

The upper argument only needs chiffon_sparse, a finite
positive-map estimate on selected rows. It avoids analysis
of the early exit histogram. No bound of the required kind
is assumed to hold for the Collatz graph.
-/

namespace CollatzConjecture.Ceiling.LabelHeightMoments
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak HeightRateEquivalence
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

variable {full : Bool}

lemma chiffon_row (s : S ⊆ silesiaSites full N) (b : x ∈ Icc 1 N) (k : ℕ) :
    (∑ z ∈ S, velvetAt N x z) ≤ mark (taffetaPre S (2*k)) x +
      mark ((crestRows N N k).filter (fun x => ∃ z ∈ S, 0 < velvetAt N x z)) x := by
  have d := taffeta_nn (taffetaPre S (2*k)) x
  have e := taffeta_nn ((crestRows N N k).filter (fun x => ∃ z ∈ S, 0 < velvetAt N x z)) x
  by_cases p : ∃ z ∈ S, 0 < velvetAt N x z
  case neg =>
    exact (sum_nonpos fun z v => le_of_not_gt fun t => p ⟨z,v,t⟩).trans (add_nonneg d e)
  have f := velvet_once (mem_Icc.mp b).2 (s.trans (silesia_sub full N))
  by_cases l : UnderCrest k N x
  · have m : x ∈ (crestRows N N k).filter (fun x => ∃ z ∈ S, 0 < velvetAt N x z) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨b,l⟩,p⟩
    rw [marked m]
    exact f.trans (le_add_of_nonneg_left d)
  obtain ⟨z,m,a⟩ := p
  rw [marked (taffeta_early a m l)]
  exact f.trans (le_add_of_nonneg_right e)

theorem chiffon_test :
    ∃ B : ℝ, 0 < B ∧ ∀ h k N : ℕ, 1 ≤ h → ∀ full : Bool,
      (∀ y, 0 < y → y ≤ 2^h → SilesiaGood full N y) →
        ∀ S ⊆ silesiaSites full N,
          taffetaMass N S ≤ 2^(2*k+1)*S.card + (480*crestRatio^k+B/2^(5*(h/350)))*N := by
  obtain ⟨B,p,b⟩ := fustian_avoid
  refine ⟨B,p,fun h k N u full a S s => ?_⟩
  let A := (crestRows N N k).filter (fun x => ∃ z ∈ S, 0 < velvetAt N x z)
  have t : A ⊆ Icc 1 N := (filter_subset ..).trans (filter_subset ..)
  have l := b h k N N u A t fun x m => by
    obtain ⟨g,z,v,e⟩ := mem_filter.mp m
    exact ⟨(mem_filter.mp g).2,silesia_charge a (t m) (s v) e⟩
  rw [taffeta_swap]
  refine (sum_le_sum fun x m => chiffon_row s m k).trans ?_
  rw [sum_add_distrib,taffeta_marker t]
  refine add_le_add ((taffeta_mark_le ..).trans ?_) l
  exact_mod_cast (Nat.le_add_right _ _).trans (saxony_tree S (2*k))

end CollatzConjecture.Ceiling.LabelHeightMoments

namespace CollatzConjecture.Ceiling.LabelHeightMoments
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak HeightRateEquivalence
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

variable {full : Bool}

lemma chiffon_budget (s : S ⊆ silesiaSites full N) : taffetaMass N S ≤ (N:ℝ) :=
  (sum_le_sum_of_subset_of_nonneg (s.trans (silesia_sub ..))
    (fun _ _ _ => gingham_nonneg ..)).trans (gingham_budget (le_refl N))

lemma chiffon_one (g : z ∈ silesiaSites full N) : ginghamBill N N z ≤ (N:ℝ) := by
  simpa only [taffetaMass,sum_singleton] using chiffon_budget (singleton_subset_iff.mpr g)

/-- A list of normalized size at most 2^(-285 n) can collect only
O(2^(-5 n)) of the starts if the first 2^(350 n) starts are good. -/
theorem chiffon_sparse :
    ∃ B : ℝ, 0 < B ∧ ∀ n N : ℕ, 1 ≤ n → ∀ full : Bool,
      (∀ y, 0 < y → y ≤ 2^(350*n) → SilesiaGood full N y) →
        ∀ S ⊆ silesiaSites full N, 2^(285*n)*(S.card:ℝ) ≤ N →
          taffetaMass N S * 2^(5*n) ≤ B*N := by
  obtain ⟨B,p,b⟩ := chiffon_test
  refine ⟨2+480+B,by positivity,fun n N u full g S s a => ?_⟩
  have v := b (350*n) (28*(5*n)) N (by omega) full g S s
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 350)] at v
  have d : (2:ℝ)^(2*(28*(5*n))+1)*S.card*2^(5*n) ≤ 2*N := by
    rw [mul_right_comm,← pow_add,show 2*(28*(5*n))+1+5*n=285*n+1 by omega,pow_succ]
    linarith only [a]
  have e : (480*crestRatio^(28*(5*n))+B/2^(5*n))*N*2^(5*n) ≤ (480+B)*N := by
    have r := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^(5*n))).mp (saxony_ratio (5*n))
    rw [mul_right_comm,add_mul,mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith only [r]) (by positivity)
  have f := mul_le_mul_of_nonneg_right v (show 0 ≤ (2:ℝ)^(5*n) by positivity)
  linarith only [f,e,d]

noncomputable def chiffonAbove (full : Bool) (N : ℕ) (X : ℝ) :=
  (silesiaSites full N).filter (fun z => X < ginghamBill N N z)

lemma chiffon_size (full : Bool) (N : ℕ) (X : ℝ) :
    X*((chiffonAbove full N X).card:ℝ) ≤ N := by
  refine le_trans ?_ (chiffon_budget (full:=full) (N:=N)
    (S:=chiffonAbove full N X) (filter_subset ..))
  simpa only [sum_const,nsmul_eq_mul,mul_comm,taffetaMass] using
    sum_le_sum (s:=chiffonAbove full N X) (f:=fun _ => X) (g:=ginghamBill N N)
      (fun z v => (mem_filter.mp v).2.le)

end CollatzConjecture.Ceiling.LabelHeightMoments

namespace CollatzConjecture.Ceiling.LabelHeightMoments
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak HeightRateEquivalence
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

variable {full : Bool} {ψ : ℝ → ℝ}

/-- The size scale can grow as slowly as desired.
The growth condition is equivalent to ψ(y)/y nonincreasing above 1. -/
structure ChiffonScale (ψ : ℝ → ℝ) : Prop where
  mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → ψ x ≤ ψ y
  nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ ψ x
  one : ψ 1 ≤ 1
  grow : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → ψ (x*y) ≤ x*ψ y

lemma chiffon_contract (d : ChiffonScale ψ) (a : 1 ≤ X) : ψ X ≤ X := by
  have t := d.grow X 1 a le_rfl
  rw [mul_one] at t
  exact t.trans (mul_le_of_le_one_right (zero_le_one.trans a) d.one)

def ChiffonCost (full : Bool) (ψ : ℝ → ℝ) (a : ℕ) (B : ℝ) :=
  0 < a ∧ 1 ≤ B ∧ ∀ x N : ℕ, 0 < x → 64 ≤ N →
    ¬SilesiaGood full N x → ψ N ≤ B*x^a

noncomputable def chiffonList (full : Bool) (N : ℕ) (ψ : ℝ → ℝ) (X : ℝ) :=
  (silesiaSites full N).filter (fun z => X < ψ (ginghamBill N N z))

lemma chiffon_size_scale (d : ChiffonScale ψ) (b : 1 ≤ X) (full : Bool) (N : ℕ) :
    X*((chiffonList full N ψ X).card:ℝ) ≤ N := by
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_))
    (zero_le_one.trans b)) (chiffon_size full N X)
  intro z m
  obtain ⟨v,h⟩ := mem_filter.mp m
  refine mem_filter.mpr ⟨v,lt_of_not_ge fun f => h.not_ge ?_⟩
  exact (d.mono _ _ (gingham_nonneg ..) f).trans (chiffon_contract d b)

lemma chiffon_profile (d : ChiffonScale ψ) (p : ChiffonCost full ψ a B)
    (u : 64 ≤ N) (v : z ∈ chiffonList full N ψ (B*2^(350*a*n))) :
    ∀ x, 0 < x → x ≤ 2^(350*n) → SilesiaGood full N x := by
  obtain ⟨_,b,f⟩ := p
  obtain ⟨w,h⟩ := mem_filter.mp v
  intro x t q
  by_contra g
  have l := d.mono _ _ (gingham_nonneg ..) (chiffon_one w)
  have r : (x:ℝ)^a ≤ 2^(350*a*n) := by
    rw [show 350*a*n=350*n*a by ring,pow_mul]
    exact_mod_cast Nat.pow_le_pow_left q a
  exact h.not_ge ((l.trans (f x N t u g)).trans
    (mul_le_mul_of_nonneg_left r (zero_le_one.trans b)))

end CollatzConjecture.Ceiling.LabelHeightMoments

namespace CollatzConjecture.Ceiling.LabelHeightMoments
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak HeightRateEquivalence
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

variable {full : Bool} {ψ : ℝ → ℝ}

lemma chiffon_scale (b : 1 ≤ B) (v : 0 < a) (n : ℕ) :
    (2:ℝ)^(285*n) ≤ B*2^(350*a*n) := by
  have t : 285*n ≤ 350*a*n := Nat.mul_le_mul_right _ (by omega)
  exact (pow_le_pow_right₀ (by norm_num) t).trans
    (le_mul_of_one_le_left (by positivity) b)

/-- One common bound for each level, with the size of the ceiling
and the value of the height parameter both unrestricted. -/
theorem chiffon_tails (d : ChiffonScale ψ) (p : ChiffonCost full ψ a B) :
    ∃ C : ℝ, 0 < C ∧ ∀ n N : ℕ, 64 ≤ N →
      taffetaMass N (chiffonList full N ψ (B*2^(350*a*n))) * 2^(5*n) ≤ C*N := by
  obtain ⟨C,c,w⟩ := chiffon_sparse
  refine ⟨C+1,by positivity,fun n N u => ?_⟩
  let A := chiffonList full N ψ (B*2^(350*a*n))
  have s : A ⊆ silesiaSites full N := filter_subset ..
  by_cases q : n = 0
  · rw [show 5*n=0 by omega,pow_zero,mul_one]
    exact (chiffon_budget s).trans
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left c.le))
  by_cases h : A.Nonempty
  case neg =>
    change taffetaMass N A * _ ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,taffetaMass,sum_empty,zero_mul]
    positivity
  obtain ⟨z,f⟩ := h
  have l := chiffon_scale p.2.1 p.1 n
  have g : 1 ≤ B*2^(350*a*n) := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans l
  have r := chiffon_size_scale d g full N
  have j : (2:ℝ)^(285*n)*A.card ≤ N :=
    (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg _)).trans r
  exact (w n N (by omega) full (chiffon_profile d p u f) A s j).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

end CollatzConjecture.Ceiling.LabelHeightMoments

namespace CollatzConjecture.Ceiling.LabelHeightMoments
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak HeightRateEquivalence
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

variable {full : Bool} {ψ : ℝ → ℝ}

noncomputable def chiffonMoment (full : Bool) (N : ℕ) (ψ : ℝ → ℝ) (δ : ℝ) :=
  ∑ z ∈ silesiaSites full N, ginghamBill N N z * ψ (ginghamBill N N z) ^ δ

noncomputable def chiffonCap (full : Bool) (N : ℕ) (ψ : ℝ → ℝ) (δ X : ℝ) :=
  ∑ z ∈ silesiaSites full N, ginghamBill N N z *
    min (ψ (ginghamBill N N z) ^ δ) (X^δ)

lemma chiffon_start (u : 0 ≤ X) (full : Bool) (N : ℕ) (ψ : ℝ → ℝ) (δ : ℝ) :
    chiffonCap full N ψ δ X ≤ N*X^δ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (chiffon_budget (Subset.refl (silesiaSites full N))) (Real.rpow_nonneg u δ))
  rw [taffetaMass,sum_mul]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (min_le_right ..) (gingham_nonneg ..)

lemma chiffon_step (d : ChiffonScale ψ) (x : 0 ≤ X) (v : 0 ≤ δ)
    (full : Bool) (N : ℕ) :
    chiffonCap full N ψ δ Y ≤ chiffonCap full N ψ δ X +
      taffetaMass N (chiffonList full N ψ X)*Y^δ := by
  unfold chiffonCap taffetaMass chiffonList
  rw [sum_mul,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have a := gingham_nonneg N N z
  have b := d.nonneg _ a
  split
  · exact (mul_le_mul_of_nonneg_left (min_le_right ..) a).trans
      (le_add_of_nonneg_left (mul_nonneg a
        (le_min (Real.rpow_nonneg b δ) (Real.rpow_nonneg x δ))))
  rename_i h
  rw [add_zero,min_eq_left (Real.rpow_le_rpow b (le_of_not_gt h) v)]
  exact mul_le_mul_of_nonneg_left (min_le_left ..) a

lemma chiffon_end (d : ChiffonScale ψ) (v : 0 ≤ δ) (g : ψ N ≤ X) (full : Bool) :
    chiffonCap full N ψ δ X = chiffonMoment full N ψ δ := by
  refine sum_congr rfl fun z m => ?_
  have l := d.mono _ _ (gingham_nonneg ..) (chiffon_one m)
  rw [min_eq_left (Real.rpow_le_rpow (d.nonneg _ (gingham_nonneg ..)) (l.trans g) v)]

end CollatzConjecture.Ceiling.LabelHeightMoments

namespace CollatzConjecture.Ceiling.LabelHeightMoments
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak HeightRateEquivalence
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

variable {full : Bool} {ψ : ℝ → ℝ} {M₀ : ℕ → ℝ}

lemma chiffon_series {D : ℝ} (d : 0 ≤ D)
    (r : 0 ≤ X) (p : X < 32) (s : M₀ 0 ≤ B)
    (g : ∀ n : ℕ, M₀ (n+1) ≤ M₀ n + D*(X/32)^n) (n : ℕ) :
    M₀ n ≤ B + D/(1-X/32) := by
  have v : 0 < 1-X/32 := by linarith
  suffices M₀ n ≤ B + D/(1-X/32)*(1-(X/32)^n) by
    exact this.trans (add_le_add_right
      (mul_le_of_le_one_right (div_nonneg d v.le) (sub_le_self _ (by positivity))) _)
  induction n with
  | zero => simpa using s
  | succ n ih =>
    refine (g n).trans ((add_le_add_left ih _).trans_eq ?_)
    rw [pow_succ]
    field_simp
    ring

lemma chiffon_geometric (b : 0 ≤ B) (v : X*2^(5*n) ≤ C*N)
    (a : ℕ) (δ : ℝ) :
    X*(B*2^(350*a*(n+1)))^δ ≤
      C*N*B^δ*((2:ℝ)^(350*a))^δ*(((2:ℝ)^(350*a))^δ/32)^n := by
  let T := ((2:ℝ)^(350*a))^δ
  have r : 0 ≤ T := Real.rpow_nonneg (by positivity) _
  have f : (B*2^(350*a*(n+1)))^δ = B^δ*T^(n+1) := by
    rw [Real.mul_rpow b (by positivity),pow_mul,← Real.rpow_natCast_mul (by positivity),
      mul_comm ((n+1:ℕ):ℝ),Real.rpow_mul_natCast (by positivity)]
  have l := mul_le_mul_of_nonneg_right v
    (by positivity : 0 ≤ B^δ*T*(T/32)^n)
  refine le_trans (le_of_eq ?_) (l.trans_eq (by unfold T;ring))
  rw [f,pow_succ,pow_mul,div_pow,show (2:ℝ)^5=32 by norm_num]
  field_simp

end CollatzConjecture.Ceiling.LabelHeightMoments

namespace CollatzConjecture.Ceiling.LabelHeightMoments
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak HeightRateEquivalence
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

variable {full : Bool} {ψ : ℝ → ℝ}

def ChiffonBound (full : Bool) (ψ : ℝ → ℝ) (δ : ℝ) :=
  ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 64 ≤ N → chiffonMoment full N ψ δ ≤ D*N

theorem chiffon_bound (d : ChiffonScale ψ) (p : ChiffonCost full ψ a B)
    (v : 0 ≤ δ) (w : 350*a*δ < 5) : ChiffonBound full ψ δ := by
  obtain ⟨C,c,g⟩ := chiffon_tails d p
  let T := ((2:ℝ)^(350*a))^δ
  have t : 0 < T := by unfold T;positivity
  have b : 0 < B := zero_lt_one.trans_le p.2.1
  have l : T < 32 := by
    have r := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) w
    rw [show (350:ℝ)*a=↑(350*a:ℕ) by push_cast;rfl,
      Real.rpow_natCast_mul (by norm_num)] at r
    norm_num at r
    exact r
  have q : 0 < 1-T/32 := by linarith
  refine ⟨B^δ+C*B^δ*T/(1-T/32),by positivity,fun N u => ?_⟩
  let P := fun n : ℕ => B*2^(350*a*n)
  let M := fun n : ℕ => chiffonCap full N ψ δ (P n)
  have f : M 0 ≤ N*B^δ := by
    simpa [M,P] using chiffon_start b.le full N ψ δ
  have h : ∀ n : ℕ, M (n+1) ≤ M n + C*N*B^δ*T*(T/32)^n := by
    intro n
    exact (chiffon_step d (X:=P n) (Y:=P (n+1)) (by unfold P;positivity)
      v full N).trans (add_le_add_right (chiffon_geometric b.le (g n N u) a δ) _)
  have m : ψ N ≤ P N := by
    have j : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have i : (N:ℝ) ≤ 2^(285*N) := by
      exact_mod_cast (Nat.lt_two_pow_self (n:=N)).le.trans
        (Nat.pow_le_pow_right (by decide : 0<2) (by omega : N ≤ 285*N))
    exact (chiffon_contract d j).trans (i.trans (chiffon_scale p.2.1 p.1 N))
  rw [← chiffon_end d v m]
  exact (chiffon_series (by positivity) t.le l f h N).trans_eq (by ring)

end CollatzConjecture.Ceiling.LabelHeightMoments

namespace CollatzConjecture.Ceiling.LabelHeightMoments
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak HeightRateEquivalence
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

variable {full : Bool} {ψ : ℝ → ℝ}

lemma chiffon_peak (d : ChiffonScale ψ) (u : 4 ≤ N) (full : Bool) (δ : ℝ) :
    silesiaPeak full N * ψ (silesiaPeak full N)^δ ≤ chiffonMoment full N ψ δ := by
  have t : silesiaPeak full N ∈ silesiaValues full N := max'_mem _ _
  rcases mem_insert.mp t with p|p
  · have l := silesia_one u full
    rw [p] at l
    norm_num at l
  obtain ⟨z,m,g⟩ := mem_image.mp p
  rw [← g]
  exact single_le_sum (f:=fun i => ginghamBill N N i * ψ (ginghamBill N N i)^δ)
    (fun _ _ => mul_nonneg (gingham_nonneg ..)
      (Real.rpow_nonneg (d.nonneg _ (gingham_nonneg ..)) δ)) m

lemma chiffon_seed (d : ChiffonScale ψ) (p : ChiffonBound full ψ δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x N : ℕ, 0 < x → 64 ≤ N → ¬SilesiaGood full N x →
      ψ N ≤ B*x^101*ψ (silesiaPeak full N) ∧ ψ (silesiaPeak full N)^δ ≤ B*x^101 := by
  obtain ⟨D,t,u⟩ := p
  obtain ⟨A,b,g⟩ := jersey_lower
  let B := 1+A+D*A
  have b₀ : 1 ≤ B := by unfold B;linarith [mul_pos t b]
  refine ⟨B,b₀,fun x N i a h => ?_⟩
  have q := silesia_one (by omega : 4 ≤ N) full
  have m : 0 < silesiaPeak full N := zero_lt_one.trans_le q
  have v := g x N i a full h
  have f : 1 ≤ B*x^101 :=
    one_le_mul_of_one_le_of_one_le b₀ (one_le_pow₀ (by exact_mod_cast i : (1:ℝ) ≤ x))
  constructor
  · have e : (N:ℝ) ≤ B*x^101*silesiaPeak full N := v.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by unfold B;linarith [mul_pos t b]) (by positivity)) m.le)
    exact (d.mono _ _ (by positivity) e).trans (d.grow _ _ f q)
  apply le_of_mul_le_mul_left _ m
  calc
    _ ≤ D*N := (chiffon_peak d (by omega) full δ).trans (u N a)
    _ ≤ D*(A*x^101*silesiaPeak full N) := mul_le_mul_of_nonneg_left v t.le
    _ = silesiaPeak full N*(D*A*x^101) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by unfold B;linarith only [b]) (by positivity)) m.le

end CollatzConjecture.Ceiling.LabelHeightMoments

namespace CollatzConjecture.Ceiling.LabelHeightMoments
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak HeightRateEquivalence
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

variable {full : Bool} {ψ : ℝ → ℝ}

lemma chiffon_restore (v : 1 ≤ X) (p : Y^δ ≤ X) (q : 1 ≤ δ*k) :
    Y ≤ X^k := by
  rcases le_total Y 1 with h|h
  · exact h.trans (one_le_pow₀ v)
  have f := Real.rpow_le_rpow_of_exponent_le h q
  rw [Real.rpow_one,Real.rpow_mul_natCast (zero_le_one.trans h)] at f
  exact f.trans (pow_le_pow_left₀ (Real.rpow_nonneg (zero_le_one.trans h) _) p k)

theorem chiffon_cost (d : ChiffonScale ψ) (p : ChiffonBound full ψ δ)
    (q : 1 ≤ δ*k) : ∃ B, ChiffonCost full ψ (101*(k+1)) B := by
  obtain ⟨B,h,b⟩ := chiffon_seed d p
  refine ⟨B^(k+1),by omega,one_le_pow₀ h,fun x N i a g => ?_⟩
  obtain ⟨t,v⟩ := b x N i a g
  have f : 1 ≤ B*x^101 :=
    one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by exact_mod_cast i : (1:ℝ) ≤ x))
  refine t.trans ((mul_le_mul_of_nonneg_left (chiffon_restore f v q)
    (zero_le_one.trans f)).trans_eq ?_)
  rw [← pow_succ',mul_pow,← pow_mul]

/-- Comparison with an arbitrary size scale. An existential
moment of the label size corresponds exactly to a polynomial
cost in the starting point for the same scale of a failed ceiling. -/
theorem chiffon_duality (d : ChiffonScale ψ) (full : Bool) :
    (∃ δ : ℝ, 0 < δ ∧ ChiffonBound full ψ δ) ↔
    (∃ a B, ChiffonCost full ψ a B) := by
  constructor
  · rintro ⟨δ,v,p⟩
    obtain ⟨k,t⟩ := exists_nat_gt (1/δ)
    refine ⟨_,chiffon_cost d p (k:=k) ?_⟩
    rw [mul_comm]
    exact ((div_lt_iff₀ v).mp t).le
  rintro ⟨a,B,p⟩
  have r : 0 < a := p.1
  refine ⟨1/(350*a),by positivity,chiffon_bound d p (by positivity) ?_⟩
  rw [mul_one_div,div_self (by positivity)]
  norm_num

end CollatzConjecture.Ceiling.LabelHeightMoments

namespace CollatzConjecture.Ceiling.LabelHeightMoments
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak HeightRateEquivalence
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

variable {full : Bool} {ψ : ℝ → ℝ}

def ChiffonHeights (ψ : ℝ → ℝ) :=
  ∃ (a : ℕ) (B : ℝ), 0 < a ∧ 1 ≤ B ∧ ∀ x : ℕ, 0 < x → ∀ i : ℕ,
    ψ (collatzStep^[i] x) ≤ B*x^a

def ChiffonUnbounded (ψ : ℝ → ℝ) :=
  ∀ C : ℝ, ∃ N : ℕ, 64 ≤ N ∧ C < ψ N

lemma chiffon_dates (d : ChiffonScale ψ) (p : ChiffonCost full ψ a B) :
    ChiffonHeights ψ := by
  obtain ⟨r,b,f⟩ := p
  refine ⟨a,64+2*B,r,by linarith,fun x u i => ?_⟩
  let y := collatzStep^[i] x
  have t : 1 ≤ (x:ℝ)^a := one_le_pow₀ (by exact_mod_cast u : (1:ℝ) ≤ x)
  by_cases h : y ≤ 64
  · have l := d.mono y 64 (Nat.cast_nonneg _) (by exact_mod_cast h)
    exact (l.trans (chiffon_contract d (by norm_num))).trans
      ((show (64:ℝ) ≤ 64+2*B by linarith).trans (le_mul_of_one_le_right (by linarith) t))
  let N := y-1
  have k : 64 ≤ N := by unfold N;omega
  have g : ¬SilesiaGood full N x := fun v =>
    (show N < y by unfold N;omega).not_ge (v.1 i)
  have l := d.mono y (2*N) (Nat.cast_nonneg _) (by exact_mod_cast (show y ≤ 2*N by omega))
  have j : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  exact ((l.trans (d.grow 2 N (by norm_num) j)).trans
    (mul_le_mul_of_nonneg_left (f x N u k g) (by norm_num))).trans
      (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity))

lemma chiffon_cycle (v : ChiffonUnbounded ψ) (p : ChiffonCost full ψ a B)
    (q : full = true) : NoNontrivialCycle := by
  refine (open_steps_of_collatz ?_).1
  intro x t
  obtain ⟨N,u,r⟩ := v (B*x^a)
  exact (Classical.byContradiction (fun g => r.not_ge (p.2.2 x N t u g)) :
    SilesiaGood full N x).2 q

theorem chiffon_heights (d : ChiffonScale ψ) (v : ChiffonUnbounded ψ) (full : Bool) :
    (∃ δ : ℝ, 0 < δ ∧ ChiffonBound full ψ δ) ↔
      ChiffonHeights ψ ∧ (full = true → NoNontrivialCycle) := by
  rw [chiffon_duality d]
  constructor
  · rintro ⟨a,B,p⟩
    exact ⟨chiffon_dates d p,chiffon_cycle v p⟩
  rintro ⟨⟨a,B,s,b,p⟩,q⟩
  refine ⟨a,B,s,b,fun x N i _ g => ?_⟩
  have t : ¬Stays N x := fun h => g (gauze_good_height i h le_rfl q)
  unfold Stays at t
  obtain ⟨j,l⟩ := not_forall.mp t
  exact (d.mono N _ (Nat.cast_nonneg _) (Nat.cast_le.mpr (le_of_not_ge l))).trans (p x i j)

end CollatzConjecture.Ceiling.LabelHeightMoments

namespace CollatzConjecture.Ceiling.LabelHeightMoments
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak HeightRateEquivalence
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

noncomputable def chiffonLog (x : ℝ) := 1 + Real.log (max 1 x)

theorem chiffon_log_scale : ChiffonScale chiffonLog := by
  constructor
  · intro x y _ b
    exact add_le_add_right
      (Real.log_le_log (zero_lt_one.trans_le (le_max_left ..)) (max_le_max le_rfl b)) _
  · intro x _
    exact add_nonneg zero_le_one (Real.log_nonneg (le_max_left ..))
  · simp [chiffonLog]
  intro x y a b
  rw [chiffonLog,chiffonLog,max_eq_right (one_le_mul_of_one_le_of_one_le a b),
    max_eq_right b,Real.log_mul (zero_lt_one.trans_le a).ne' (zero_lt_one.trans_le b).ne']
  have d := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le a)
  have f := le_mul_of_one_le_left (Real.log_nonneg b) a
  linarith only [f,d]

theorem chiffon_log_unbounded : ChiffonUnbounded chiffonLog := by
  intro C
  obtain ⟨N,h⟩ := exists_nat_gt (Real.exp C)
  refine ⟨64+N,by omega,?_⟩
  have t : Real.exp C < max 1 (((64+N:ℕ):ℝ)) :=
    h.trans_le ((Nat.cast_le.mpr (Nat.le_add_left N 64)).trans (le_max_right ..))
  have b := Real.log_lt_log (Real.exp_pos C) t
  rw [Real.log_exp] at b
  exact b.trans_le (le_add_of_nonneg_left zero_le_one)

def ChiffonExponential :=
  ∃ (a : ℕ) (B : ℝ), 0 < a ∧ 1 ≤ B ∧ ∀ x : ℕ, 0 < x → ∀ i : ℕ,
    (collatzStep^[i] x:ℝ) ≤ Real.exp (B*x^a)

lemma chiffon_log_height : ChiffonHeights chiffonLog ↔ ChiffonExponential := by
  constructor
  · rintro ⟨a,B,p,b,g⟩
    refine ⟨a,B,p,b,fun x u i => ?_⟩
    have q : 1 ≤ (collatzStep^[i] x:ℝ) := by exact_mod_cast iterate_collatzStep_pos u i
    have t := g x u i
    rw [chiffonLog,max_eq_right q] at t
    exact (Real.log_le_iff_le_exp (zero_lt_one.trans_le q)).mp (by linarith only [t])
  rintro ⟨a,B,p,b,g⟩
  refine ⟨a,B+1,p,by linarith,fun x u i => ?_⟩
  have q : 1 ≤ (collatzStep^[i] x:ℝ) := by exact_mod_cast iterate_collatzStep_pos u i
  have t := (Real.log_le_iff_le_exp (zero_lt_one.trans_le q)).mpr (g x u i)
  have v := one_le_pow₀ (n:=a) (by exact_mod_cast u : (1:ℝ) ≤ x)
  rw [chiffonLog,max_eq_right q]
  linarith only [t,v]

theorem chiffon_logarithmic (full : Bool) :
    (∃ δ : ℝ, 0 < δ ∧ ChiffonBound full chiffonLog δ) ↔
      ChiffonExponential ∧ (full = true → NoNontrivialCycle) := by
  rw [chiffon_heights chiffon_log_scale chiffon_log_unbounded,chiffon_log_height]

end CollatzConjecture.Ceiling.LabelHeightMoments

namespace CollatzConjecture.Ceiling.LabelHeightMoments
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak HeightRateEquivalence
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

lemma chiffon_identity : ChiffonScale id :=
  ⟨fun _ _ _ a => a,fun _ a => a,le_rfl,fun _ _ _ _ => le_rfl⟩

lemma chiffon_id_range : ChiffonUnbounded id := by
  intro C
  obtain ⟨n,h⟩ := exists_nat_gt C
  exact ⟨64+n,by omega,h.trans_le (Nat.cast_le.mpr (Nat.le_add_left n 64))⟩

lemma chiffon_id_height : ChiffonHeights id ↔ GauzeHeight := by
  constructor
  · rintro ⟨a,B,p,t,g⟩
    obtain ⟨n,h⟩ := exists_nat_gt B
    have u : 0 < (n:ℝ) := lt_of_le_of_lt (by linarith) h
    refine ⟨a,n,p,by exact_mod_cast u,fun x l i => ?_⟩
    have f : (collatzStep^[i] x:ℝ) ≤ n*x^a := (g x l i).trans
      (mul_le_mul_of_nonneg_right h.le (by positivity))
    exact_mod_cast f
  rintro ⟨a,b,t,u,g⟩
  refine ⟨a,b,t,by exact_mod_cast u,fun x l i => ?_⟩
  change (collatzStep^[i] x:ℝ) ≤ (b:ℝ)*x^a
  exact_mod_cast g x l i

lemma chiffon_id_sum (full : Bool) (N : ℕ) (u : 0 ≤ δ) :
    chiffonMoment full N id δ =
      ∑ z ∈ silesiaSites full N, ginghamBill N N z^((1:ℝ)+δ) := by
  refine sum_congr rfl fun z _ => ?_
  rw [Real.rpow_add_of_nonneg (gingham_nonneg ..) zero_le_one u,Real.rpow_one]
  rfl

theorem chiffon_polynomial (full : Bool) :
    (∃ p : ℝ, 1 < p ∧ ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 64 ≤ N →
      (∑ z ∈ silesiaSites full N, (ginghamBill N N z)^p) ≤ B*N) ↔
      GauzeHeight ∧ (full = true → NoNontrivialCycle) := by
  rw [← chiffon_id_height,← chiffon_heights chiffon_identity chiffon_id_range]
  constructor
  · rintro ⟨p,h,B,b,g⟩
    refine ⟨p-1,by linarith,B,b,fun N u => ?_⟩
    rw [chiffon_id_sum full N (by linarith : 0 ≤ p-1),show 1+(p-1)=p by ring]
    exact g N u
  rintro ⟨δ,p,B,b,g⟩
  refine ⟨1+δ,by linarith,B,b,fun N u => ?_⟩
  rw [← chiffon_id_sum full N p.le]
  exact g N u

end CollatzConjecture.Ceiling.LabelHeightMoments

namespace CollatzConjecture.Ceiling.LabelHeightMoments
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak HeightRateEquivalence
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

/-- Given any proposed height function, this lower envelope grows
at most linearly and is universally unbounded. It need not be fast. -/
noncomputable def chiffonEnvelope (T : ℕ → ℕ) (X : ℝ) :=
  ⨅ m : ℕ, (m:ℝ) + X/(1+T m)

lemma chiffon_line (T : ℕ → ℕ) (u : 0 ≤ X) (m : ℕ) :
    chiffonEnvelope T X ≤ (m:ℝ) + X/(1+T m) := by
  apply ciInf_le
  refine ⟨0,fun _ e => ?_⟩
  obtain ⟨n,rfl⟩ := e
  positivity

lemma chiffon_envelope (T : ℕ → ℕ) : ChiffonScale (chiffonEnvelope T) := by
  constructor
  · intro x y u p
    refine le_ciInf fun m => (chiffon_line T u m).trans ?_
    exact add_le_add_right (div_le_div_of_nonneg_right p (by positivity)) _
  · intro x p
    exact Real.iInf_nonneg fun _ => by positivity
  · refine (chiffon_line T zero_le_one 0).trans ?_
    rw [Nat.cast_zero,zero_add]
    exact div_le_self zero_le_one (le_add_of_nonneg_right (by positivity))
  intro x y u v
  have t := zero_lt_one.trans_le u
  have q := zero_lt_one.trans_le v
  rw [← div_le_iff₀' t]
  refine le_ciInf fun m => ?_
  rw [div_le_iff₀' t,mul_add,← mul_div_assoc]
  exact (chiffon_line T (by positivity) m).trans
    (add_le_add_left (le_mul_of_one_le_left (Nat.cast_nonneg _) u) _)

lemma chiffon_envelope_unbounded (T : ℕ → ℕ) : ChiffonUnbounded (chiffonEnvelope T) := by
  intro C
  obtain ⟨k,p⟩ := exists_nat_gt C
  let V := ∑ m ∈ range k, (1+T m)
  let N := 64+k*V
  refine ⟨N,by unfold N;omega,lt_of_lt_of_le p (le_ciInf fun m => ?_)⟩
  rcases le_or_gt k m with b|b
  · exact (Nat.cast_le.mpr b).trans (le_add_of_nonneg_right (by positivity))
  have g : 1+T m ≤ V := single_le_sum (f:=fun i => 1+T i)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr b)
  have f : k*(1+T m) ≤ N := (Nat.mul_le_mul_left k g).trans (Nat.le_add_left ..)
  exact ((le_div_iff₀ (by positivity)).mpr (by exact_mod_cast f :
    (k:ℝ)*(1+T m) ≤ N)).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

end CollatzConjecture.Ceiling.LabelHeightMoments

namespace CollatzConjecture.Ceiling.LabelHeightMoments
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak HeightRateEquivalence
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

variable {T : ℕ → ℕ}

lemma chiffon_inverse (p : Monotone T) (v : chiffonEnvelope T N < (m:ℝ)) :
    N < m*(1+T m) := by
  by_contra! h
  refine v.not_ge (le_ciInf fun j => ?_)
  rcases le_or_gt m j with l|l
  · exact (Nat.cast_le.mpr l).trans (le_add_of_nonneg_right (by positivity))
  have g : m*(1+T j) ≤ N :=
    (Nat.mul_le_mul_left m (Nat.add_le_add_left (p l.le) 1)).trans h
  exact ((le_div_iff₀ (by positivity)).mpr (by exact_mod_cast g :
    (m:ℝ)*(1+T j) ≤ N)).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

/-- The ceiling schedule may be any nondecreasing function. The
argument is allowed to be a fixed polynomial in the starting point. -/
def ChiffonSchedule (T : ℕ → ℕ) :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∀ x : ℕ, 0 < x →
    Stays (b*x^a*(1+T (b*x^a))) x

lemma chiffon_scheduled (p : Monotone T) :
    ChiffonHeights (chiffonEnvelope T) ↔ ChiffonSchedule T := by
  constructor
  · rintro ⟨a,B,q,t,g⟩
    obtain ⟨b,h⟩ := exists_nat_gt B
    have u : 0 < (b:ℝ) := lt_of_le_of_lt (by linarith) h
    refine ⟨a,b,q,by exact_mod_cast u,fun x l i => ?_⟩
    apply le_of_lt
    apply chiffon_inverse p
    push_cast
    exact (g x l i).trans_lt (mul_lt_mul_of_pos_right h (by positivity))
  rintro ⟨a,b,q,t,g⟩
  have v : (1:ℝ) ≤ b := by exact_mod_cast t
  refine ⟨a,2*b,q,by linarith,fun x u i => ?_⟩
  let m := b*x^a
  let y := collatzStep^[i] x
  have l : (y:ℝ) / (1+T m) ≤ m := (div_le_iff₀ (by positivity)).mpr
    (by exact_mod_cast (show y ≤ m*(1+T m) from g x u i))
  refine (chiffon_line T (Nat.cast_nonneg y) m).trans ?_
  refine (add_le_add_right l _).trans_eq ?_
  unfold m
  push_cast
  ring

theorem chiffon_schedule (p : Monotone T) (full : Bool) :
    (∃ δ : ℝ, 0 < δ ∧ ChiffonBound full (chiffonEnvelope T) δ) ↔
      ChiffonSchedule T ∧ (full = true → NoNontrivialCycle) := by
  rw [chiffon_heights (chiffon_envelope T) (chiffon_envelope_unbounded T),chiffon_scheduled p]

end CollatzConjecture.Ceiling.LabelHeightMoments

namespace CollatzConjecture.Ceiling.LabelHeightMoments
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak HeightRateEquivalence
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

variable {ψ : ℝ → ℝ}

lemma chiffon_bounded (d : ChiffonScale ψ) (v : ChiffonUnbounded ψ) (g : ChiffonHeights ψ) :
    NoDivergentOrbit := by
  obtain ⟨a,B,_,_,f⟩ := g
  intro x u
  obtain ⟨N,_,h⟩ := v (B*x^a)
  exact ⟨N,fun i => le_of_not_gt fun t =>
    h.not_ge ((d.mono _ _ (Nat.cast_nonneg _) (Nat.cast_le.mpr t.le)).trans (f x u i))⟩

lemma chiffon_witness (p : NoDivergentOrbit) :
    ∃ T : ℕ → ℕ, ChiffonHeights (chiffonEnvelope T) := by
  have v : ∀ x : ℕ, ∃ h, 0 < x → Stays h x := by
    intro x
    by_cases q : 0 < x
    · obtain ⟨H,t⟩ := p x q
      exact ⟨H,fun _ => t⟩
    exact ⟨0,fun r => False.elim (q r)⟩
  choose T h using v
  refine ⟨T,1,2,by decide,by norm_num,fun x u i => ?_⟩
  have b : 1 ≤ (x:ℝ) := by exact_mod_cast u
  have f : (collatzStep^[i] x:ℝ)/(1+T x) ≤ 1 := (div_le_one (by positivity)).mpr
    ((Nat.cast_le.mpr (h x u i)).trans (le_add_of_nonneg_left zero_le_one))
  exact (chiffon_line T (Nat.cast_nonneg _) x).trans (by rw [pow_one];linarith only [b,f])

/-- With the scale allowed to be arbitrarily slow the cost of the
test reduces to the two qualitative targets of Collatz.Reduction. -/
theorem chiffon_qualitative (full : Bool) :
    (∃ ψ : ℝ → ℝ, ChiffonScale ψ ∧ ChiffonUnbounded ψ ∧
      ∃ δ : ℝ, 0 < δ ∧ ChiffonBound full ψ δ) ↔
      NoDivergentOrbit ∧ (full = true → NoNontrivialCycle) := by
  constructor
  · rintro ⟨ψ,d,v,p⟩
    obtain ⟨g,b⟩ := (chiffon_heights d v full).mp p
    exact ⟨chiffon_bounded d v g,b⟩
  rintro ⟨g,b⟩
  obtain ⟨T,t⟩ := chiffon_witness g
  have d := chiffon_envelope T
  have v := chiffon_envelope_unbounded T
  exact ⟨_,d,v,(chiffon_heights d v full).mpr ⟨t,b⟩⟩

end CollatzConjecture.Ceiling.LabelHeightMoments
