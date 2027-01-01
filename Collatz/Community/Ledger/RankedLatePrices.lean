import Collatz.Community.Ledger.SignedLaunchCutoff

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
# Ranking and clipping the actual late prices in the signed test

Keep the odd-count cutoff of SignedLaunchCutoff and group the late
fees by any natural labels. One label can include several launches.
The label can depend on the entire finite calculation.

* crepon_sandwich discards light rows with a relative power saving.
* crepon_ranked permits the price of the best list of a given size.
* crepon_soft subtracts a common amount per row and keeps positive
  remainders. crepon_exact is the exact duality with the best list.
* crepon_collatz and crepon_escape give the two cofinal implications.

This is the deterministic part of the list comparison for the late
price. The independent fair-reference calculation is a paper result.
No bound on the actual retained price with the required sign is
claimed.
-/

namespace CollatzConjecture.Ceiling.RankedLatePrices
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices LateLaunchCutoff SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance EntrancePeakBounds ClassTwoSignCriterion SignedLaunchCutoff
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

variable {full : Bool} {label : ℕ → ℕ} {u₀ : ℝ}

/-- Late price selected by any finite list of labels. Labels may
depend on the graph. Every contributing launch keeps its own fee. -/
noncomputable def creponPrice (full : Bool) (H : ℕ) (label : ℕ → ℕ) (S : Finset ℕ) :=
  locknitPrice H ((locknitLate full H).filter (fun x => label x ∈ S))

noncomputable def creponCell (full : Bool) (H : ℕ) (label : ℕ → ℕ) (z : ℕ) :=
  locknitPrice H ((locknitLate full H).filter (fun x => label x = z))

noncomputable def creponAll (full : Bool) (H : ℕ) :=
  locknitPrice H (locknitLate full H)

lemma crepon_fee (h : 9232 ≤ H) (a : x ∈ locknitLate full H) :
    0 ≤ locknitGap x :=
  (show 0 ≤ 2/9*(1/(x:ℝ)^2) by positivity).trans
    (locknit_size h (show x ∈ locknitOdd full H from (mem_filter.mp a).1)).1

lemma crepon_mono (h : 9232 ≤ H) (e : S ⊆ A) (a : A ⊆ locknitLate full H) :
    locknitPrice H S ≤ locknitPrice H A :=
  mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg e
    (fun _ z _ => crepon_fee h (a z))) (by positivity)

lemma crepon_atom (h : 9232 ≤ H) (a : x ∈ locknitLate full H) (b : x<N) :
    2*(H:ℝ)/(9*N^2) ≤ H*locknitGap x := by
  have t : x ∈ locknitOdd full H := (mem_filter.mp a).1
  have l : 0 < (x:ℝ) := by exact_mod_cast (show 0<x from (mem_filter.mp t).2.1)
  have f : (x:ℝ) < N := by exact_mod_cast b
  have p := one_div_le_one_div_of_le (by positivity : 0 < (x:ℝ)^2)
    (pow_le_pow_left₀ l.le f.le 2)
  calc
    _ = H*(2/9*(1/(N:ℝ)^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left p
        (by norm_num : (0:ℝ) ≤ 2/9)).trans (locknit_size h t).1) (by positivity)

theorem crepon_sum (full : Bool) (H : ℕ) (label : ℕ → ℕ) (S : Finset ℕ) :
    ∑ z ∈ S, creponCell full H label z = creponPrice full H label S := by
  unfold creponCell creponPrice locknitPrice
  rw [← mul_sum]
  congr 1
  let A := (locknitLate full H).filter (fun x => label x ∈ S)
  have d : ∀ x ∈ A, label x ∈ S := fun _ q => (mem_filter.mp q).2
  rw [← sum_fiberwise_of_maps_to d locknitGap]
  refine sum_congr rfl fun z hz => ?_
  have e : (locknitLate full H).filter (fun x => label x = z) =
      A.filter (fun x => label x = z) := by
    ext x
    simp only [A,mem_filter]
    constructor
    · rintro ⟨l,rfl⟩
      exact ⟨⟨l,hz⟩,rfl⟩
    · exact fun a => ⟨a.1.1,a.2⟩
  rw [e]

end CollatzConjecture.Ceiling.RankedLatePrices

namespace CollatzConjecture.Ceiling.RankedLatePrices
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices LateLaunchCutoff SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance EntrancePeakBounds ClassTwoSignCriterion SignedLaunchCutoff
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

variable {full : Bool} {label : ℕ → ℕ} {u₀ : ℝ}

/-- All occupied labels paying at least the price floor. -/
noncomputable def creponHeavy (full : Bool) (H : ℕ) (label : ℕ → ℕ) (q : ℝ) :=
  ((locknitLate full H).image label).filter (fun z => q ≤ creponCell full H label z)

noncomputable def creponRetain (full : Bool) (H : ℕ) (label : ℕ → ℕ) (q : ℝ) :=
  creponPrice full H label (creponHeavy full H label q)

lemma crepon_upper (h : 9232 ≤ H) (full : Bool) (label : ℕ → ℕ) (S : Finset ℕ) :
    creponPrice full H label S ≤ creponAll full H :=
  crepon_mono h (filter_subset _ _) (Subset.refl _)

/-- The floor test is on the total at a label. -/
lemma crepon_cover (h : 9232 ≤ H) (q : u₀ ≤ 2*(H:ℝ)/(9*N^2)) (label : ℕ → ℕ)
    (full : Bool) :
    locknitLow full H N ≤ creponRetain full H label u₀ := by
  refine crepon_mono (full:=full) h ?_ (filter_subset _ _)
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨a,mem_filter.mpr ⟨mem_image_of_mem label a,?_⟩⟩
  apply (q.trans (crepon_atom h a b)).trans
  unfold creponCell locknitPrice
  exact mul_le_mul_of_nonneg_left (single_le_sum (f:=locknitGap)
    (fun z l => crepon_fee (full:=full) h (mem_filter.mp l).1)
    (mem_filter.mpr ⟨a,rfl⟩)) (by positivity)

lemma crepon_card (full : Bool) (H : ℕ) (label : ℕ → ℕ) (u₀ : ℝ)
    (e : S ⊆ creponHeavy full H label u₀) :
    S.card*u₀ ≤ creponPrice full H label S := by
  rw [← crepon_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun z hz => (mem_filter.mp (e hz)).2)

/-- An upper bound for every list of M labels, including arbitrary
choices made after observing the payments. -/
def CreponBound (full : Bool) (H M : ℕ) (label : ℕ → ℕ) (Y : ℝ) :=
  ∀ S : Finset ℕ, S.card ≤ M → creponPrice full H label S ≤ Y

theorem crepon_top (e : CreponBound full H M label Y)
    (p : Y < M*u₀) :
    (creponHeavy full H label u₀).card < M ∧ creponRetain full H label u₀ ≤ Y := by
  have v : (creponHeavy full H label u₀).card < M := by
    by_contra! a
    obtain ⟨s,b,t⟩ := exists_subset_card_eq a
    have r := (crepon_card full H label u₀ b).trans (e s t.le)
    rw [t] at r
    exact (not_lt_of_ge r) p
  exact ⟨v,e _ v.le⟩

end CollatzConjecture.Ceiling.RankedLatePrices

namespace CollatzConjecture.Ceiling.RankedLatePrices
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices LateLaunchCutoff SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance EntrancePeakBounds ClassTwoSignCriterion SignedLaunchCutoff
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

variable {full : Bool} {label : ℕ → ℕ} {u₀ : ℝ}

lemma crepon_split (full : Bool) (H N : ℕ) :
    creponAll full H = locknitLow full H N + locknitHigh full H N := by
  unfold creponAll locknitLow locknitHigh locknitPrice
  rw [← mul_add,sum_filter_add_sum_filter_not]

/-- Lift the low-launch bound to a uniform statement about prices at
arbitrary labels. There is no assumption on the size of any fibre. -/
theorem crepon_sandwich :
    ∀ᶠ H : ℕ in atTop, ∀ (full : Bool) (N : ℕ) (label : ℕ → ℕ) (q : ℝ),
      H^20 ≤ N^21 → q ≤ 2*(H:ℝ)/(9*N^2) →
      0 ≤ creponAll full H - creponRetain full H label q ∧
      (H:ℝ)^((1000000:ℝ)⁻¹)*(creponAll full H - creponRetain full H label q) ≤
          16/9+8*creponRetain full H label q := by
  filter_upwards [eventually_ge_atTop 9232,late_price_cut] with H h p
  intro full N label q a b
  have v := crepon_cover h b label full
  have w := (p full N a).2
  refine ⟨sub_nonneg.mpr (crepon_upper h _ _ _),?_⟩
  have d : creponAll full H - creponRetain full H label q ≤ locknitHigh full H N := by
    rw [crepon_split full H N]
    linarith only [v]
  exact (mul_le_mul_of_nonneg_left d (by positivity)).trans (w.trans (by linarith only [v]))

theorem crepon_ranked :
    ∀ᶠ H : ℕ in atTop, ∀ (full : Bool) (N M : ℕ) (label : ℕ → ℕ) (Y : ℝ),
      H^20 ≤ N^21 → Y < M*(2*(H:ℝ)/(9*N^2)) → CreponBound full H M label Y →
      (H:ℝ)^((1000000:ℝ)⁻¹)*(creponAll full H-Y) ≤ 16/9+8*Y := by
  filter_upwards [crepon_sandwich] with H p
  intro full N M label Y a q e
  have v := (crepon_top e q).2
  have w := (p full N label _ a le_rfl).2
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left v (creponAll full H))
    (by positivity)).trans (w.trans (by linarith only [v]))

lemma crepon_identity (full : Bool) (h : 9232 ≤ H) :
    H*spandexRaw full H =
      locknitBoundary full H + locknitEarly full H + creponAll full H := by
  rw [locknit_split full H h,locknitReading,crepon_split full H H,add_assoc]

end CollatzConjecture.Ceiling.RankedLatePrices

namespace CollatzConjecture.Ceiling.RankedLatePrices
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices LateLaunchCutoff SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance EntrancePeakBounds ClassTwoSignCriterion SignedLaunchCutoff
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

variable {full : Bool} {label : ℕ → ℕ} {u₀ : ℝ}

/-- Subtract q from each late row, clipping individual remainders at zero. -/
noncomputable def creponExcess (full : Bool) (H : ℕ) (label : ℕ → ℕ) (q : ℝ) :=
  ∑ z ∈ (locknitLate full H).image label, max (creponCell full H label z - q) 0

lemma crepon_paid (e : 0 ≤ X) (p : u₀ ≤ X*Y) :
    (1-X)*creponRetain full H label Y ≤ creponExcess full H label u₀ := by
  rw [creponRetain,← crepon_sum,mul_sum,creponExcess]
  refine le_trans (sum_le_sum (g:=fun z => max (creponCell full H label z-u₀) 0)
    (fun z hz => ?_)) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
      le_max_right _ _))
  apply le_trans _ (le_max_left _ _)
  have w : Y ≤ creponCell full H label z := (mem_filter.mp hz).2
  linarith only [mul_le_mul_of_nonneg_left w e,p]

theorem crepon_soft :
    ∀ᶠ H : ℕ in atTop, ∀ (full : Bool) (N : ℕ) (label : ℕ → ℕ) (q X : ℝ),
      H^20 ≤ N^21 → 0 ≤ X → X ≤ 1 → q ≤ X*(2*(H:ℝ)/(9*N^2)) →
      (H:ℝ)^((1000000:ℝ)⁻¹)*((1-X)*creponAll full H - creponExcess full H label q) ≤
          16/9*(1-X)+8*creponExcess full H label q := by
  filter_upwards [crepon_sandwich] with H p
  intro full N label q X a l r e
  have v := crepon_paid (H:=H) (full:=full) (label:=label) l e
  have w := mul_le_mul_of_nonneg_left (p full N label _ a le_rfl).2 (sub_nonneg.mpr r)
  have j := mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (H:ℝ)^((1000000:ℝ)⁻¹))
  linarith only [v,w,j]

/-- Every price list admits the dual upper bound M q + total excess. -/
theorem crepon_dual (full : Bool) (H M : ℕ) (label : ℕ → ℕ) (e : 0 ≤ u₀) :
    CreponBound full H M label (M*u₀ + creponExcess full H label u₀) := by
  intro S s
  let V := S ∩ (locknitLate full H).image label
  have v : creponPrice full H label S = creponPrice full H label V := by
    have d : (locknitLate full H).filter (fun x => label x ∈ S) =
        (locknitLate full H).filter (fun x => label x ∈ V) := by
      ext x
      simp only [mem_filter,V,mem_inter]
      exact ⟨fun ⟨a,b⟩ => ⟨a,b,mem_image_of_mem label a⟩,fun ⟨a,b,_⟩ => ⟨a,b⟩⟩
    rw [creponPrice,creponPrice,d]
  have j : V.card ≤ M := (card_le_card inter_subset_left).trans s
  rw [v,← crepon_sum]
  let f := fun z => max (creponCell full H label z - u₀) 0
  calc
    _ ≤ ∑ z ∈ V, (u₀+f z) := by
      refine sum_le_sum fun z _ => ?_
      unfold f
      linarith only [le_max_left (creponCell full H label z-u₀) 0]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast j) e)
        (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => le_max_right _ _))

end CollatzConjecture.Ceiling.RankedLatePrices

namespace CollatzConjecture.Ceiling.RankedLatePrices
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices LateLaunchCutoff SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance EntrancePeakBounds ClassTwoSignCriterion SignedLaunchCutoff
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

variable {full : Bool} {label : ℕ → ℕ} {u₀ : ℝ}

/-- The measured part of the price pays the estimated remainder. -/
def CreponReserve (full : Bool) (H : ℕ) (X Y : ℝ) :=
  (H:ℝ)^((1000000:ℝ)⁻¹)*((1-X)*(locknitBoundary full H+locknitEarly full H)+Y) +
    16/9*(1-X)+8*Y ≤ 0

/-- At each ceiling one may use the top M prices, a hard cutoff or
the sum of clipped excesses. The labels can change with the ceiling. -/
def CreponTest (full : Bool) (H : ℕ) :=
  ∃ (N : ℕ) (label : ℕ → ℕ), H^20 ≤ N^21 ∧
    ((∃ (M : ℕ) (Y : ℝ), CreponBound full H M label Y ∧
          Y < M*(2*(H:ℝ)/(9*N^2)) ∧ CreponReserve full H 0 Y) ∨
     (∃ q : ℝ, q ≤ 2*(H:ℝ)/(9*N^2) ∧ CreponReserve full H 0
          (creponRetain full H label q)) ∨
     (∃ q X : ℝ, 0 ≤ X ∧ X < 1 ∧ q ≤ X*(2*(H:ℝ)/(9*N^2)) ∧
          CreponReserve full H X (creponExcess full H label q)))

lemma crepon_finish (a : 9232 ≤ H) (p : X < 1) (u : CreponReserve full H X Y)
    (w : (H:ℝ)^((1000000:ℝ)⁻¹)*((1-X)*creponAll full H - Y) ≤ 16/9*(1-X)+8*Y) :
    spandexRaw full H ≤ 0 := by
  have b : 0 < (H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have f : (H:ℝ)^((1000000:ℝ)⁻¹)*(1-X)*(H * spandexRaw full H) ≤ 0 := by
    rw [crepon_identity full a]
    unfold CreponReserve at u
    linarith only [w,u]
  exact nonpos_of_mul_nonpos_right
    (nonpos_of_mul_nonpos_right f (mul_pos (by positivity) (sub_pos.mpr p))) b

theorem crepon_sign :
    ∀ᶠ H : ℕ in atTop, ∀ full : Bool, CreponTest full H → spandexRaw full H ≤ 0 := by
  filter_upwards [eventually_ge_atTop 9232,crepon_ranked,crepon_sandwich,crepon_soft]
    with H a b c d
  rintro full ⟨N,label,n,p⟩
  rcases p with ⟨M,Y,u,w,r⟩|⟨q,v,r⟩|⟨q,X,l,t,v,r⟩
  · exact crepon_finish a zero_lt_one r (by simpa using b full N M label Y n w u)
  · exact crepon_finish a zero_lt_one r (by simpa using (c full N label q n v).2)
  · exact crepon_finish a t r (d full N label q X n l t.le v)

theorem crepon_cofinal (p : ∀ M : ℕ, ∃ H ≥ M, CreponTest full H) :
    ∀ M : ℕ, ∃ H ≥ M, spandexRaw full H ≤ 0 := by
  intro M
  obtain ⟨B,h⟩ := eventually_atTop.1 crepon_sign
  obtain ⟨H,d,e⟩ := p (max M B)
  exact ⟨H,by omega,h H (by omega) full e⟩

theorem crepon_collatz (p : ∀ M : ℕ, ∃ H ≥ M, CreponTest true H) :
    ∀ x : ℕ, 0 < x → ∃ t, collatzStep^[t] x = 1 :=
  spandex_collatz (crepon_cofinal p)

theorem crepon_escape (p : ∀ M : ℕ, ∃ H ≥ M, CreponTest false H) :
    NoDivergentOrbit :=
  spandex_escape (crepon_cofinal p)

end CollatzConjecture.Ceiling.RankedLatePrices

namespace CollatzConjecture.Ceiling.RankedLatePrices
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices LateLaunchCutoff SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance EntrancePeakBounds ClassTwoSignCriterion SignedLaunchCutoff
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

variable {full : Bool} {label : ℕ → ℕ} {u₀ : ℝ}

lemma crepon_cut (s : Finset ℕ) (f : ℕ → ℝ) (p : ∀ i ∈ s, 0 ≤ f i) (M : ℕ) :
    ∃ (q : ℝ) (a : Finset ℕ), 0 ≤ q ∧ a ⊆ s ∧ a.card ≤ M ∧
      M*q + ∑ i ∈ s, max (f i-q) 0 = ∑ i ∈ a, f i := by
  by_cases b : s.card ≤ M
  · refine ⟨0,s,le_refl _,Subset.refl _,b,?_⟩
    rw [mul_zero,zero_add]
    exact sum_congr rfl fun i hi => by rw [sub_zero,max_eq_left (p i hi)]
  by_cases d : M = 0
  · obtain ⟨t,ht,u⟩ := exists_max_image s f (card_pos.mp (by omega))
    refine ⟨f t,∅,p _ ht,empty_subset _,by simp,?_⟩
    rw [d,Nat.cast_zero,zero_mul,zero_add,sum_empty]
    exact sum_eq_zero fun i hi => max_eq_right (sub_nonpos.mpr (u i hi))
  obtain ⟨a,ha,v⟩ := exists_max_image (s.powersetCard M) (fun u => ∑ i ∈ u, f i)
    (powersetCard_nonempty.mpr (by omega))
  obtain ⟨l,c⟩ := mem_powersetCard.mp ha
  obtain ⟨x,hx,t⟩ := exists_min_image a f (card_pos.mp (by omega))
  have w (y : ℕ) (hy : y ∈ s) (h : y ∉ a) : f y ≤ f x := by
    have e : y ∉ a.erase x := fun z => h (mem_of_mem_erase z)
    have j : insert y (a.erase x) ∈ s.powersetCard M := by
      exact mem_powersetCard.mpr ⟨insert_subset hy ((erase_subset _ _).trans l),
        by rw [card_insert_of_notMem e,card_erase_add_one hx,c]⟩
    have k := v _ j
    rw [sum_insert e,← sum_erase_add a f hx] at k
    exact le_of_add_le_add_left (by rw [add_comm]; exact k)
  refine ⟨f x,a,p _ (l hx),l,c.le,?_⟩
  have z : ∑ i ∈ a, max (f i-f x) 0 = ∑ i ∈ s, max (f i-f x) 0 :=
    sum_subset l (fun y hy q => max_eq_right (sub_nonpos.mpr (w y hy q)))
  rw [← z,sum_congr rfl (show ∀ i ∈ a, max (f i-f x) 0 = f i-f x from
    fun i hi => max_eq_left (sub_nonneg.mpr (t i hi))),sum_sub_distrib,
    sum_const,nsmul_eq_mul,c,add_sub_cancel]

/-- A rank bound is exactly one threshold plus the clipped excess.
The threshold can be chosen after reading the box. -/
theorem crepon_exact (a : 9232 ≤ H) :
    CreponBound full H M label Y ↔
      ∃ q : ℝ, 0 ≤ q ∧ M*q + creponExcess full H label q ≤ Y := by
  constructor
  · intro p
    have f (i : ℕ) : 0 ≤ creponCell full H label i :=
      mul_nonneg (by positivity) (sum_nonneg fun _ hx =>
        crepon_fee (full:=full) a (mem_filter.mp hx).1)
    obtain ⟨q,S,b,_,l,r⟩ := crepon_cut ((locknitLate full H).image label)
      (creponCell full H label) (fun i _ => f i) M
    rw [crepon_sum] at r
    exact ⟨q,b,r.le.trans (p S l)⟩
  · rintro ⟨q,b,r⟩ S l
    exact (crepon_dual full H M label b S l).trans r

end CollatzConjecture.Ceiling.RankedLatePrices
