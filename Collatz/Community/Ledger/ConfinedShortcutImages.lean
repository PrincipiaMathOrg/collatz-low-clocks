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
# A computable restricted image and a finite signed score

After m shortcut steps confined to a box through N, every continuation
uses the same smaller graph until leaving the box. A single finite
cap per vertex supplies all the smaller ordinary ceilings.

* vellum_count transfers an occupation estimate to image size.
* vellum_duplicate and vellum_range give an exact clock.
* vellum_lookup uses only the restricted image after the initial guard.
* vellum_complete and vellum_bounded treat both cases of the sign test.

For the paper application to Hart's Theorem 2 see n-a1dbc5375a.
This file does not use or assume its asymptotic exponent.
-/

namespace CollatzConjecture.Ceiling.ConfinedShortcutImages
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

variable {full : Bool}

/-- The ceiling here is on shortcut sites. The signed test will also
check every skipped peak against the smaller ordinary ceiling. -/
def VellumFits (Y m x : ℕ) :=
  ∀ i ≤ m, T^[i] x ∈ Icc 1 Y

noncomputable def vellumCore (Y m : ℕ) :=
  ((Icc 1 Y).filter (VellumFits Y m)).image (T^[m])

theorem vellum_mem : y ∈ vellumCore N m ↔ ∃ x, VellumFits N m x ∧ T^[m] x = y := by
  simp only [vellumCore,mem_image,mem_filter]
  exact ⟨fun ⟨x,⟨_,u⟩,v⟩ => ⟨x,u,v⟩,
    fun ⟨x,u,v⟩ => ⟨x,⟨u 0 (Nat.zero_le _),u⟩,v⟩⟩

theorem vellum_sub : vellumCore N m ⊆ Icc 1 N := by
  intro i hi
  obtain ⟨x,v,rfl⟩ := vellum_mem.mp hi
  exact v _ le_rfl

theorem vellum_late (f : VellumFits N t x) (h : m ≤ t) :
    T^[t] x ∈ vellumCore N m := by
  refine vellum_mem.mpr ⟨T^[t-m] x,fun i hi => ?_,?_⟩
  · rw [← Function.iterate_add_apply]
    exact f _ (by omega)
  rw [← Function.iterate_add_apply,Nat.add_sub_of_le h]

theorem vellum_antitone (h : m ≤ t) : vellumCore N t ⊆ vellumCore N m := by
  intro y hy
  obtain ⟨x,f,rfl⟩ := vellum_mem.mp hy
  exact vellum_late f h

theorem vellum_closed (y0 : y ∈ vellumCore N m) (q : T y ∈ Icc 1 N) :
    T y ∈ vellumCore N m := by
  obtain ⟨x,f,rfl⟩ := vellum_mem.mp y0
  rw [← Function.iterate_succ_apply' T]
  refine vellum_late (fun i hi => ?_) (by omega)
  rcases Nat.eq_or_lt_of_le hi with rfl|u
  · rw [Function.iterate_succ_apply']
    exact q
  exact f _ (by omega)

end CollatzConjecture.Ceiling.ConfinedShortcutImages

namespace CollatzConjecture.Ceiling.ConfinedShortcutImages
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

variable {full : Bool}

/-- Each starting column that stays inside for m steps makes at least
r visits to E. Repeated sites count once for each date of the visit. -/
def VellumVisits (N m r : ℕ) (E : Finset ℕ) :=
  ∀ x, VellumFits N m x → r ≤ ((range m).filter (fun i => T^[i] x ∈ E)).card

theorem vellum_count {E : Finset ℕ} (u : VellumVisits N m r E) :
    (vellumCore N m).card * r ≤ m * E.card := by
  let S := vellumCore N m
  let G (i : ℕ) := E.image (T^[m-i])
  have row (y : ℕ) (hy : y ∈ S) :
      r ≤ ∑ i ∈ range m, if y ∈ G i then 1 else 0 := by
    obtain ⟨x,p,rfl⟩ := vellum_mem.mp hy
    rw [← card_filter]
    refine (u x p).trans (card_le_card ?_)
    intro i hi
    obtain ⟨l,a⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨l,mem_image.mpr ⟨_,a,by
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel (mem_range.mp l).le]⟩⟩
  have f := sum_le_sum row
  rw [sum_const,smul_eq_mul,sum_comm] at f
  refine f.trans ?_
  calc
    _ ≤ ∑ _i ∈ range m, E.card := by
      refine sum_le_sum fun i _ => ?_
      rw [← card_filter]
      exact (card_le_card (show (S.filter fun y => y ∈ G i) ⊆ G i from
        fun _ h => (mem_filter.mp h).2)).trans card_image_le
    _ = _ := by simp

theorem vellum_half {E : Finset ℕ} (u : VellumVisits N m r E)
    (a : 0 < m) (b : m ≤ 2*r) :
    (vellumCore N m).card ≤ 2*E.card := by
  apply (Nat.mul_le_mul_right_iff a).mp
  calc
    _ ≤ (vellumCore N m).card*(2*r) := Nat.mul_le_mul_left _ b
    _ = 2*((vellumCore N m).card*r) := by ring
    _ ≤ 2*(m*E.card) := Nat.mul_le_mul_left 2 (vellum_count u)
    _ = _ := by ring

end CollatzConjecture.Ceiling.ConfinedShortcutImages

namespace CollatzConjecture.Ceiling.ConfinedShortcutImages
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

variable {full : Bool}

/-- Number of shortcut steps sufficient for either the first departure
or a repeated vertex. It is defined purely by the finite restricted image. -/
noncomputable def vellumTime (N m : ℕ) := m + (vellumCore N m).card

theorem vellum_duplicate (v : VellumFits N (vellumTime N m) x) :
    ∃ i j, m ≤ i ∧ i < j ∧ j ≤ vellumTime N m ∧ T^[i] x = T^[j] x := by
  let d := vellumTime N m
  have g : (vellumCore N m).card < (Icc m d).card := by
    dsimp [d,vellumTime]
    rw [Nat.card_Icc]
    omega
  have w : Set.MapsTo (fun i => T^[i] x) ↑(Icc m d) ↑(vellumCore N m) := by
    intro i hi
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    exact vellum_late (fun j hj => v j (hj.trans r)) l
  obtain ⟨i,u,j,s,a,q⟩ := exists_ne_map_eq_of_card_lt_of_maps_to g w
  obtain ⟨l,r⟩ := mem_Icc.mp u
  obtain ⟨p,b⟩ := mem_Icc.mp s
  rcases Nat.lt_or_gt_of_ne a with h|h
  · exact ⟨_,_,l,h,b,q⟩
  exact ⟨_,_,p,h,r,q.symm⟩

lemma vellum_return {F : ℕ → ℕ} (a : i < j) (e : F^[i] x = F^[j] x) (t : ℕ) :
    ∃ s < j, F^[t] x = F^[s] x := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases v : t < j
    · exact ⟨t,v,rfl⟩
    have d : t-j+i < t := by omega
    obtain ⟨s,w,q⟩ := ih _ d
    rw [Function.iterate_add_apply,e,← Function.iterate_add_apply,Nat.sub_add_cancel
      (le_of_not_gt v)] at q
    exact ⟨s,w,q⟩

theorem vellum_range (v : VellumFits N (vellumTime N m) x) (t : ℕ) :
    ∃ s < vellumTime N m, T^[t] x = T^[s] x := by
  obtain ⟨i,j,_,a,w,e⟩ := vellum_duplicate v
  obtain ⟨s,q,b⟩ := vellum_return a e t
  exact ⟨s,lt_of_lt_of_le q w,b⟩

end CollatzConjecture.Ceiling.ConfinedShortcutImages

namespace CollatzConjecture.Ceiling.ConfinedShortcutImages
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

variable {full : Bool}

lemma vellum_forward (u : Stays H x) :
    2*T x ≤ H ∧ Stays H (T x) := by
  rcases Nat.even_or_odd x with e|e
  · have f : T x = collatzStep x := by rw [T,collatzStep,ite_eq_left e,ite_eq_left e]
    have w : x ≤ H := u 0
    refine ⟨by rw [T,ite_eq_left e]; omega,fun i => ?_⟩
    rw [f]
    exact u (i+1)
  have f : collatzStep x = 2*T x := by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr e),T_odd e]
  have z : collatzStep^[2] x = T x := by
    change collatzStep (collatzStep x) = T x
    rw [f]
    simp [collatzStep]
  refine ⟨by rw [← f]; exact u 1,fun i => ?_⟩
  rw [←z,← Function.iterate_add_apply]
  exact u _

lemma vellum_stays :
    Stays H x ↔ x ≤ H ∧ ∀ i, 2*T (T^[i] x) ≤ H := by
  constructor
  · intro u
    refine ⟨u 0,fun i => (vellum_forward ?_).1⟩
    induction i with
    | zero => exact u
    | succ i ih => rw [Function.iterate_succ_apply']; exact (vellum_forward ih).2
  rintro ⟨a,b⟩ j
  induction j using Nat.strong_induction_on generalizing x with
  | ind j ih =>
    cases j with
    | zero => exact a
    | succ j =>
      have d : 2*T x ≤ H := b 0
      have u (i : ℕ) : 2*T (T^[i] (T x)) ≤ H := b (i+1)
      rcases Nat.even_or_odd x with e|e
      · have f : T x = collatzStep x := by rw [T,collatzStep,ite_eq_left e,ite_eq_left e]
        rw [Function.iterate_succ_apply,←f]
        exact ih j (by omega) (by omega) u
      have f : collatzStep x = 2*T x := by
        rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr e),T_odd e]
      cases j with
      | zero => exact f.le.trans d
      | succ j =>
        have g : collatzStep (collatzStep x) = T x := by rw [f]; simp [collatzStep]
        rw [Function.iterate_succ_apply,Function.iterate_succ_apply,g]
        exact ih j (by omega) (by omega) u

end CollatzConjecture.Ceiling.ConfinedShortcutImages

namespace CollatzConjecture.Ceiling.ConfinedShortcutImages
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

variable {full : Bool}

lemma vellum_pos (v : 0 < x) (t : ℕ) : 0 < T^[t] x := by
  induction t with
  | zero => exact v
  | succ t ih => rw [Function.iterate_succ_apply']; exact shortcutStep_pos ih

def VellumGuard (H d x : ℕ) :=
  x ≤ H ∧ ∀ i < d, 2*T (T^[i] x) ≤ H

lemma vellum_fits (h : H ≤ N) (v : 0 < x) (q : VellumGuard H d x) :
    VellumFits N d x := by
  intro i hi
  refine mem_Icc.mpr ⟨vellum_pos v i,?_⟩
  cases i with
  | zero => exact q.1.trans h
  | succ i =>
    have u := q.2 i hi
    rw [Function.iterate_succ_apply']
    omega

/-- All smaller ordinary ceilings use the same shortcut image. -/
theorem vellum_ordinary (h : H ≤ N) (v : 0 < x) (m : ℕ) :
    Stays H x ↔ VellumGuard H (vellumTime N m) x := by
  rw [vellum_stays]
  refine ⟨fun q => ⟨q.1,fun i _ => q.2 i⟩, fun q => ⟨q.1,?_⟩⟩
  intro i
  obtain ⟨s,a,e⟩ := vellum_range (vellum_fits h v q) i
  rw [e]
  exact q.2 s a

def VellumGood (full : Bool) (H d x : ℕ) :=
  VellumGuard H d x ∧ (full = true → ∃ t < d, T^[t] x = 1)

/-- The finite clock handles both unbounded motion and a cycle away from 1. -/
theorem vellum_exact (full : Bool) (h : H ≤ N) (v : 0 < x) (m : ℕ) :
    SilesiaGood full H x ↔ VellumGood full H (vellumTime N m) x := by
  rw [SilesiaGood,vellum_ordinary h v m]
  constructor
  · intro p
    refine ⟨p.1,fun a => ?_⟩
    obtain ⟨j,(g : T^[j] x = 1)⟩ := (reachesOne_iff_shortcut x).mp (p.2 a)
    obtain ⟨s,i,e⟩ := vellum_range (vellum_fits h v p.1) j
    exact ⟨s,i,e.symm.trans g⟩
  intro p
  refine ⟨p.1,fun a => ?_⟩
  obtain ⟨s,_,e⟩ := p.2 a
  exact (reachesOne_iff_shortcut x).mpr ⟨s,e⟩

end CollatzConjecture.Ceiling.ConfinedShortcutImages

namespace CollatzConjecture.Ceiling.ConfinedShortcutImages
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

variable {full : Bool}

/-- One finite integer can be compared with every ordinary ceiling up
to N. The full test also requires a visit to 1. -/
noncomputable def vellumCap (full : Bool) (N m x : ℕ) :=
  let d := vellumTime N m
  if full = true → ∃ t < d, T^[t] x = 1 then
    min (N+1) (max x ((range d).sup (fun i => 2*T (T^[i] x))))
  else N+1

theorem vellum_compare (full : Bool) (h : H ≤ N) (v : 0 < x) (m : ℕ) :
    vellumCap full N m x ≤ H ↔ SilesiaGood full H x := by
  rw [vellum_exact full h v m]
  unfold vellumCap VellumGood VellumGuard
  dsimp only
  split
  · rename_i e
    rw [and_iff_left e, min_le_iff, or_iff_right (by omega : ¬ N+1 ≤ H),
      max_le_iff,Finset.sup_le_iff]
    simp only [mem_range]
  rename_i e
  simp only [e,and_false,iff_false]
  omega

noncomputable def vellumMark (full : Bool) (N m H x : ℕ) : ℝ :=
  if 0 < x ∧ H < vellumCap full N m x then 1 else 0

theorem vellum_mark (full : Bool) (h : H ≤ N) (m : ℕ) :
    vellumMark full N m H = spandexMark full H := by
  funext x
  by_cases v : 0 < x
  · simp only [vellumMark,spandexMark,v, true_and,← vellum_compare full h v m,not_le]
  simp [vellumMark,spandexMark,v]

noncomputable def vellumRaw (full : Bool) (N m H : ℕ) :=
  petershamRaw (vellumMark full N m H) (spandexL H)

theorem vellum_raw (full : Bool) (h : H ≤ N) (m : ℕ) :
    vellumRaw full N m H = spandexRaw full H := by
  rw [vellumRaw,spandexRaw,vellum_mark full h]

end CollatzConjecture.Ceiling.ConfinedShortcutImages

namespace CollatzConjecture.Ceiling.ConfinedShortcutImages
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

variable {full : Bool}

lemma vellum_move (v : VellumGuard H m x) :
    SilesiaGood full H x ↔ SilesiaGood full H (T^[m] x) := by
  have b : One x ↔ One (T^[m] x) := by
    have u : reachesTarget (T^[m] x) x := exists_collatzIterate_eq_shortcutIterate m x
    exact same_one (same_ancestor u)
  rw [SilesiaGood,SilesiaGood,b,vellum_stays,vellum_stays]
  refine and_congr_left' ?_
  constructor
  · intro a
    refine ⟨?_,fun i => ?_⟩
    · cases m with
      | zero => exact v.1
      | succ m =>
        rw [Function.iterate_succ_apply']
        have := a.2 m
        omega
    rw [← Function.iterate_add_apply]
    exact a.2 _
  rintro ⟨_,q⟩
  refine ⟨v.1,fun i => ?_⟩
  rcases lt_or_ge i m with w|w
  · exact v.2 i w
  have u := q (i-m)
  rwa [← Function.iterate_add_apply,Nat.sub_add_cancel w] at u

/-- Only table entries on the restricted image are used. -/
theorem vellum_lookup (full : Bool) (h : H ≤ N) (v : 0 < x)
    (q : VellumGuard H m x) :
    T^[m] x ∈ vellumCore N m ∧
    (vellumCap full N m x ≤ H ↔ vellumCap full N m (T^[m] x) ≤ H) :=
  ⟨vellum_late (vellum_fits h v q) le_rfl, (vellum_compare full h v m).trans
    ((vellum_move q).trans (vellum_compare full h (vellum_pos v m) m).symm)⟩

end CollatzConjecture.Ceiling.ConfinedShortcutImages

namespace CollatzConjecture.Ceiling.ConfinedShortcutImages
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

variable {full : Bool}

/-- Arbitrary outer ceilings and prefix lengths are permitted. -/
def VellumSmall (full : Bool) :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ N m H : ℕ, M ≤ H ∧ H ≤ N ∧ vellumRaw full N m H < ε

theorem vellum_small (full : Bool) :
    VellumSmall full ↔ SpandexSmall full := by
  constructor
  · intro p e v M
    obtain ⟨N,m,H,u,g,f⟩ := p e v M
    exact ⟨H,u,by rwa [vellum_raw full g] at f⟩
  intro p e v M
  obtain ⟨H,u,g⟩ := p e v M
  exact ⟨H,0,H,u,le_rfl,by rwa [vellum_raw full le_rfl]⟩

theorem vellum_complete : VellumSmall true ↔
    ∀ x : ℕ, 0 < x → ∃ t, collatzStep^[t] x = 1 :=
  (vellum_small true).trans spandex_complete

theorem vellum_bounded : VellumSmall false ↔ NoDivergentOrbit :=
  (vellum_small false).trans spandex_bounded

/-- Enough to get just one nonpositive reading at arbitrarily large
heights, allowing any common outer ceiling at least as large. -/
theorem vellum_sign (p : ∀ M : ℕ, ∃ N m H : ℕ,
    M ≤ H ∧ H ≤ N ∧ vellumRaw full N m H ≤ 0) : VellumSmall full := by
  intro ε e M
  obtain ⟨N,m,H,u,g,f⟩ := p M
  exact ⟨N,m,H,u,g,f.trans_lt e⟩

end CollatzConjecture.Ceiling.ConfinedShortcutImages
