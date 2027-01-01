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
# Summing the class-two sign over intervals of heights

Exchange heights and starts. Each start contributes the length of one
integer interval times the exact gap. At any shortcut deadline the
part up to the ordinary peak is independent of which mark we use.
The upper bound on the remaining height is open.
-/

namespace CollatzConjecture.Ceiling.SignedPeakWindows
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

variable {full : Bool} {U₁ U₂ : ℕ}

lemma stammel_up (a : SilesiaGood full H x) (h : H ≤ N) : SilesiaGood full N x :=
  ⟨fun i => (a.1 i).trans h,a.2⟩

lemma stammel_exists (full : Bool) (N x : ℕ) :
    ∃ H, N ≤ H ∨ SilesiaGood full H x := ⟨N,.inl le_rfl⟩

/-- Least successful height, clipped at N. -/
noncomputable def stammelCap (full : Bool) (N x : ℕ) :=
  Nat.find (stammel_exists full N x)

lemma stammel_bound (full : Bool) (N x : ℕ) : stammelCap full N x ≤ N :=
  Nat.find_min' (stammel_exists full N x) (.inl le_rfl)

lemma stammel_lt : H < stammelCap full N x ↔ H < N ∧ LocknitMiss full H x := by
  constructor
  · intro h
    exact ⟨h.trans_le (stammel_bound full N x),fun e =>
      h.not_ge (Nat.find_min' (stammel_exists full N x) (.inr e))⟩
  rintro ⟨h,e⟩
  by_contra! p
  have v : N ≤ stammelCap full N x ∨ SilesiaGood full (stammelCap full N x) x :=
    Nat.find_spec (stammel_exists full N x)
  exact e (stammel_up (v.resolve_left (by omega)) p)

lemma stammel_admit (o : Odd x) : x < 2 * spandexL H ↔ 3*x+1 ≤ H := by
  unfold spandexL
  rw [Nat.odd_iff] at o
  omega

end CollatzConjecture.Ceiling.SignedPeakWindows

namespace CollatzConjecture.Ceiling.SignedPeakWindows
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

variable {full : Bool} {U₁ U₂ : ℕ}

def stammelStarts (N : ℕ) := (range N).filter (fun x => 0<x ∧ Odd x)

lemma stammel_rows (full : Bool) (d : H<N) :
    locknitOdd full H = (stammelStarts N).filter
       (fun x => 3*x+1 ≤ H ∧ LocknitMiss full H x) := by
  ext x
  simp only [locknitOdd,linonBox,stammelStarts,mem_filter,mem_range]
  by_cases o : Odd x
  · rw [stammel_admit o]
    grind
  simp [o]

lemma stammel_columns (full : Bool) (M N x : ℕ) :
    ((Ico M N).filter (fun H => 3*x+1 ≤ H ∧ LocknitMiss full H x)) =
      Ico (max M (3*x+1)) (stammelCap full N x) := by
  ext H
  simp only [mem_filter,mem_Ico,stammel_lt,max_le_iff]
  tauto

noncomputable def stammelArea (full : Bool) (M N : ℕ) : ℝ :=
  ∑ x ∈ stammelStarts N,
    ((stammelCap full N x - max M (3*x+1) : ℕ) : ℝ) * locknitGap x

lemma stammel_pivot (full : Bool) (M N : ℕ) :
    ∑ H ∈ Ico M N, ∑ x ∈ locknitOdd full H, locknitGap x =
      stammelArea full M N := by
  calc
    _ = ∑ H ∈ Ico M N, ∑ x ∈ stammelStarts N,
        if 3*x+1 ≤ H ∧ LocknitMiss full H x then locknitGap x else 0 := by
      refine sum_congr rfl fun H h => ?_
      rw [stammel_rows full (mem_Ico.mp h).2,sum_filter]
    _ = _ := by
      rw [sum_comm]
      unfold stammelArea
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter, stammel_columns, sum_const, Nat.card_Ico, nsmul_eq_mul]

end CollatzConjecture.Ceiling.SignedPeakWindows

namespace CollatzConjecture.Ceiling.SignedPeakWindows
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

variable {full : Bool} {U₁ U₂ : ℕ}

noncomputable def stammelEdge (full : Bool) (M N : ℕ) :=
  ∑ H ∈ Ico M N, petershamEdge (spandexMark full H) (spandexL H)

theorem stammel_area (full : Bool) (N : ℕ) (h : 9232 ≤ M) :
    ∑ H ∈ Ico M N, spandexRaw full H =
       stammelEdge full M N + stammelArea full M N := by
  rw [← stammel_pivot,stammelEdge,← sum_add_distrib]
  refine sum_congr rfl fun H d => ?_
  unfold spandexRaw locknitOdd
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp (locknit_balance (full:=full) (h.trans (mem_Ico.mp d).1) le_rfl)

/-- Portion up to the supplied peak. -/
noncomputable def stammelPaid (full : Bool) (M N : ℕ) (peak : ℕ → ℕ) : ℝ :=
  ∑ x ∈ stammelStarts N,
    ((min (stammelCap full N x) (peak x) - max M (3*x+1) : ℕ) : ℝ) * locknitGap x

/-- Further height beyond the supplied peak. -/
noncomputable def stammelRest (full : Bool) (M N : ℕ) (peak : ℕ → ℕ) : ℝ :=
  ∑ x ∈ stammelStarts N,
    ((stammelCap full N x - max (peak x) (max M (3*x+1)) : ℕ) : ℝ) * locknitGap x

theorem stammel_split (full : Bool) (M N : ℕ) (peak : ℕ → ℕ) :
    stammelArea full M N = stammelPaid full M N peak + stammelRest full M N peak := by
  rw [stammelArea,stammelPaid,stammelRest,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← add_mul,← Nat.cast_add]
  congr 2
  omega

end CollatzConjecture.Ceiling.SignedPeakWindows

namespace CollatzConjecture.Ceiling.SignedPeakWindows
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

variable {full : Bool} {U₁ U₂ : ℕ}

def StammelPays (full : Bool) (M N : ℕ) (peak : ℕ → ℕ) : Prop :=
  stammelRest full M N peak ≤ -stammelEdge full M N - stammelPaid full M N peak

theorem stammel_height (h : 9232 ≤ M) (d : M<N) {peak : ℕ → ℕ}
    (p : StammelPays full M N peak) :
    ∃ H ∈ Ico M N, spandexRaw full H ≤ 0 := by
  by_contra! q
  have v := sum_lt_sum_of_nonempty (nonempty_Ico.mpr d)
    (f:=fun _ => (0:ℝ)) (g:=spandexRaw full) q
  rw [sum_const_zero,stammel_area full N h,stammel_split full M N peak] at v
  unfold StammelPays at p
  linarith

def StammelCofinal (full : Bool) : Prop :=
  ∀ R : ℕ, ∃ M ≥ R, ∃ N > M, ∃ peak, StammelPays full M N peak

theorem stammel_cofinal (p : StammelCofinal full) :
    ∀ R : ℕ, ∃ H ≥ R, spandexRaw full H ≤ 0 := by
  intro R
  obtain ⟨M,h,N,d,peak,q⟩ := p (max R 9232)
  obtain ⟨H,f,v⟩ := stammel_height (by omega) d q
  exact ⟨H,(le_trans (by omega : R ≤ M) (mem_Ico.mp f).1),v⟩

theorem stammel_collatz (p : StammelCofinal true) :
    ∀ x : ℕ, 0 < x → ∃ t, collatzStep^[t] x = 1 :=
  spandex_collatz (stammel_cofinal p)

theorem stammel_escape (p : StammelCofinal false) : NoDivergentOrbit :=
  spandex_escape (stammel_cofinal p)

end CollatzConjecture.Ceiling.SignedPeakWindows

namespace CollatzConjecture.Ceiling.SignedPeakWindows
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

variable {full : Bool} {U₁ U₂ : ℕ}

/-- Small upper averages on whole octaves of heights. -/
def StammelSmall (full : Bool) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∃ M ≥ R,
    stammelEdge full M (2*M) + stammelArea full M (2*M) < (M:ℝ)*ε

theorem stammel_small : StammelSmall full ↔ SpandexSmall full := by
  constructor
  · intro p ε e R
    obtain ⟨M,h,d⟩ := p ε e (max R 9232)
    have v : ∑ H ∈ Ico M (2*M), spandexRaw full H < ∑ _ ∈ Ico M (2*M), ε := by
      rwa [stammel_area full _ (by omega),sum_const,Nat.card_Ico,show 2*M-M=M by omega,
        nsmul_eq_mul]
    obtain ⟨H,j,k⟩ := exists_lt_of_sum_lt v
    exact ⟨H,le_trans (by omega : R ≤ M) (mem_Ico.mp j).1,k⟩
  intro p ε e R
  have v := (spandex_limit (spandex_small.mp p)).eventually (gt_mem_nhds e)
  obtain ⟨M,h⟩ := eventually_atTop.1 v
  let L := max (max M R) 9232
  have q : ∀ H ∈ Ico L (2*L), spandexRaw full H < ε :=
    fun H j => h H ((show M ≤ L by unfold L; omega).trans (mem_Ico.mp j).1)
  have a := sum_lt_sum_of_nonempty (nonempty_Ico.mpr
    (by unfold L; omega : L<2*L)) (f:=spandexRaw full) (g:=fun _ => ε) q
  rw [stammel_area full _ (by unfold L; omega),sum_const,Nat.card_Ico,
    show 2*L-L=L by omega,nsmul_eq_mul] at a
  exact ⟨L,by unfold L; omega,a⟩

theorem stammel_equiv : StammelSmall true ↔
    ∀ x : ℕ, 0 < x → ∃ t, collatzStep^[t] x = 1 :=
  stammel_small.trans spandex_complete

theorem stammel_bounded : StammelSmall false ↔ NoDivergentOrbit :=
  stammel_small.trans spandex_bounded

end CollatzConjecture.Ceiling.SignedPeakWindows

namespace CollatzConjecture.Ceiling.SignedPeakWindows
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

variable {full : Bool} {U₁ U₂ : ℕ}

/-- Largest ordinary value in the first k shortcut steps. -/
def stammelPeak (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => max (stammelPeak x k) (2*T^[k+1] x)

lemma stammel_one (p : SilesiaGood full H x) :
    2*T x ≤ H ∧ SilesiaGood full H (T x) := by
  rcases Nat.even_or_odd x with e|e
  · have v : T x = collatzStep x := by rw [T,collatzStep,ite_eq_left e,ite_eq_left e]
    have w : x ≤ H := p.1 0
    exact ⟨by rw [T,ite_eq_left e]; omega,silesia_tail p ⟨1,v.symm⟩⟩
  have a : collatzStep x = 2*T x := by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr e),T_odd e]
  have z : collatzStep^[2] x = T x := by
    change collatzStep (collatzStep x) = T x
    rw [a]
    simp [collatzStep]
  exact ⟨by rw [← a]; exact p.1 1,silesia_tail p ⟨2,z⟩⟩

lemma stammel_peak_le (p : SilesiaGood full H x) (k : ℕ) : stammelPeak x k ≤ H := by
  have q : ∀ i, SilesiaGood full H (T^[i] x) := by
    intro i
    induction i with
    | zero => exact p
    | succ i ih => rw [Function.iterate_succ_apply']; exact (stammel_one ih).2
  induction k with
  | zero => exact p.1 0
  | succ k ih =>
    rw [stammelPeak,Function.iterate_succ_apply']
    exact max_le ih (stammel_one (q k)).1

lemma stammel_peak_cap (full : Bool) (x N k : ℕ) :
    min (stammelCap full N x) (stammelPeak x k) = min N (stammelPeak x k) := by
  rcases lt_or_ge (stammelCap full N x) N with v|v
  · have p : SilesiaGood full (stammelCap full N x) x := by
      by_contra e
      exact lt_irrefl _ (stammel_lt.mpr ⟨v,e⟩)
    have b := stammel_peak_le p k
    omega
  rw [le_antisymm (stammel_bound full N x) v]

end CollatzConjecture.Ceiling.SignedPeakWindows

namespace CollatzConjecture.Ceiling.SignedPeakWindows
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

variable {full : Bool} {U₁ U₂ : ℕ}

/-- The measured prefix uses no information about later steps. -/
noncomputable def stammelPrefix (M N : ℕ) (clock : ℕ → ℕ) : ℝ :=
  ∑ x ∈ stammelStarts N,
    ((min N (stammelPeak x (clock x)) - max M (3*x+1) : ℕ) : ℝ) * locknitGap x

theorem stammel_prefix (full : Bool) (M N : ℕ) (clock : ℕ → ℕ) :
    stammelPaid full M N (fun x => stammelPeak x (clock x)) =
      stammelPrefix M N clock := by
  unfold stammelPaid stammelPrefix
  refine sum_congr rfl fun x _ => ?_
  rw [stammel_peak_cap]

theorem stammel_clock (full : Bool) (N : ℕ) (h : 9232 ≤ M) (clock : ℕ → ℕ) :
    ∑ H ∈ Ico M N, spandexRaw full H =
       stammelEdge full M N + stammelPrefix M N clock +
         stammelRest full M N (fun x => stammelPeak x (clock x)) := by
  rw [stammel_area full N h,stammel_split full M N (fun x => stammelPeak x (clock x)),
    stammel_prefix,add_assoc]

theorem stammel_margin {clock : ℕ → ℕ} (h : 9232 ≤ M) (d : M<N)
    (p : stammelRest full M N (fun x => stammelPeak x (clock x)) ≤
      -stammelEdge full M N - stammelPrefix M N clock) :
    ∃ H ∈ Ico M N, spandexRaw full H ≤ 0 := by
  apply stammel_height (peak:=fun x => stammelPeak x (clock x)) h d
  rwa [StammelPays,stammel_prefix]

end CollatzConjecture.Ceiling.SignedPeakWindows
