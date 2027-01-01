import Collatz.Community.Ledger.LateLaunchCutoff
import Collatz.Community.Ledger.ClassTwoSignCriterion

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
# Cutting the actual class-two sum at a power of the height

Both choices of the mark in ClassTwoSignCriterion satisfy the closure
condition. Keep the boundary, every early term and the late terms
below the chosen cutoff. A cofinal upper bound with an explicit
reserve suffices. Proving that upper bound remains open.
-/

namespace CollatzConjecture.Ceiling.SignedLaunchCutoff
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices LateLaunchCutoff SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance EntrancePeakBounds ClassTwoSignCriterion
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

def LocknitMiss (full : Bool) (H x : ℕ) := ¬ SilesiaGood full H x

lemma locknit_inside (v : 2*x ≤ H) (w : 2*T x ≤ H) : Inside H x (T x) := by
  rcases Nat.even_or_odd x with e|e
  · have a : T x = collatzStep x := by rw [T,collatzStep,ite_eq_left e,ite_eq_left e]
    rw [a] at w ⊢
    exact Inside.step (by omega) (by omega)
  have m : collatzStep x = 2*T x := by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr e),T_odd e]
  have r : collatzStep (collatzStep x)=T x := by rw [m]; simp [collatzStep]
  have b := Inside.step (by omega : x ≤ H) (by omega : collatzStep x ≤ H)
  have d := Inside.step (by omega : collatzStep x ≤ H)
    (by omega : collatzStep (collatzStep x) ≤ H)
  rw [r] at d
  exact b.trans d

theorem locknit_closed (full : Bool) (H : ℕ) : LinonClosed H (LocknitMiss full H) := by
  intro x _ v w g q
  exact g (silesia_low q (locknit_inside v w))

noncomputable def locknitOdd (full : Bool) (H : ℕ) :=
  linonBox (LocknitMiss full H) (2*spandexL H)

noncomputable def locknitLate (full : Bool) (H : ℕ) :=
  linonLate (LocknitMiss full H) H (2*spandexL H)

noncomputable def locknitGap (x : ℕ) := petershamGap x (T x)

noncomputable def locknitPrice (H : ℕ) (S : Finset ℕ) :=
  H * ∑ x ∈ S, locknitGap x

lemma locknit_size (h : 9232 ≤ H) (e : x ∈ locknitOdd full H) :
    2/9*(1/(x:ℝ)^2) ≤ locknitGap x ∧ locknitGap x ≤ 16/9*(1/(x:ℝ)^2) := by
  obtain ⟨_,l,o,g⟩ := mem_filter.mp e
  have v : 64 ≤ x := le_of_not_gt fun q =>
    g (silesia_low (spandex_home (by omega)) (spandex_clear h l q))
  exact petersham_scalar v (T_odd o)

end CollatzConjecture.Ceiling.SignedLaunchCutoff

namespace CollatzConjecture.Ceiling.SignedLaunchCutoff
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices LateLaunchCutoff SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance EntrancePeakBounds ClassTwoSignCriterion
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

lemma locknit_price (h : 9232 ≤ H) (e : S ⊆ locknitOdd full H) :
    2/9*(H*baftMass S) ≤ locknitPrice H S ∧ locknitPrice H S ≤ 16/9*(H*baftMass S) := by
  unfold locknitPrice baftMass
  rw [mul_left_comm (2/9:ℝ),mul_left_comm (16/9:ℝ),mul_sum S _ (2/9:ℝ),mul_sum S _ (16/9:ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left (sum_le_sum (fun x z => (locknit_size h (e z)).1))
    (Nat.cast_nonneg _),mul_le_mul_of_nonneg_left
    (sum_le_sum (fun x z => (locknit_size h (e z)).2)) (Nat.cast_nonneg _)⟩

noncomputable def locknitLow (full : Bool) (H N : ℕ) :=
  locknitPrice H ((locknitLate full H).filter (fun x => x<N))

noncomputable def locknitHigh (full : Bool) (H N : ℕ) :=
  locknitPrice H ((locknitLate full H).filter (fun x => ¬x<N))

lemma locknit_piece (full : Bool) (H : ℕ) {Q : ℕ → Prop} [DecidablePred Q] :
    ((locknitLate full H).filter Q) ⊆ locknitOdd full H :=
  (filter_subset _ _).trans (filter_subset _ _)

lemma locknit_scale {V₀ : ℝ} (a : 0 ≤ X) (c : 2/9*V₀ ≤ Y)
    (d : W ≤ 16/9*Z) (h : X*Z ≤ 1+V₀) :
    X*W ≤ 16/9+8*Y := by
  linarith only [mul_le_mul_of_nonneg_left d a,h,c]

theorem late_price_cut :
    ∀ᶠ H : ℕ in atTop, ∀ (full : Bool) (N : ℕ), H^20 ≤ N^21 →
      0 ≤ locknitHigh full H N ∧
      (H:ℝ)^((1000000:ℝ)⁻¹)*locknitHigh full H N ≤ 16/9+8*locknitLow full H N := by
  filter_upwards [eventually_ge_atTop 9232,late_launch_cut] with H h p
  intro full N e
  have v := locknit_price h (locknit_piece full H (Q:=fun x => ¬x<N))
  have a := locknit_price h (locknit_piece full H (Q:=fun x => x<N))
  have u := p _ (2*spandexL H) N (locknit_closed full H) (by unfold spandexL; omega) e
  refine ⟨le_trans ?_ v.1,locknit_scale (by positivity) a.1 v.2 u⟩
  unfold baftMass
  positivity

end CollatzConjecture.Ceiling.SignedLaunchCutoff

namespace CollatzConjecture.Ceiling.SignedLaunchCutoff
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices LateLaunchCutoff SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance EntrancePeakBounds ClassTwoSignCriterion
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

lemma locknit_balance (h : 9232 ≤ H) (d : L ≤ spandexL H) :
    petershamRaw (spandexMark full H) L - petershamEdge (spandexMark full H) L =
      ∑ x ∈ linonBox (LocknitMiss full H) (2*L), locknitGap x := by
  induction L with
  | zero => simp [petershamRaw,petershamEdge,mousselineE,mousselineW,linonBox]
  | succ L ih =>
    rw [petersham_step (spandex_test full h) (by omega),ih (by omega)]
    have o : Odd (2*L+1) := Nat.odd_iff.mpr (by omega)
    have e : ¬ Odd (2*L) := by rw [Nat.odd_iff]; omega
    have r : T (2*L+1) = 3*L+2 := by have v := T_odd o; omega
    unfold linonBox
    rw [show 2*(L+1) = 2*L+1+1 by omega, sum_filter, sum_filter, sum_range_succ,
      sum_range_succ]
    simp [e,o,spandexMark,locknitGap,LocknitMiss,r,ite_mul]

end CollatzConjecture.Ceiling.SignedLaunchCutoff

namespace CollatzConjecture.Ceiling.SignedLaunchCutoff
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices LateLaunchCutoff SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance EntrancePeakBounds ClassTwoSignCriterion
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

noncomputable def locknitEarly (full : Bool) (H : ℕ) :=
  locknitPrice H ((locknitOdd full H).filter (fun x => ¬ChinoLate H (linonCut H) x))

noncomputable def locknitBoundary (full : Bool) (H : ℕ) :=
  H * petershamEdge (spandexMark full H) (spandexL H)

noncomputable def locknitReading (full : Bool) (H N : ℕ) :=
  locknitBoundary full H + locknitEarly full H + locknitLow full H N

theorem locknit_split (full : Bool) (N : ℕ) (h : 9232 ≤ H) :
    H * spandexRaw full H = locknitReading full H N + locknitHigh full H N := by
  have b := locknit_balance (full:=full) h (le_refl (spandexL H))
  rw [← sum_filter_add_sum_filter_not _ (ChinoLate H (linonCut H)),
    ← sum_filter_add_sum_filter_not _ (fun x => x<N)] at b
  unfold spandexRaw locknitReading locknitBoundary locknitEarly locknitLow locknitHigh
    locknitPrice locknitOdd locknitLate linonLate
  rw [sub_eq_iff_eq_add.mp b]
  ring

theorem locknit_sandwich :
    ∀ᶠ H : ℕ in atTop, ∀ (full : Bool) (N : ℕ), H^20 ≤ N^21 →
      locknitReading full H N ≤ H * spandexRaw full H ∧
      (H:ℝ)^((1000000:ℝ)⁻¹)*(H * spandexRaw full H - locknitReading full H N) ≤
          16/9+8*locknitLow full H N := by
  filter_upwards [eventually_ge_atTop 9232,late_price_cut] with H h p
  intro full N e
  rw [locknit_split full N h,add_sub_cancel_left]
  exact ⟨le_add_of_nonneg_right (p full N e).1,(p full N e).2⟩

end CollatzConjecture.Ceiling.SignedLaunchCutoff

namespace CollatzConjecture.Ceiling.SignedLaunchCutoff
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices LateLaunchCutoff SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance EntrancePeakBounds ClassTwoSignCriterion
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

/-- The test charges the late launches below N and a reserve for the rest. -/
def LocknitMargin (full : Bool) (H N : ℕ) :=
  H^20 ≤ N^21 ∧ (H:ℝ)^((1000000:ℝ)⁻¹)*locknitReading full H N +
    (16/9+8*locknitLow full H N) ≤ 0

theorem locknit_sign :
    ∀ᶠ H : ℕ in atTop, ∀ (full : Bool) (N : ℕ), LocknitMargin full H N →
      spandexRaw full H ≤ 0 := by
  filter_upwards [eventually_gt_atTop 0, locknit_sandwich] with H h p
  rintro full N ⟨e,q⟩
  have v := (p full N e).2
  have a : (H:ℝ)^((1000000:ℝ)⁻¹)*(H * spandexRaw full H) ≤ 0 := by
    linarith only [q,v]
  exact nonpos_of_mul_nonpos_right
    (nonpos_of_mul_nonpos_right a (by positivity)) (by positivity)

def LocknitCofinal (full : Bool) :=
  ∀ M : ℕ, ∃ H ≥ M, ∃ N : ℕ, LocknitMargin full H N

theorem locknit_cofinal (p : LocknitCofinal full) :
    ∀ M : ℕ, ∃ H ≥ M, spandexRaw full H ≤ 0 := by
  intro M
  obtain ⟨B,h⟩ := eventually_atTop.1 locknit_sign
  obtain ⟨H,d,N,e⟩ := p (max M B)
  exact ⟨H,by omega,h H (by omega) full N e⟩

theorem locknit_collatz (p : LocknitCofinal true) :
    ∀ x : ℕ, 0 < x → ∃ t, collatzStep^[t] x = 1 :=
  spandex_collatz (locknit_cofinal p)

theorem locknit_escape (p : LocknitCofinal false) : NoDivergentOrbit :=
  spandex_escape (locknit_cofinal p)

end CollatzConjecture.Ceiling.SignedLaunchCutoff
