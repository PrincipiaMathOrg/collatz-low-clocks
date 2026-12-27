import Collatz.Community.Ledger.Row314BasinMinimum
import Collatz.Community.Ledger.Row314Ray29Periodic

namespace CollatzConjecture.Row314Ray29BasinBounds

open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open Row314OrbitRank (Origin)
open Row314BasinMinimum (Along Accessible least least_le least_spec max_eq eq_iff same)
open Row314Ray29Transfer (B)
open Row314Ray29Periodic (X Y)
open Row314CriticalOriginal (old L lp)
open Row314UnitContacts (price29)
open Row314DyadicAnchor (contact)

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

abbrev y (t : ℕ) : ℕ := 687202471+408146688*t

private theorem step_unit {x : ℕ} (pos : 0 < x) (unit : x%3≠0) :
    0 < shortcutStep x ∧ (shortcutStep x)%3≠0 := by
  by_cases even : x%2=0
  · rw [shortcutStep,if_pos (Nat.even_iff.mpr even)]
    constructor <;> omega
  · rw [OneFamilyRetainedSource.step_odd (by omega : x%2=1)]
    constructor <;> omega

private theorem iterate_unit {x : ℕ} (pos : 0 < x) (unit : x%3≠0) (i : ℕ) :
    0 < shortcutStep^[i] x ∧ (shortcutStep^[i] x)%3≠0 := by
  induction i with
  | zero => exact ⟨pos,unit⟩
  | succ i ih =>
    simpa only [Function.iterate_succ_apply'] using step_unit ih.1 ih.2

/-- The tested endpoint is an actual positive ternary unit at every clock. -/
theorem endpoint_unit (t i : ℕ) :
    0 < shortcutStep^[i] (X t) ∧ (shortcutStep^[i] (X t))%3≠0 :=
  iterate_unit (by unfold X; omega) (by unfold X; omega) i

private theorem forward (V : ℕ → ℕ) (b x i : ℕ) :
    Along V b x (shortcutStep^[i] x) := by
  intro P inv _
  exact Row314PositiveFloor.line inv i x

private theorem lower_contact (V : ℕ → ℕ) (t : ℕ) :
    Along V (B t) (B t) (X t) := by
  intro P inv _
  change P (5004055690642+2972033482752*t) ↔
    P (1426592066453+847288609443*t)
  exact contact inv ⟨5004055690642,2972033482752⟩
    ⟨1426592066453,847288609443⟩ 24 0 t
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem upper_contact (V : ℕ → ℕ) (t : ℕ) :
    Along V (B t) (9*B t-1) (Y t) := by
  intro P inv _
  rw [show 9*B t-1=45036501215777+26748301344768*t by unfold B; omega]
  exact contact inv ⟨45036501215777,26748301344768⟩
    ⟨1956916415,1162261467⟩ 24 0 t
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem upper_small_contact (V : ℕ → ℕ) (t : ℕ) :
    Along V (B t) (9*B t-1) (y t) := by
  intro P inv _
  rw [show 9*B t-1=45036501215777+26748301344768*t by unfold B; omega]
  exact contact inv ⟨45036501215777,26748301344768⟩
    ⟨687202471,408146688⟩ 24 8 t
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A literal ordinary endpoint test bounds an actual assigned unit at any
comparison rank. No comparison or lower-set transfer is used. -/
theorem origin_bound {V : ℕ → ℕ} {t n i : ℕ}
    (origin : Origin V (B t) n)
    (small : shortcutStep^[i] (X t) ≤ y t) :
    n ≤ y t ∧ 7281*n < B t := by
  have positive := endpoint_unit t i
  have left : least V (B t) (B t) ≤ y t := by
    exact (least_le (by unfold B; omega)
      (show Accessible V (B t) (B t) (shortcutStep^[i] (X t)) from
        ⟨positive.1,positive.2,(lower_contact V t).chain (forward V (B t) (X t) i)⟩)).trans small
  have right : least V (B t) (9*B t-1) ≤ y t :=
    least_le (by unfold B; omega)
      ⟨by unfold y; omega,by unfold y; omega,upper_small_contact V t⟩
  have bound : n ≤ y t := by
    rw [← max_eq origin]
    exact max_le left right
  refine ⟨bound,(Nat.mul_le_mul_left 7281 bound).trans_lt ?_⟩
  unfold y B
  omega

private theorem one_minimum (V : ℕ → ℕ) (b : ℕ) : least V b 1=1 := by
  have pos := (least_spec V b (by decide : 0 < (1 : ℕ))).1
  have le : least V b 1 ≤ 1 :=
    least_le (by decide) ⟨by decide,by decide,same V b 1⟩
  omega

private theorem one_of_along {V : ℕ → ℕ} {b x : ℕ}
    (pos : 0 < x) (hit : Along V b x 1) : least V b x=1 :=
  ((eq_iff pos (by decide : 0 < (1 : ℕ))).mpr hit).trans (one_minimum V b)

/-- Both tested endpoints fit the admitted small-unit interval at the SAME
original buyer. The two clocks may be chosen independently. -/
theorem old_minima_one {t i j : ℕ}
    (lower : 2^2131*shortcutStep^[i] (X t) ≤ B t)
    (upper : 2^2131*shortcutStep^[j] (Y t) ≤ B t) :
    least old (B t) (B t)=1 ∧ least old (B t) (9*B t-1)=1 := by
  have floor : B t ≤ old (B t) := by
    rw [price29 t]
    exact Nat.le_mul_of_pos_left _ lp
  have left : Along old (B t) (B t) 1 := by
    intro P inv low
    exact ((lower_contact old t P inv low).trans
      (Row314PositiveFloor.line inv i (X t))).trans
      (Row314DyadicAnchor.small inv low (endpoint_unit t i).1 (lower.trans floor))
  have right : Along old (B t) (9*B t-1) 1 := by
    intro P inv low
    have positive := iterate_unit (by unfold Y; omega : 0 < Y t)
      (by unfold Y; omega : (Y t)%3≠0) j
    exact ((upper_contact old t P inv low).trans
      (Row314PositiveFloor.line inv j (Y t))).trans
      (Row314DyadicAnchor.small inv low positive.1 (upper.trans floor))
  exact ⟨one_of_along (by unfold B; omega) left,
    one_of_along (by unfold B; omega) right⟩

#print axioms endpoint_unit
#print axioms origin_bound
#print axioms old_minima_one
end CollatzConjecture.Row314Ray29BasinBounds
