import Collatz.Community.Ledger.Row314DirectShieldCrossings
import Collatz.Community.Ledger.Row314AdjacentMerger

namespace CollatzConjecture.Row314DirectClockObstruction

open Row314DirectShieldCrossings (Root Certified contacts)
open Row314AdjacentMerger (Sync)

set_option maxRecDepth 10000

private theorem one_two (j : ℕ) : shortcutStep^[j] 1 ≠ shortcutStep^[j] 2 := by
  have one : shortcutStep 1 = 2 := by decide
  have two : shortcutStep 2 = 1 := by decide
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, one, two]
    exact Ne.symm ih

/-- Two orbits in opposite phases of the positive two-cycle cannot have
 a same-clock contact, even before entering that cycle. -/
theorem not_sync_of_opposite {a b t : ℕ}
    (h : (shortcutStep^[t] a = 1 ∧ shortcutStep^[t] b = 2) ∨
         (shortcutStep^[t] a = 2 ∧ shortcutStep^[t] b = 1)) : ¬ Sync a b := by
  rw [Row314AdjacentMerger.after t a b]
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [ha,hb]
    exact fun ⟨j,e⟩ => one_two j e
  · rw [ha,hb]
    exact fun ⟨j,e⟩ => one_two j e.symm

/-- This is the exact clock restriction used by the direct-root certificates. -/
def FixedLag (f : Root) (v : ℕ) : Prop :=
  ∃ j : ℕ,
    shortcutStep^[j] (9*f.buyer v-1) = shortcutStep^[j+1] (f.helper v) ∧
    shortcutStep^[j] (f.buyer v) = shortcutStep^[j+1] (9*f.helper v-1)

private theorem left {f : Root} {v t : ℕ}
    (h : (shortcutStep^[t] (f.buyer v) = 1 ∧ shortcutStep^[t+1] (9*f.helper v-1) = 2) ∨
         (shortcutStep^[t] (f.buyer v) = 2 ∧ shortcutStep^[t+1] (9*f.helper v-1) = 1)) :
    ¬ FixedLag f v := by
  have miss := not_sync_of_opposite (t := t)
    (a := f.buyer v) (b := shortcutStep (9*f.helper v-1))
    (by simpa only [Function.iterate_succ_apply] using h)
  rintro ⟨j,_,eq⟩
  exact miss ⟨j,by simpa only [Function.iterate_succ_apply] using eq⟩

private theorem right {f : Root} {v t : ℕ}
    (h : (shortcutStep^[t] (9*f.buyer v-1) = 1 ∧ shortcutStep^[t+1] (f.helper v) = 2) ∨
         (shortcutStep^[t] (9*f.buyer v-1) = 2 ∧ shortcutStep^[t+1] (f.helper v) = 1)) :
    ¬ FixedLag f v := by
  have miss := not_sync_of_opposite (t := t)
    (a := 9*f.buyer v-1) (b := shortcutStep (f.helper v))
    (by simpa only [Function.iterate_succ_apply] using h)
  rintro ⟨j,eq,_⟩
  exact miss ⟨j,by simpa only [Function.iterate_succ_apply] using eq⟩

theorem row6 : ¬ FixedLag .row6 0 := right (t := 170) (by decide +kernel)
theorem row29 : ¬ FixedLag .row29 3 := left (t := 371) (by decide +kernel)
theorem row31 : ¬ FixedLag .row31 1 := left (t := 282) (by decide +kernel)
theorem row35 : ¬ FixedLag .row35 0 := left (t := 245) (by decide +kernel)
theorem row40 : ¬ FixedLag .row40 4 := right (t := 217) (by decide +kernel)

def badCofactor : Root → ℕ
  | .row6 => 0
  | .row29 => 3
  | .row31 => 1
  | .row35 => 0
  | .row40 => 4

theorem root_obstruction (f : Root) : ¬ FixedLag f (badCofactor f) := by
  cases f
  · exact row6
  · exact row29
  · exact row31
  · exact row35
  · exact row40

/-- No collection of the direct-root reflected fixed-lag certificates
 covers every natural cofactor of any one of the five roots. -/
theorem no_full_certificate_cover (f : Root) :
    ¬ ∀ v : ℕ, ∃ r k j z : ℕ, v = r+2^k*z ∧ Certified f r k j := by
  intro full
  obtain ⟨r,k,j,z,eq,ok⟩ := full (badCofactor f)
  apply root_obstruction f
  rw [eq]
  exact ⟨j,contacts ok z⟩

#print axioms root_obstruction
#print axioms no_full_certificate_cover

end CollatzConjecture.Row314DirectClockObstruction
