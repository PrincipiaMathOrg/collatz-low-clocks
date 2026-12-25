import Collatz.Community.Ledger.Row314B08TwoPortTest

namespace CollatzConjecture.Row314B08FiveHeads
open Axis36OddGate (B N Agree)
open Axis36ReturnPrice (buyer)
open Row314B08SixArms (Y2 Y3)
open Row314B08GateFourInterior (BuyerExclusion)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
open Row314B08TwoPortTest (sameLine sameLine_sound)
set_option autoImplicit false
set_option maxHeartbeats 2000000

inductive LowerPort | selected | physical
inductive UpperPort | first | second | third

def lower : LowerPort → ℕ × ℕ
  | .selected => (666755975,1162261467)
  | .physical => (162021701675,282429536481)
def upper : UpperPort → ℕ × ℕ
  | .first => (6000803777,10460353203)
  | .second => (6000803770,10460353203)
  | .third => (54007233902,94143178827)
def val (a : ℕ × ℕ) (v : ℕ) := a.1 + a.2*v

theorem raw_lower (v : ℕ) : shortcutStep^[35] (buyer v) = val (lower .physical) v := by
  rw [show buyer v = 4789820051218+2^35*(243*v) by unfold buyer B; omega,
    shortcutIterate_add_pow,
    show shortcutStep^[35] 4789820051218 = 162021701675 by decide +kernel,
    show shortcutSlope 35 4789820051218 = 1162261467 by decide +kernel]
  change _ = 162021701675+282429536481*v
  omega

theorem raw_upper (v : ℕ) : shortcutStep^[35] (9*buyer v-1) = val (upper .second) v := by
  rw [show 9*buyer v-1 = 43108380460961+2^35*(2187*v) by unfold buyer B; omega,
    shortcutIterate_add_pow,
    show shortcutStep^[35] 43108380460961 = 6000803770 by decide +kernel,
    show shortcutSlope 35 43108380460961 = 4782969 by decide +kernel]
  change _ = 6000803770+10460353203*v
  omega

def test (h r : ℕ) (l : LowerPort) (u : UpperPort) : Bool :=
  sameLine h (val (lower l) r) (lower l).2 (val (upper u) r) (upper u).2

theorem meets {h r : ℕ} {l : LowerPort} {u : UpperPort} (hit : test h r l u = true)
    (k : ℕ) : ShortcutMeets (val (lower l) (r+2^h*k)) (val (upper u) (r+2^h*k)) := by
  have expand (a : ℕ × ℕ) : val a (r+2^h*k) = val a r + 2^h*(a.2*k) := by unfold val; ring
  refine ⟨h,h,?_⟩
  rw [expand,expand]
  exact sameLine_sound (show sameLine h (val (lower l) r) (lower l).2
    (val (upper u) r) (upper u).2 = true from hit) k

theorem original (v : ℕ) (l : LowerPort) (u : UpperPort)
    (hit : ShortcutMeets (val (lower l) v) (val (upper u) v))
    (excluded : BuyerExclusion) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (buyer v)) : Agree P (buyer v) := by
  obtain ⟨nl,ua,ub,uc⟩ := Row314B08SixArms.labels excluded v inv below
  have L : P (buyer v) ↔ P (val (lower l) v) := by
    cases l with
    | selected => exact nl
    | physical => exact (show ShortcutMeets (buyer v) (val (lower .physical) v) from ⟨35,0,raw_lower v⟩).label inv
  have U : P (9*buyer v-1) ↔ P (val (upper u) v) := by
    cases u with
    | first =>
      rw [show val (upper .first) v = 9*N v+2 by change 6000803777+10460353203*v = 9*(666755975+1162261467*v)+2; omega]
      exact ua
    | second =>
      exact (show ShortcutMeets (9*buyer v-1) (val (upper .second) v) from ⟨35,0,raw_upper v⟩).label inv
    | third =>
      rw [show val (upper .third) v = Y3 v by change 54007233902+94143178827*v = 81*(666755975+1162261467*v)-73; omega]
      exact uc
  exact L.trans ((hit.label inv).trans U.symm)

theorem every_lift {h r : ℕ} {l : LowerPort} {u : UpperPort} (hit : test h r l u = true)
    (k : ℕ) (excluded : BuyerExclusion) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (buyer (r+2^h*k))) : Agree P (buyer (r+2^h*k)) :=
  original _ l u (meets hit k) excluded inv below

#print axioms raw_lower
#print axioms raw_upper
#print axioms meets
#print axioms original
#print axioms every_lift
end CollatzConjecture.Row314B08FiveHeads
