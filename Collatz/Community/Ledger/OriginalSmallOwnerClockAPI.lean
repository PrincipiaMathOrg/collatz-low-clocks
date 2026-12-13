import Collatz.Community.Ledger.OriginalPhysicalComponents
namespace CollatzConjecture.OriginalSmallOwnerClockAPI
open Function
def reaches : ℕ→ℕ→Bool
  | 0,x=>decide (x=1)
  | k+1,x=>if x=1 then true else reaches k (shortcutStep x)
theorem sound {k x : ℕ} (ok : reaches k x=true) : ReachesOne x :=by
  apply (reachesOne_iff_shortcut _).mpr
  induction k generalizing x with
  | zero=>exact ⟨0,of_decide_eq_true ok⟩
  | succ k ih=>
    by_cases one : x=1
    · exact ⟨0,one⟩
    rw [reaches,if_neg one] at ok
    obtain ⟨j,h⟩:=ih ok
    exact ⟨j+1,by rw [Function.iterate_succ_apply];exact h⟩
def left (i : ℕ) := 2098+2304*i
def check (i : ℕ) := reaches 263 (left i) && reaches 263 (9*left i-1)
def page (p : ℕ) := (List.range (min 32 (634-32*p))).all (fun i=>check (32*p+i))
theorem of_pages (all : ∀ j,j<20 → page j=true) {t : ℕ} (small : t<634) :
    ReachesOne (left t) ∧ ReachesOne (9*left t-1) :=by
  have n:=all (t/32) (by omega)
  have inside : t % 32 < min 32 (634-32*(t/32)) :=lt_min (by omega) (by omega)
  have v:=List.all_eq_true.mp n (t%32) (List.mem_range.mpr inside)
  rw [show 32*(t/32)+t%32=t by omega] at v
  exact ⟨sound (Bool.and_eq_true_iff.mp v).1,sound (Bool.and_eq_true_iff.mp v).2⟩
#print axioms of_pages
end CollatzConjecture.OriginalSmallOwnerClockAPI
