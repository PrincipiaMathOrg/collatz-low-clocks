import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314OriginalTernaryCover

namespace CollatzConjecture.Row314Shared32DirectSections
open Row314Shared32DirectBook (Price Entry check Span span)
open Row314OriginalTernaryCover (Grant Cover Applies)
open Row314DirectAffineCoupons (Bought val)

def offer (e : Entry) : Grant := ⟨e.r,e.m,fun _ => true⟩

def lookup (es : Array Entry) (i : Nat) : Option Grant :=
  if hi : i < es.size then some (offer es[i]) else none

theorem section_paid {prices : Array Price} {es : Array Entry} {r m : Nat} (tree : Cover)
    (paths : ∀ i : Fin es.size, check prices es[i.val] = true)
    (covered : tree.check (lookup es) 0 r m = true) : Span r m := by
  intro k
  apply tree.useTickets (paid := fun n => Bought (val Row314Shared32DirectBook.source n)) covered _ k
  intro i g n found valid
  by_cases hi : i < es.size
  · have eg : offer es[i] = g := by simpa only [lookup, dif_pos hi, Option.some.injEq] using found
    subst g
    have phase : n % es[i].m = es[i].r := valid.2.2
    have repr : es[i].r + es[i].m * (n / es[i].m) = n := by
      rw [← phase]
      exact Nat.mod_add_div _ _
    rw [← repr]
    exact span (paths ⟨i,hi⟩) _
  · simp [lookup,hi] at found

#print axioms section_paid
end CollatzConjecture.Row314Shared32DirectSections
