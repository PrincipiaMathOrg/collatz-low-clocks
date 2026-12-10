import Collatz.Community.Ledger.RegistryWeightTable
import Collatz.Community.Ledger.RegistryRowWordInjection
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy

/-! Canonical arithmetic signatures. Their sorted multiset determines
the sum of every integer weight on the accepted row occurrences. -/
namespace CollatzConjecture.RegistrySignatureAPI
open TriplingOneFamilySparseRequests RegistryWeightTable OneFamilyPaperRequestBounds
open TriplingMersenneSupport

def dyadic (r : RequestRay) := r.sourceStride.factorization 2
def bandLog (r : RequestRay) := r.parentStride.log2
def oddCount (r : RequestRay) := shortcutOddCount (dyadic r) r.sourceBase

def accepts (r : RequestRay) := (List.range (dyadic r+1)).all fun i => 
  decide (99*2^i ≤ 100*3^(shortcutOddCount i r.sourceBase))

def pack (a b o : ℕ) := 4096*a+64*b+o

def tag (r : RequestRay) : Option ℕ :=
  if accepts r then some (pack (dyadic r) (bandLog r) (oddCount r)) else none

def entryTag (e : Entry) := pack e.a e.b e.o

def valid (r : RequestRay) := decide (
  0<r.sourceStride ∧ 615 ≤ r.sourceBase ∧ dyadic r ≤ r.sourceBase.log2+1 ∧
  2^(bandLog r) ≤ r.parentStride ∧ bandLog r ≤ 48 ∧ dyadic r<64 ∧
  2^(dyadic r)*r.parentBase ≤ 2^(bandLog r)*r.sourceBase ∧
  2^(dyadic r)*r.parentStride ≤ 2^(bandLog r)*r.sourceStride)

def expanded := entries.flatMap fun e => List.replicate e.mult (entryTag e)

theorem sum_replicates (f : ℕ → ℕ) :
    (expanded.map f).sum=(entries.map fun e => e.mult*f (entryTag e)).sum := by
  unfold expanded
  generalize entries=xs
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem histogram_of_perm
    (perm : (paperRequests.tail.filterMap tag).Perm expanded) (f : ℕ → ℕ) :
    ((paperRequests.tail.filterMap tag).map f).sum=(entries.map fun e => e.mult*f (entryTag e)).sum :=
  ((perm.map f).sum_eq).trans (sum_replicates f)

theorem tag_injective {a b o a' b' o' : ℕ}
    (bsmall : b<64) (osmall : o<64) (bsmall' : b'<64) (osmall' : o'<64)
    (equal : pack a b o=pack a' b' o') : a=a' ∧ b=b' ∧ o=o' := by
  unfold pack at equal
  omega

end CollatzConjecture.RegistrySignatureAPI
