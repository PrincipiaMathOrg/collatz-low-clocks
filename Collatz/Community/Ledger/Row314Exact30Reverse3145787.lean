import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Floor000

namespace CollatzConjecture.Row314Exact30Reverse3145787
open Row314Common13TicketData (Entry)
open Row314Common13WalletAffine (Ray Registered)
open Row314Exact30RegisteredPages (valid verified pair)
open Row314Exact30OriginalClient (source)
open Row314RunOneSourceOriginalClient (Witness)

private def upper : Entry := ⟨16190, 59049, 0, 1, 2, 200207615341375379171590766629426, 730166745731460135262101046296576, 1, false, 42, 106, 2, 0⟩
private def upperPrice : Ray := ⟨372019762, 1207959552, 1⟩

private theorem upperRegistered : Registered upperPrice := by
  intro j
  simpa only [upperPrice, Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j

private theorem upperChecked : valid upperPrice upper = true := by decide +kernel

private def lower : Entry := ⟨134288, 177147, 0, 1, 1, 553513702268098549898348125186450, 730166745731460135262101046296576, 1073741824, false, 42, 106, 0, 0⟩
private def lowerPrice : Ray := ⟨9132796306, 38654705664, (2^30)⟩

private theorem lowerRegistered : Registered lowerPrice := by
  intro j
  simpa only [lowerPrice, Row314Common13WalletAffine.val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry187 j

private theorem lowerChecked : valid lowerPrice lower = true := by decide +kernel

/-- The intersection of the two licensed ternary progressions, with arbitrary natural cofactor. -/
theorem intersection (n : ℕ) : Witness (source (134288+177147*n)) :=
  pair (verified upperRegistered upperChecked) (verified lowerRegistered lowerChecked)
    ⟨2, 3, by decide, by decide⟩
    ⟨0, 1, by decide, by decide⟩
    (by decide) (by decide) n

/-- The native row-30 arm needed on the common 3017213 modulo 4782969 progression. -/
theorem cofactor (k : ℕ) : Witness (source (3145787+4782969*k)) := by
  rw [show 3145787+4782969*k = 134288+177147*(17+27*k) by ring]
  exact intersection _

#print axioms upperChecked
#print axioms lowerChecked
#print axioms intersection
#print axioms cofactor
end CollatzConjecture.Row314Exact30Reverse3145787
