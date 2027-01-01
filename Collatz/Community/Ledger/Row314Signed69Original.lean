import Collatz.Community.Ledger.Row314Signed69Guard
import Collatz.Community.Ledger.Row314Signed69ACarryPrice
import Collatz.Community.Ledger.Row314Signed69BCarryPrice
import Collatz.Community.Ledger.Row314Signed69CCarryPrice
import Collatz.Community.Ledger.Row314Signed69DCarryPrice
import Collatz.Community.Ledger.Row314Signed69ECarryPrice
import Collatz.Community.Ledger.Row314Signed69FCarryPrice
import Collatz.Community.Ledger.Row314Signed69GCarryPrice

namespace CollatzConjecture.Row314Signed69Original
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option autoImplicit false

theorem carryA (j : ℕ) {P : ℕ → Prop} (iv : Inv P)
    (below : Below old P (149084295688594+1283918464548864*j)) : Q P (149084295688594+1283918464548864*j) := by
  have address : Row314Signed69APaidCore.face j=Row314Signed69Guard.buyer (3949385+34012224*j) := by
    unfold Row314Signed69APaidCore.face Row314Signed69Guard.buyer Row314Signed69Guard.row Row314SignedTwoParentSection.atLine
    omega
  apply Row314Signed69ACarryPrice.funded j iv _ below
  rw [address]
  exact Row314Signed69Guard.unmarked _

theorem carryB (j : ℕ) {P : ℕ → Prop} (iv : Inv P)
    (below : Below old P (1005029938721170+3851755393646592*j)) : Q P (1005029938721170+3851755393646592*j) := by
  have address : Row314Signed69BPaidCore.face j=Row314Signed69Guard.buyer (26624201+102036672*j) := by
    unfold Row314Signed69BPaidCore.face Row314Signed69Guard.buyer Row314Signed69Guard.row Row314SignedTwoParentSection.atLine
    omega
  apply Row314Signed69BCarryPrice.funded j iv _ below
  rw [address]
  exact Row314Signed69Guard.unmarked _

theorem carryC (j : ℕ) {P : ℕ → Prop} (iv : Inv P)
    (below : Below old P (1710708054090871186+9983749980331966464*j)) : Q P (1710708054090871186+9983749980331966464*j) := by
  have address : Row314Signed69CPaidCore.face j=Row314Signed69Guard.buyer (45318287057+264479053824*j) := by
    unfold Row314Signed69CPaidCore.face Row314Signed69Guard.buyer Row314Signed69Guard.row Row314SignedTwoParentSection.atLine
    omega
  apply Row314Signed69CCarryPrice.funded j iv _ below
  rw [address]
  exact Row314Signed69Guard.unmarked _

theorem carryD (j : ℕ) {P : ℕ → Prop} (iv : Inv P)
    (below : Below old P (292838417441505440146+319479999370622926848*j)) : Q P (292838417441505440146+319479999370622926848*j) := by
  have address : Row314Signed69DPaidCore.face j=Row314Signed69Guard.buyer (7757568821417+8463329722368*j) := by
    unfold Row314Signed69DPaidCore.face Row314Signed69Guard.buyer Row314Signed69Guard.row Row314SignedTwoParentSection.atLine
    omega
  apply Row314Signed69DCarryPrice.funded j iv _ below
  rw [address]
  exact Row314Signed69Guard.unmarked _

theorem carryE (j : ℕ) {P : ℕ → Prop} (iv : Inv P)
    (below : Below old P (147425683963320758674+159739999685311463424*j)) : Q P (147425683963320758674+159739999685311463424*j) := by
  have address : Row314Signed69EPaidCore.face j=Row314Signed69Guard.buyer (3905446899290+4231664861184*j) := by
    unfold Row314Signed69EPaidCore.face Row314Signed69Guard.buyer Row314Signed69Guard.row Row314SignedTwoParentSection.atLine
    omega
  apply Row314Signed69ECarryPrice.funded j iv _ below
  rw [address]
  exact Row314Signed69Guard.unmarked _

theorem carryF (j : ℕ) {P : ℕ → Prop} (iv : Inv P)
    (below : Below old P (8910902742054891922+159739999685311463424*j)) : Q P (8910902742054891922+159739999685311463424*j) := by
  have address : Row314Signed69FPaidCore.face j=Row314Signed69Guard.buyer (236058307808+4231664861184*j) := by
    unfold Row314Signed69FPaidCore.face Row314Signed69Guard.buyer Row314Signed69Guard.row Row314SignedTwoParentSection.atLine
    omega
  apply Row314Signed69FCarryPrice.funded j iv _ below
  rw [address]
  exact Row314Signed69Guard.unmarked _

theorem carryG (j : ℕ) {P : ℕ → Prop} (iv : Inv P)
    (below : Below old P (9763044123945496978+19967499960663932928*j)) : Q P (9763044123945496978+19967499960663932928*j) := by
  have address : Row314Signed69GPaidCore.face j=Row314Signed69Guard.buyer (258632345304+528958107648*j) := by
    unfold Row314Signed69GPaidCore.face Row314Signed69Guard.buyer Row314Signed69Guard.row Row314SignedTwoParentSection.atLine
    omega
  apply Row314Signed69GCarryPrice.funded j iv _ below
  rw [address]
  exact Row314Signed69Guard.unmarked _

theorem original (t : ℕ) {P : ℕ → Prop} (iv : Inv P)
    (below : Below old P (3961234+37748736*t)) : Q P (3961234+37748736*t) :=
  Row314Signed69Guard.of_seven t iv below
    (fun j localBelow => carryA j iv localBelow)
    (fun j localBelow => carryB j iv localBelow)
    (fun j localBelow => carryC j iv localBelow)
    (fun j localBelow => carryD j iv localBelow)
    (fun j localBelow => carryE j iv localBelow)
    (fun j localBelow => carryF j iv localBelow)
    (fun j localBelow => carryG j iv localBelow)

#print axioms original
end CollatzConjecture.Row314Signed69Original
