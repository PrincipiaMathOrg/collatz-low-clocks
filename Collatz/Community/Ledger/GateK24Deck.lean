import Collatz.Community.Ledger.Row314Axis40Price
/-! # Permit deck for the gate-ray k24 helper tables

`Axis40Deck.choose` with entries 213 through 230 replaced by 18 interior permits that the k24 helper tables need and
the axis-40 deck lacks (none of the k24 helpers needs the replaced entries). Each new permit is a landed
interior book path (`Row314JointInteriorCore.PathData`) at the receipt index, with its proposed form checked
by `Row314CycleDeck.inside` (`Low` and `Align` with the receipt gate form). -/

namespace CollatzConjecture.GateK24Deck
open Row314CycleDeck (Permit inside)
open Row314PositiveFloor (Ticket)
open ThreeHeightSixGateCertificates (value)

set_option maxRecDepth 90000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 4096

def k213 : Permit := inside .b124416_79026Path 11 ⟨2983142368306,4696546738176⟩ (by decide +kernel) (by decide +kernel)
def k214 : Permit := inside .b41472_1714Path 4 ⟨776544551218,18786186952704⟩ (by decide +kernel) (by decide +kernel)
def k215 : Permit := inside .b124416_9906Path 7 ⟨1682773650226,21134460321792⟩ (by decide +kernel) (by decide +kernel)
def k216 : Permit := inside .b124416_6322Path 11 ⟨1272844357426,25048249270272⟩ (by decide +kernel) (by decide +kernel)
def k217 : Permit := inside .b41472_1714Path 7 ⟨1965628426546,47552535724032⟩ (by decide +kernel) (by decide +kernel)
def k218 : Permit := inside .b124416_79026Path 13 ⟨50969784058930,80244904034304⟩ (by decide +kernel) (by decide +kernel)
def k219 : Permit := inside .b41472_17586Path 2 ⟨35848440483634,84537841287168⟩ (by decide +kernel) (by decide +kernel)
def k220 : Permit := inside .b124416_49842Path 12 ⟨45155597591602,112717121716224⟩ (by decide +kernel) (by decide +kernel)
def k221 : Permit := inside .b4608_1202Path 10 ⟨37221138454834,142657607172096⟩ (by decide +kernel) (by decide +kernel)
def k222 : Permit := inside .b4608_1202Path 11 ⟨44113941872434,169075682574336⟩ (by decide +kernel) (by decide +kernel)
def k223 : Permit := inside .b41472_15538Path 12 ⟨63347479612210,169075682574336⟩ (by decide +kernel) (by decide +kernel)
def k224 : Permit := inside .b124416_37554Path 9 ⟨64590624239410,213986410758144⟩ (by decide +kernel) (by decide +kernel)
def k225 : Permit := inside .b41472_15538Path 14 ⟨84463306149682,225434243432448⟩ (by decide +kernel) (by decide +kernel)
def k226 : Permit := inside .b124416_37554Path 10 ⟨145328904538930,481469424205824⟩ (by decide +kernel) (by decide +kernel)
def k227 : Permit := inside .b41472_17586Path 3 ⟨241976973265714,570630428688384⟩ (by decide +kernel) (by decide +kernel)
def k228 : Permit := inside .b124416_37554Path 8 ⟨229655552850226,760840571584512⟩ (by decide +kernel) (by decide +kernel)
def k229 : Permit := inside .b124416_79026Path 12 ⟨644358751554610,1014454095446016⟩ (by decide +kernel) (by decide +kernel)
def k230 : Permit := inside .b41472_17586Path 4 ⟨430181285805874,1014454095446016⟩ (by decide +kernel) (by decide +kernel)

/-- Entries 213 through 230 are the permits above; every other entry is `Axis40Deck.choose`. -/
def choose (i : ℕ) : Permit :=
  if i < 213 then Axis40Deck.choose i else
  if 231 ≤ i then Axis40Deck.choose i else
  if i < 222 then
    if i < 218 then
      if i < 216 then
        if i < 215 then
          if i < 214 then
            k213
          else
            k214
        else
          k215
      else
        if i < 217 then
          k216
        else
          k217
    else
      if i < 220 then
        if i < 219 then
          k218
        else
          k219
      else
        if i < 221 then
          k220
        else
          k221
  else
    if i < 227 then
      if i < 225 then
        if i < 224 then
          if i < 223 then
            k222
          else
            k223
        else
          k224
      else
        if i < 226 then
          k225
        else
          k226
    else
      if i < 229 then
        if i < 228 then
          k227
        else
          k228
      else
        if i < 230 then
          k229
        else
          k230

theorem paid (i t : ℕ) : Ticket (value (choose i).form t) := (choose i).paid t

#print axioms paid
end CollatzConjecture.GateK24Deck
