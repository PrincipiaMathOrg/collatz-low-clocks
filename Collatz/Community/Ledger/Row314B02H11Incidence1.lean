import Collatz.Community.Ledger.Row314B02OddPaths
import Collatz.Community.Ledger.Row314Common34F22
import Collatz.Community.Ledger.Row314Common34F38

namespace CollatzConjecture.Row314B02H11Incidence1
open Row314B02OddPaths
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def buyer : Line := (29534867459330194,246512345193381888)

private def branch0 : Line := (29534867459330194,493024690386763776)

private theorem p0_0 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (242770152590423783,4052555153018976267) :=
  ordinary inv branch0 branch0 (242770152590423783,4052555153018976267) 35 (by decide +kernel)

private theorem p0_1 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (8991487132978661,150094635296999121) :=
  chain (p0_0 inv) (flip (purchased inv branch0 (30384902962,57982058496) (889201020149,14843406974976) (8991487132978661,150094635296999121) (242770152590423783,4052555153018976267) 70 CollatzConjecture.Row314Common34Coupons.wallet1226 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_2 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (2997162377659553,50031545098999707) :=
  chain (p0_1 inv) (purchased inv branch0 (36168500530,38654705664) (269790176187588,4503599627370496) (8991487132978661,150094635296999121) (2997162377659553,50031545098999707) 84 CollatzConjecture.Row314Common34Coupons.wallet716 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_3 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (2997162377659553,50031545098999707) :=
  ordinary inv branch0 (upper branch0) (2997162377659553,50031545098999707) 35 (by decide +kernel)

private theorem c0_0_1 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 0 1 :=
  closeLeaf inv (p0_2 inv) (p0_3 inv) 0 1 0 (2997162377659553,50031545098999707)
    (by decide +kernel) (by decide +kernel)

private theorem settle0 (u : ℕ) {P : ℕ → Prop} (inv : Inv P)
    (room : Room P branch0 u) : Q P (value branch0 u) := by
  have test := c0_0_1 inv u
  simp only [Nat.one_mul,Nat.zero_add] at test
  have eq := test room
  rw [upper_value branch0 (by decide +kernel)] at eq
  exact eq

private def branch1 : Line := (276047212652712082,493024690386763776)

private theorem p1_0 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (756349243033303972,1350851717672992089) :=
  ordinary inv branch1 branch1 (756349243033303972,1350851717672992089) 35 (by decide +kernel)

private theorem p1_1 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (28012934927159407,50031545098999707) :=
  chain (p1_0 inv) (flip (purchased inv branch1 (30384902962,57982058496) (8310904507637,14843406974976) (28012934927159407,50031545098999707) (756349243033303972,1350851717672992089) 70 CollatzConjecture.Row314Common34Coupons.wallet1226 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p1_2 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (84038804781478220,150094635296999121) :=
  chain (p1_1 inv) (purchased inv branch1 (36168500530,38654705664) (2521589989872836,4503599627370496) (28012934927159407,50031545098999707) (84038804781478220,150094635296999121) 84 CollatzConjecture.Row314Common34Coupons.wallet716 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p1_3 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (84038804781478220,150094635296999121) :=
  ordinary inv branch1 (upper branch1) (84038804781478220,150094635296999121) 35 (by decide +kernel)

private theorem c1_0_1 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 0 1 :=
  closeLeaf inv (p1_2 inv) (p1_3 inv) 0 1 0 (84038804781478220,150094635296999121)
    (by decide +kernel) (by decide +kernel)

private theorem settle1 (u : ℕ) {P : ℕ → Prop} (inv : Inv P)
    (room : Room P branch1 u) : Q P (value branch1 u) := by
  have test := c1_0_1 inv u
  simp only [Nat.one_mul,Nat.zero_add] at test
  have eq := test room
  rw [upper_value branch1 (by decide +kernel)] at eq
  exact eq

theorem at_price (j : ℕ) {P : ℕ → Prop} (inv : Inv P) (room : Room P buyer j) :
    Q P (value buyer j) := by
  obtain ⟨u,h | h⟩ : ∃ u : ℕ, j=2*u ∨ j=1+2*u := ⟨j/2,by omega⟩
  · have addr : value buyer j = value branch0 u := by unfold value buyer branch0; omega
    rcases room with ⟨price,below⟩
    rw [addr] at price below ⊢
    exact settle0 u inv ⟨price,below⟩
  · have addr : value buyer j = value branch1 u := by unfold value buyer branch1; omega
    rcases room with ⟨price,below⟩
    rw [addr] at price below ⊢
    exact settle1 u inv ⟨price,below⟩

#print axioms at_price
end CollatzConjecture.Row314B02H11Incidence1
