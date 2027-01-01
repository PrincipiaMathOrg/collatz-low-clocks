import Collatz.Community.Ledger.Row314B02OddPaths
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor021

namespace CollatzConjecture.Row314B02H11Incidence11
open Row314B02OddPaths
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def buyer : Line := (361489440535138450,657366253849018368)

private def branch0 : Line := (361489440535138450,1314732507698036736)

private theorem p0_0 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (123806839999348894,450283905890997363) :=
  ordinary inv branch0 branch0 (123806839999348894,450283905890997363) 38 (by decide +kernel)

private theorem p0_1 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (3342784679982419969,12157665459056928801) :=
  chain (p0_0 inv) (purchased inv branch0 (48126808882,57982058496) (9674043128545,35184372088832) (123806839999348894,450283905890997363) (3342784679982419969,12157665459056928801) 76 CollatzConjecture.Row314Shared54Coupons.wallet319 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_2 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (13756315555483210,50031545098999707) :=
  chain (p0_1 inv) (flip (purchased inv branch0 (70029874,1207959552) (195899373353053,712483534798848) (13756315555483210,50031545098999707) (3342784679982419969,12157665459056928801) 70 CollatzConjecture.Row314Shared54Coupons.wallet49 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_3 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (13756315555483213,50031545098999707) :=
  chain (p0_2 inv) (flip (purchased inv branch0 (282956534578,309237645312) (4837021564272,17592186044416) (13756315555483213,50031545098999707) (13756315555483210,50031545098999707) 79 CollatzConjecture.Row314Shared54Coupons.wallet65 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_4 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (13756315555483211,50031545098999707) :=
  ordinary inv branch0 (upper branch0) (13756315555483211,50031545098999707) 38 (by decide +kernel)

private theorem p0_5 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (13756315555483213,50031545098999707) :=
  chain (p0_4 inv) (flip (purchased inv branch0 (37674436402,38654705664) (3714832561361598,13510798882111488) (13756315555483213,50031545098999707) (13756315555483211,50031545098999707) 84 CollatzConjecture.Row314Shared54Coupons.wallet3 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem c0_0_1 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 0 1 :=
  closeLeaf inv (p0_3 inv) (p0_5 inv) 0 1 0 (13756315555483213,50031545098999707)
    (by decide +kernel) (by decide +kernel)

private theorem settle0 (u : ℕ) {P : ℕ → Prop} (inv : Inv P)
    (room : Room P branch0 u) : Q P (value branch0 u) := by
  have test := c0_0_1 inv u
  simp only [Nat.one_mul,Nat.zero_add] at test
  have eq := test room
  rw [upper_value branch0 (by decide +kernel)] at eq
  exact eq

private def branch1 : Line := (1018855694384156818,1314732507698036736)

private theorem p1_0 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (1046846378834542727,1350851717672992089) :=
  ordinary inv branch1 branch1 (1046846378834542727,1350851717672992089) 38 (by decide +kernel)

private theorem p1_1 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (3140539136503628123,4052555153018976267) :=
  chain (p1_0 inv) (purchased inv branch1 (48126808882,57982058496) (27266229172961,35184372088832) (1046846378834542727,1350851717672992089) (3140539136503628123,4052555153018976267) 76 CollatzConjecture.Row314Shared54Coupons.wallet319 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p1_2 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (116316264314949191,150094635296999121) :=
  chain (p1_1 inv) (flip (purchased inv branch1 (70029874,1207959552) (552141140752477,712483534798848) (116316264314949191,150094635296999121) (3140539136503628123,4052555153018976267) 70 CollatzConjecture.Row314Shared54Coupons.wallet49 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p1_3 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (38772088104983066,50031545098999707) :=
  chain (p1_2 inv) (purchased inv branch1 (269733682,301989888) (70674066016317063,91197892454252544) (116316264314949191,150094635296999121) (38772088104983066,50031545098999707) 75 CollatzConjecture.Row314Shared54Coupons.wallet24 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p1_4 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (84794556685597962416,109418989131512359209) :=
  chain (p1_3 inv) (purchased inv branch1 (1460530,603979776) (11779011002719511,15199648742375424) (38772088104983066,50031545098999707) (84794556685597962416,109418989131512359209) 75 CollatzConjecture.Row314Shared54Coupons.wallet5 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p1_5 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (116316264314949194,150094635296999121) :=
  ordinary inv branch1 (upper branch1) (116316264314949194,150094635296999121) 38 (by decide +kernel)

private theorem p1_6 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (84794556685597962416,109418989131512359209) :=
  chain (p1_5 inv) (flip (purchased inv branch1 (5640606514,7247757312) (2617558000604335,3377699720527872) (84794556685597962416,109418989131512359209) (116316264314949194,150094635296999121) 78 CollatzConjecture.Row314Shared54Coupons.wallet524 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem c1_0_1 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 0 1 :=
  closeLeaf inv (p1_4 inv) (p1_6 inv) 0 1 0 (84794556685597962416,109418989131512359209)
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
end CollatzConjecture.Row314B02H11Incidence11
