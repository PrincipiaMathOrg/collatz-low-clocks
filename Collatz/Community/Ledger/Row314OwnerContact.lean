import Collatz.Community.Ledger.Lower16DutyEndpoints
import Collatz.Community.Ledger.Lower16SiblingPrice
import Collatz.Community.Ledger.Row314FloorTable

namespace CollatzConjecture.Row314OwnerContact
open Lower16SiblingPrice (O)
open Lower16DutyEndpoints (z)
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open Row314PositiveFloor (Ticket)
open Row314SmallerTransfers (Meets)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 60000
set_option maxHeartbeats 12500000
set_option exponentiation.threshold 8192

theorem contact {x y : Form} {i j : ℕ} (prec : 2^i ∣ x.slope) (prec' : 2^j ∣ y.slope)
    (eq : endpoint x i=endpoint y j) (n : ℕ) : Meets (value x n) (value y n) :=
  ⟨i,j,by rw [endpoint_value x i n prec,endpoint_value y j n prec',eq]⟩

abbrev r := 20270315103255225703787357059454088
abbrev v := 480558436748634227135
abbrev C (w : ℕ) := 35092661554+2^112*(9*w)
def f : Form := ⟨74868705680419485582949759661181719546538005888053042,
  153422595880448864741350018999224526271401174631448576⟩
def g : Form := ⟨22456818553251070461968220639952110858601473811527206194,
  46019005756060253668579986775065619341853848225850589184⟩

abbrev plan : Form := ⟨35092661554,2^112*9⟩

theorem ticket (w : ℕ) : Ticket (C w) := by
  have p := Row314FloorTable.paired (x:=plan)
    (g:=Row314JointCheap.book729_76[0]'(by decide +kernel))
    (e:=Row314FootRank.b243_130[8]'(by decide +kernel))
    .of729_76 (List.getElem_mem (by decide +kernel))
    .of243_130 (List.getElem_mem (by decide +kernel))
    ⟨7436,2^93⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) w
  simpa only [plan,value,C,Nat.mul_assoc] using p

theorem meet_low : endpoint f 164=endpoint g 112 := by decide +kernel
theorem meet_high : endpoint (upper f) 164=endpoint (upper g) 112 := by decide +kernel

theorem both (n : ℕ) : Meets (value f n) (value g n) ∧
    Meets (9*value f n-1) (9*value g n-1) := by
  rw [←upper_value f n (by decide +kernel),←upper_value g n (by decide +kernel)]
  exact ⟨contact (x:=f) (y:=g) (i:=164) (j:=112) (by decide +kernel)
    (by decide +kernel) meet_low n,
    contact (x:=upper f) (y:=upper g) (i:=164) (j:=112) (by decide +kernel)
    (by decide +kernel) meet_high n⟩

theorem payment (n : ℕ) :
    ∃ c, Ticket c ∧ c < 2^65*O (z (r+2^115*n)) ∧
      Meets (O (z (r+2^115*n))) c ∧ Meets (9*O (z (r+2^115*n))-1) (9*c-1) := by
  have addr : O (z (r+2^115*n))=value f n := by dsimp [O,z,r,value,f];omega
  have cost : value g n=C (v+3^44*n) := by dsimp [g,v,C,value];omega
  rw [addr]
  refine ⟨value g n,?_,?_,both n⟩
  · rw [cost];exact ticket _
  dsimp [value,f,g];omega

#print axioms ticket
#print axioms meet_low
#print axioms meet_high
#print axioms both
#print axioms payment
end CollatzConjecture.Row314OwnerContact
