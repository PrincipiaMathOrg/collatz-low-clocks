import Collatz.Community.Ledger.Row314JoinedBook
import Collatz.Community.Ledger.row314_h2_port_bank

namespace CollatzConjecture.Row314WideContacts
open Row314H2PortBank (Link)
open private affineMeet from Collatz.Community.Ledger.Row314SmallerTransfers
open private upper_value from Collatz.Ledger.TriplingLowerPositiveAffine
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

structure Pair where
  left : TriplingLowerAffineForm
  right : TriplingLowerAffineForm
  aligned : Bool
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ

def table : Fin 17 → Pair := ![
    ⟨⟨12352523410,15479341056⟩,⟨877410935954,1099511627776⟩,false,5,27,18,40⟩,
    ⟨⟨206780783005490,4503599627370496⟩,⟨727784541586,15850845241344⟩,false,52,28,30,6⟩,
    ⟨⟨116127545979324466,144115188075855872⟩,⟨3103731865800082,3851755393646592⟩,true,33,4,57,28⟩,
    ⟨⟨1373334930,2147483648⟩,⟨1019584,1594323⟩,true,31,0,31,0⟩,
    ⟨⟨4315105947026,8796093022208⟩,⟨7111075474,14495514624⟩,false,24,10,43,29⟩,
    ⟨⟨98228202898,137438953472⟩,⟨27347266,38263752⟩,false,37,3,34,0⟩,
    ⟨⟨892308516242,1099511627776⟩,⟨6281128594,7739670528⟩,true,27,4,40,17⟩,
    ⟨⟨21970,589824⟩,⟨39058,1048576⟩,true,4,8,16,20⟩,
    ⟨⟨65323945,1162261467⟩,⟨30898570962,549755813888⟩,true,0,39,0,39⟩,
    ⟨⟨2162840489362,5283615080448⟩,⟨7201336905490,17592186044416⟩,true,4,20,28,44⟩,
    ⟨⟨47454075932050,47552535724032⟩,⟨140446084676914,140737488355328⟩,true,4,23,28,47⟩,
    ⟨⟨7274195740306,10567230160896⟩,⟨1550078153246418,2251799813685248⟩,false,29,51,10,32⟩,
    ⟨⟨9707755851154,15850845241344⟩,⟨21548459329074,35184372088832⟩,false,4,21,28,45⟩,
    ⟨⟨16876152730,27894275208⟩,⟨21286691718866,35184372088832⟩,false,0,42,3,45⟩,
    ⟨⟨178304722,268435456⟩,⟨37611154,56623104⟩,true,18,11,28,21⟩,
    ⟨⟨327242898,536870912⟩,⟨184074130,301989888⟩,true,8,4,29,25⟩,
    ⟨⟨1141432806034,5642219814912⟩,⟨56942973339346,281474976710656⟩,true,4,35,17,48⟩]

private theorem clocks : ∀ i : Fin 17, let r := table i
    0 < r.left.seed ∧ 0 < r.right.seed ∧
    (if r.aligned then r.left.Joins r.right r.i r.j ∧ r.left.upper.Joins r.right.upper r.k r.l
      else r.left.Joins r.right.upper r.i r.j ∧ r.left.upper.Joins r.right r.k r.l) := by decide +kernel

/-- Both orbit contacts hold on the entire affine pair, with separate clocks on the two arms. -/
theorem link (i : Fin 17) (t : ℕ) : Link ((table i).left.value t) ((table i).right.value t) := by
  obtain ⟨x,y,eq⟩ := clocks i
  by_cases align : (table i).aligned=true
  · simp only [align,ite_true] at eq
    have hi := affineMeet eq.2 t
    rw [upper_value x,upper_value y] at hi
    exact Or.inl ⟨affineMeet eq.1 t,hi⟩
  simp only [align,ite_false] at eq
  have lo := affineMeet eq.1 t
  have hi := affineMeet eq.2 t
  rw [upper_value y] at lo
  rw [upper_value x] at hi
  exact Or.inr ⟨lo,hi⟩

structure Lift where
  pair : Fin 17
  offset : ℕ
  stride : ℕ

def lift : Fin 18 → Lift := ![
    ⟨0,8,9⟩,
    ⟨1,2,9⟩,
    ⟨2,0,9⟩,
    ⟨3,230,576⟩,
    ⟨4,4,9⟩,
    ⟨5,66,72⟩,
    ⟨6,2,9⟩,
    ⟨7,3621,177147⟩,
    ⟨8,11,576⟩,
    ⟨9,6,9⟩,
    ⟨10,0,9⟩,
    ⟨11,5,9⟩,
    ⟨12,8,9⟩,
    ⟨13,7,72⟩,
    ⟨14,4593,19683⟩,
    ⟨15,14384,19683⟩,
    ⟨7,3432,6561⟩,
    ⟨16,0,9⟩]

private theorem equations : ∀ i : Fin 18, let q := lift i
    let p := table q.pair
    let l := (Row314JoinedBook.charts i).1
    let r := (Row314JoinedBook.charts i).2
    Row314JoinedBook.base l 0 = p.left.seed+p.left.stride*q.offset ∧
    Row314JoinedBook.step l 0 = p.left.stride*q.stride ∧
    Row314JoinedBook.base r 0 = p.right.seed+p.right.stride*q.offset ∧
    Row314JoinedBook.step r 0 = p.right.stride*q.stride ∧ 9≤q.stride := by decide +kernel

/-- Each previous chart occupies a single congruence class of a broader contact pair. -/
theorem original (i : Fin 18) (t : ℕ) :
    Link (Row314JoinedBook.left i t) (Row314JoinedBook.right i t) := by
  obtain ⟨a,b,c,d,_⟩ := equations i
  let p := table (lift i).pair
  let z := (lift i).offset+(lift i).stride*t
  have l : Row314JoinedBook.left i t=p.left.value z := by
    change Row314JoinedBook.base _ 0+Row314JoinedBook.step _ 0*t=_
    unfold TriplingLowerAffineForm.value z p
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.add_assoc]
    exact congrArg₂ Nat.add a (congrArg (· * t) b)
  have r : Row314JoinedBook.right i t=p.right.value z := by
    change Row314JoinedBook.base _ 0+Row314JoinedBook.step _ 0*t=_
    unfold TriplingLowerAffineForm.value z p
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.add_assoc]
    exact congrArg₂ Nat.add c (congrArg (· * t) d)
  rw [l,r]
  exact link _ _

#print axioms link
#print axioms original
end CollatzConjecture.Row314WideContacts
