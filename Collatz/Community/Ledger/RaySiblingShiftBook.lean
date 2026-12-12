import Collatz.Community.Ledger.RaySiblingShift1
import Collatz.Community.Ledger.RaySiblingShift2
import Collatz.Community.Ledger.RaySiblingShift3

namespace CollatzConjecture.RaySiblingShift
open RaySiblingTicket (buyer Ready)
set_option maxRecDepth 80000
set_option maxHeartbeats 16000000

def book := page0 ++ page1 ++ page2 ++ page3

theorem size : book.length=1560 := by
  simp only [book,List.length_append,size0,size1,size2,size3]

theorem shifted (x : Checked) (z : ℕ) :
    let a:=x.val.1
    let s:=x.val.2.1
    let sh:=x.val.2.2
    let c:=a+s/2+s*z
    s%2=0 ∧ Ready (a+s/2) s ∧
      (if sh then c+44508322111496832 ≤ buyer z else c+800102886606 ≤ 2^30*buyer z) := by
  rcases x with ⟨⟨a,s,sh⟩,ready,even,bd⟩
  refine ⟨even,ready,?_⟩
  cases sh
  · change a+s/2+800102886606 ≤ 2^30*212069064178429714 ∧ s ≤ 2^30*346266997912240128 at bd
    change a+s/2+s*z+800102886606 ≤ 2^30*(212069064178429714+346266997912240128*z)
    rw [Nat.add_right_comm (a+s/2),Nat.mul_add,← Nat.mul_assoc]
    exact Nat.add_le_add bd.1 (Nat.mul_le_mul_right z bd.2)
  · change a+s/2+44508322111496832 ≤ 212069064178429714 ∧ s ≤ 346266997912240128 at bd
    change a+s/2+s*z+44508322111496832 ≤ 212069064178429714+346266997912240128*z
    rw [Nat.add_right_comm (a+s/2)]
    exact Nat.add_le_add bd.1 (Nat.mul_le_mul_right z bd.2)

theorem all_ready : ∀ x ∈ book, Ready (x.val.1+x.val.2.1/2) x.val.2.1 :=
  fun x _ => x.property.1

def margin (x : Checked) : ℕ :=
  (if x.val.2.2 then 212069064178429714 else 2^30*212069064178429714) -
  (x.val.1+x.val.2.1/2)

theorem attained :
    (book[10]?).map (fun x => (x.val.2.2,margin x)) = some (true,44508322111496832) ∧
    (book[525]?).map (fun x => (x.val.2.2,margin x)) = some (false,800102886606) := by
  decide +kernel

#print axioms attained
#print axioms all_ready
#print axioms shifted
#print axioms size
end CollatzConjecture.RaySiblingShift
