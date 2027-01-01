import Collatz.Community.Ledger.Lower16OwnerFirstPage0
import Collatz.Community.Ledger.Lower16OwnerFirstPage1
namespace CollatzConjecture.Lower16OwnerFirstBook
open Lower16OwnerOldPaid (Purchases Cell z)
open Lower16SiblingPrice (O stock)
open Row314CommonRank (Guard parent Paid)
open Lower16OwnerFirstPage0
open Lower16OwnerFirstPage1
def cells : List Cell:=[c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31]
def covered (w : ℕ) := cells.any fun c=>decide (c.r≤w ∧ w%c.p=c.r ∧ c.r<c.p)
theorem sound {w h L : ℕ} (hit : covered w=true) (owner : parent h=O w) (guard : Guard h) : Paid (stock L) h :=by
  obtain ⟨c,mem,used⟩:=List.any_eq_true.mp hit
  obtain ⟨_,address,small⟩:=of_decide_eq_true used
  have eq : w=z c (w/c.p) :=by
    unfold z
    rw [←address,Nat.mod_add_div]
  have go : Purchases c :=by
    simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact purchase0
    · exact purchase1
    · exact purchase2
    · exact purchase3
    · exact purchase4
    · exact purchase5
    · exact purchase6
    · exact purchase7
    · exact purchase8
    · exact purchase9
    · exact purchase10
    · exact purchase11
    · exact purchase12
    · exact purchase13
    · exact purchase14
    · exact purchase15
    · exact purchase16
    · exact purchase17
    · exact purchase18
    · exact purchase19
    · exact purchase20
    · exact purchase21
    · exact purchase22
    · exact purchase23
    · exact purchase24
    · exact purchase25
    · exact purchase26
    · exact purchase27
    · exact purchase28
    · exact purchase29
    · exact purchase30
    · exact purchase31
  exact go _ (owner.trans (congrArg O eq)) guard
#print axioms sound
end CollatzConjecture.Lower16OwnerFirstBook
