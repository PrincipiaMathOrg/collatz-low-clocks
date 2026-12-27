import Collatz.Community.Ledger.NativeUpperPathAPI
namespace CollatzConjecture.Lower16SiblingPaths
open NativeUpperPathAPI (Form value upper check Wallet Q)
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def B : Form := ⟨2223208050643090,5135673858195456,30⟩
def D : Form := ⟨2193284489633938,5066549580791808,49⟩
def F : Form := ⟨274160561204242,633318697598976,46⟩
def pool : Array Form := #[D,F]
def paths : List (List ℕ) := [[],[0],[1],[2],[3],[0,2],[0,3],[1,2],[1,3],[2,0],[2,1],[3,0],[3,1]]
def accepts (r h : ℕ) := paths.any (check pool r h (upper B) B)
theorem transfer {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {r h : ℕ}
    (ok : accepts r h=true) (z : ℕ) (left : Q P (value D (r+2^h*z))) (right : Q P (value F (r+2^h*z))) :
    Q P (value B (r+2^h*z)) :=by
  obtain ⟨path,_,step⟩:=List.any_eq_true.mp ok
  have wallet : Wallet pool P (r+2^h*z) :=by
    intro i
    have bound : i.val<2:=i.isLt
    interval_cases pos : i.val
    · have eq : i=⟨0,by decide⟩:=Fin.ext pos
      subst i
      exact ⟨by decide,left⟩
    · have eq : i=⟨1,by decide⟩:=Fin.ext pos
      subst i
      exact ⟨by decide,right⟩
  have got:=NativeUpperPathAPI.chain inv step z wallet
  rw [NativeUpperPathAPI.upper_value (f:=B) (by decide)] at got
  exact got
theorem first : accepts 147 10=true :=by decide +kernel
theorem ordinary_misses : check pool 147 10 (upper B) B []=false :=by decide +kernel
#print axioms transfer
#print axioms first
#print axioms ordinary_misses
end CollatzConjecture.Lower16SiblingPaths
