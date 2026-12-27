import Collatz.Community.Ledger.Lower16SiblingPaths
namespace CollatzConjecture.Lower16ThreePaths
open Lower16SiblingPaths (B D F)
open NativeUpperPathAPI (Form value upper check Wallet Q)
set_option maxRecDepth 35000
set_option maxHeartbeats 7000000
def G : Form := ⟨2193284489633362,5066549580791808,49⟩
def pool : Array Form := #[D,F,G]

theorem transfer {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {r h : ℕ} {path : List ℕ}
    (ok : check pool r h (upper B) B path=true) (z : ℕ)
    (d : Q P (value D (r+2^h*z))) (f : Q P (value F (r+2^h*z))) (g : Q P (value G (r+2^h*z))) :
    Q P (value B (r+2^h*z)) :=by
  have wallet : Wallet pool P (r+2^h*z) :=by
    intro i
    have bound : i.val<3 :=i.isLt
    interval_cases pos : i.val
    · have eq : i=⟨0,by decide⟩:=Fin.ext pos
      subst i;exact ⟨by decide,d⟩
    · have eq : i=⟨1,by decide⟩:=Fin.ext pos
      subst i;exact ⟨by decide,f⟩
    · have eq : i=⟨2,by decide⟩:=Fin.ext pos
      subst i;exact ⟨by decide,g⟩
  have got:=NativeUpperPathAPI.chain inv ok z wallet
  rw [NativeUpperPathAPI.upper_value (f:=B) (by decide)] at got
  exact got

theorem single : check pool 69280 19 (upper B) B [4]=true :=by decide +kernel
theorem triple : check pool 23184 20 (upper B) B [4,3,1]=true :=by decide +kernel
theorem no_pair : Lower16SiblingPaths.accepts 23184 20=false :=by decide +kernel
#print axioms transfer
#print axioms single
#print axioms triple
#print axioms no_pair
end CollatzConjecture.Lower16ThreePaths
