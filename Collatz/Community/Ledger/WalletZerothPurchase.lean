import Collatz.Community.Ledger.WalletZerothArms
import Collatz.Community.Ledger.WalletZerothSource
import Collatz.Community.Ledger.WalletBoundedPaid
namespace CollatzConjecture.WalletZerothPurchase
open WalletWholeCalledExit (Y O)
open WalletZerothSource (C v)
open Row314CommonRank (parent)
local notation "T" => shortcutStep
set_option exponentiation.threshold 1200

theorem address (n : ℕ) : parent (O (v n)/288)=O (v n) :=by unfold parent O;omega

theorem unit_phase {n U:ℕ} (h:Y (v n)+112=2^199*U) : v n%64=3 :=by
  have z : (Y (v n)+112)%64=0 :=by
    rw [h, Nat.mul_mod]
    norm_num
  have hz : ((2416530168341%64+(2541865828329%64*(v n%64))%64)%64+112%64)%64=0 :=by
    change (2416530168341+2541865828329*v n+112)%64=0 at z
    rw [Nat.add_mod (2416530168341+2541865828329*v n) 112,
      Nat.add_mod 2416530168341 (2541865828329*v n),Nat.mul_mod 2541865828329 (v n)] at z
    exact z
  have tab : ∀ r:Fin 64, ((2416530168341%64+(2541865828329%64*(r.val))%64)%64+112%64)%64=0 → r.val=3 :=
    by decide +kernel
  exact tab ⟨v n%64,Nat.mod_lt _ (by decide)⟩ hz

theorem bounded {n U V t : ℕ} (W : ℕ→ℕ)
    (paid : W (C n)≤C n) (floor : O (v n)≤W (O (v n)))
    (head : Y (v n)+112=2^199*U) (shell : 3^130*U=5+2^(240+t)*V) :
    WalletBoundedPaid.Bounded W (O (v n)/288) (504+t) :=by
  let Z:=2^t*V
  have sh : 3^130*U=5+2^240*Z :=by simpa only [Z,pow_add,Nat.mul_assoc] using shell
  have line : 3^175*C n+WalletZerothSource.offset=2^504*Z :=by
    calc
      _=2^264*(2^240*Z) := WalletZerothSource.raw head sh
      _=2^504*Z :=by rw [←Nat.mul_assoc] <;> rfl
  have alt : 3^175*C n+WalletZerothSource.offset=2^(504+t)*V :=by
    calc
      _=2^504*Z := line
      _=2^(504+t)*V :=by unfold Z;rw [pow_add,Nat.mul_assoc]
  obtain ⟨lo,up⟩:=WalletStaticOwnerReference.owner head shell
  have dl:=WalletZerothArms.paid_lower (c:=C n) (W:=Z) line
  have du:=WalletZerothArms.paid_upper (c:=C n) (V:=V) (t:=t) (WalletZerothSource.pos n) alt
  have loeq:=lo.trans dl.symm
  have upeq:=Nat.add_right_cancel (up.trans du.symm)
  have h465:465≤504+t:=le_trans (by decide : 465≤504) (Nat.le_add_right 504 t)
  have h465t:=Nat.add_le_add_right (by decide : 465≤504) t
  apply Or.inr;apply Or.inr;apply Or.inl
  rw [address]
  exact ⟨C n,WalletZerothSource.pos n,WalletZerothSource.row n,
    paid.trans_lt ((WalletZerothSource.price n).trans_le floor),
    ⟨465,h465,504,Nat.le_add_right 504 t,loeq⟩,⟨465+t,h465t,504+t,le_rfl,upeq⟩⟩
#print axioms bounded
end CollatzConjecture.WalletZerothPurchase
