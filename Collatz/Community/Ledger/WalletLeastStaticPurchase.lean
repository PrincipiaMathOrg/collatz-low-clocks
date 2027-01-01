import Collatz.Community.Ledger.WalletLeastStaticPack
namespace CollatzConjecture.WalletLeastStaticPurchase
open WalletWholeCalledExit (Y O)
open WalletLeastStaticPack (package endpoint)
local notation "T" => shortcutStep
set_option exponentiation.threshold 1200
set_option maxHeartbeats 110000
set_option maxRecDepth 3000

theorem first {v U V t r:ℕ} (W:ℕ→ℕ)
    (stock:∀ s:ℕ,W (174211419538+220150628352*s)≤2^30*(174211419538+220150628352*s))
    (floor:O v≤W (O v)) (pos:0<V) (head:Y v+112=2^199*U) (shell:3^130*U=5+2^(240+t)*V)
    (meet:T^[r] (3^(239+t)*V-1)=T^[r] (3^(128+t)*V-1)) :
    WalletBoundedPaid.Bounded W (O v/288) ((465+t)+r) :=by
  let Z:=2^t*V
  have zp : 0<Z :=Nat.mul_pos (pow_pos (by decide) _) pos
  have sh : 3^130*U=5+2^240*Z :=by simpa only [Z,pow_add,Nat.mul_assoc] using shell
  obtain ⟨s,eq⟩:=WalletLeastStaticArithmetic.first zp sh
  let c:=174211419538+220150628352*s
  have cp : 0<c := Nat.lt_of_lt_of_le (by decide : 0<174211419538) (Nat.le_add_right _ _)
  have row : c%9=1 :=by change (174211419538+220150628352*s)%9=1;clear * - s;omega
  have cash:= (stock s).trans_lt ((WalletLeastStaticArithmetic.first_cash head sh eq).trans_le floor)
  obtain ⟨ownerL,ownerU⟩:= WalletStaticOwnerReference.owner head shell
  have alt : 3^15*c+54653182968762362=2^(221+t)*V :=by
    calc
      _=2^221*Z :=eq
      _=2^(221+t)*V :=by unfold Z;rw [pow_add,Nat.mul_assoc]
  have donorL:=WalletLeastStaticArms.first_lower (c:=c) (W:=Z) eq
  have donorU:=WalletLeastStaticArms.first_upper (c:=c) (V:=V) (t:=t) cp alt
  have high :=
    ((congrArg (T^[r]) (endpoint ownerU)).trans meet).trans
      (congrArg (T^[r]) (endpoint donorU)).symm
  exact package (v:=v) (c:=c) (a:=221) (b:=221) (t:=t) (r:=r)
    W cp row cash (ownerL.trans donorL.symm) (by decide) high (by decide)
#print axioms first

theorem unit {v U V t r:ℕ} (W:ℕ→ℕ)
    (stock:∀ s:ℕ,W (456942477106+463856467968*s)≤(456942477106+463856467968*s))
    (floor:O v≤W (O v)) (pos:0<V) (head:Y v+112=2^199*U) (shell:3^130*U=5+2^(240+t)*V)
    (meet:T^[r] (3^(239+t)*V-1)=T^[r] (3^(107+t)*V-1)) :
    WalletBoundedPaid.Bounded W (O v/288) ((465+t)+r) :=by
  let Z:=2^t*V
  have zp : 0<Z :=Nat.mul_pos (pow_pos (by decide) _) pos
  have sh : 3^130*U=5+2^240*Z :=by simpa only [Z,pow_add,Nat.mul_assoc] using shell
  obtain ⟨s,eq⟩:=WalletLeastStaticArithmetic.unit zp sh
  let c:=456942477106+463856467968*s
  have cp : 0<c := Nat.lt_of_lt_of_le (by decide : 0<456942477106) (Nat.le_add_right _ _)
  have row : c%9=1 :=by change (456942477106+463856467968*s)%9=1;clear * - s;omega
  have cash:= (stock s).trans_lt ((WalletLeastStaticArithmetic.unit_cash head sh eq).trans_le floor)
  obtain ⟨ownerL,ownerU⟩:= WalletStaticOwnerReference.owner head shell
  have alt : 3^16*c+9745786751631027858331214=2^(249+t)*V :=by
    calc
      _=2^249*Z :=eq
      _=2^(249+t)*V :=by unfold Z;rw [pow_add,Nat.mul_assoc]
  have donorL:=WalletLeastStaticArms.unit_lower (c:=c) (W:=Z) eq
  have donorU:=WalletLeastStaticArms.unit_upper (c:=c) (V:=V) (t:=t) cp alt
  have high :=
    ((congrArg (T^[r]) (endpoint ownerU)).trans meet).trans
      (congrArg (T^[r]) (endpoint donorU)).symm
  exact package (v:=v) (c:=c) (a:=249) (b:=249) (t:=t) (r:=r)
    W cp row cash (ownerL.trans donorL.symm) (by decide) high (by decide)
#print axioms unit
end CollatzConjecture.WalletLeastStaticPurchase
