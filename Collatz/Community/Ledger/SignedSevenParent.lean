import Collatz.Community.Ledger.SignedSevenBlocks
import Collatz.Community.Ledger.SignedSevenPrefix
import Collatz.Community.Ledger.FourthCofinalGeometry
import Collatz.Community.Ledger.CommonRankNegativeCentre
namespace CollatzConjecture.SignedSevenParent
open Function
open FourthCofinalGeometry (gate parent)
open private minimum from Collatz.Community.Ledger.CommonRankNegativeCentre
set_option exponentiation.threshold 1200
set_option maxRecDepth 64000
set_option maxHeartbeats 3000000

def blocks (t : ℕ) := 150+18*t
def coeff : ℕ:=3^166*SignedSevenPrefix.K

theorem coordinates (t : ℕ) : gate t=1584*2^336*8^blocks t-4310 ∧ parent t=SignedSevenPrefix.D (8^blocks t) := by
  have h : FourthCofinalGeometry.height t=216+3*blocks t := by unfold FourthCofinalGeometry.height blocks;omega
  have lo : gate t=1584*2^336*8^blocks t-4310 := by
    unfold gate FourthCofinalPrefix.D
    rw [h,pow_add,pow_mul]
    change 1584*2^120*(2^216*8^blocks t)-4310=1584*2^336*8^blocks t-4310
    omega
  refine ⟨lo,?_⟩
  unfold parent;rw [lo];unfold SignedSevenPrefix.D SignedSevenPrefix.K
  have p : 0<(8:ℕ)^blocks t:=pow_pos (by decide) _
  omega

theorem collides (t : ℕ) : shortcutStep^[16] (parent t)=shortcutStep^[16] (9*parent t-1) := by
  let b:=parent t
  have phase : b%65536=9819 := by
    change parent t%65536=9819
    rw [(coordinates t).2]
    have pos : 0<(8:ℕ)^blocks t := pow_pos (by decide) _
    unfold SignedSevenPrefix.D SignedSevenPrefix.K;omega
  let z:=b/65536
  have eq : b=9819+2^16*z := by unfold z;omega
  have hi : 9*b-1=88370+2^16*(9*z) := by rw [eq];omega
  change shortcutStep^[16] b=shortcutStep^[16] (9*b-1)
  rw [hi,eq,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[16] 9819=8849 by decide +kernel,
      show shortcutStep^[16] 88370=8849 by decide +kernel,
      show shortcutSlope 16 9819=59049 by decide +kernel,
      show shortcutSlope 16 88370=6561 by decide +kernel]
  omega

private theorem margin (w : ℕ) : 2^75*(1584*2^336*8^(402+w))+196609*7 <
    196609*(9^(402+w)*coeff) := by
  induction w with
  | zero=>decide +kernel
  | succ w ih=>
    rw [show 402+(w+1)=(402+w)+1 by omega,pow_succ,pow_succ]
    unfold coeff SignedSevenPrefix.K at ih ⊢;omega

theorem lower (t j : ℕ) (late : 14≤t) (lim : j≤ max 768 (parent t).log2) :
    gate t<196609*shortcutStep^[j] (parent t) := by
  let m:=blocks t
  let v:=(8:ℕ)^m
  have pv : 0<v := pow_pos (by decide) _
  obtain ⟨dg,db⟩:=coordinates t
  change gate t=1584*2^336*v-4310 at dg
  change parent t=SignedSevenPrefix.D v at db
  by_cases early : j≤336
  · rw [db];have f:=SignedSevenPrefix.first v j pv early;omega
  have a : 402≤ m := by unfold m blocks;omega
  have loglim : (parent t).log2<336+3*m+75 := by
    have num : 0<parent t := by rw [db];unfold SignedSevenPrefix.D SignedSevenPrefix.K;omega
    apply (Nat.log2_lt (by omega : parent t≠0)).mpr
    rw [db,pow_add,pow_add,pow_mul];unfold SignedSevenPrefix.D SignedSevenPrefix.K
    change 23698162860765431943168*2^336*v-64481743642613012421029<2^336*v*2^75
    omega
  have exitAt : shortcutStep^[336] (parent t)=8^m*coeff-7 := by
    rw [db,SignedSevenPrefix.exitAt v pv]
    unfold coeff v;apply congrArg (fun x : ℕ=>x-7);ring
  let k:=j-336
  have jk : j=k+336 := by unfold k;omega
  rw [jk,iterate_add_apply,exitAt]
  obtain ⟨ex,floor⟩:=SignedSevenBlocks.blocks m coeff (by decide +kernel)
  by_cases pre : k≤3*m
  · have f:=floor k pre
    change 3*(v*coeff)≤4*(shortcutStep^[k] (8^m*coeff-7)+7) at f
    generalize shortcutStep^[k] (8^m*coeff-7)=x at f ⊢
    unfold coeff SignedSevenPrefix.K at f
    omega
  let r:=k-3*m
  have kr : k=r+3*m := by unfold r;omega
  have small : r≤75 := by unfold r k;omega
  rw [kr,iterate_add_apply,ex]
  have minx:=minimum (9^m*coeff-7) r
  have bnd:=Nat.mul_le_mul_right (shortcutStep^[r] (9^m*coeff-7)) (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) small)
  have w:=margin (m-402)
  rw [show 402+(m-402)=m by omega] at w
  change 2^75*(1584*2^336*v)+196609*7<196609*(9^m*coeff) at w
  omega
#print axioms lower
#print axioms collides
end CollatzConjecture.SignedSevenParent
