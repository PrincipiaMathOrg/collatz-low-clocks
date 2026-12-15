import Collatz.Community.Ledger.MixedEvenExponentHelpers
namespace CollatzConjecture.CofactoredEvenHelpers
open Function
open MixedEvenExponentHelpers (a)
open private minimum run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private upper_bound from Collatz.Community.Ledger.CommonRankIndependentWall
open private triple from Collatz.Community.Ledger.SeparateWalletWitness
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

def size (t v : ℕ) := 2^(a t)*v
def c (t v : ℕ) := 72*size t v-854

private theorem cut (t v j : ℕ) (hj : j≤a t) :
    size t v=2^j*(2^(a t-j)*v) := by
  unfold size;rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le hj]

private theorem lo9 (t v : ℕ) (pv : 0<v) :
    shortcutStep^[9] (c t v)=27*(2^(a t-6)*v)-5 := by
  let u:=2^(a t-6)*v
  have p : 0<u := Nat.mul_pos (Nat.two_pow_pos _) pv
  have f:=cut t v 6 (by unfold a;omega)
  change size t v=64*u at f
  rw [show c t v=3754+2^9*(9*(u-1)) by unfold c;omega,shortcutIterate_add_pow,
    show shortcutStep^[9] 3754=22 by decide,show shortcutSlope 9 3754=3 by decide]
  change 22+3*(9*(u-1))=27*u-5;omega

private theorem hi62 (t v : ℕ) (pv : 0<v) :
    shortcutStep^[62] (9*c t v-1)=3^35*(2^(a t-59)*v)-1 := by
  let u:=2^(a t-59)*v
  have p : 0<u := Nat.mul_pos (Nat.two_pow_pos _) pv
  have f:=cut t v 59 (by unfold a;omega)
  change size t v=576460752303423488*u at f
  let d : ℕ:=2^62*81-7687
  rw [show 9*c t v-1=d+2^62*(81*(u-1)) by unfold c d;omega,shortcutIterate_add_pow,
    show shortcutStep^[62] d=3^35-1 by decide +kernel,show shortcutSlope 62 d=3^31 by decide +kernel]
  change 3^35-1+3^31*(81*(u-1))=3^35*u-1;omega

private theorem hi_exit (t v : ℕ) (pv : 0<v) :
    shortcutStep^[a t+3] (9*c t v-1)=3^(a t-24)*v-1 := by
  have big : 770≤a t := by unfold a;omega
  conv_lhs => rw [show a t+3=(a t-59)+62 by omega,iterate_add_apply,hi62 _ _ pv,
    show 3^35*(2^(a t-59)*v)=2^(a t-59)*(3^35*v) by ring,
    run _ _ (Nat.mul_pos (by decide) pv),←Nat.mul_assoc,←pow_add,show a t-59+35=a t-24 by omega]

private theorem amplify {g : ℕ} (hg : 80≤g) : 1024*(8:ℕ)^g≤9^g := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hg
  have high:=Nat.pow_le_pow_left (by decide : (8:ℕ)≤9) d
  rw [pow_add,pow_add,←Nat.mul_assoc]
  exact Nat.mul_le_mul (by decide +kernel) high

private theorem lo_exit (t v : ℕ) (pv : 0<v) :
    let x:=shortcutStep^[a t+3] (c t v)
    let g:=(a t-6)/3
    c t v≤x ∧ x+1≤981*(9^g*v) := by
  let g:=(a t-6)/3
  let r:=(a t-6)%3
  let b:=2^r*v
  let y:=shortcutStep^[3*g+9] (c t v)
  let x:=shortcutStep^[a t+3] (c t v)
  have base : 770≤a t := by unfold a;omega
  have rem : r≤2 := by dsimp [r];omega
  have eq : a t-6=3*g+r := by dsimp [g,r];omega
  have sum : a t+3=r+(3*g+9) := by omega
  have p : 0<b := Nat.mul_pos (Nat.two_pow_pos _) pv
  have f : 2^(a t-6)*v=2^(3*g)*b := by rw [eq,pow_add,Nat.mul_assoc]
  have state : y=27*(9^g*b)-5 := by
    dsimp only [y];rw [iterate_add_apply,lo9 _ _ pv,f,
      show 27*(2^(3*g)*b)=2^(3*g)*(27*b) by ring,triple _ _ (by omega),
      show 9^g*(27*b)=27*(9^g*b) by ring]
  have shifted : shortcutStep^[r] y=x := by dsimp only [y,x];rw [←iterate_add_apply,←sum]
  have lo:=minimum y r
  have hi:=upper_bound y r
  rw [shifted] at lo hi
  have le4:=Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) rem)
  have le9:=Nat.mul_le_mul_right (y+1) (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) rem)
  have step:=Nat.mul_le_mul_right (x+1) (Nat.two_pow_pos r)
  have amp:=Nat.mul_le_mul_right b (amplify (g:=g) (by dsimp [g];omega))
  rw [Nat.mul_assoc] at amp
  have raw : size t v=64*(8^g*b) := by
    rw [cut t v 6 (by omega),f,pow_mul];rfl
  have pos8:=Nat.mul_pos (Nat.pow_pos (by decide : 0<(8:ℕ)) (n:=g)) p
  have small : b≤4*v := Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) rem)
  have cap:=Nat.mul_le_mul_left (9^g) small
  rw [show 9^g*(4*v)=4*(9^g*v) by ring] at cap
  change c t v≤x ∧ x+1≤981*(9^g*v)
  unfold c;omega

theorem inside (t v j : ℕ) (positive : 0<v) (bounded : v≤161)
    (lim : j ≤ max 768 (c t v).log2) :
    2<shortcutStep^[j] (c t v) ∧ c t v+288<196609*shortcutStep^[j] (c t v) ∧
    shortcutStep^[j] (c t v)≠shortcutStep^[j] (9*c t v-1) := by
  let L:=shortcutStep^[a t+3] (c t v)
  let U:=shortcutStep^[a t+3] (9*c t v-1)
  let g:=(a t-6)/3
  have big : 770≤a t := by unfold a;omega
  have amount : 128*(2:ℕ)^(a t)<2^(a t+15) := by rw [pow_add];have:=Nat.two_pow_pos (a t);omega
  have seed:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16≤a t by omega)
  have minv : 2^(a t)≤ size t v := by unfold size;exact Nat.le_mul_of_pos_right _ positive
  have maxv:=Nat.mul_le_mul_left ((2:ℕ)^(a t)) bounded
  have real : 100000<c t v := by unfold c;omega
  have log : (c t v).log2<a t+15 := by
    apply (Nat.log2_lt (by omega : c t v≠0)).mpr
    unfold c size;rw [pow_add];omega
  have endj : j≤a t+14 := by omega
  have f : 2^(a t+3)∣c t v+854 := by
    refine ⟨9*v,?_⟩;unfold c;rw [show 72*size t v-854+854=72*size t v by omega]
    unfold size;rw [pow_add];ring
  obtain ⟨grown,hi⟩:=lo_exit t v positive
  change c t v≤L at grown
  change L+1≤981*(9^g*v) at hi
  have floor : c t v≤2048*shortcutStep^[j] (c t v) := by
    by_cases early : j≤a t+3
    · have low:=ExactGateReflection.bound (by decide : 0<854) ((Nat.pow_dvd_pow 2 early).trans f)
      omega
    let d:=j-(a t+3)
    have dm : d≤11 := by dsimp [d];omega
    have sum : j=d+(a t+3) := by dsimp [d];omega
    have e : shortcutStep^[d] L=shortcutStep^[j] (c t v) := by dsimp only [L];rw [←iterate_add_apply,←sum]
    have low:=minimum L d;rw [e] at low
    have four:=Nat.mul_le_mul_right (shortcutStep^[j] (c t v)) (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) dm)
    omega
  have upper : U=3^(a t-24)*v-1 := hi_exit t v positive
  have exp : 2*g+20≤a t-24 := by dsimp [g];omega
  have gap:=Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) exp)
  rw [pow_add,pow_mul,show (3:ℕ)^2=9 by decide,show 9^g*3^20*v=3^20*(9^g*v) by ring] at gap
  have vp:=Nat.mul_pos (Nat.pow_pos (by decide : 0<(9:ℕ)) (n:=g)) positive
  have room : 3^11*(L+1)<U := by omega
  have z:=(upper_bound L 11).trans_lt (room.trans_le (minimum U 11))
  refine ⟨by omega,by omega,?_⟩
  intro hit
  have eq : shortcutStep^[a t+14] (c t v)=shortcutStep^[a t+14] (9*c t v-1) := by
    rw [show a t+14=(a t+14-j)+j by omega,iterate_add_apply _ _ j (c t v),iterate_add_apply _ _ j (9*c t v-1),hit]
  rw [show a t+14=11+(a t+3) by omega,iterate_add_apply _ 11 (a t+3) (c t v),iterate_add_apply _ 11 (a t+3) (9*c t v-1)] at eq
  change shortcutStep^[11] L=shortcutStep^[11] U at eq
  omega

#print axioms inside
end CollatzConjecture.CofactoredEvenHelpers
