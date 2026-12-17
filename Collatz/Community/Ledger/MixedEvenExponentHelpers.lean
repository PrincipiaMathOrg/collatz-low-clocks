import Collatz.Community.Ledger.SeparateWalletWitness
import Collatz.Community.Ledger.CommonRankIndependentWall
import Collatz.Community.Ledger.ExactGateReflection
namespace CollatzConjecture.MixedEvenExponentHelpers
open Function
open private minimum run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private upper_bound from Collatz.Community.Ledger.CommonRankIndependentWall
open private triple from Collatz.Community.Ledger.SeparateWalletWitness
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000

def a (t : ℕ) := 770+2*t
def B (t : ℕ) := 2^(a t)-12
def c (t : ℕ) := 72*2^(a t)-854
private theorem factor (t j : ℕ) (h : j ≤ a t) :
    (2:ℕ)^(a t)=2^j*2^(a t-j) := by rw [←pow_add,Nat.add_sub_of_le h]

theorem named (t : ℕ) : c t=10+288*(B t/4) := by
  have f:=factor t 2 (by unfold a;omega)
  have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 12 ≤ a t by unfold a;omega)
  unfold c B;change 2^(a t)=4*_ at f;omega

theorem lower9 (t : ℕ) : shortcutStep^[9] (c t)=27*2^(a t-6)-5 := by
  let u:=(2:ℕ)^(a t-6)
  have p : 0<u := Nat.two_pow_pos _
  have f:=factor t 6 (by unfold a;omega)
  change 2^(a t)=64*u at f
  have eq : c t=3754+2^9*(9*(u-1)) := by unfold c;omega
  rw [eq,shortcutIterate_add_pow,show shortcutStep^[9] 3754=22 by decide +kernel,
    show shortcutSlope 9 3754=3 by decide +kernel]
  change 22+3*(9*(u-1))=27*u-5;omega

theorem upper62 (t : ℕ) : shortcutStep^[62] (9*c t-1)=3^35*2^(a t-59)-1 := by
  let u:=(2:ℕ)^(a t-59)
  have p : 0<u := Nat.two_pow_pos _
  have f:=factor t 59 (by unfold a;omega)
  change 2^(a t)=576460752303423488*u at f
  let d : ℕ:=2^62*81-7687
  have eq : 9*c t-1=d+2^62*(81*(u-1)) := by unfold c d;omega
  rw [eq,shortcutIterate_add_pow,show shortcutStep^[62] d=3^35-1 by decide +kernel,
    show shortcutSlope 62 d=3^31 by decide +kernel]
  change (3:ℕ)^35-1+3^31*(81*(u-1))=3^35*u-1;omega

private theorem block (t m : ℕ) (lim : 3*m≤a t-6) :
    let v:=27*2^(a t-6-3*m)
    shortcutStep^[3*m+9] (c t)=9^m*v-5 ∧
    shortcutStep^[9] (c t)≤ shortcutStep^[3*m+9] (c t) := by
  let v:=27*2^(a t-6-3*m)
  have vp : 5≤v := by have:=Nat.two_pow_pos (a t-6-3*m);dsimp [v];omega
  have pow : (2:ℕ)^(a t-6)=2^(3*m)*2^(a t-6-3*m) := by rw [←pow_add];congr 1;omega
  have f : 27*2^(a t-6)=2^(3*m)*v := by rw [pow];dsimp [v];ring
  have e : shortcutStep^[3*m+9] (c t)=9^m*v-5 := by rw [iterate_add_apply,lower9,f,triple m v vp]
  refine ⟨e,?_⟩;rw [lower9,f,e]
  have le : (2:ℕ)^(3*m)≤9^m := by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right v le) _


private theorem upper_exit (t : ℕ) :
    shortcutStep^[a t+3] (9*c t-1)=3^(a t-24)-1 := by
  have base : 770≤a t := by unfold a;omega
  conv_lhs => rw [show a t+3=(a t-59)+62 by omega,iterate_add_apply,upper62,
    Nat.mul_comm (3^35),run _ _ (by decide)]
  rw [←pow_add];congr 2;omega

private theorem lower_exit (t : ℕ) :
    let g:=(a t-6)/3
    shortcutStep^[a t+3] (c t)+1≤981*9^g := by
  let g:=(a t-6)/3
  let r:=(a t-6)%3
  have base : 770≤a t := by unfold a;omega
  have rem : r≤2 := by dsimp [r];omega
  have room : 3*g≤a t-6 := by dsimp [g];omega
  have leftover : a t-6-3*g=r := by dsimp [r,g];omega
  have b:=(block t g room).1
  rw [leftover] at b
  let y:=shortcutStep^[3*g+9] (c t)
  have eq : a t+3=r+(3*g+9) := by dsimp [g,r];omega
  have p2:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) rem
  have p3:=Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) rem
  have cap:=Nat.mul_le_mul_left (9^g) (Nat.mul_le_mul_left 27 p2)
  change y=9^g*(27*2^r)-5 at b
  have init : y+1≤109*9^g := by have p:=Nat.pow_pos (by decide : 0<(9:ℕ)) (n:=g);omega
  have high:=upper_bound y r
  have scale:=Nat.mul_le_mul_right (y+1) p3
  have low:=Nat.mul_le_mul_right (shortcutStep^[r] y+1) (Nat.two_pow_pos r)
  rw [eq,iterate_add_apply]
  change shortcutStep^[r] y+1≤981*9^g
  omega

theorem no_contact (t j : ℕ) (lim : j≤a t+7) : shortcutStep^[j] (c t)≠shortcutStep^[j] (9*c t-1) := by
  let g:=(a t-6)/3
  let L:=shortcutStep^[a t+3] (c t)
  let U:=shortcutStep^[a t+3] (9*c t-1)
  have b : L+1≤981*9^g := lower_exit t
  have h : U=3^(a t-24)-1 := upper_exit t
  have base : 770≤a t := by unfold a;omega
  have exp : 2*g+12≤a t-24 := by dsimp [g];omega
  have pw:=Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) exp
  rw [pow_add,pow_mul,show (3:ℕ)^2=9 by decide] at pw
  have p:=Nat.pow_pos (by decide : 0<(9:ℕ)) (n:=g)
  have room : 3^4*(L+1)<U := by omega
  have z:=(upper_bound L 4).trans_lt (room.trans_le (minimum U 4))
  have neq : shortcutStep^[a t+7] (c t)≠shortcutStep^[a t+7] (9*c t-1) := by
    rw [show a t+7=4+(a t+3) by omega,iterate_add_apply _ 4 (a t+3) (c t),iterate_add_apply _ 4 (a t+3) (9*c t-1)]
    change shortcutStep^[4] L≠shortcutStep^[4] U
    omega
  intro hit;apply neq
  rw [show a t+7=(a t+7-j)+j by omega,iterate_add_apply _ (a t+7-j) j (c t),iterate_add_apply _ (a t+7-j) j (9*c t-1),hit]

theorem floor (t j : ℕ) (lim : j≤a t+7) : c t≤13664*shortcutStep^[j] (c t) := by
  have seed:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 12≤a t by unfold a;omega)
  have factor : 2^(a t+3)∣c t+854 := by
    refine ⟨9,?_⟩;unfold c;rw [pow_add];omega
  have early (i : ℕ) (hi : i≤a t+3) : c t≤854*shortcutStep^[i] (c t) :=
    ExactGateReflection.bound (by decide : 0<854) ((Nat.pow_dvd_pow 2 hi).trans factor)
  by_cases before : j≤a t+3
  · have :=early j before;omega
  let d:=j-(a t+3)
  have short : d≤4 := by dsimp [d];omega
  have sum : j=d+(a t+3) := by dsimp [d];omega
  have shifted : shortcutStep^[d] (shortcutStep^[a t+3] (c t))=shortcutStep^[j] (c t) := by rw [←iterate_add_apply,←sum]
  have minimum1:=minimum (shortcutStep^[a t+3] (c t)) d
  rw [shifted] at minimum1
  have cp:=Nat.mul_le_mul_right (shortcutStep^[j] (c t)) (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) short)
  have orig:=early (a t+3) le_rfl
  omega

theorem residual (t j : ℕ) (lim : j ≤ max 768 (c t).log2) :
    2<shortcutStep^[j] (c t) ∧ c t+288<196609*shortcutStep^[j] (c t) ∧
    shortcutStep^[j] (c t)≠shortcutStep^[j] (9*c t-1) := by
  have big:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16≤a t by unfold a;omega)
  have cpos : 100000<c t := by unfold c;omega
  have log : (c t).log2<a t+7 := by
    apply (Nat.log2_lt (by omega : c t≠0)).mpr
    rw [pow_add];unfold c;omega
  have wide : 770≤a t := by unfold a;omega
  have endj : j≤a t+7 := by omega
  have fl:=floor t j endj
  exact ⟨by omega,by omega,no_contact t j endj⟩

#print axioms residual
end CollatzConjecture.MixedEvenExponentHelpers
