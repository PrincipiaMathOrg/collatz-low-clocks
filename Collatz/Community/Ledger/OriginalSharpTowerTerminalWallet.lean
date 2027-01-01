import Collatz.Community.Ledger.OriginalSharpTowerThirdDescent
import Collatz.Community.Ledger.OriginalThirtyOneCrestGap

/-! # Two cheaper ordinary representatives for the last original pair

A 31-level meeting between odd crests supplies the upper representative.
The lower representative comes from following the ordinary trajectory for
145 steps. Both fit the interval for induction at the fourth gate.
-/
namespace CollatzConjecture.OriginalSharpTowerTerminalWallet

open Function
open OriginalSinglePairReduction (upper)
open OriginalSharpTowerThirdRequest (Chart)
open OriginalSharpTowerThirdDescent (Descent)
open OriginalSharpTowerPairDescent (laps)
open OriginalTwoDonorInterval (Affordable)
open private signedFive_adaptive_odd_run from Collatz.Ledger.SignedFiveAdaptive
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 300000
set_option maxRecDepth 8000

/-- The same two positive starts represent the two tips at the original
parent and at its third strictly smaller child. -/
structure Wallet (k E v : ℕ) : Prop where
  price : 1031632*(2^22*v-1) ≤ E
  order : 0<1+243*v ∧ 1+243*v ≤ 2^22*v-1
  lower : T^[145] E=1+243*v
  upper_hit : T^[2*k+193] (upper E)=T^[2*k+70] (2^22*v-1)

theorem Wallet.affordable {k E v : ℕ} (a : Wallet k E v) :
    Affordable E E ∧ Affordable E (upper E) := by
  have cash : 196609*(2^22*v-1) ≤ E :=
    (Nat.mul_le_mul_right _ (by decide : 196609≤1031632)).trans a.price
  exact ⟨⟨_,a.order.1,(Nat.mul_le_mul_left _ a.order.2).trans cash,0,145,a.lower.symm⟩,
    ⟨_,a.order.1.trans_le a.order.2,cash,_,_,a.upper_hit.symm⟩⟩

/-- A pair of ordinary meetings, both with fewer steps from the cheaper
representative than from the corresponding original parent. -/
theorem Wallet.original {m B C D E v : ℕ} (a : Wallet (laps m) E v) (g : Descent m B C D E) :
    T^[2*laps m+104] B=T^[2*laps m+43] (1+243*v) ∧
    T^[2*laps m+109] (upper B)=T^[2*laps m+70] (2^22*v-1) := by
  let k:=laps m
  have adv {x y i j : ℕ} (d : ℕ) (hit : T^[i] x=T^[j] y) :
      T^[d+i] x=T^[d+j] y := (iterate_add_apply T d i x).trans
        ((congrArg (T^[d]) hit).trans (iterate_add_apply T d j y).symm)
  have l:=adv 24 (g.first.lower_first.trans g.first.lower_second)
  have u:=adv 24 (g.first.upper_first.trans g.first.upper_second)
  have q : 24+(2*laps m+80)=2*k+104 := by dsimp only [k];omega
  have s : 24+(2*laps m+152)=2*k+176 := by dsimp only [k];omega
  rw [q,s] at l u
  have left:=l.trans g.lower
  have both:=adv 5 (u.trans g.upper_hit)
  rw [show 5+(2*k+104)=2*k+109 by omega,
    show 5+(2*laps m+188)=2*k+193 by dsimp only [k];omega] at both
  refine ⟨left.trans ?_,both.trans a.upper_hit⟩
  rw [show 2*laps m+188=(2*laps m+43)+145 by ring]
  exact (iterate_add_apply T (2*laps m+43) 145 E).trans (congrArg (T^[2*laps m+43]) a.lower)

private theorem prices {B E v : ℕ} (mass : 729*B+166=2^38*(2^23*v)) (scale : B<731*E) (vp : 0<v) :
    1031632*(2^22*v-1) ≤ E ∧ 0<1+243*v ∧ 1+243*v ≤ 2^22*v-1 := by
  have bound : 2^61*v ≤ (729*731)*E := calc
    2^61*v = 729*B+166 := (show 2^61*v=2^38*(2^23*v) by ring).trans mass.symm
    _ ≤ 729*(B+1) := by omega
    _ ≤ 729*(731*E) := Nat.mul_le_mul_left 729 scale
    _ = _ := by ring
  have price : 1031632*(2^22*v) ≤ E := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<729*731)
    calc (729*731)*(1031632*(2^22*v))=((729*731)*1031632*2^22)*v := by ring
         _ ≤ 2^61*v := Nat.mul_le_mul_right v (by decide +kernel)
         _ ≤ _ := bound
  have order : 1+243*v ≤ 2^22*v-1 := by
    change 1+243*v ≤ 4194304*v-1
    clear * - vp
    omega
  exact ⟨(Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans price,Nat.add_pos_left (by decide : 0<1) _,order⟩

/-- The terminal parent only needs its two ordinary chart contacts and
a joint phase of the lower and upper odd towers. -/
theorem of_chart {B E k w : ℕ} (tall : 12≤k) (phase : 3^(2*k-1)*w ≡
    OriginalThirtyOneCrestGap.residue [MOD 2^71]) (positive : 0<w)
    (addr : 729*B+166=2^38*(4^k*w)) (scale : B<731*E)
    (head : T^[94] (upper E)+1=9*2^28*(4^k*w)) (low : T^[145] E=1+243*((4^k*w)/2^23)) :
    Wallet k E ((4^k*w)/2^23) := by
  let v:=(4^k*w)/2^23
  let h:=2*k-1
  have four : 4^k=(2:ℕ)^(2*k) := (pow_mul 2 2 k).symm
  have dv : 2^23∣4^k*w := by rw [four];exact (pow_dvd_pow 2 (by clear * - tall;omega : 23≤2*k)).mul_right w
  have vline : 4^k*w=2^23*v := (Nat.mul_div_cancel' dv).symm
  have vt : 0<v := by
    have pos : 0<4^k*w := Nat.mul_pos (by positivity) positive
    rw [vline] at pos
    clear * - pos
    omega
  have raw : 2^h*w=2^22*v := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    calc 2*(2^h*w)=2^(h+1)*w := by rw [pow_succ];ring
         _ = 4^k*w := by rw [four,show h+1=2*k by dsimp only [h];clear * - tall;omega]
         _ = _ := vline.trans (by ring)
  have bounds:=prices (addr.trans (congrArg (fun z:ℕ=>2^38*z) vline)) scale vt
  refine ⟨bounds.1,bounds.2,low,?_⟩
  have up : T^[94] (upper E)=2^(2*k+28)*(9*w)-1 := by
    have e : 9*2^28*(4^k*w)=2^(2*k+28)*(9*w) := by rw [four,pow_add];ring
    rw [e] at head
    exact Nat.eq_sub_of_add_eq head
  have coeff : 3^(2*k+28)*(9*w)=3^31*(3^h*w) := by
    calc 3^(2*k+28)*(9*w)=3^((2*k+28)+2)*w := by rw [pow_add 3 (2*k+28) 2];ring
         _ = _ := by rw [show (2*k+28)+2=31+h by dsimp only [h];clear * - tall;omega,pow_add 3 31 h];ring
  have ucrest : T^[2*k+122] (upper E)=3^31*(3^h*w)-1 := by
    rw [show 2*k+122=(2*k+28)+94 by ring,iterate_add_apply T (2*k+28) 94,up,
      signedFive_adaptive_odd_run (2*k+28) (9*w) (Nat.mul_pos (by decide) positive),coeff]
  have small : T^[h] (2^22*v-1)=3^h*w-1 := by rw [←raw,signedFive_adaptive_odd_run h w positive]
  rw [show 2*k+193=71+(2*k+122) by ring,iterate_add_apply T 71 (2*k+122),ucrest,
    show 2*k+70=71+h by dsimp only [h];clear * - tall;omega,iterate_add_apply T 71 h,small]
  exact OriginalThirtyOneCrestGap.meet phase

#print axioms Wallet.original
#print axioms of_chart
end CollatzConjecture.OriginalSharpTowerTerminalWallet
