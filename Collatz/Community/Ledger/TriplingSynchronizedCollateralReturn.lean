import Mathlib
import Collatz.Community.Ledger.TriplingForwardEndpointResidual
import Collatz.Community.Ledger.TriplingSparseLowerLabel
import Collatz.Community.Ledger.OneFamilyBoundedRank

/-! A paid mixed meeting at the second forward iterate of the synchronized exit.
All paths use the original shortcut and the exact comparison price. -/
namespace CollatzConjecture.SynchronizedCollateral
open Function
open private odd_tower even_tower iter_pos from Collatz.Community.Ledger.TriplingForwardEndpointResidual
set_option maxHeartbeats 1200000

private theorem step_even (v : ℕ) : shortcutStep (2*v)=v := by
  rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)]; omega

private theorem step_odd (v : ℕ) : shortcutStep (2*v+1)=3*v+2 := by
  rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]; omega

private theorem odd_even_pairs (n v : ℕ) : shortcutStep^[2*n] (4^n*v+1)=3^n*v+1 := by
  have two (u : ℕ) : shortcutStep^[2] (4*u+1)=3*u+1 := by
    change shortcutStep (shortcutStep (4*u+1)) = _
    rw [show 4*u+1=2*(2*u)+1 by omega,step_odd,show 3*(2*u)+2=2*(3*u+1) by omega,step_even]
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,iterate_add_apply,
      show 4^(n+1)*v+1=4*(4^n*v)+1 by rw [pow_succ]; ring,two,
      show 3*(4^n*v)+1=4^n*(3*v)+1 by ring,ih,pow_succ,Nat.mul_assoc]

private theorem three_steps (r : ℕ) : shortcutStep^[3] (4*2^(r+1)-3)=3*2^r-1 := by
  let u := 2^r
  have pos : 0<u := by dsimp [u]; positivity
  change shortcutStep (shortcutStep (shortcutStep (4*2^(r+1)-3))) = _
  rw [pow_succ,show 4*(2^r*2)-3=2*(4*u-2)+1 by change 4*(u*2)-3=_; omega,
    step_odd,show 3*(4*u-2)+2=2*(2*(3*u-1)) by omega,step_even,step_even]

/-- Exact path from the additional boundary node to the collateral Mersenne root. -/
theorem boundary_orbit (L r w : ℕ) (tower : 3^(L+2)*w+1=2^(r+1)) :
    let q := L+2; let t := 2^L*w; let e := r+1
    shortcutStep^[e+2*q+6] (2^(q+8)*t+21)=3^e-1 := by
  let j := L+1
  let t := 2^L*w
  let z := 2^(L+2+8)*t+21
  have zform : z=64*(4^(L+2)*w)+21 := by
    dsimp [z,t]
    rw [show (4:ℕ) = 2^2 by decide,←pow_mul]
    have eq : 2^(L+2+8)*2^L = 2^6*2^(2*(L+2)) := by rw [←pow_add,←pow_add]; congr 1; omega
    change 2^(L+2+8)*(2^L*w)+21 = 2^6*(2^(2*(L+2))*w)+21
    rw [←Nat.mul_assoc,eq,Nat.mul_assoc]
  have six : shortcutStep^[6] z=4^j*(12*w)+1 := by
    rw [show (6:ℕ)=5+1 by decide,iterate_add_apply]
    change shortcutStep^[5] (shortcutStep z)=_
    let u := 4^(L+2)*w
    have a : z=2*(32*u+10)+1 := by rw [zform]; dsimp [u]; omega
    rw [a,step_odd,show 3*(32*u+10)+2=2^5*(3*u+1) by omega,even_tower]
    dsimp [u,j]
    rw [show L+2=(L+1)+1 by omega,pow_succ (4:ℕ) (L+1)]
    ring
  have mid : 3^j*(12*w)+1 = 4*2^(r+1)-3 := by
    dsimp [j]
    rw [show L+2=(L+1)+1 by omega,pow_succ (3:ℕ) (L+1)] at tower
    have eq : 3^(L+1)*(12*w) = 4*(3^(L+1)*3*w) := by ring
    omega
  change shortcutStep^[r+1+2*(L+2)+6] z=3^(r+1)-1
  rw [show r+1+2*(L+2)+6=(r+3+2*j)+6 by dsimp [j]; omega,iterate_add_apply,six,
    iterate_add_apply,odd_even_pairs,mid,iterate_add_apply,three_steps,
    show 3*2^r=2^r*3 by omega,odd_tower r 3 (by decide),pow_succ]

/-- The original price follows directly from the ternary test and the integer gain. -/
theorem paid_suffix {B t q a H : ℕ} (shape : 27*B+2=16*t) (qpos : 0<q)
    (ter : 3^H ∣ 2^a*(2^(q+8)*t+21)+1) (gain : 27*196609*2^(H+(q+4+a)) ≤ 3^H) :
    ∃ y, 0<y ∧ 196609*y<B ∧ shortcutStep^[a+H] y = 2^(q+8)*t+21 := by
  let z := 2^(q+8)*t+21
  let m := 2^(q+4+a)
  obtain ⟨u,hu⟩ := ter
  change 2^a*z+1=3^H*u at hu
  have up : 0<u := by by_contra! hz; rw [show u=0 by omega,mul_zero] at hu; omega
  have gain' : (27*196609*2^H)*m ≤ 3^H := by simpa only [m,pow_add (2:ℕ) H,Nat.mul_assoc] using gain
  have big : (2:ℕ)^5 ≤ 2^(q+4) := Nat.pow_le_pow_right (by decide) (by omega)
  have pa : 0 < (2:ℕ)^a := by positivity
  have constant : 21*2^a+1 ≤ m := by
    dsimp [m]; rw [pow_add]
    exact (show 21*2^a+1 ≤ 32*2^a by omega).trans (Nat.mul_le_mul_right (2^a) big)
  have leading : 2^a*2^(q+8)=16*m := by
    dsimp [m]
    rw [show q+8=(q+4)+4 by omega,pow_add (2:ℕ) (q+4) 4,pow_add (2:ℕ) (q+4) a]
    norm_num; ring
  have total : 3^H*u ≤ m*(16*t+1) := by
    rw [←hu]
    dsimp only [z]
    calc
      _ = (2^a*2^(q+8))*t+(21*2^a+1) := by ring
      _ ≤ (16*m)*t+m := by rw [leading]; exact Nat.add_le_add_left constant _
      _ = _ := by ring
  have price : 27*196609*(2^H*u) ≤ 16*t+1 := by
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (3:ℕ)^H)
    calc
      _ = (27*196609*2^H)*(3^H*u) := by ring
      _ ≤ (27*196609*2^H)*(m*(16*t+1)) := Nat.mul_le_mul_left _ total
      _ ≤ 3^H*(16*t+1) := by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ gain'
  have hpos : H≠0 := by
    intro h; subst H
    have pm : 0 < m := by dsimp [m]; positivity
    simp only [pow_zero,mul_one] at gain'; omega
  have pl : 1<2^H*u := (Nat.one_lt_pow hpos (by decide : 1<2)).trans_le (Nat.le_mul_of_pos_right _ up)
  refine ⟨2^H*u-1,by omega,by omega,?_⟩
  rw [iterate_add_apply,odd_tower H u up,←hu,Nat.add_sub_cancel,even_tower]

#print axioms boundary_orbit
#print axioms paid_suffix

private theorem upper_exit (L r w k : ℕ) (wpos : 0<w)
    (shape : 27*(10+144*k)+2=16*(2^L*w)) (tower : 3^(L+2)*w+1=2^(r+1)) :
    shortcutStep^[r+1+L+4] (9*(10+144*k)-1)=3^r-1 := by
  let B := 10+144*k
  let t := 2^L*w
  have first : shortcutStep (9*B-1)=8*t-2 := by
    have odd : ¬Even (9*B-1) := by rw [Nat.even_iff]; dsimp [B]; omega
    change 27*B+2=16*t at shape
    rw [shortcutStep,ite_eq_right odd]; omega
  have tp : 0<t := Nat.mul_pos (by positivity) wpos
  have two : shortcutStep^[2] (9*B-1)=2^(L+2)*w-1 := by
    change shortcutStep (shortcutStep (9*B-1))=_
    rw [first,show 8*t-2=2*(4*t-1) by omega,step_even]
    have eq : 2^(L+2)*w = 4*t := by dsimp [t]; rw [pow_add]; ring
    rw [eq]
  have twoPow : 0<(2:ℕ)^r := by positivity
  have bridge : shortcutStep (3^(L+2)*w-1)=2^r*1-1 := by
    rw [pow_succ (2:ℕ) r] at tower
    rw [show 3^(L+2)*w-1=2*(2^r-1) by omega,step_even,mul_one]
  change shortcutStep^[r+1+L+4] (9*B-1)=_
  rw [show r+1+L+4=(r+1+(L+2))+2 by omega,iterate_add_apply,two,iterate_add_apply,
    odd_tower (L+2) w wpos,iterate_add_apply]
  change shortcutStep^[r] (shortcutStep (3^(L+2)*w-1))=_
  rw [bridge,odd_tower r 1 (by decide),mul_one]

private theorem common_second (r : ℕ) (odd : Odd r) :
    shortcutStep^[2] (3^r-1)=shortcutStep^[2] (3^(r+1)-1) := by
  obtain ⟨i,hi⟩ := odd
  have eq : 3^r ≡ 3 [MOD 4] := by
    have mod := ((by decide : (9:ℕ) ≡ 1 [MOD 4]).pow i).mul_right 3
    rw [hi,pow_succ,pow_mul]
    simpa using mod
  have rem : 3^r%4=3 := eq
  let v := 3^r/4
  have form : 3^r=4*v+3 := by dsimp [v]; omega
  have left : 3^r-1=2*(2*v+1) := by omega
  have right : 3^(r+1)-1=2^2*(3*v+2) := by rw [pow_succ,form]; omega
  rw [right,even_tower,left]
  change shortcutStep (shortcutStep (2*(2*v+1)))=_
  rw [step_even,step_odd]

/-- A physical input passing the explicit suffix test admits a strict original-price
mixed meeting. Both sides use their specified clocks. -/
theorem paid_meeting (L r w k a H : ℕ) (wpos : 0<w) (odd : Odd r)
    (shape : 27*(10+144*k)+2=16*(2^L*w)) (tower : 3^(L+2)*w+1=2^(r+1))
    (ter : 3^H ∣ 2^a*(2^((L+2)+8)*(2^L*w)+21)+1)
    (gain : 27*196609*2^(H+((L+2)+4+a)) ≤ 3^H) :
    let B := 10+144*k; let q := L+2; let e := r+1
    ∃ y, 0<y ∧ 196609*y<B ∧
      shortcutStep^[e+2*q+8+a+H] y = shortcutStep^[e+L+6] (9*B-1) := by
  obtain ⟨y,yp,fee,hit⟩ := paid_suffix shape (by omega : 0<L+2) ter gain
  refine ⟨y,yp,fee,?_⟩
  rw [show r+1+2*(L+2)+8+a+H=(2+(r+1+2*(L+2)+6))+(a+H) by omega,
    iterate_add_apply,hit,iterate_add_apply,boundary_orbit L r w tower,
    show r+1+L+6=2+(r+1+L+4) by omega,iterate_add_apply,upper_exit L r w k wpos shape tower,
    common_second r odd]

theorem paid_meeting_step (L r w k a H : ℕ) (lowerClock : 77≤L) (wpos : 0<w) (odd : Odd r)
    (shape : 27*(10+144*k)+2=16*(2^L*w)) (tower : 3^(L+2)*w+1=2^(r+1))
    (ter : 3^H ∣ 2^a*(2^((L+2)+8)*(2^L*w)+21)+1)
    (gain : 27*196609*2^(H+((L+2)+4+a)) ≤ 3^H) :
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → OneFamilyBoundedRank.Step P k := by
  let B := 10+144*k
  have bp : 0<B := Nat.add_pos_left (by decide : 0<10) _
  have div : 2^77 ∣ 2^L*w := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 lowerClock) w
  have low := (TriplingSparseLowerLabel.first_label B _ shape div).1
  obtain ⟨y,yp,fee,meet⟩ := paid_meeting L r w k a H wpos odd shape tower ter gain
  intro P hp _ labels
  have lft := (TriplingResidualFirstPassage.label hp 81 B).trans (labels _ (iter_pos 81 B bp) low.le)
  have paid := TriplingResidualFirstPassage.label hp (r+1+2*(L+2)+8+a+H) y
  rw [meet] at paid
  have high := TriplingResidualFirstPassage.label hp (r+1+L+6) (9*B-1)
  exact lft.trans ((labels y yp fee.le).symm.trans (paid.trans high.symm))

#print axioms paid_meeting
#print axioms paid_meeting_step
end CollatzConjecture.SynchronizedCollateral
