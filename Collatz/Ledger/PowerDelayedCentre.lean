import Collatz.Ledger.PowerClockBudget

/-!
# Wait at the positive cycle before using a negative centre

The positive return on the normalized pair changes a displacement
4^q w to 3^q w. Pulling a negative centre back through q such returns
permits arbitrarily large powers of three in its denominator.
-/
namespace CollatzConjecture.PowerDelayedCentre
open Function
open PowerClockBudget (cap Room Join)
open PowerCofactorRank (X Y line)
open PowerDoorOrder (rank)
open PowerCofactorPaths (Door)
open PowerSignedLifts (Entry)
open Row314SmallerTransfers (Meets)
open Row314CriticalTransfer (Active Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 3000000
set_option maxRecDepth 54000
set_option exponentiation.threshold 8192

variable {t q w H m b u x y : ℕ} {P : ℕ → Prop}

theorem run (q w : ℕ) :
    shortcutStep^[2*q] (1+4^q*w)=1+3^q*w := by
  induction q generalizing w with
  | zero => simp
  | succ q ih =>
    have step (v : ℕ) : shortcutStep^[2] (1+4*v)=1+3*v := by
      rw [iterate_succ_apply,iterate_one]
      unfold shortcutStep
      simp only [Nat.even_iff]
      split_ifs <;> omega
    rw [Nat.mul_succ,iterate_add_apply,pow_succ',Nat.mul_assoc,step,Nat.mul_left_comm 3]
    rw [ih,pow_succ,Nat.mul_assoc]

def Native (t q m : ℕ) := Door (line t) ∧
  (4^q*(m+1)=3^q*58544 ∨ 4^q*(m+1)=3^q*137276)

private theorem eq_of_small {A B z s : ℕ}
    (a : 2^s ∣ z+A) (b : 2^63 ∣ z+B)
    (c : A < 2^s) (d : A < 2^63) (e : B < 2^s) (f : B < 2^63) : A=B := by
  have r:=dvd_trans (Nat.pow_dvd_pow (2:ℕ) (min_le_left s 63)) a
  have k:=dvd_trans (Nat.pow_dvd_pow (2:ℕ) (min_le_right s 63)) b
  have eq : z+A ≡ z+B [MOD 2^(min s 63)] := by
    change (z+A)%_= (z+B)%_
    rw [Nat.mod_eq_zero_of_dvd r,Nat.mod_eq_zero_of_dvd k]
  have h:=Nat.ModEq.add_left_cancel' z eq
  change A%_ = B%_ at h
  rcases le_total s 63 with p|p
  · rwa [min_eq_left p,Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt e] at h
  rwa [min_eq_right p,Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt f] at h

theorem short (d : Door (line t)) (h : X t=1+4^q*w) : q≤2 := by
  by_contra! big
  have v : 64 ∣ X t-1 := by
    rw [h,Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 4 (show 3 ≤ q from big)) _
  rcases PowerSignedBudget.residue d with ⟨r,e⟩|⟨r,e⟩ <;> omega

theorem large (d : Door (line t)) (h : X t=1+4^q*w)
    (f : Entry m 0 H) (hit : 2^H ∣ (1+3^q*w)+m) (away : ¬Native t q m) :
    2^52 ≤ m := by
  by_contra! sm
  have sl:=short d h
  obtain ⟨l,b⟩:=PowerSignedLifts.size f
  have hi:=Nat.pow_le_pow_right (show 0<2 by decide) l
  have u4:=Nat.pow_le_pow_right (show 0<4 by decide) sl
  have u3:=Nat.pow_le_pow_right (show 0<3 by decide) sl
  have lo : 2^(2*q+H) ∣ 3^q*(X t-1)+4^q*(m+1) := by
    rw [pow_add,pow_mul,show (2:ℕ)^2=4 by decide,h,Nat.add_sub_cancel_left,
      show 3^q*(4^q*w)+4^q*(m+1)=4^q*((1+3^q*w)+m) by ring]
    exact Nat.mul_dvd_mul_left _ hit
  have a : 4^q*(m+1)<2^(2*q+H) := by
    rw [pow_add,pow_mul,show (2:ℕ)^2=4 by decide]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have c : 4^q*(m+1)<2^63 := by
    have r:=Nat.mul_le_mul_right (m+1) u4
    omega
  have z : ∀ b, b < 200000 → 2^63 ∣ X t+b → 4^q*(m+1)=3^q*(b+1) := by
    intro v p j
    have bc : 2^63 ∣ 3^q*(X t-1)+3^q*(v+1) := by
      rw [←Nat.mul_add,show X t-1+(v+1)=X t+v by omega]
      exact dvd_mul_of_dvd_right j _
    have up:=Nat.mul_le_mul_right (v+1) u3
    have up2:=Nat.pow_le_pow_right (show 0<2 by decide) (show 40 ≤ 2*q+H by omega)
    exact eq_of_small lo bc a c (by omega) (by omega)
  apply away
  exact ⟨d,(PowerSignedBudget.residue d).imp (z 58543 (by decide)) (z 137275 (by decide))⟩

private theorem room (b : x+m ≤ line t)
    (large : Door (line t) → 2^52 ≤ m) : Room (cap (line t)) x m := by
  by_cases o : Door (line t)
  · have s:=large o
    rw [PowerClockBudget.on_door o]
    by_cases l : line t < 2^46
    · omega
    exact .inr ⟨by omega,le_trans (by omega : 36*(x+m) ≤ line t/2^46*2^52)
      (Nat.mul_le_mul_left _ s)⟩
  rw [PowerClockBudget.off o]
  exact .inl b

theorem delay (h : X t=1+4^q*w)
    (f : Entry m 0 H) (g : Entry (3*m+2) 1 H)
    (hit : 2^H ∣ (1+3^q*w)+m) (away : ¬Native t q m) :
    2^43 ≤ line t ∧ Join t := by
  have keep:=large (t:=t) (q:=q) (w:=w) (H:=H) (m:=m) (h:=h)
    (f:=f) (hit:=hit) (away:=away)
  obtain ⟨u,e⟩:=hit
  have p : 0<u := by
    by_contra! no
    rw [show u=0 by omega,mul_zero] at e
    omega
  have a : 1+3^q*w ≤ X t := by
    rw [h]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by decide) q)) _
  have x : Meets (X t) (1+3^q*w) := ⟨2*q,0,by rw [h,run]; rfl⟩
  have y : Meets (Y t) (1+3^q*(3*w)) := by
    have b : Y t=1+4^q*(3*w) := by
      rw [show Y t=3*X t-2 by unfold X Y; omega,h,Nat.mul_left_comm (4^q)]
      omega
    exact ⟨2*q,0,by rw [b,run]; rfl⟩
  have ce : (1+3^q*(3*w))+(3*m+2)=2^H*(3^1*u) := by
    rw [pow_one,Nat.mul_left_comm (2^H),←e]
    ring
  have be : (1+3^q*w)+m=2^H*(3^0*u) := by simpa using e
  have z : 14*X t ≤ line t := by unfold X line; omega
  have b:=PowerClockBudget.small f p be
  have lo : 2^43 ≤ line t := by omega
  have ba : (1+3^q*w)+m ≤ line t := by omega
  have bc : (1+3^q*(3*w))+(3*m+2) ≤ line t := by
    rw [Nat.mul_left_comm (3^q)]
    omega
  exact ⟨lo,u,p,PowerClockBudget.shifted f p x be (room ba keep),
    PowerClockBudget.shifted g p y ce (room bc (fun d => by have:=keep d; omega))⟩

theorem pay (h : X t=1+4^q*w) (f : Entry m 0 H) (g : Entry (3*m+2) 1 H)
    (hit : 2^H ∣ (1+3^q*w)+m) (away : ¬Native t q m)
    (i : Inv P) (l : Below rank P (line t)) : Q P (line t) := by
  obtain ⟨b,j⟩:=delay h f g hit away
  exact PowerClockBudget.pay b j i l

theorem excluded (a : Active rank (line t)) (h : X t=1+4^q*w)
    (f : Entry m 0 H) (g : Entry (3*m+2) 1 H)
    (hit : 2^H ∣ (1+3^q*w)+m) : Native t q m := by
  obtain ⟨_,_,i,l,bad⟩:=a
  by_contra no
  exact bad (pay h f g hit no i l)

#print axioms run
#print axioms short
#print axioms large
#print axioms delay
#print axioms pay
#print axioms excluded
end CollatzConjecture.PowerDelayedCentre
