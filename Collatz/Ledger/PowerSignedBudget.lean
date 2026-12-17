import Collatz.Ledger.PowerDoorRank

/-!
# A size saving from the magnitude of a signed centre

The loss of effective height before entry pays for all comparisons
used at a different negative centre, even at a door itself.
-/
namespace CollatzConjecture.PowerSignedBudget
open PowerSignedEntry (Cycle atTime odds clock count)
open PowerSignedLifts (level Entry size)
open PowerCofactorRank (X Y line)
open PowerCofactorPaths (Fits Door)
open PowerCofactorJoins (left right turn)
open private prefixBound from Collatz.Ledger.PowerSignedEntry
open private classify contact from Collatz.Ledger.PowerSignedLifts
set_option maxHeartbeats 2500000
set_option maxRecDepth 64000
set_option exponentiation.threshold 8192

variable {m z H a r p i u t x v b : ℕ}

theorem saving (c : Cycle r p i) (h : atTime a m=r) :
    2^(p*odds a m)*m^i ≤ 2^(i*a)*36^i := by
  have final : atTime a m<36 := by
    rw [h]
    rcases c with ⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> decide
  obtain ⟨b,l,near,k⟩:=prefixBound c final
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le l
  rw [clock] at h
  have f:=PowerSignedEntry.bound c h
  rw [count,Nat.mul_add,Nat.mul_add,pow_add,pow_add]
  calc
    _ = 2^(p*odds d (atTime b m))*(2^(p*odds b m)*m^i) := by ring
    _ ≤ 2^(i*d)*(2^(i*b)*(atTime b m)^i) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) f) k
    _ ≤ 2^(i*d)*(2^(i*b)*36^i) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left near.le _))
    _ = _ := by ring

theorem charged (c : Cycle r p i) (h : atTime a m=r) (k : a ≤ H) (s : z ≤ 1) :
    2^(level H a p i m z)*m ≤ 144*2^H := by
  have ex : level H a p i m z*i+i*a ≤ (H+2)*i+p*odds a m := by
    unfold level
    rcases c with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  have nz : i≠0 := by rcases c with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> decide
  rw [show 144*2^H=2^(H+2)*36 by rw [pow_add]; ring]
  apply (Nat.pow_le_pow_iff_left nz).mp
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul]
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (i*a))
  calc
    _ = 2^(level H a p i m z*i+i*a)*m^i := by rw [pow_add]; ring
    _ ≤ 2^((H+2)*i+p*odds a m)*m^i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ex)
    _ = 2^((H+2)*i)*(2^(p*odds a m)*m^i) := by rw [pow_add]; ring
    _ ≤ 2^((H+2)*i)*(2^(i*a)*36^i) := Nat.mul_le_mul_left _ (saving c h)
    _ = _ := by ring

theorem budget (f : Entry m z H) (s : z ≤ 1) (up : 0<u)
    (e : x+m=2^H*(3^z*u)) (big : 2^52 ≤ m)
    (room : 144*(2^H*u) ≤ 2^52*v) : Fits v u x := by
  obtain ⟨a,r,p,i,c,h,k,t⟩:=f
  have pos : 0 < i := by rcases c with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> decide
  refine classify c t ?_ (Nat.mod_lt _ pos) (contact c h k t up e)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos 52)
  calc
    _ ≤ m*(2^(level H a p i m z)*u) := Nat.mul_le_mul_right _ big
    _ = 2^(level H a p i m z)*m*u := by ring
    _ ≤ 144*2^H*u := Nat.mul_le_mul_right _ (charged c h k s)
    _ ≤ 2^52*v := by rw [Nat.mul_assoc]; exact room

theorem both (f : Entry m 0 H) (g : Entry (3*m+2) 1 H)
    (up : 0<u) (e : X t+m=2^H*u) (big : 2^52 ≤ m) :
    Fits (line t/2^46) u (X t) ∧ Fits (line t/2^46) u (Y t) := by
  have a:=Nat.le_mul_of_pos_right (2^H) up
  have b:=(size f).2
  have h : 14*X t ≤ line t := by unfold X line; omega
  have room : 144*(2^H*u) ≤ 2^52*(line t/2^46) := by omega
  refine ⟨budget f (by decide) up ?_ big room,budget g (by decide) up ?_ (by omega) room⟩
  · simpa using e
  rw [pow_one,Nat.mul_left_comm,←e]
  unfold X Y
  omega

/-- A signed centre at one of the two native door offsets. -/
def Native (t m : ℕ) := Door (line t) ∧ (m=58543 ∨ m=137275)

theorem residue (d : Door (line t)) :
    (2^63 ∣ X t+58543) ∨ (2^63 ∣ X t+137275) := by
  obtain ⟨u,p,h⟩:=d
  unfold line left right turn at h
  unfold X
  rcases h with e|e|e
  · exact .inr ⟨19683*4*u,by omega⟩
  · exact .inl ⟨19683*4*u,by omega⟩
  exact .inr ⟨19683*9*u,by omega⟩

private theorem small (e : 2^H ∣ X t+m) (j : 2^63 ∣ X t+b) (k : 40 ≤ H)
    (a : 4*m ≤ 2^H) (s : m < 2^52) (c : b < 2^40) : m=b := by
  have d:=dvd_trans (Nat.pow_dvd_pow (2:ℕ) (min_le_left H 63)) e
  have n:=dvd_trans (Nat.pow_dvd_pow (2:ℕ) (min_le_right H 63)) j
  have l : m < 2^(min H 63) := by
    rcases le_total H 63 with h|h
    · rw [min_eq_left h]
      have w:=Nat.two_pow_pos H
      omega
    rw [min_eq_right h]
    omega
  have r:=c.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (show 40 ≤ min H 63 by omega))
  have q : X t+m ≡ X t+b [MOD 2^(min H 63)] := by
    change (X t+m)%_= (X t+b)%_
    rw [Nat.mod_eq_zero_of_dvd d,Nat.mod_eq_zero_of_dvd n]
  have eq:=Nat.ModEq.add_left_cancel' (X t) q
  change m % _ = b % _ at eq
  rwa [Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r] at eq

theorem large (d : Door (line t)) (f : Entry m 0 H) (e : 2^H ∣ X t+m)
    (other : ¬Native t m) : 2^52 ≤ m := by
  by_contra! h
  obtain ⟨k,a⟩:=size f
  apply other
  exact ⟨d,(residue d).imp (fun j => small e j k a h (by decide))
    (fun j => small e j k a h (by decide))⟩

#print axioms saving
#print axioms charged
#print axioms budget
#print axioms both
#print axioms large
end CollatzConjecture.PowerSignedBudget
