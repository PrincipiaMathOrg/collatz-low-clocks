import Collatz.Ledger.PowerPairedHighData

/-!
# A least missing middle above the original interval

The large witness exists regardless of the first unrestricted witness.
Its budget can be tested on any forced failure. In particular a lift
can target the odd preimage of twice the first omission.
-/
namespace CollatzConjecture.PowerPairedHigh
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerBoundaryQuartet (halves)
open PowerSixShort (turn)
open PowerShortWitness (Missing)
open PowerPairedHeight (Index side odd_three labels)
set_option maxHeartbeats 5200000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {m w v r u k n : ℕ} {b : Bool}

theorem eliminate (i : Inv P) (h : First P m) (l : Band P m (144*m+1)) : False := by
  have s:=PowerTriplingBand.at_first i h
  have t:=s.trit
  have g:=s.bits
  have a : m%24=7 ∨ m%24=15 ∨ m%96=27 ∨ m%96=91 := by omega
  rcases a with a|a|a|a
  · obtain ⟨j,rfl⟩:∃ j, m=24*j+7 := ⟨m/24,by omega⟩
    exact row7 j P i h l
  · obtain ⟨j,rfl⟩:∃ j, m=24*j+15 := ⟨m/24,by omega⟩
    exact row15 j P i h l
  · obtain ⟨j,rfl⟩:∃ j, m=96*j+27 := ⟨m/96,by omega⟩
    exact row27 j P i h l
  obtain ⟨j,rfl⟩:∃ j, m=96*j+91 := ⟨m/96,by omega⟩
  exact row91 j P i h l

def Target (m n : ℕ) := ∀ A : ℕ → Prop, PowerPairTransfer.Inv A → First A m → ¬A n

def Offer (m r : ℕ) := ∃ b k u, u%2=1 ∧ Index b k u r ∧
  u < m ∧ side b (3^k*u) < m ∧ Target m (side b (3^(k+1)*u))

theorem offer_missing (i : Inv P) (f : First P m) (g : Offer m r) : Missing P r := by
  obtain ⟨b,k,u,o,e,h,p,a⟩:=g
  apply (PowerPairedHeight.missing_iff i o e).mpr
  have odd:=odd_three o k
  exact ⟨f.earlier _ (by omega) h,f.earlier _ (by unfold side;split <;> omega) p,a P i f⟩

theorem ordinary (o : u%2=1) (e : Index true k u r) (t : 3^(k+1)*u < 3*m)
    (p : Target m (3^(k+1)*u)) : Offer m r := by
  have a:=Nat.le_mul_of_pos_left u (show 0<3^k by positivity)
  rw [pow_succ',Nat.mul_assoc] at t
  exact ⟨true,k,u,o,e,by omega,show 3^k*u < m by omega,p⟩

theorem upper (hi : 1 < m) (o : u%2=1) (e : Index true k u r)
    (p : 3^(k+1)*u=2*m+1) : Offer m r := by
  apply ordinary o e (by omega)
  rw [p]
  exact fun _ i f => PowerSixTriple.double_bad i f

theorem predecessor (o : u%2=1) (e : Index true k u r)
    (p : 3*(3^(k+1)*u)+1=4*m) : Offer m r := by
  apply ordinary o e (by omega)
  intro A i f q
  have g:=(turn i (odd_three o (k+1)) (y:=2*m) (by omega)).mp q
  exact f.missing ((halves i _).mp g)

theorem above (e : Index true (k+1) u r)
    (p : 3*(3^(k+1+1)*u)+1=4*m) : m ≤ r := by
  change 9*r+1=4^(k+1+1)*(4*u) at e
  have a:=Nat.mul_le_mul_right u (Nat.pow_le_pow_left (show 3≤4 by decide) k)
  have b:=Nat.le_mul_of_pos_left u (show 0<3^k by positivity)
  rw [show 4^(k+1+1)*(4*u)=64*(4^k*u) by simp only [pow_succ];ring] at e
  rw [show 3*(3^(k+1+1)*u)=27*(3^k*u) by simp only [pow_succ];ring] at p
  omega

structure Large (m v : ℕ) : Prop where
  odd : v%2=1
  lower : m < v
  upper : v ≤ 144*m
  price : ∀ r, m ≤ r → Offer m r → v ≤ r

theorem select (i : Inv P) (f : First P m) :
    ∃ v, Large m v ∧ Missing P v ∧ Band P m v := by
  classical
  have ex : ∃ r, m ≤ r ∧ r ≤ 144*m ∧ Missing P r := by
    by_contra no
    apply eliminate i f
    intro r o y l c d
    by_contra g
    exact no ⟨r,y,by omega,o,c,g,d⟩
  let v:=Nat.find ex
  have a : m ≤ v ∧ v ≤ 144*m ∧ Missing P v:=Nat.find_spec ex
  obtain ⟨g,h,s⟩:=a
  have first (r : ℕ) (l : m ≤ r) (p : Missing P r) : v ≤ r := by
    by_contra! b
    exact (show v ≤ r from Nat.find_min' ex ⟨l,by omega,p⟩).not_gt b
  have neq : v ≠ m := fun e => f.missing (e ▸ s.start)
  refine ⟨v,⟨s.odd,by omega,h,fun r l q => first r l (offer_missing i f q)⟩,s,?_⟩
  intro r o y l c d
  by_contra b
  exact (first r y ⟨o,c,b,d⟩).not_gt l

#print axioms eliminate
#print axioms offer_missing
#print axioms ordinary
#print axioms upper
#print axioms predecessor
#print axioms above
#print axioms select
end CollatzConjecture.PowerPairedHigh
