import Collatz.Ledger.PowerTwinLift

/-!
# One certificate for recurring simultaneous comparisons

A common height h has a two-step test for A and one binary
endpoint test for each of B,C. The template uses h=i+66q, with
q adjusted by the two-multiplier lifting theorem.
-/
namespace CollatzConjecture.PowerTwinRow
open PowerSignedEntry (odds atTime laps Cycle clock count)
open PowerHalfIndex (Hit Gate)
open PowerTwinLift (pair periodic window b44 c42)
open PowerDoorDrop (Drop)
open PowerCofactorJoins (A B C)
set_option maxRecDepth 65000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 131072

variable {w i q d m x p g z r j k a c : ℕ}

def Works (h w : ℕ) :=
  3^h*w%4=3 ∧ Hit (atTime (63+h) 5) (3^(odds (63+h) 5)*w) ∧
    Hit (atTime (67+h) 17) (3^(odds (67+h) 17)*w)

def Sheet (m x : ℕ) :=
  ∀ w, w ≡ x [MOD 2^m] → ∀ H, ∃ h, H ≤ h ∧ h < H+67584 ∧ Works h w

def Ticket (m x i d j r k z : ℕ) :=
  i < 66 ∧ 4 ≤ m ∧ x%2=1 ∧ j ≤ 13 ∧ k ≤ 13 ∧
  ((j ≤ m ∧ j ≤ k) ∨ (k+1 ≤ m ∧ k < j)) ∧
  3^i*x%4=3 ∧
  Gate (atTime (63+i) 5) j r ∧ r ≤ 3^20 ∧
  3^(odds (63+i) 5 + 44*d)*x ≡ r [MOD 2^j] ∧
  Gate (atTime (67+i) 17) k z ∧ z ≤ 3^20 ∧
  3^(odds (67+i) 17 + 42*d)*x ≡ z [MOD 2^k]

theorem phase5 (q : ℕ) : atTime (66*q) 5=5 ∧ odds (66*q) 5=44*q := by
  simpa only [←Nat.mul_assoc] using
    laps (show Cycle 5 3 2 from .inr (.inl ⟨rfl,rfl,rfl⟩)) (22*q)

theorem phase17 (q : ℕ) : atTime (66*q) 17=17 ∧ odds (66*q) 17=42*q := by
  simpa only [←Nat.mul_assoc] using
    laps (show Cycle 17 11 7 from .inr (.inr ⟨rfl,rfl,rfl⟩)) (6*q)

theorem enough (a i r : ℕ) (b : 20 ≤ odds a r) : 20 ≤ odds (a+i) r := by
  rw [count]
  omega

theorem transfer (big : 20 ≤ odds (a+i) p)
    (phase : atTime (66*q) p=p ∧ odds (66*q) p=g*q)
    (ok : Gate (atTime (a+i) p) j r) (b : r ≤ 3^20)
    (base : 3^(odds (a+i) p + g*d)*x ≡ r [MOD 2^j])
    (pos : 0 < w) (eq : (3^g)^q*w ≡ (3^g)^d*x [MOD 2^j]) :
    Hit (atTime (a+(i+66*q)) p) (3^(odds (a+(i+66*q)) p)*w) := by
  rw [show a+(i+66*q)=66*q+(a+i) by omega,clock,count,phase.1,phase.2,Nat.add_comm (g*q)]
  refine ⟨j,r,ok,?_,?_⟩
  · exact b.trans ((Nat.pow_le_pow_right (by decide) (by omega : 20 ≤ odds (a+i) p+g*q)).trans
      (Nat.le_mul_of_pos_right _ pos))
  rw [pow_add,pow_mul,mul_assoc] at base ⊢
  exact (eq.mul_left _).trans base

theorem one (b : 4 ≤ m) (e : w ≡ x [MOD 2^m]) (f : 3^i*x%4=3) (q : ℕ) :
    3^(i+66*q)*w%4=3 := by
  have a : 3^(66*q) ≡ 1 [MOD 4] := by
    rw [pow_mul]
    simpa using (show 3^66 ≡ 1 [MOD 4] by decide).pow q
  have u : w ≡ x [MOD 4] := e.of_dvd (pow_dvd_pow 2 (by omega : 2 ≤ m))
  rw [pow_add]
  have g : 3^i*3^(66*q)*w ≡ 3^i*x [MOD 4] := by simpa using (a.mul_left (3^i)).mul u
  exact g.trans (show 3^i*x ≡ 3 [MOD 4] from f)

theorem ticket (m x i d j r k z : ℕ) (proof : Ticket m x i d j r k z) : Sheet m x := by
  obtain ⟨small,b,o,jb,kb,width,a,u,rb,g,t,zb,f⟩:=proof
  intro w v H
  obtain ⟨n,y1,y2⟩:=pair o b v width
  obtain ⟨q,eq,lo,hi⟩:=window i (d+n) H small
  have pos : 0 < w := by
    have e : w ≡ x [MOD 2] := v.of_dvd (dvd_pow_self _ (by omega))
    unfold Nat.ModEq at e
    omega
  refine ⟨i+66*q,lo,hi,one b v a q,?_,?_⟩
  · apply transfer (enough 63 i 5 (by decide +kernel)) (phase5 q) u rb g pos
    apply ((periodic b44 (by decide) jb eq).mul_right w).trans
    rw [pow_add,mul_assoc]
    exact y1.mul_left _
  apply transfer (enough 67 i 17 (by decide +kernel)) (phase17 q) t zb f pos
  apply ((periodic c42 (by decide) kb eq).mul_right w).trans
  rw [pow_add,mul_assoc]
  exact y2.mul_left _

theorem fork (m x : ℕ) (b : x < 2^m) (lo : Sheet (m+1) x) (hi : Sheet (m+1) (x+2^m)) :
    Sheet m x := by
  intro w e
  have v : w%2^m=x := (show w%2^m=x%2^m from e).trans (Nat.mod_eq_of_lt b)
  have a : w=x+2^m*(w/2^m) := by rw [←v,Nat.mod_add_div]
  let q:=w/2^m
  have d : q=q%2+2*(q/2) := (Nat.mod_add_div q 2).symm
  change w=x+2^m*q at a
  rcases show q%2=0 ∨ q%2=1 by omega with s|s
  · apply lo
    have h : w=x+2^(m+1)*(q/2) := by
      calc
        _ = x+2^m*(0+2*(q/2)) := by rw [←s,←d];exact a
        _ = _ := by rw [pow_succ];ring
    rw [h]
    exact Nat.add_mul_mod_self_left _ _ _
  apply hi
  have h : w=x+2^m+2^(m+1)*(q/2) := by
    calc
      _ = x+2^m*(1+2*(q/2)) := by rw [←s,←d];exact a
      _ = _ := by rw [pow_succ];ring
  rw [h]
  exact Nat.add_mul_mod_self_left _ _ _

#print axioms transfer
#print axioms ticket
#print axioms fork
end CollatzConjecture.PowerTwinRow
