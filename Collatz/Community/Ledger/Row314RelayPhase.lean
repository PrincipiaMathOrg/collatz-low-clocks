import Collatz.Community.Ledger.Row314RelayAlign
import Collatz.Community.Ledger.Row314RelayCenters

/-!
Only the levels divisible by three need a comparison. For an input x,
rotate a binary multiple to 1 + 3^17 w. Three affine equalities transfer
from this rotated base at offsets 2, 6 and 13, one in each residue modulo
three. Just four comparisons are used at the rotated base.
-/
namespace CollatzConjecture.Row314RelayPhase
open Row314CriticalTransfer (Inv)
open Row314RelayLattice (F E AtE exchange)
open Row314RelayPositive (pair_pow double_pow unit_pow)
open Row314RelayTwin (rotate)
open Row314RelayInterval (contact)
open Row314RelayCenters (period)

set_option maxRecDepth 60000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {v x y w r n : ℕ}

def Two (P : ℕ → Prop) (v : ℕ) := AtE P v ∧ AtE P (6*v)
def Line (P : ℕ → Prop) (v : ℕ) := ∀ j : ℕ, Two P (27^j*v)
def Near (w : ℕ) : Prop := 34359738368 ∣ 1+129140163*w
def Root (w : ℕ) : Prop := w%3=2 ∧ Near w
def Starts (P : ℕ → Prop) : Prop := ∀ w, Root w → Two P w ∧ Two P (27*w)

theorem link (i : Inv P) (a : Two P v) : F P v ↔ F P (27*v) := by
  have h:=exchange i (9*v)
  rw [show 4*(9*v)=6*(6*v) by omega,show 3*(9*v)=27*v by omega] at h
  exact Iff.trans a.1 (Iff.trans a.2 h)

theorem sixtyfour (i : Inv P) (v : ℕ) : F P (64*v) ↔ F P (27*v) := by
  have a:=exchange i (16*v)
  have b:=exchange i (12*v)
  have c:=exchange i (9*v)
  rw [show 4*(16*v)=64*v by omega,show 3*(16*v)=4*(12*v) by omega] at a
  rw [show 3*(12*v)=4*(9*v) by omega] at b
  rw [show 3*(9*v)=27*v by omega] at c
  exact a.trans (b.trans c)

theorem next_line (l : Line P v) : Line P (27*v) := by
  intro j
  rw [←Nat.mul_assoc,←pow_succ]
  exact l (j+1)

theorem lift (i : Inv P) (l : Line P v) (r : ℕ) : F P v ↔ F P (8^r*v) := by
  induction r using Nat.strong_induction_on generalizing v with
  | _ r ih =>
    have l0 : Two P v := by simpa using l 0
    rcases r with _|r
    · simp
    rcases r with _|r
    · rw [pow_one]
      exact (period i _).mp l0.1
    apply (link i l0).trans
    apply (ih r (by omega) (next_line l)).trans
    rw [show 8^(r+1+1)*v=64*(8^r*v) by rw [pow_succ',pow_succ'];ring,
        Nat.mul_left_comm (8^r) 27]
    exact (sixtyfour i _).symm

theorem root_line (i : Inv P) (a : Two P w) (b : Two P (27*w)) :
    (F P (729*w) ↔ F P w) ∧ (F P (729*w) ↔ F P (27*w)) ∧
    (F P (729*w) ↔ F P (162*w)) := by
  have k:=(link i b).symm
  rw [show 27*(27*w)=729*w by omega] at k
  rw [show 162*w=6*(27*w) by omega]
  exact ⟨k.trans (link i a).symm,k,k.trans b.1⟩

private theorem solve_scale (a y x : ℕ) (q : 0< a) (p : 0< y)
    (h : (1+a)*y=1+a*x) : y≤ x ∧ 1+a*(x-y)=y := by
  rw [Nat.add_mul,one_mul] at h
  have l : a*y≤ a*x := by omega
  exact ⟨Nat.le_of_mul_le_mul_left l q,by rw [Nat.mul_sub];omega⟩

theorem unpack (p : 0< y) (h : 129140164*y=1+387420489*n) :
    ∃ w, 1+129140163*w=y ∧ w%3=2 := by
  have r : (1+129140163)*y=1+129140163*(3*n) := by
    rw [←Nat.mul_assoc 129140163 3 n]
    exact h
  obtain ⟨l,e⟩:=solve_scale 129140163 y (3*n) (by decide +kernel) p r
  have q : y%3=1 := by
    rw [←e,Nat.add_mod,Nat.mul_mod,show (129140163:ℕ)%3=0 by decide +kernel,zero_mul]
    rfl
  refine ⟨3*n-y,e,?_⟩
  clear e h r
  omega

theorem align (u : x%3≠0) : ∃ k w : ℕ, 35≤ k ∧ 1+129140163*w=2^k*x ∧ Root w := by
  obtain ⟨_,a⟩:=Row314RelayAlign.turn 17
  have g : 129140164*(2^35*x)%3≠0 := by
    rw [Nat.mul_mod,show (129140164:ℕ)%3=1 by decide +kernel,one_mul,Nat.mod_mod]
    exact unit_pow u 35
  obtain ⟨j,_,b,r⟩:=a _ g
  rw [Nat.mul_left_comm,←Nat.mul_assoc (2^j),←pow_add] at r
  change 129140164*(2^(j+35)*x)=1+387420489*b at r
  have z : 0< x := by omega
  obtain ⟨w,f,d⟩:=unpack (y:=2^(j+35)*x) (by positivity) r
  refine ⟨j+35,w,Nat.le_add_left _ _,f,d,?_⟩
  unfold Near
  rw [f]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℕ) (Nat.le_add_left 35 j)) x

theorem residue (h : Near w) : ∃ t, w=93461+131072*t := by
  have l : 131072 ∣ 1+129140163*w := dvd_trans
    (show 131072 ∣ 34359738368 from ⟨262144,rfl⟩) h
  have m : 1+129140163*w ≡ 1+129140163*93461 [MOD 131072] := by
    change (1+129140163*w)%131072=0
    exact Nat.mod_eq_zero_of_dvd l
  have q : w ≡ 93461 [MOD 131072] :=
    Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 131072 129140163=1 by decide +kernel)
      (Nat.ModEq.add_left_cancel' 1 m)
  change w%131072=93461 at q
  exact ⟨w/131072,by exact (Nat.mod_add_div w 131072).symm.trans (by rw [q])⟩

theorem odd (h : Root w) : w%2=1 := by
  obtain ⟨t,e⟩:=residue h.2
  omega

theorem clock2 (i : Inv P) (m : Near w) (e : 1+129140163*w=4*y) :
    F P (162*w) ↔ P (1+y) := by
  obtain ⟨t,r⟩:=residue m
  have p : P (2682126394255+3761479876608*t) ↔ P (3017392193537+4231664861184*t) :=
    contact (x:=⟨2682126394255,3761479876608⟩) (y:=⟨3017392193537,4231664861184⟩) (i:=7) (j:=4) i (by decide +kernel) t
  unfold F
  have eq : y=3017392193536+4231664861184*t := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<4 by decide)
    rw [←e,r]
    ring
  rw [show 1+177147*(162*w)=2682126394255+3761479876608*t by rw [r];ring,
      show 1+y=3017392193537+4231664861184*t by rw [eq];ring]
  exact p

theorem clock6 (i : Inv P) (m : Near w) (e : 1+129140163*w=64*y) :
    F P (27*w) ↔ P (1+y) := by
  obtain ⟨t,r⟩:=residue m
  have p : P (447021065710+626913312768*t) ↔ P (188587012097+264479053824*t) :=
    contact (x:=⟨447021065710,626913312768⟩) (y:=⟨188587012097,264479053824⟩) (i:=6) (j:=0) i (by decide +kernel) t
  unfold F
  have eq : y=188587012096+264479053824*t := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<64 by decide)
    rw [←e,r]
    ring
  rw [show 1+177147*(27*w)=447021065710+626913312768*t by rw [r];ring,
      show 1+y=188587012097+264479053824*t by rw [eq];ring]
  exact p

theorem clock13 (i : Inv P) (m : Near w) (e : 1+129140163*w=8192*y) :
    F P w ↔ P (1+y) := by
  obtain ⟨t,r⟩:=residue m
  have p : P (16556335768+23219011584*t) ↔ P (1473336033+2066242608*t) :=
    contact (x:=⟨16556335768,23219011584⟩) (y:=⟨1473336033,2066242608⟩) (i:=17) (j:=4) i (by decide +kernel) t
  unfold F
  have eq : y=1473336032+2066242608*t := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<8192 by decide)
    rw [←e,r]
    ring
  rw [show 1+177147*w=16556335768+23219011584*t by rw [r];ring,
      show 1+y=1473336033+2066242608*t by rw [eq];ring]
  exact p

theorem low (i : Inv P) (l : Line P x) (r : ℕ) :
    P (1+4194304*(8^r*x)) ↔ F P x :=
  (pair_pow i 11 (8^r*x)).trans (lift i l r).symm

theorem offsets (m : 35≤ n) :
    (∃ r, n=2+22+3*r) ∨ (∃ r, n=6+22+3*r) ∨ (∃ r, n=13+22+3*r) := by
  by_cases a : n%3=0
  · exact .inl ⟨(n-24)/3,by omega⟩
  by_cases b : n%3=1
  · exact .inr (.inl ⟨(n-28)/3,by omega⟩)
  exact .inr (.inr ⟨(n-35)/3,by omega⟩)

theorem binary (d r x : ℕ) :
    2^(d+22+3*r)*x=2^d*(4194304*(8^r*x)) := by
  rw [pow_add 2 (d+22),pow_add 2 d,pow_mul, Nat.mul_assoc, Nat.mul_assoc] <;> rfl

theorem turn (i : Inv P) (l : Line P x) (s : Starts P)
    (m : 35≤ n) (b : 1+129140163*w=2^n*x) (p : Root w) :
    P x ↔ F P x := by
  have h : P x ↔ F P (729*w) := by
    unfold F
    rw [show 1+177147*(729*w)=2^n*x by rw [←b];ring]
    exact (double_pow i n x).symm
  obtain ⟨t,f,c⟩:=root_line i (s w p).1 (s w p).2
  apply h.trans
  rcases offsets m with ⟨r,rfl⟩|⟨r,rfl⟩|⟨r,rfl⟩
  · rw [binary 2] at b
    exact c.trans ((clock2 i p.2 b).trans (low i l r))
  · rw [binary 6] at b
    exact f.trans ((clock6 i p.2 b).trans (low i l r))
  rw [binary 13] at b
  exact t.trans ((clock13 i p.2 b).trans (low i l r))

theorem jump (i : Inv P) (u : x%3≠0) (l : Line P x) (s : Starts P) :
    P x ↔ F P x := by
  obtain ⟨k,w,m,b,h⟩:=align u
  exact turn i l s m b h

#print axioms link
#print axioms sixtyfour
#print axioms next_line
#print axioms lift
#print axioms root_line
#print axioms unpack
#print axioms align
#print axioms residue
#print axioms odd
#print axioms clock2
#print axioms clock6
#print axioms clock13
#print axioms low
#print axioms offsets
#print axioms binary
#print axioms turn
#print axioms jump
end CollatzConjecture.Row314RelayPhase
