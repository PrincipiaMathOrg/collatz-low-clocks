import Collatz.Ledger.PowerClockBudget

/-!
# Independent inverse clocks on every binary lift of a ternary class

The signed words suggested the identities. We check both positive
preimages directly on each progression through ordinary shortcutSteps.
-/
namespace CollatzConjecture.PowerTernaryContacts
open PowerCofactorJoins (A B C)
open PowerCofactorRank (X Y line)
open Row314SmallerTransfers (Meets)
open ThreeHeightSixGateCertificates (Form value endpoint)
open private endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxHeartbeats 6000000
set_option maxRecDepth 55000
set_option exponentiation.threshold 8192

variable {k m r u a c t l : ℕ}

def start (k m r u : ℕ) : Form :=
  ⟨2^k*(3^m*u)-r,2^k*(3^m*2^23)⟩

def finish (a c t : ℕ) : Form := ⟨a+c*t,c*3^50⟩

def Ticket (k m r u a c t l : ℕ) :=
  r ≤ 2^k*(3^m*u) ∧ 2^l ∣ (start k m r u).slope ∧
  endpoint (start k m r u) l=finish a c t

instance (k m r u a c t l : ℕ) : Decidable (Ticket k m r u a c t l) := by
  unfold Ticket
  infer_instance

theorem arrive (h : Ticket k m r u a c t l) (n : ℕ) :
    Meets (a+c*(t+3^50*n)) (2^k*(3^m*(u+2^23*n))-r) := by
  obtain ⟨b,s,e⟩:=h
  have f : 2^k*(3^m*(u+2^23*n))-r=value (start k m r u) n := by
    unfold value start
    dsimp only
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc (3^m) (2^23),←Nat.mul_assoc (2^k) _ n]
    omega
  refine ⟨0,l,?_⟩
  rw [f,endpoint_value _ _ _ s,e]
  change a+c*(t+3^50*n)=a+c*t+c*3^50*n
  ring

def tA : ℕ := 98013615230758594528405
def tB : ℕ := 652128390160175808515555
def uA : ℕ := 1145285
def uB : ℕ := 7620093

theorem first (n : ℕ) :
    Meets (X (tA+3^50*n)) (C (24*(uA+2^23*n))) ∧
    Meets (Y (tA+3^50*n)) (C (128*(uA+2^23*n))) := by
  have l : Ticket 70 1 17 uA 506 19683 tA 93 := by decide +kernel
  have r : Ticket 74 0 17 uA 1516 59049 tA 97 := by decide +kernel
  constructor
  · rw [show C (24*(uA+2^23*n))=2^70*(3^1*(uA+2^23*n))-17 by
      unfold C; congr 1; ring]
    exact arrive l n
  rw [show C (128*(uA+2^23*n))=2^74*(3^0*(uA+2^23*n))-17 by
    unfold C; congr 1; ring]
  exact arrive r n

theorem second (n : ℕ) :
    Meets (X (tB+3^50*n)) (B (6*(uB+2^23*n))) ∧
    Meets (Y (tB+3^50*n)) (C (128*(uB+2^23*n))) := by
  have l : Ticket 64 1 5 uB 506 19683 tB 87 := by decide +kernel
  have r : Ticket 74 0 17 uB 1516 59049 tB 97 := by decide +kernel
  constructor
  · rw [show B (6*(uB+2^23*n))=2^64*(3^1*(uB+2^23*n))-5 by
      unfold B; congr 1; ring]
    exact arrive l n
  rw [show C (128*(uB+2^23*n))=2^74*(3^0*(uB+2^23*n))-17 by
    unfold C; congr 1; ring]
  exact arrive r n

def Pair (t u : ℕ) :=
  (Meets (X t) (C (24*u)) ∨ Meets (X t) (B (6*u))) ∧
  Meets (Y t) (C (128*u))

private theorem solve {b v w : ℕ} (t0 : w < 3^50)
    (seed : 2^23*w+b=3^50*v) (h : 2^23*t+b=3^50*u) :
    ∃ n, t=w+3^50*n ∧ u=v+2^23*n := by
  have c : Nat.Coprime (3^50) (2^23) := by decide +kernel
  have a : 2^23*t+b ≡ 2^23*w+b [MOD 3^50] := by
    rw [h,seed]
    change 3^50*u%_=3^50*v%_
    rw [Nat.mul_mod_right,Nat.mul_mod_right]
  have d : t ≡ w [MOD 3^50] := Nat.ModEq.cancel_left_of_coprime c (a.add_right_cancel' b)
  change t%_=w%_ at d
  rw [Nat.mod_eq_of_lt t0] at d
  let n:=t/3^50
  have ht : t=w+3^50*n := by rw [←d]; exact (Nat.mod_add_div t _).symm
  refine ⟨n,ht,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (3:ℕ)^50)
  rw [←h,ht,Nat.mul_add (3^50),←seed]
  ring

theorem pair (h : 2^23*t+215725=3^50*u ∨ 2^23*t+215717=3^50*u) :
    Pair t u ∧ 0<u ∧ 2^74*u ≤ line t := by
  have bound (s v n : ℕ) (p : 0<v) (b : 2^74*v ≤ line s) :
      0<v+2^23*n ∧ 2^74*(v+2^23*n) ≤ line (s+3^50*n) := by
    have next:=Nat.mul_le_mul_right n (show (2:ℕ)^74*2^23 ≤ 294912*3^50 by decide +kernel)
    rw [Nat.mul_add,←Nat.mul_assoc (2^74) (2^23)]
    unfold line at *
    rw [Nat.mul_add 294912,←Nat.mul_assoc 294912 (3^50),←Nat.add_assoc]
    exact ⟨Nat.add_pos_left p _,Nat.add_le_add b next⟩
  rcases h with e|e
  · obtain ⟨n,rfl,rfl⟩:=solve (w:=tA) (v:=uA) (by decide) (by decide) e
    exact ⟨⟨.inl (first n).1,(first n).2⟩,bound _ _ _ (by decide) (by decide)⟩
  obtain ⟨n,rfl,rfl⟩:=solve (w:=tB) (v:=uB) (by decide) (by decide) e
  exact ⟨⟨.inr (second n).1,(second n).2⟩,bound _ _ _ (by decide) (by decide)⟩

#print axioms arrive
#print axioms first
#print axioms second
#print axioms pair
end CollatzConjecture.PowerTernaryContacts
