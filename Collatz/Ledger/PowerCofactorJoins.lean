import Collatz.Ledger.PowerHubPaths
import Collatz.Ledger.Row314CriticalTransfer

/-!
# Three uniform affine joins through two signed centres

The only positive comparisons used here are Q at two progressions
on the H1 line. The signed cycles serve to find the identities. All
identities below are checked as iterates of the ordinary natural map.
-/
namespace CollatzConjecture.PowerCofactorJoins
open Row314CriticalTransfer (Inv)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open ThreeLowPairRank (Q)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 8192

def A (u : ℕ) := 2^40*u-1
def B (u : ℕ) := 2^63*u-5
def C (u : ℕ) := 2^67*u-17

def left (u : ℕ) := 7570+294912*(2^65*u-7)
def right (u : ℕ) := 7570+294912*(2^65*u-3)
def turn (u : ℕ) := 7570+294912*(2^63*(9*u)-7)

private def arm (n s : ℕ) : Form := ⟨n-s,n⟩

private def Bridge (f g h : Form) (l m n : ℕ) :=
  0<f.constant ∧ 0<g.constant ∧ 0<h.constant ∧
  2^l ∣ f.slope ∧ 2^m ∣ g.slope ∧ 2^n ∣ h.slope ∧
  endpoint f l=endpoint g m ∧ endpoint (upper f) l=endpoint h n

private instance (f g h : Form) (l m n : ℕ) : Decidable (Bridge f g h l m n) := by
  unfold Bridge
  infer_instance

variable {P : ℕ → Prop} {u : ℕ}

private theorem cross {f g h : Form} {l m n : ℕ} (b : Bridge f g h l m n)
    (inv : Inv P) (z : ℕ) : Q P (value f z) ↔ (P (value g z) ↔ P (value h z)) := by
  obtain ⟨a,b,c,d,e,r,x,y⟩:=b
  obtain ⟨lft,rgt⟩:=endpoints_labels inv (k:=z) a d
  rw [x] at lft
  rw [y] at rgt
  have lo:=lft.trans (endpoints_labels inv (k:=z) b e).1.symm
  have hi:=rgt.trans (endpoints_labels inv (k:=z) c r).1.symm
  exact ⟨fun q => lo.symm.trans (q.trans hi),fun q => lo.trans (q.trans hi.symm)⟩

theorem first_iff (inv : Inv P) (p : 0<u) : Q P (left u) ↔ (P (B u) ↔ P (A u)) := by
  obtain ⟨z,rfl⟩:=Nat.exists_eq_succ_of_ne_zero p.ne'
  have b : Bridge (PowerHubPaths.line 7 65 0) (arm (2^63) 5) (arm (2^40) 1) 80 63 40 := by
    decide +kernel
  have e : value (PowerHubPaths.line 7 65 0) z = left (z+1) := by
    unfold value PowerHubPaths.line left
    dsimp
    omega
  have t:=cross b inv z
  rw [e] at t
  rw [show value (arm (2^63) 5) z=B (z+1) by unfold value arm B; dsimp; omega,
      show value (arm (2^40) 1) z=A (z+1) by unfold value arm A; dsimp; omega] at t
  exact t

theorem first (inv : Inv P) (p : 0<u) (q : Q P (left u)) : P (B u) ↔ P (A u) :=
  (first_iff inv p).mp q

theorem second_iff (inv : Inv P) (p : 0<u) : Q P (right u) ↔ (P (C u) ↔ P (B u)) := by
  obtain ⟨z,rfl⟩:=Nat.exists_eq_succ_of_ne_zero p.ne'
  have b : Bridge (PowerHubPaths.line 3 65 0) (arm (2^67) 17) (arm (2^63) 5) 80 67 63 := by
    decide +kernel
  have e : value (PowerHubPaths.line 3 65 0) z = right (z+1) := by
    unfold value PowerHubPaths.line right
    dsimp
    omega
  have t:=cross b inv z
  rw [e] at t
  rw [show value (arm (2^67) 17) z=C (z+1) by unfold value arm C; dsimp; omega,
      show value (arm (2^63) 5) z=B (z+1) by unfold value arm B; dsimp; omega] at t
  exact t

theorem second (inv : Inv P) (p : 0<u) (q : Q P (right u)) : P (C u) ↔ P (B u) :=
  (second_iff inv p).mp q

theorem third_iff (inv : Inv P) (p : 0<u) : Q P (turn u) ↔ (P (B (2*u)) ↔ P (A u)) := by
  obtain ⟨z,rfl⟩:=Nat.exists_eq_succ_of_ne_zero p.ne'
  have b : Bridge (PowerHubPaths.line 7 63 2) (arm (2^64) 5) (arm (2^40) 1) 78 64 40 := by
    decide +kernel
  have e : value (PowerHubPaths.line 7 63 2) z = turn (z+1) := by
    unfold value PowerHubPaths.line turn
    dsimp
    omega
  have t:=cross b inv z
  rw [e] at t
  rw [show value (arm (2^64) 5) z=B (2*(z+1)) by unfold value arm B; dsimp; omega,
      show value (arm (2^40) 1) z=A (z+1) by unfold value arm A; dsimp; omega] at t
  exact t

theorem third (inv : Inv P) (p : 0<u) (q : Q P (turn u)) : P (B (2*u)) ↔ P (A u) :=
  (third_iff inv p).mp q

/-- A purely ordinary contact. No comparison hypothesis is used. -/
private theorem matchArms {f g : Form} {m n : ℕ} (inv : Inv P) (z : ℕ)
    (a : 0<f.constant) (b : 0<g.constant) (d : 2^m ∣ f.slope) (e : 2^n ∣ g.slope)
    (eq : endpoint f m=endpoint g n) : P (value f z) ↔ P (value g z) := by
  have l:=(endpoints_labels inv (k:=z) a d).1
  rw [eq] at l
  exact l.trans (endpoints_labels inv (k:=z) b e).1.symm

theorem a_cycle (inv : Inv P) (p : 0<u) : P (A (3*u)) ↔ P (A (2*u)) := by
  obtain ⟨z,rfl⟩:=Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [show A (3*(z+1)) = value (arm (2^40*3) 1) z by unfold A value arm; dsimp; omega,
      show A (2*(z+1)) = value (arm (2^41) 1) z by unfold A value arm; dsimp; omega]
  exact matchArms (m:=40) (n:=41) inv z (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

theorem b_cycle (inv : Inv P) (p : 0<u) : P (B (9*u)) ↔ P (B (8*u)) := by
  obtain ⟨z,rfl⟩:=Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [show B (9*(z+1)) = value (arm (2^63*9) 5) z by unfold B value arm; dsimp; omega,
      show B (8*(z+1)) = value (arm (2^66) 5) z by unfold B value arm; dsimp; omega]
  exact matchArms (m:=63) (n:=66) inv z (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

theorem c_cycle (inv : Inv P) (p : 0<u) : P (C (2187*u)) ↔ P (C (2048*u)) := by
  obtain ⟨z,rfl⟩:=Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [show C (2187*(z+1)) = value (arm (2^67*2187) 17) z by unfold C value arm; dsimp; omega,
      show C (2048*(z+1)) = value (arm (2^78) 17) z by unfold C value arm; dsimp; omega]
  exact matchArms (m:=67) (n:=78) inv z (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

#print axioms first_iff
#print axioms second_iff
#print axioms third_iff
#print axioms first
#print axioms second
#print axioms third
#print axioms a_cycle
#print axioms b_cycle
#print axioms c_cycle
end CollatzConjecture.PowerCofactorJoins
