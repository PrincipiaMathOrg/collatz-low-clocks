import Collatz.Ledger.PowerRationalCentre

/-!
# Binary classes independently of all ternary digits

Each admissible positive centre gives a full class above that
centre. For the three displayed small centres every positive
buyer in the indicated class is above it. The classes consist
of odd indices and admit any prescribed ternary residue.
-/
namespace CollatzConjecture.PowerRationalRows
open PowerPositiveClasses (solve)
open PowerNormalizedDoors (Kind)
open PowerRationalCentre (Center test)
open PowerPositiveContact (Test)
open PowerCycleLifts (Ready)
set_option maxHeartbeats 4600000
set_option maxRecDepth 46000

variable {D : Kind} {u b k : ℕ}

def span (k : ℕ) := 2^(k+416)

theorem multiple (c : Center D b k) (up : b<3^D.depth*u)
    (eq : 3^D.depth*u ≡ b [MOD span k]) : Test (D.buyer u) := by
  obtain ⟨w,e⟩:=(Nat.modEq_iff_dvd' up.le).mp eq.symm
  have wp : 0<w := by
    by_contra! no
    rw [show w=0 by omega,mul_zero] at e
    omega
  apply test (t:=0) c wp
  have m : span k*w=2^k*(4^(208+0)*w) := by
    rw [span,pow_add,show (2:ℕ)^416=4^(208+0) by decide +kernel,mul_assoc]
  rw [←m]
  omega

theorem row (c : Center D b k) :
    ∃ r, ∀ u, u ≡ r [MOD span k] → b<3^D.depth*u → Test (D.buyer u) := by
  obtain ⟨r,h⟩:=solve ((by decide : Nat.Coprime 3 2).pow D.depth (k+416)) b
  exact ⟨r,fun _ e p => multiple c p ((e.mul_left _).trans h)⟩

def base : Kind → ℕ
  | .L | .T => 5
  | .R => 9

def time : Kind → ℕ
  | .L => 7
  | .T => 8
  | .R => 2

theorem small (D : Kind) : Center D (base D) (time D) := by
  cases D <;> constructor <;> (try unfold Ready) <;> decide +kernel

theorem odd (h : 3^D.depth*u ≡ base D [MOD span (time D)]) : u%2=1 := by
  have v:=h.of_dvd (dvd_pow_self 2 (by omega : time D+416≠0))
  have m : base D%2=1 := by cases D <;> decide
  by_contra no
  have g : 2 ∣ 3^D.depth*u := dvd_mul_of_dvd_right (by omega : 2∣u) _
  unfold Nat.ModEq at v
  omega

theorem full (D : Kind) :
    ∃ r, ∀ u, u ≡ r [MOD span (time D)] → u%2=1 ∧ Test (D.buyer u) := by
  obtain ⟨r,h⟩:=solve ((by decide : Nat.Coprime 3 2).pow D.depth (time D+416)) (base D)
  refine ⟨r,?_⟩
  intro u e
  have a:=(e.mul_left (3^D.depth)).trans h
  have o:=odd a
  have p : base D<3^D.depth := by cases D <;> decide +kernel
  exact ⟨o,multiple (small D) (p.trans_le (Nat.le_mul_of_pos_right _ (by omega))) a⟩

theorem arbitrary (D : Kind) (h r N : ℕ) :
    ∃ u, N<u ∧ u ≡ r [MOD 3^h] ∧ u%2=1 ∧ Test (D.buyer u) := by
  obtain ⟨x,g⟩:=full D
  let c:=Nat.chineseRemainder ((by decide : Nat.Coprime 2 3).pow (time D+416) h) x r
  let A:=span (time D)
  let u:=c.val+A*3^h*(N+1)
  have j : N+1≤A*3^h*(N+1) := Nat.le_mul_of_pos_left _ (by unfold A span;positivity)
  have m : c.val ≡ u [MOD A*3^h] := by
    unfold u Nat.ModEq
    rw [Nat.add_mul_mod_self_left]
  refine ⟨u,by unfold u;omega,?_,g u ?_⟩
  · exact (m.symm.of_dvd (dvd_mul_left _ _)).trans c.prop.2
  exact (m.symm.of_dvd (dvd_mul_right _ _)).trans c.prop.1

#print axioms row
#print axioms small
#print axioms full
#print axioms arbitrary
end CollatzConjecture.PowerRationalRows
