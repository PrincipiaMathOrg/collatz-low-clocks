import Collatz.Community.Ledger.B09SignedExit
import Collatz.Community.Ledger.B09ReturnMultiplier

/-! An all-scale product estimate for arbitrary changes of the expansion
lengths, each followed by a nonnegative-rank return of unrestricted length.
No initial residue class, finite cutoff or earlier comparisons are needed. -/
namespace CollatzConjecture.B09ChangingLengths
open AdjacentSmoothTransport
set_option autoImplicit false
set_option maxHeartbeats 500000

def Block (g v h : ℕ) : Prop :=
  9 ≤ h ∧ ∃ t w n i l : ℕ, 9*g+25=256*(8^h*t) ∧ 8*w+5=81*(9^h*t) ∧
    0<n ∧ B09ReturnMultiplier.Run w n v (9*v-1) 9 i l

inductive Chain (g : ℕ) : ℕ → ℕ → ℕ → Prop
  | start : Chain g g 0 0
  | step {u v n s h} : Chain g u n s → Block u v h → Chain g v (n+1) (s+h)

theorem block_bound {g v h : ℕ} (b : Block g v h) :
    (100*9^17)*8^h*v ≤ (99*8^17)*9^h*g := by
  obtain ⟨large,t,w,n,i,l,entry,out,pn,path⟩ := b
  have pos : 0<t := by by_contra! z;rw [show t=0 by omega,mul_zero] at entry;omega
  have ge : 1000000≤g := by
    have hv : 8^9 ≤ 8^h*t := by simpa using Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<8) large) pos
    omega
  have small := B09ReturnMultiplier.contract (by omega) pn path
  have le : 64*v ≤ 3*81*(9^h*t) := by clear * - small out;omega
  have c : (100*9^17)*(3*81*(9*g+25)) ≤ (99*8^17)*g*(256*64) := by
    clear * - ge
    omega
  apply le_of_mul_le_mul_right _ (show 0<256*64 by decide)
  calc
    _ = (100*9^17)*(256*8^h)*(64*v) := by ring
    _ ≤ (100*9^17)*(256*8^h)*(3*81*(9^h*t)) := Nat.mul_le_mul_left _ le
    _ = (100*9^17)*(3*81*(9*g+25))*9^h := by rw [entry];ring
    _ ≤ (99*8^17)*g*(256*64)*9^h := Nat.mul_le_mul_right _ c
    _ = _ := by ring

theorem product {g v n s : ℕ} (c : Chain g v n s) :
    (100*9^17)^n*8^s*v ≤ (99*8^17)^n*9^s*g := by
  induction c with
  | start => simp
  | @step u v n s h prior b ih =>
    rw [pow_succ,pow_succ (99*8^17),pow_add,pow_add 9 s]
    calc
      _ = (100*9^17)^n*8^s*((100*9^17)*8^h*v) := by ring
      _ ≤ (100*9^17)^n*8^s*((99*8^17)*9^h*u) := Nat.mul_le_mul_left _ (block_bound b)
      _ = (99*8^17)*9^h*((100*9^17)^n*8^s*u) := by ring
      _ ≤ (99*8^17)*9^h*((99*8^17)^n*9^s*g) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem contract {g v n s : ℕ} (c : Chain g v n s) (avg : s ≤ 17*n) :
    100^n*v ≤ 99^n*g := by
  have ctrl : 8^(17*n)*9^s ≤ 9^(17*n)*8^s := by
    calc
      _ = 8^(17*n-s)*(8^s*9^s) := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel avg]
      _ ≤ 9^(17*n-s)*(8^s*9^s) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by rw [mul_comm (8^s),←mul_assoc,←pow_add,Nat.sub_add_cancel avg]
  apply le_of_mul_le_mul_right _ (show 0<9^(17*n)*8^s by positivity)
  calc
    _ = (100*9^17)^n*8^s*v := by rw [mul_pow,pow_mul];ring
    _ ≤ (99*8^17)^n*9^s*g := product c
    _ = 99^n*g*(8^(17*n)*9^s) := by rw [mul_pow,pow_mul];ring
    _ ≤ 99^n*g*(9^(17*n)*8^s) := Nat.mul_le_mul_left _ ctrl

theorem transfer {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {g v n s : ℕ} (c : Chain g v n s) : Q P g ↔ Q P v := by
  induction c with
  | start => exact Iff.rfl
  | step _ b ih =>
    obtain ⟨_,_,_,_,_,_,entry,out,_,path⟩ := b
    exact ih.trans ((B09SignedExit.pulse inv entry out).trans
      (B09ReturnMultiplier.transfer inv path))
#print axioms contract
#print axioms transfer
end CollatzConjecture.B09ChangingLengths
