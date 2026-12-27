import Collatz.Ledger.PowerPairedLogSeparation

namespace CollatzConjecture.PowerPairedLog

/-! An equal cofactor on the input and output of a ladder. -/

variable {u z s i k d : ℕ}

set_option maxHeartbeats 1500000 in
/-- No starting label and no lower bound on z are required. -/
theorem near_return (hu : 0 < u) (hs : 2*i ≤ s)
    (e : 2^(s+2)*u+1 = 3^k*z) (f : 3^(i+1)*u+1 = 2^(k+d)*z) :
    (s=1 ∧ i=0 ∧ k=2 ∧ d=0 ∧ u=1 ∧ z=1) ∨
    (s=2 ∧ i=0 ∧ k=4 ∧ d=0 ∧ u=5 ∧ z=1) := by
  let A := s+2+(k+d)
  let B := k+(i+1)
  have hp : 3^(i+1) < 2^(s+2) := by
    calc
      _ < 4^(i+1) := Nat.pow_lt_pow_left (by decide) (by omega)
      _ = 2^(2*(i+1)) := by rw [pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hpz : 0 < z := by
    by_contra! n
    rw [show z=0 by omega,mul_zero] at e
    omega
  have hz : 2^A*z + 3^(i+1) = 3^B*z + 2^(s+2) := by
    unfold A B
    rw [pow_add 2 (s+2),mul_assoc,← f,pow_add 3 k,mul_comm (3^k),
      mul_assoc (3^(i+1)) (3^k),← e]
    ring
  have p : 3^B < 2^A := Nat.lt_of_mul_lt_mul_right (show 3^B*z < 2^A*z by omega)
  have hv : (2^A-3^B)*u + 2^(k+d) = 3^k := by
    have h : 2^A*u + 2^(k+d) = 3^B*u + 3^k := by
      calc
        _ = 2^(k+d)*(2^(s+2)*u+1) := by unfold A; rw [pow_add 2 (s+2)]; ring
        _ = 3^k*(3^(i+1)*u+1) := by rw [e,f];ring
        _ = _ := by unfold B;rw [pow_add 3 k];ring
    rw [Nat.sub_mul]
    have w := Nat.mul_le_mul_right u p.le
    omega
  have hmin : 2^(B/2) ≤ 3^(i+1)*u := by
    by_cases j : B/2 ≤ i+1
    · exact (Nat.pow_le_pow_right (by decide : 0<2) j).trans
        ((Nat.pow_le_pow_left (by decide : 2≤3) _).trans (Nat.le_mul_of_pos_right _ hu))
    have jb : B/2 < k+d := by unfold B at *;omega
    have h₂ := (Nat.pow_lt_pow_right (by decide : 1<2) jb).trans_le
      (Nat.le_mul_of_pos_right _ hpz)
    omega
  have hn : 2^(B/2)*(2^A-3^B)<3^B := by
    have hw : (2^A-3^B)*u < 3^k := by
      have : 0 < 2^(k+d) := by positivity
      omega
    calc
      _ ≤ 3^(i+1)*u*(2^A-3^B) := Nat.mul_le_mul_right _ hmin
      _ = 3^(i+1)*((2^A-3^B)*u) := by ac_rfl
      _ < 3^(i+1)*3^k := Nat.mul_lt_mul_of_pos_left hw (by positivity)
      _ = _ := by rw [mul_comm, ← pow_add]
  have low := separation p hn
  have cases : (s=1 ∧ i=0 ∧ k=2 ∧ d=0 ∧ u=1) ∨
      (s=2 ∧ i=0 ∧ k=4 ∧ d=0 ∧ u=5) := by
    clear hmin hn hpz e f hz p
    have k4 : k ≤ 4 := by unfold B at low; omega
    have d6 : d ≤ 6 := by unfold A at low; omega
    rcases low with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at hv <;>
      unfold A at a <;> unfold B at b <;> interval_cases k <;>
      interval_cases d <;> norm_num at hv <;> omega
  rcases cases with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;>
    norm_num at f ⊢ <;> omega

theorem no_return (hu : 0 < u) (hs : 2*i ≤ s) (eligible : 0 < d ∨ s = 2*i)
    (e : 2^(s+2)*u+1 = 3^k*z) (f : 3^(i+1)*u+1 = 2^(k+d)*z) : False := by
  rcases near_return hu hs e f with a|a <;> omega

#print axioms near_return
#print axioms no_return
end CollatzConjecture.PowerPairedLog
