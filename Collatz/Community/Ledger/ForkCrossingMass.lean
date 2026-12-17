import Collatz.Community.Ledger.OddForkSplit

/-! A bound on all extra inverse words after a negative prefix.
Each first crossing of gain 2^e at depth t, with r odd inversions,
can contribute one residue modulo 3^r. Express its mass in cells at the
common ternary precision t+s. Overlaps can only decrease the union. -/
namespace CollatzConjecture.ForkCrossingMass
set_option autoImplicit false
set_option maxHeartbeats 1500000

def cells (e : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,t,r => if 2^(t+e) < 3^r then 3^(t-r) else 0
  | s+1,t,r => if 2^(t+e) < 3^r then 3^(t+(s+1)-r)
    else cells e s (t+1) r + cells e s (t+1) (r+1)

private theorem paid (e s t r : ℕ) (hr : r≤t) (hx : 2^(t+e)<3^r) :
    4^(t+e)*3^(t+s-r) ≤ 3^(t+s)*3^r := by
  calc
    _ = (2^(t+e))^2*3^(t+s-r) := by rw [← pow_mul,mul_comm (t+e),pow_mul];rfl
    _ ≤ (3^r)^2*3^(t+s-r) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx.le _)
    _ = _ := by rw [sq,mul_right_comm,← pow_add,Nat.add_sub_of_le (by omega : r≤t+s)]

theorem discount (e s t r : ℕ) (hr : r≤t) :
    4^(t+e)*cells e s t r ≤ 3^(t+s)*3^r := by
  induction s generalizing t r with
  | zero =>
    rw [cells]
    split
    · exact paid e 0 t r hr (by assumption)
    · simp
  | succ s ih =>
    rw [cells]
    split
    · exact paid e (s+1) t r hr (by assumption)
    · have he := ih (t+1) r (by omega)
      have ho := ih (t+1) (r+1) (by omega)
      rw [show t+1+e=t+e+1 by omega,pow_succ,show t+1+s=t+(s+1) by omega] at he ho
      rw [pow_succ (3:ℕ) r] at ho
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0<4)
      linarith only [he,ho]

theorem kraft (e k : ℕ) : 4^e*cells e k 0 0 ≤ 3^k := by
  simpa using discount e k 0 0 (by omega)

theorem fourth (k : ℕ) : 65536*cells 8 k 0 0 ≤ 3^k := kraft 8 k

/-- Two geometric series, one for each possible parity of the gap.
The negative tree update with a doublings has child
(2^(a+1) u + 1)/3. Its potential is the child minus one. -/
noncomputable def stream (u : ℝ) (a : ℕ) : ℝ :=
  (2/3)*((4/3)*u/2^a - (16/15)/4^a)

theorem telescope (u : ℝ) (a : ℕ) :
    stream u a = ((2^(a+1)*u+1)/3-1)/4^a + stream u (a+2) := by
  unfold stream
  rw [pow_add (2:ℝ) a 2,pow_add (4:ℝ) a 2,pow_succ,show (4:ℝ)^a=(2^a)^2 by rw [← pow_mul,mul_comm,pow_mul];norm_num]
  field_simp
  ring

theorem contract_even (u : ℝ) (hu : 4 ≤ u) : stream u 0 ≤ 128/135*(u-1) := by
  unfold stream
  norm_num
  linarith

theorem contract_odd (u : ℝ) (hu : 2 ≤ u) : stream u 1 ≤ 128/135*(u-1) := by
  unfold stream
  norm_num
  linarith

#print axioms fourth
#print axioms telescope
#print axioms contract_even
#print axioms contract_odd
end CollatzConjecture.ForkCrossingMass
