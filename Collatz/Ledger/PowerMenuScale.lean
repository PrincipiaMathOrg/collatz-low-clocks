import Collatz.Ledger.PowerMenuMoments

/-! The reset length and the elementary uniform constants. -/
namespace CollatzConjecture.PowerMenu
open PairedWalk
noncomputable section
set_option maxRecDepth 44000
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 3000

structure Scale (Q m : ℕ) : Prop where
  large : 10^7 ≤ m
  below : m^2 ≤ Q
  above : Q ≤ (m+1)^2

variable {Q m v t : ℕ}

theorem Scale.room (s : Scale Q m) : 4*(m+1) ≤ Q ∧ 10^14 ≤ Q := by
  have p:=s.large
  have b:=s.below
  constructor <;> nlinarith

theorem linear (t : ℕ) : (t:ℝ) ≤ 1000*r^t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [Nat.cast_succ,pow_succ]
    have v : (1:ℝ)≤r^t := one_le_pow₀ one_r
    conv_rhs => rhs; rhs; unfold r
    linarith

theorem envelope (a : Scale Q m) (e : v≤t+m+1) :
    (Q:ℝ)*(2*M^(100*Q)*r^v) ≤ 5000*r^t*r^Q := by
  have z : M^400 ≤ r := by norm_num [M,r]
  have w : M^(100*Q)*r^(m+1+Q/2) ≤ r^Q := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by have:=r_pos;positivity)
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,show 100*Q*4=400*Q by omega,pow_mul M]
    have mh:=M_one
    have rp:=r_pos
    calc
      _ ≤ r^Q * r^((m+1+Q/2)*4) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) z Q) (by positivity)
      _ ≤ _ := by
        rw [←pow_add]
        apply pow_le_pow_right₀ one_r
        have:=a.room
        omega
  have x : (2:ℝ)*Q ≤ 5000*r^(Q/2) := by
    have l : 2*Q ≤ 5*(Q/2) := by have:=a.room;omega
    have i : (2:ℝ)*Q ≤ 5*((Q/2:ℕ):ℝ) := by exact_mod_cast l
    linarith only [i,linear (Q/2)]
  have l : r^v ≤ r^t*r^(m+1) := by
    rw [←pow_add]
    exact pow_le_pow_right₀ one_r (by omega)
  have rp:=r_pos
  have mp : 0<M := by linarith [M_one]
  calc
    _ = 2*(Q:ℝ)*(M^(100*Q)*r^v) := by ring
    _ ≤ (5000*r^(Q/2))*(M^(100*Q)*(r^t*r^(m+1))) := by gcongr
    _ = 5000*r^t*(M^(100*Q)*r^(m+1+Q/2)) := by rw [pow_add r (m+1)];ring
    _ ≤ _ := by gcongr

theorem decay (Q : ℕ) :
    (29/30:ℝ)^(100*Q)*3^(2*Q) ≤ 1/2^Q := by
  rw [pow_mul,pow_mul,←mul_pow,←one_pow (M:=ℝ) Q,←div_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem polynomial (l : 64≤Q) : 27*(Q:ℝ)^4 ≤ 2^Q := by
  induction Q, l using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have t : (64:ℝ)≤n := by exact_mod_cast hn
    have a : (n:ℝ)+1≤(65/64)*n := by linarith
    rw [Nat.cast_succ,pow_succ (2:ℝ)]
    calc
      _ ≤ 27*((65/64)*(n:ℝ))^4 := by gcongr
      _ ≤ _ := by rw [mul_pow];linarith only [ih,show (0:ℝ)≤(n:ℝ)^4 by positivity]

#print axioms envelope
#print axioms decay
#print axioms polynomial
end
end CollatzConjecture.PowerMenu
