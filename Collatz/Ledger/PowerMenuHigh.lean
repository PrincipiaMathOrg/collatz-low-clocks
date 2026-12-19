import Collatz.Ledger.PowerMenuReset
import Collatz.Ledger.PowerMenuLow

/-! At and above Q the whole list costs at most a small share. -/
namespace CollatzConjecture.PowerMenu
open PairedWalk
noncomputable section
set_option maxRecDepth 44000
set_option maxHeartbeats 27000000

variable {s v : State} {Q m : ℕ} {B : ℝ}

theorem grown (a : Scale Q m) (j : Reset Q m s v) :
    ((Q:ℝ)/r^Q)*avg (block Q) grow v ≤ 5000*r^(s.1-Q) := by
  have p:=r_pos
  have e:=envelope a j.near
  have w:=mul_le_mul_of_nonneg_left (grow_many (block Q) v) (Nat.cast_nonneg (α:=ℝ) Q)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact w.trans e

theorem first (a : Scale Q m) (j : Reset Q m s v) :
    avg (block Q) g v ≤ ((s.1-Q:ℕ):ℝ)+11*m+11 := by
  have z : (block Q:ℝ) ≤ (10*((m:ℝ)+1))^2 := by
    have b : (Q:ℝ) ≤ ((m:ℝ)+1)^2 := by exact_mod_cast a.above
    unfold block
    push_cast
    linarith
  have g0 : g v ≤ ((s.1-Q:ℕ):ℝ)+m+1 := by unfold g;exact_mod_cast j.near
  linarith only [g0, first_many (block Q) v (by positivity) z]

def share (Q m : ℕ) (s : State) :=
  1120*(m:ℝ)*r^(s.1-Q)+(rad s/bottom s)/Q

theorem reset_cost (a : Scale Q m) (j : Reset Q m s v) (b : B ≤ m) :
    avg (block Q) (cost B Q) v ≤ share Q m s := by
  have p : (10:ℝ)^7 ≤ m := by exact_mod_cast a.large
  have u : 1≤r^(s.1-Q) := one_le_pow₀ one_r
  have c : (10:ℝ)^7 * r^(s.1-Q) ≤ m*r^(s.1-Q) :=
    mul_le_mul_of_nonneg_right p (by linarith)
  have d : (m:ℝ) ≤ m*r^(s.1-Q) := le_mul_of_one_le_right (by positivity) u
  unfold share
  linarith only [estimate a j B,first a j,radius_block a j,grown a j,b,u,c,d,linear (s.1-Q)]

theorem affordable (a : Scale Q m) (h : Q ≤ s.1) (b : 0≤B) (n : ℕ)
    (u : n*10000 ≤ m) : (n:ℝ)*share Q m s ≤ 0.12 *cost B Q s := by
  have z : (n:ℝ)*10000 ≤ m := by exact_mod_cast u
  have y : (m:ℝ)^2 ≤ Q := by exact_mod_cast a.below
  have w : (m:ℝ)*4 ≤ Q := by
    have t:=a.room
    exact_mod_cast (show m*4≤Q by omega)
  have p : 0<(Q:ℝ) := by exact_mod_cast (show 0<Q by have:=a.room;omega)
  have f : (n:ℝ)*(1120*m) ≤ 0.12*Q := by
    nlinarith only [y,mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α:=ℝ) m),
      Nat.cast_nonneg (α:=ℝ) Q]
  have q : (n:ℝ)/Q ≤ 0.12 := by rw [div_le_iff₀ p];linarith
  have rp:=r_pos
  have r0:=rad_nn s
  have bp:=bottom_pos s
  have x :=mul_le_mul_of_nonneg_right q (by positivity : 0≤rad s/bottom s)
  rw [div_mul_eq_mul_div,mul_div_assoc] at x
  unfold share
  linarith only [big s b h,x,mul_le_mul_of_nonneg_right f (by positivity : 0≤r^(s.1-Q))]

theorem lo_fee (s : State) : fee (lo s) ≤ fee s + 1 := by
  have l : g s ≤ g (lo s) ∧ g (lo s)≤g s+1 := by
    unfold g lo
    split <;> simp
  have p:=g_nn s
  have q:=g_nn (lo s)
  have r0:=rad_nn (lo s)
  have z : rad (lo s) ≤ rad s+1 := by
    have a:=mass_lo s
    rw [←rad_sq,←rad_sq] at a
    apply le_of_sq_le_sq _ (by have:=rad_nn s;positivity)
    nlinarith [rad_nn s]
  have e : bottom s ≤ bottom (lo s) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  unfold fee
  refine (div_le_div_of_nonneg_left (by positivity) (bottom_pos s) e).trans ?_
  rw [←sub_le_iff_le_add',←sub_div,div_le_iff₀ (bottom_pos s),bottom]
  linarith only [z,l.2,cap_real (lo s),Nat.cast_nonneg (α:=ℝ) (cap s),
    p,sq_nonneg (g s),pow_nonneg p 3]

theorem lo_cost (a : Scale Q m) (h : Q ≤ s.1) (b : 0≤B) :
    cost B Q (lo s) ≤ 1.01*cost B Q s := by
  have u:=grades s
  have t : H (lo s).1≤H s.1+1 := H_close u.2.2.1
  have j : g (lo s) ≤ g s+1 := by unfold g;exact_mod_cast u.2.2.1
  have z : core (lo s) ≤ core s+101 := by unfold core D;linarith only [j,t]
  have e : r^((lo s).1-Q) ≤ r^(s.1-Q)*r := by
    rw [←pow_succ];exact pow_le_pow_right₀ one_r (by omega)
  have q := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) Q)
  have w : 10^14 ≤ (Q:ℝ)*r^(s.1-Q) :=
    le_trans (by exact_mod_cast a.room.2 : (10:ℝ)^14 ≤ Q)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_r))
  have p := div_nonneg (rad_nn s) (bottom_pos s).le
  have l:=big s b h
  have v : extra Q (lo s) ≤ extra Q s+0.001*Q*r^(s.1-Q) := by
    conv_rhs at q => rhs;rhs;unfold r
    unfold extra
    linarith only [q]
  have d : cost B Q (lo s)≤cost B Q s+102+0.001*Q*r^(s.1-Q) := by
    unfold cost
    linarith only [v,z,lo_fee s]
  linarith only [d,l,w,p]

#print axioms reset_cost
#print axioms affordable
#print axioms lo_cost
end
end CollatzConjecture.PowerMenu
