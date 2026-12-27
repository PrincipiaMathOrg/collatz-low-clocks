import Collatz.Ledger.PowerMenuScale
import Collatz.Ledger.PowerMenuCost

/-!
# The cost of a choice after an ordinary block

Every available branch can be followed at once. Its height returns
to a neighborhood of the origin, but the intercept error can be
exponentially large. Give it 100Q steps to shrink before recursing.
-/
namespace CollatzConjecture.PowerMenu
open PairedWalk
noncomputable section
set_option maxRecDepth 44000
set_option maxHeartbeats 26000000

variable {s v : State} {Q m : ℕ} {B : ℝ}

structure Reset (Q m : ℕ) (s v : State) : Prop where
  high : Q ≤ s.1
  near : v.1 ≤ s.1-Q+m+1
  down : s.1 ≤ v.1+2*Q
  radius : rad v ≤ 3^(2*Q)*(rad s+1)

def block (Q : ℕ) := 100*Q
def penalty (Q : ℕ) (s : State) := min (1/100^3) (27*(Q:ℝ)^3 /bottom s)

theorem compare_bottom (u : State) (p : 1≤Q) (l : s.1≤u.1+102*Q) :
    1/bottom u ≤ penalty Q s := by
  have b : g s≤g u+102*Q := by unfold g; exact_mod_cast l
  have q : 1≤(Q:ℝ) := by exact_mod_cast p
  have a:=g_nn u
  have d:=g_nn s
  have k : g s+100 ≤ 3*Q*(g u+100) := by nlinarith
  have t:=pow_le_pow_left₀ (by positivity) k 3
  rw [mul_pow,mul_pow] at t
  apply le_min (one_div_le_one_div_of_le (by norm_num) (bottom_large u))
  rw [div_le_div_iff₀ (bottom_pos u) (bottom_pos s)]
  unfold bottom
  linarith only [t]

theorem pay_overflow (Q : ℕ) (u : State) :
    extra Q u ≤ ((Q:ℝ)/r^Q)*grow u := by
  have p:=r_pos
  rcases le_total u.1 Q with l|l
  · rw [extra_low l,grow]
    positivity
  unfold grow extra
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have a : r^(u.1-Q)*r^Q=r^u.1 := by rw [←pow_add,Nat.sub_add_cancel l]
  linarith only [congrArg (fun t=>(Q:ℝ)*t) a,show (0:ℝ) ≤ Q*r^Q by positivity]

theorem fee_cap (u : State) (p : 1≤Q) (l : s.1≤u.1+102*Q) :
    fee u ≤ 1/10+penalty Q s*rad u := by
  have e : 8*(cap u:ℝ)/bottom u ≤ 1/10 := by
    rw [div_le_iff₀ (bottom_pos u),bottom]
    have t:=g_nn u
    linarith only [cap_real u,t,sq_nonneg (g u),pow_nonneg t 3]
  have t:=mul_le_mul_of_nonneg_right (compare_bottom u p l) (rad_nn u)
  rw [div_mul_eq_mul_div,one_mul] at t
  rw [fee,add_div]
  linarith only [t,e]

theorem estimate (a : Scale Q m) (j : Reset Q m s v) (B : ℝ) :
    avg (block Q) (cost B Q) v ≤
      (B+1/10)+101*avg (block Q) g v+penalty Q s*avg (block Q) rad v+
        ((Q:ℝ)/r^Q)*avg (block Q) grow v := by
  let f := fun u:State => (B+1/10)+101*g u+penalty Q s*rad u+((Q:ℝ)/r^Q)*grow u
  have z : avg (block Q) (cost B Q) v ≤ avg (block Q) f v := by
    apply local_mono
    intro u l
    have d:=j.down
    unfold block at l
    have e:=fee_cap u (s:=s) (Q:=Q) (by have:=a.room;omega) (by omega)
    unfold f cost
    linarith only [core_cap u,pay_overflow Q u,e]
  simp only [f,avg_add,avg_scale,const] at z
  exact z

theorem radius_block (a : Scale Q m) (j : Reset Q m s v) :
    penalty Q s*avg (block Q) rad v ≤ (rad s/bottom s)/Q + 1/2 := by
  have b:=a.room
  have r : (29/30:ℝ)^(100*Q)*rad v ≤ (rad s+1)/2^Q := by
    have t:=mul_le_mul_of_nonneg_left j.radius (by norm_num : (0:ℝ)≤(29/30)^(100*Q))
    rw [←mul_assoc] at t
    have:=rad_nn s
    rw [show (rad s+1)/2^Q=(1/2^Q)*(rad s+1) by ring]
    exact t.trans (mul_le_mul_of_nonneg_right (decay Q) (by positivity))
  have u:=radius_many (100*Q) v
  have c : 1≤(2:ℝ)^Q := one_le_pow₀ (by norm_num)
  have d : avg (block Q) rad v ≤ rad s/2^Q+31 := by
    have z : (1:ℝ)/2^Q≤1 := div_le_self (by norm_num) c
    rw [add_div] at r
    unfold block
    linarith only [r,u,z]
  have q : 0<(Q:ℝ) := by exact_mod_cast (show 0<Q by omega)
  have t:=bottom_pos s
  have w : (27*(Q:ℝ)^3/bottom s)*(rad s/2^Q) ≤ rad s/bottom s/Q := by
    have l:=mul_le_mul_of_nonneg_right (polynomial (Q:=Q) (by omega)) (rad_nn s)
    field_simp
    linarith only [l]
  have pp : 0 ≤ penalty Q s := by unfold penalty;positivity
  have z:=rad_nn s
  have w' : penalty Q s*(rad s/2^Q) ≤ rad s/bottom s/Q :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans w
  have h : penalty Q s*31 ≤ 1/2 := by
    have u : penalty Q s ≤ 1/100^3 := min_le_left _ _
    linarith only [u]
  linarith only [mul_le_mul_of_nonneg_left d pp,w',h]

#print axioms estimate
#print axioms radius_block
end
end CollatzConjecture.PowerMenu
