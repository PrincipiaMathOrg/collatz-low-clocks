import Collatz.Ledger.PowerMenuState
import Collatz.Ledger.PowerMenuMoments

/-! A charge linear in the height up to Q and geometric above Q. -/
namespace CollatzConjecture.PowerMenu
open PairedWalk
noncomputable section
set_option maxRecDepth 44000
set_option maxHeartbeats 26000000

variable {s : State} {k Q n : ℕ} {c : ℤ} {B : ℝ}

def bottom (s : State) := (g s+100)^3
def fee (s : State) := (rad s+8*cap s)/bottom s
def core (s : State) := g s + 100*D s
def extra (Q : ℕ) (s : State) := (Q:ℝ)*(r^(s.1-Q)-1)
def cost (B : ℝ) (Q : ℕ) (s : State) := B+core s+fee s+extra Q s
def save (Q : ℕ) : ℝ := 1/((Q:ℝ)+100)^3

theorem bottom_pos (s : State) : 0<bottom s := by
  have := g_nn s
  unfold bottom
  positivity

theorem bottom_large (s : State) : 100^3≤bottom s :=
  pow_le_pow_left₀ (by norm_num) (le_add_of_nonneg_left (g_nn s)) _

theorem fee_nn (s : State) : 0≤fee s := by
  have:=rad_nn s
  have:=bottom_pos s
  unfold fee
  positivity

theorem core_min (s : State) : g s≤core s :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (H_nn _))

theorem core_cap (s : State) : core s≤101*g s := by
  have t (k : ℕ) : H k≤(k:ℝ) := by
    induction k with
    | zero => simp [H]
    | succ k ih =>
      rw [Nat.cast_succ]
      exact (H_close (show k+1≤k+1 by omega)).trans (by linarith)
  unfold core D g
  linarith only [t s.1]

theorem cap_real (s : State) : (cap s:ℝ) ≤ 2*g s := by
  unfold g
  exact_mod_cast cap_le s

theorem extra_nn (Q : ℕ) (s : State) : 0≤extra Q s :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ one_r))

theorem extra_low (l : s.1≤Q) : extra Q s=0 := by
  simp [extra,Nat.sub_eq_zero_of_le l]

theorem lower (s : State) (B : ℝ) (Q : ℕ) : B+g s+fee s≤cost B Q s := by
  unfold cost
  linarith only [core_min s,extra_nn Q s]

theorem mincost (s : State) (B : ℝ) (Q : ℕ) : B≤cost B Q s := by
  linarith only [lower s B Q,g_nn s,fee_nn s]

theorem big (s : State) (p : 0 ≤ B) (h : Q ≤ s.1) :
    (Q:ℝ)*r^(s.1-Q) + rad s / bottom s ≤ cost B Q s := by
  have t : (Q:ℝ) ≤ g s := by unfold g;exact_mod_cast h
  have u : rad s / bottom s ≤ fee s :=
    div_le_div_of_nonneg_right (by simp) (bottom_pos s).le
  unfold cost extra
  linarith only [p,t,u,core_min s]

theorem save_pos (Q : ℕ) : 0<save Q := by unfold save; positivity
theorem save_le (Q : ℕ) : save Q ≤ 1 :=
  div_le_self (by norm_num) (one_le_pow₀ (by linarith [(Nat.cast_nonneg (α:=ℝ) Q)]))

theorem save_bound (l : s.1≤Q) : save Q≤1/bottom s := by
  have u : g s ≤ (Q:ℝ) := by unfold g;exact_mod_cast l
  have v:=g_nn s
  apply one_div_le_one_div_of_le (bottom_pos s)
  unfold bottom
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem fee_even (p : 0<k) (z : c%2=0) :
    avg 1 fee (k,c) ≤ fee (k,c)-1/bottom (k,c) := by
  let s : State := (k,c)
  have e : (cap (lo s):ℝ)+(cap (hi s):ℝ)+1 ≤ 2*cap s := by exact_mod_cast loses p z
  have a : bottom (lo s)=bottom s := by simp [s,bottom,lo,g,z]
  have b : bottom (hi s)=bottom s := by simp [s,bottom,hi,g,z]
  change avg 1 fee s ≤ fee s - 1/bottom s
  rw [avg,avg,avg,fee,fee,fee,a,b,←add_div,←sub_div,div_right_comm]
  apply div_le_div_of_nonneg_right _ (bottom_pos s).le
  linarith only [radius_one s,rad_nn s,e]

theorem bottom_ratio (u : State) (l : s.1 ≤ u.1+1) :
    bottom s ≤ (101/100)^3*bottom u := by
  have a : g s ≤ g u+1 := by unfold g;exact_mod_cast l
  have b:=g_nn u
  have v:=g_nn s
  unfold bottom
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem fee_ratio (u : State) (l : s.1 ≤ u.1+1) (a : u.1 ≤ s.1+1) :
    fee u ≤ (101/100)^3*(rad u+16*(g s+1))/bottom s := by
  have p : g u≤g s+1 := by unfold g;exact_mod_cast a
  have e : rad u+8*cap u≤rad u+16*(g s+1) := by linarith only [cap_real u,p]
  rw [fee,div_le_div_iff₀ (bottom_pos u) (bottom_pos s)]
  have := rad_nn u
  calc
    _ ≤ (rad u+8*cap u)*((101/100)^3*bottom u) :=
      mul_le_mul_of_nonneg_left (bottom_ratio u l) (by positivity)
    _ = (101/100)^3*(rad u+8*cap u)*bottom u := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (by norm_num))
      (bottom_pos u).le

theorem fee_step (s : State) :
    avg 1 fee s ≤ fee s+18/(g s+100)^2 := by
  have t:=grades s
  have a:=fee_ratio (lo s) t.1 t.2.2.1
  have b:=fee_ratio (hi s) t.2.1 t.2.2.2
  have p:=g_nn s
  have e : 18/(g s+100)^2 = 18*(g s+100)/bottom s := by
    rw [bottom,pow_succ]
    field_simp
  rw [avg,avg,avg,e]
  conv_rhs => rw [fee,←add_div]
  refine (div_le_div_of_nonneg_right (add_le_add a b) (by norm_num : (0:ℝ)≤2)).trans ?_
  rw [←add_div,div_right_comm]
  apply div_le_div_of_nonneg_right _ (bottom_pos s).le
  linarith only [radius_one s,rad_nn s,p,Nat.cast_nonneg (α:=ℝ) (cap s)]

#print axioms big
#print axioms fee_even
#print axioms fee_step
end
end CollatzConjecture.PowerMenu
