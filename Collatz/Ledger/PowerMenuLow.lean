import Collatz.Ledger.PowerMenuCost

/-! Below Q the new cost strictly decreases outside the merger box. -/
namespace CollatzConjecture.PowerMenu
open PairedWalk
noncomputable section
set_option maxRecDepth 44000
set_option maxHeartbeats 24000000

variable {s : State} {k Q n : ℕ} {c : ℤ} {B : ℝ}

def Box (s : State) := s.1=0 ∧ rad s ≤ 10^10

theorem core_step (s : State) : avg 1 core s ≤ core s + 101 := by
  have a:=short_bounds s
  unfold core
  rw [avg_add,avg_scale]
  linarith

theorem split_cost (B : ℝ) (h : s.1<Q) :
    avg 1 (cost B Q) s=B+avg 1 core s+avg 1 fee s := by
  have m:=grades s
  simp only [avg,cost,extra_low (s:=lo s) (Q:=Q) (by omega),
    extra_low (s:=hi s) (Q:=Q) (by omega)]
  ring

theorem ordinary (B : ℝ) (h : s.1<Q) :
    avg 1 (cost B Q) s ≤ cost B Q s+102 := by
  have r : 18/(g s+100)^2 ≤ 1 := by
    have:=g_nn s
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [split_cost B h,cost,extra_low h.le]
  linarith only [core_step s,fee_step s,r]

theorem odd_core (p : 0<k) (z : c%2≠0) :
    avg 1 core (k,c) = core (k,c)-50/((k:ℝ)*(k+1)) := by
  have a:=(fair (s:=(k,c)) p).2
  unfold core
  rw [avg_add,avg_scale,a,height_odd p z]
  unfold D loss
  dsimp only
  have q : 0<(k:ℝ) := by exact_mod_cast p
  field_simp
  <;> ring

theorem odd_drop (p : 0<k) (z : c%2≠0) :
    avg 1 core (k,c)+avg 1 fee (k,c) ≤ core (k,c)+fee (k,c)-1/bottom (k,c) := by
  have n : 0<(k:ℝ) := by exact_mod_cast p
  have a : 50/((k:ℝ)+100)^2 ≤ 50/((k:ℝ)*(k+1)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have b : 1/((k:ℝ)+100)^3 ≤ 1/((k:ℝ)+100)^2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))
  have e:=fee_step (k,c)
  rw [odd_core p z,bottom]
  simp only [g] at e ⊢
  have m : 0≤1/((k:ℝ)+100)^2 := by positivity
  simp only [div_eq_mul_inv] at a b e m ⊢
  linarith only [a,b,e,m]

theorem zero_drop (e : s.1=0) (high : 10^10<rad s) :
    avg 1 fee s ≤ fee s-102 := by
  have u (a : State) (l : a.1 ≤ s.1+1) : fee a ≤ (rad a+16)/100^3 := by
    have p : g a ≤ 1 := by unfold g; exact_mod_cast (show a.1 ≤ 1 by omega)
    have := rad_nn a
    refine (div_le_div_of_nonneg_right (show rad a+8*cap a ≤ rad a+16 by linarith only [cap_real a,p]) (bottom_pos a).le).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (bottom_large a)
  have a:=grades s
  have l : bottom s=(100:ℝ)^3 := by simp [bottom,g,e]
  rw [avg,avg,avg]
  conv_rhs => rw [fee,l]
  linarith only [u (lo s) a.2.2.1,u (hi s) a.2.2.2,radius_one s,high,
    Nat.cast_nonneg (α:=ℝ) (cap s)]

theorem drop (B : ℝ) (h : s.1<Q) (b : ¬Box s) :
    avg 1 (cost B Q) s ≤ cost B Q s-save Q := by
  rw [split_cost B h,cost,extra_low h.le]
  by_cases v : s.1=0
  · have y : 10^10<rad s := lt_of_not_ge (fun u=>b ⟨v,u⟩)
    linarith only [zero_drop v y,core_step s,save_le Q]
  have d:=save_bound h.le
  rcases s with ⟨k,c⟩
  have k0 : 0<k := Nat.pos_of_ne_zero v
  by_cases t : c%2=0
  · have a:=fee_even k0 t
    have w : avg 1 core (k,c)=core (k,c) := by
      simp only [avg,lo,hi,ite_eq_left t,core,D,g]
      ring
    linarith only [d,a,w]
  linarith only [d,odd_drop k0 t]

#print axioms ordinary
#print axioms drop
end
end CollatzConjecture.PowerMenu
