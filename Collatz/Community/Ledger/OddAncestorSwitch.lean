import Collatz.Community.Ledger.BalancedAlternatingDonors

/- A smaller odd ancestor of the standard odd-run / two-halving companion.
Uses the project's shortcut map and BalancedAlternatingDonors.all_odd_prefix.
The ordinary orbit meeting follows pointwise. No convergence base or table. -/
namespace CollatzConjecture.OddAncestorSwitch
open Function ProtectedRunReturnAlgebra BalancedAlternatingDonors
set_option autoImplicit false
set_option maxHeartbeats 400000

private theorem even_step {x y : ℕ} (eq : x=2*y) : shortcutStep x=y := by
  have he : Even x := ⟨y,by omega⟩
  have h := two_mul_step x
  rw [ite_eq_left he] at h
  omega

private theorem odd_step {x y : ℕ} (hx : x%2=1) (eq : 3*x+1=2*y) :
    shortcutStep x=y := by
  have ho : ¬Even x := by rw [Nat.even_iff]; omega
  have h := two_mul_step x
  rw [ite_eq_right ho] at h
  omega

/-- Run of j+1 odd steps followed by two even steps. The companion can be
    larger than the original n. We will use its own smaller predecessor. -/
theorem run_switch (j v : ℕ) (hv : 0<v) (he : 3^j*v%4=3) :
    shortcutStep^[3+j] (2^(j+1)*v-1) =
      shortcutStep^[2+j] (2^j*v-1) := by
  let r := (3^j*v)/4
  have hr : 3^j*v=4*r+3 := by dsimp [r]; omega
  have e₁ : shortcutStep (3^(j+1)*v-1)=6*r+4 := by
    apply even_step
    rw [pow_succ,show 3^j*3*v=3*(3^j*v) by ring,hr]
    omega
  have e₂ : shortcutStep (6*r+4)=3*r+2 := even_step (by omega)
  have e₃ : shortcutStep (3^j*v-1)=2*r+1 := even_step (by omega)
  have e₄ : shortcutStep (2*r+1)=3*r+2 := odd_step (by omega) (by omega)
  rw [show 3+j=2+(j+1) by omega,iterate_add_apply,all_odd_prefix (j+1) v hv,
    iterate_add_apply,all_odd_prefix j v hv]
  change shortcutStep (shortcutStep (3^(j+1)*v-1))=shortcutStep (shortcutStep (3^j*v-1))
  rw [e₁,e₂,e₃,e₄]

/-- The first companion of this prefix is above n for every positive u.
    A single preceding odd step gives a smaller one. -/
theorem initial_phase (u w : ℕ) (h : 729*u=16*w+11) :
    shortcutStep^[10] (64*u-1)=3*w+2 ∧ 0<w ∧ w<64*u-1 ∧
      64*u-1<(3*w+1)/2 := by
  have hu : 0<u := by omega
  have h6 : shortcutStep^[6] (64*u-1)=16*w+10 := by
    have ha := all_odd_prefix 6 u hu
    rw [show (2:ℕ)^6=64 by norm_num,show (3:ℕ)^6=729 by norm_num,h] at ha
    omega
  have e₁ : shortcutStep (16*w+10)=8*w+5 := even_step (by omega)
  have e₂ : shortcutStep (8*w+5)=12*w+8 := odd_step (by omega) (by omega)
  have e₃ : shortcutStep (12*w+8)=6*w+4 := even_step (by omega)
  have e₄ : shortcutStep (6*w+4)=3*w+2 := even_step (by omega)
  refine ⟨?_, by omega, by omega, by omega⟩
  rw [show (10:ℕ)=4+6 by norm_num,iterate_add_apply,h6]
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (16*w+10))))=_
  rw [e₁,e₂,e₃,e₄]

private theorem join_clocks (f : ℕ → ℕ) (j n w x y : ℕ)
    (hx : f^[10] n=x) (hy : f w=y) (hs : f^[3+j] x=f^[2+j] y) :
    f^[j+13] n=f^[j+3] w := by
  have hg : f^[j+3] w=f^[2+j] y := by
    rw [show j+3=Nat.succ (2+j) by omega,iterate_succ_apply,hy]
  rw [hg,show j+13=(3+j)+10 by omega,iterate_add_apply,hx]
  exact hs

private theorem odd_from_link (w b : ℕ) (hb : 3*w+3=2*b) :
    shortcutStep w=b-1 := by
  have hodd : w%2=1 := by omega
  exact odd_step hodd (by omega)

theorem family (u w j v : ℕ) (h : 729*u=16*w+11)
    (hv : 0<v) (he : 3^j*v%4=3) (hlink : 3*w+3=2^(j+1)*v) :
    0<w ∧ w<64*u-1 ∧
    shortcutStep^[j+13] (64*u-1)=shortcutStep^[j+3] w := by
  have h2 : 3*w+3=2*(2^j*v) := by
    rw [hlink,pow_succ]; ring
  have ho : shortcutStep w=2^j*v-1 := odd_from_link w _ h2
  have heq : 3*w+2=2^(j+1)*v-1 := by
    rw [← hlink]
    exact (Nat.add_sub_cancel (3*w+2) 1).symm
  have info := initial_phase u w h
  refine ⟨info.2.1,info.2.2.1,?_⟩
  exact join_clocks shortcutStep j (64*u-1) w (2^(j+1)*v-1) (2^j*v-1)
    (info.1.trans heq) ho (run_switch j v hv he)

theorem clocks (t : ℕ) :
    0<104383+186624*t ∧ 104383+186624*t < 146623+262144*t ∧
    shortcutStep^[18] (146623+262144*t) = shortcutStep^[8] (104383+186624*t) := by
  have h := family (2291+4096*t) (104383+186624*t) 5 (4893+8748*t)
    (by omega) (by omega) (by norm_num; omega) (by norm_num; omega)
  rw [show 64*(2291+4096*t)-1=146623+262144*t by omega] at h
  exact h

theorem meetsSmaller (t : ℕ) : MeetsSmaller (146623+262144*t) := by
  obtain ⟨hp,hl,he⟩ := clocks t
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate 18 (146623+262144*t)
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate 8 (104383+186624*t)
  exact ⟨_,i,j,hp,hl,hi.trans (he.trans hj.symm)⟩

#print axioms run_switch
#print axioms initial_phase
#print axioms family
#print axioms clocks
#print axioms meetsSmaller
end CollatzConjecture.OddAncestorSwitch
