import Collatz.Community.Ledger.PureExitOdds
namespace CollatzConjecture.PureExitSandwich
open Function PureExitOdds MixedBundleTrajectory
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

theorem up (r x n : ℕ) (h : x<2^r*n) : shortcutStep^[r] x<3^odds r x*n := by
  induction r generalizing x n with
  | zero=>simpa [odds] using h
  | succ r ih=>
    rw [odds,iterate_succ_apply,pow_add]
    let m:=3^(if Even x then 0 else 1)
    have shape : shortcutStep x<2^r*(m*n) := by
      have lim : x<2*(2^r*n) := h.trans_eq (by rw [pow_succ];ring)
      unfold m shortcutStep
      simp only [Nat.even_iff];split
      · simp;omega
      · simp only [pow_one]
        rw [show 2^r*(3*n)=3*(2^r*n) by ring];omega
    have next:=ih (shortcutStep x) (m*n) shape
    change _< m*3^odds r (shortcutStep x)*n
    exact next.trans_eq (by ring)

private theorem raiseForm (u v d m e : ℕ) : (u^m*v^e)^d=u^(m*d)*(v^d)^e := by
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm e d]

private theorem highPow (k o r m : ℕ) (h : 29*k+485*o+306*m≤306*r) :
    2^m*3^(7*k+o)≤2^(11*k+r) := by
  have f:=Nat.pow_le_pow_left (by decide +kernel : (3:ℕ)^306≤2^485) (7*k+o)
  have g:=Nat.mul_le_mul_left (2^(m*306)) f
  have eq : 2^(m*306)*(2^485)^(7*k+o)=(2:ℕ)^(m*306+485*(7*k+o)) := by
    rw [pow_add 2 (m*306) (485*(7*k+o)),pow_mul 2 485]
  have z:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show m*306+485*(7*k+o)≤(11*k+r)*306 by omega)
  have all : (2^m*3^(7*k+o))^306≤(2^(11*k+r))^306 :=
    (raiseForm 2 3 306 m (7*k+o)).le.trans (g.trans (eq.le.trans (z.trans (pow_mul 2 (11*k+r) 306).le)))
  by_contra! bad;exact (Nat.not_lt_of_ge all) (Nat.pow_lt_pow_left bad (by decide : 306≠0))

private theorem lowPow (k o r m : ℕ) (h : 665*r≤63*k+1054*o+665*m) :
    2^(11*k+r)≤2^m*3^(7*k+o) := by
  have f:=Nat.pow_le_pow_left (by decide +kernel : (2:ℕ)^1054≤3^665) (7*k+o)
  have g:=Nat.mul_le_mul_left (2^(m*665)) f
  have eq : 2^(m*665+1054*(7*k+o))=2^(m*665)*((2:ℕ)^1054)^(7*k+o) := by
    rw [pow_add,pow_mul 2 1054]
  have z:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show (11*k+r)*665≤ m*665+1054*(7*k+o) by omega)
  have all : (2^(11*k+r))^665≤(2^m*3^(7*k+o))^665 :=
    (pow_mul 2 (11*k+r) 665).symm.le.trans (z.trans (eq.le.trans (g.trans (raiseForm 2 3 665 m (7*k+o)).symm.le)))
  by_contra! bad;exact (Nat.not_lt_of_ge all) (Nat.pow_lt_pow_left bad (by decide : 665≠0))

def U (k : ℕ) := 3^(7*k+6)-17

private theorem geometry (k r : ℕ) :
    let o:=odds r (U k)
    let y:=shortcutStep^[r] (U k)
    712*3^(7*k+o)≤2^r*y ∧ (r≤11*k → 2^r*y<730*3^(7*k+o)) := by
  let u:=U k
  let o:=odds r u
  let y:=shortcutStep^[r] u
  have pos : 0<(3:ℕ)^(7*k) := pow_pos (by decide) _
  have g : 712*3^(7*k)≤u := by unfold u U;rw [pow_add];omega
  have low:=Nat.mul_le_mul_right (3^o) g
  change 712*3^(7*k+o)≤2^r*y ∧ _
  constructor
  · rw [pow_add,←mul_assoc];exact low.trans ((Nat.mul_comm u (3^o)).le.trans (lower r u))
  intro hh
  change 2^r*y<730*3^(7*k+o)
  have capP:=Nat.pow_le_pow_left (by decide : (2:ℕ)^11≤3^7) k
  rw [←pow_mul,←pow_mul] at capP
  have small:=(Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hh).trans capP
  have nonzero:=Nat.two_pow_pos r
  have next:=up r u (u/2^r+1) (by
    rw [Nat.mul_add,Nat.mul_one];have eq:=Nat.mod_add_div u (2^r);have lt:=Nat.mod_lt u nonzero;omega)
  have out:=Nat.mul_lt_mul_of_pos_left next nonzero
  have int : 2^r*(u/2^r+1)≤730*3^(7*k) := by
    rw [Nat.mul_add,Nat.mul_one];have eq:=Nat.mod_add_div u (2^r)
    have uf : u≤729*3^(7*k) := by unfold u U;rw [pow_add];omega
    omega
  have b:=Nat.mul_le_mul_right (3^o) int
  rw [pow_add]
  exact out.trans_le ((by ring : 2^r*(3^o*(u/2^r+1))=(2^r*(u/2^r+1))*3^o).le.trans (b.trans_eq (by ring)))

private theorem parent_bounds (k : ℕ) : 500*2^(11*k)≤B k 1 ∧ B k 1≤512*2^(11*k) := by
  have p:=Nat.two_pow_pos (11*k);unfold B a;rw [pow_add];omega

theorem sufficient (k r m cost : ℕ) (window : r≤11*k)
    (h : 29*k+485*odds r (U k)+306*m≤306*r) (price : cost*730≤81000*500*2^m) (pc : 0<cost) :
    cost*shortcutStep^[r] (U k)<81000*B k 1 := by
  let o:=odds r (U k)
  let y:=shortcutStep^[r] (U k)
  have bound:=highPow k o r m h
  rw [pow_add 2] at bound
  have g : 2^r*y<730*3^(7*k+o) := (geometry k r).2 window
  have t1:=Nat.mul_lt_mul_of_pos_left g pc
  have t2:=Nat.mul_le_mul_right (3^(7*k+o)) price
  have t3:=Nat.mul_le_mul_left (81000*500) bound
  have t4:=Nat.mul_le_mul_right (2^r) (Nat.mul_le_mul_left 81000 (parent_bounds k).1)
  have c : (cost*y)*2^r<(81000*B k 1)*2^r := calc
    _ = cost*(2^r*y) := by ring
    _ < cost*(730*3^(7*k+o)) := t1
    _ = cost*730*3^(7*k+o) := by ring
    _ ≤ 81000*500*2^m*3^(7*k+o) := t2
    _ = 81000*500*(2^m*3^(7*k+o)) := by ring
    _ ≤ 81000*500*(2^(11*k)*2^r) := t3
    _ = 81000*(500*2^(11*k))*2^r := by ring
    _ ≤ _ := t4
  exact Nat.lt_of_mul_lt_mul_right c

theorem necessary (k r m cost : ℕ) (h : 665*r≤63*k+1054*odds r (U k)+665*m)
    (price : 81000*512*2^m<cost*712) : 81000*B k 1<cost*shortcutStep^[r] (U k) := by
  let o:=odds r (U k)
  let y:=shortcutStep^[r] (U k)
  have bound:=lowPow k o r m h
  rw [pow_add 2] at bound
  have g : 712*3^(7*k+o)≤2^r*y := (geometry k r).1
  have positive : 0<(3:ℕ)^(7*k+o):=pow_pos (by decide) _
  have t1:=Nat.mul_le_mul_right (2^r) (Nat.mul_le_mul_left 81000 (parent_bounds k).2)
  have t2:=Nat.mul_le_mul_left (81000*512) bound
  have t3:=Nat.mul_lt_mul_of_pos_right price positive
  have t4:=Nat.mul_le_mul_left cost g
  have c : (81000*B k 1)*2^r<(cost*y)*2^r := calc
    _ ≤ 81000*(512*2^(11*k))*2^r := t1
    _ = 81000*512*(2^(11*k)*2^r) := by ring
    _ ≤ 81000*512*(2^m*3^(7*k+o)) := t2
    _ = 81000*512*2^m*3^(7*k+o) := by ring
    _ < cost*712*3^(7*k+o) := t3
    _ = cost*(712*3^(7*k+o)) := by ring
    _ ≤ cost*(2^r*y) := t4
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_right c

#print axioms sufficient
#print axioms necessary
end CollatzConjecture.PureExitSandwich
