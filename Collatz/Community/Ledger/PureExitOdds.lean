import Collatz.Community.Ledger.MixedLateCrossing
namespace CollatzConjecture.PureExitOdds
open Function MixedBundleTrajectory
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

def odds : ℕ → ℕ → ℕ
  | 0,_=>0
  | r+1,x=>(if Even x then 0 else 1)+odds r (shortcutStep x)

theorem lower (r x : ℕ) : 3^odds r x*x≤2^r*shortcutStep^[r] x := by
  induction r generalizing x with
  | zero=>simp [odds]
  | succ r ih=>
    have head : 3^(if Even x then 0 else 1)*x≤2*shortcutStep x := by
      simp only [shortcutStep,Nat.even_iff];split <;> omega
    have h:=Nat.mul_le_mul_left (3^odds r (shortcutStep x)) head
    have d:=Nat.mul_le_mul_left 2 (ih (shortcutStep x))
    rw [odds,pow_add,pow_succ,iterate_succ_apply]
    exact (le_of_eq (by ring)).trans (h.trans ((le_of_eq (by ring)).trans (d.trans_eq (by ring))))

private theorem leftPower (X k o : ℕ) : X^(1054*k+150*o+95)=((X^1054)^k*(X^150)^o)*X^95 := by
  rw [pow_add X _ 95,pow_add X (1054*k) (150*o),pow_mul X 1054 k,pow_mul X 150 o]

private theorem rightPower (X Y k o : ℕ) : ((Y^665)^k*(Y^95)^o)*X^95=(X*(Y^(7*k)*Y^o))^95 := by
  rw [mul_pow X _ 95,mul_pow (Y^(7*k)) (Y^o) 95]
  rw [←pow_mul Y 665 k,←pow_mul Y 95 o,←pow_mul Y (7*k) 95,←pow_mul Y o 95]
  rw [show 665*k=7*k*95 by omega,show 95*o=o*95 by omega,mul_comm _ (X^95)]

private theorem scale {k r o : ℕ} (bound : 95*r≤9*k+150*o+95) :
    2^(11*k+r)≤2*(3^(7*k)*3^o) := by
  have p:=Nat.pow_le_pow_left (by decide +kernel : (2:ℕ)^1054≤3^665) k
  have q:=Nat.pow_le_pow_left (by decide +kernel : (2:ℕ)^150≤3^95) o
  have low:=Nat.mul_le_mul_right (2^95) (Nat.mul_le_mul p q)
  have e : (2^(11*k+r))^95≤2^(1054*k+150*o+95) := by
    rw [←pow_mul];apply Nat.pow_le_pow_right (by decide);omega
  have h : (2^(11*k+r))^95≤(2*(3^(7*k)*3^o))^95 := by
    exact e.trans ((leftPower 2 k o).le.trans (low.trans (rightPower 2 3 k o).le))
  by_contra! bad
  exact (Nat.not_lt_of_ge h) (Nat.pow_lt_pow_left bad (by decide : 95≠0))

/-- A necessary lower bound on the post-exit clock, taking every observed odd step into account. -/
theorem obstruction (k r : ℕ) (bound : 95*r≤9*k+150*odds r (3^(7*k+6)-17)+95) :
    81000*B k 1<196609*shortcutStep^[a k+r] (9*B k 1-1) := by
  let u:=(3:ℕ)^(7*k+6)-17
  let o:=odds r u
  let x:=shortcutStep^[r] u
  have sc:=scale (k:=k) (r:=r) (o:=o) bound
  rw [pow_add] at sc
  have lo : 3^o*u≤2^r*x:=lower r u
  have pp : 0<(3:ℕ)^(7*k) := pow_pos (by decide) _
  have uf : 712*3^(7*k)≤u := by unfold u;rw [pow_add];omega
  have bigger:=Nat.mul_le_mul_right (3^o) uf
  have bform : B k 1≤2^(11*k)*512 := by unfold B a;rw [pow_add];omega
  have bnd:=Nat.mul_le_mul_right (2^r) bform
  have pot : 0<3^(7*k)*3^o := mul_pos pp (pow_pos (by decide) _)
  have g : 712*(3^(7*k)*3^o)≤2^r*x := by
    rw [←Nat.mul_assoc];exact bigger.trans ((Nat.mul_comm _ _).le.trans lo)
  have br : B k 1*2^r≤1024*(3^(7*k)*3^o) := by
    exact bnd.trans ((by ring : 2^(11*k)*512*2^r=512*(2^(11*k)*2^r)).le.trans
      ((Nat.mul_le_mul_left 512 sc).trans_eq (by ring)))
  have bound2 : 81000*(B k 1*2^r)<196609*(2^r*x) := by omega
  have cmp : (81000*B k 1)*2^r<(196609*x)*2^r := by simpa only [Nat.mul_assoc,Nat.mul_comm x (2^r)] using bound2
  rw [Nat.add_comm,iterate_add_apply,(MixedLateMargins.exit k).2]
  exact Nat.lt_of_mul_lt_mul_right cmp
#print axioms lower
#print axioms obstruction
end CollatzConjecture.PureExitOdds
