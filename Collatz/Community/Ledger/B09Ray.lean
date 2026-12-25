import Collatz.Community.Ledger.B09Carried

/-! Moving down an arbitrarily long ternary ray. -/
namespace CollatzConjecture.B09Ray
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t


private theorem base {B t : ℕ} (paid : Paid P B)
    (res : t%8=5) (cost : 162*(2^19*t)≤B) :
    P (2^19*t-1) ↔ P 1 := by
  obtain ⟨u,hu⟩ : ∃ u, t=5+8*u := ⟨t/8,by omega⟩
  refine Iff.trans ?_ (interval inv paid (n:=2^9*t-1) (by omega) (by omega))
  rw [shortcutLabel_two_pow_mul_sub_one inv,shortcutLabel_two_pow_mul_sub_one inv,hu]
  rw [hu] at cost
  rw [show 3^19*(5+8*u)-1=5811307334+2^3*1162261467*u by omega,
    nf inv 3 5811307334 1162261467 6537720752 10460353203 u (by decide +kernel),
    show 3^9*(5+8*u)-1=98414+2^3*19683*u by omega,
    nf inv 3 98414 19683 110717 177147 u (by decide +kernel)]
  have p0 := paid (377487316+2^26*9*u) (by omega) (by unfold Bottom; omega) (by omega)
  rw [show 9*(377487316+2^26*9*u)-1=3397385843+2^26*81*u by omega,
    nf inv 26 377487316 9 6537720752 10460353203 u (by decide +kernel),
    nf inv 26 3397385843 81 8968066 14348907 u (by decide +kernel)] at p0
  have p1 := paid (424673236+2^23*81*u) (by omega) (by unfold Bottom; omega) (by omega)
  rw [show 9*(424673236+2^23*81*u)-1=3822059123+2^23*729*u by omega,
    nf inv 23 424673236 81 726413417 1162261467 u (by decide +kernel),
    nf inv 23 3822059123 729 8968066 14348907 u (by decide +kernel)] at p1
  have p2 := paid (212336596+2^22*81*u) (by omega) (by unfold Bottom; omega) (by omega)
  rw [show 9*(212336596+2^22*81*u)-1=1911029363+2^22*729*u by omega,
    nf inv 22 212336596 81 726413417 1162261467 u (by decide +kernel),
    nf inv 22 1911029363 729 80712587 129140163 u (by decide +kernel)] at p2
  have p3 := paid (268738507+2^16*6561*u) (by omega) (by unfold Bottom; omega) (by omega)
  rw [show 9*(268738507+2^16*6561*u)-1=2418646562+2^16*59049*u by omega,
    nf inv 16 268738507 6561 8968067 14348907 u (by decide +kernel),
    nf inv 16 2418646562 59049 80712587 129140163 u (by decide +kernel)] at p3
  have p4 := paid (11796436+2^21*9*u) (by omega) (by unfold Bottom; omega) (by omega)
  rw [show 9*(11796436+2^21*9*u)-1=106167923+2^21*81*u by omega,
    nf inv 21 11796436 9 8968067 14348907 u (by decide +kernel),
    nf inv 21 106167923 81 8968036 14348907 u (by decide +kernel)] at p4
  have p5 := paid (424671787+2^23*81*u) (by omega) (by unfold Bottom; omega) (by omega)
  rw [show 9*(424671787+2^23*81*u)-1=3822046082+2^23*729*u by omega,
    nf inv 23 424671787 81 110717 177147 u (by decide +kernel),
    nf inv 23 3822046082 729 8968036 14348907 u (by decide +kernel)] at p5
  exact p0.trans (p1.symm.trans (p2.trans (p3.symm.trans (p4.trans (p5.symm)))))

theorem step {B t : ℕ} (paid : Paid P B)
    (pos : 0<t) (cost : 162*(2^19*t)≤B) :
    P (2^19*t-1) ↔ P (2^18*t-1) := by
  obtain ⟨u,rfl⟩ : ∃ u, t=u+1 := ⟨t-1,by omega⟩
  rw [shortcutLabel_two_pow_mul_sub_one inv,shortcutLabel_two_pow_mul_sub_one inv]
  rw [show 3^19*(u+1)-1=1162261466+2^0*1162261467*u by omega,
    nf inv 0 1162261466 1162261467 1162261466 1162261467 u (by decide +kernel),
    show 3^18*(u+1)-1=387420488+2^0*387420489*u by omega,
    nf inv 0 387420488 387420489 387420488 387420489 u (by decide +kernel)]
  have p0 := paid (75497428+2^23*9*u) (by omega) (by unfold Bottom; omega) (by omega)
  rw [show 9*(75497428+2^23*9*u)-1=679476851+2^23*81*u by omega,
    nf inv 23 75497428 9 1162261466 1162261467 u (by decide +kernel),
    nf inv 23 679476851 81 14348900 14348907 u (by decide +kernel)] at p0
  have p1 := paid (84934612+2^20*81*u) (by omega) (by unfold Bottom; omega) (by omega)
  rw [show 9*(84934612+2^20*81*u)-1=764411507+2^20*729*u by omega,
    nf inv 20 84934612 81 387420488 387420489 u (by decide +kernel),
    nf inv 20 764411507 729 14348900 14348907 u (by decide +kernel)] at p1
  exact p0.trans (p1.symm)

theorem ray {B t L : ℕ} (paid : Paid P B)
    (res : t%8=5) (depth : 19≤L) (cost : 162*(2^L*t)≤B) :
    P (2^L*t-1) ↔ P 1 := by
  induction L,depth using Nat.le_induction with
  | base => exact base inv paid res cost
  | succ L hl ih =>
    rw [pow_succ',Nat.mul_assoc] at cost ⊢
    have e : 2*(2^L*t)=2^19*(2^(L-18)*t) := by
      rw [←Nat.mul_assoc,←Nat.mul_assoc,←pow_add,←pow_succ',show 19+(L-18)=L+1 by omega]
    have f : 2^18*(2^(L-18)*t)=2^L*t := by
      rw [←Nat.mul_assoc,←pow_add,show 18+(L-18)=L by omega]
    have tp : 0<t := by omega
    rw [e, step inv paid (by positivity) (by rw [←e];exact cost),f]
    exact ih (by omega)

#print axioms ray
end CollatzConjecture.B09Ray
