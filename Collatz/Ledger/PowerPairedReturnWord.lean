import Collatz.Ledger.PowerPairedExchangeCut

/-!
# Arbitrary affine returns, at either price

A word is checked at one positive representative with both shortcut
slopes. The common odd segment can have any length k. Require that
the total gain in the leading coefficient is at least one. This
forces strict growth of both values used for the comparison.
-/
namespace CollatzConjecture.PowerPairedExchange
open PowerPairTransfer (Inv)
open PowerPairedLists (Cross Chosen Earlier)
open PowerPairedThird (Tree inv)
open PowerAdjacentRules (Slot)
open PowerAdjacentRoom (Bridge)
open PowerPairedHeight (Common)
open PowerLeftRay (iterate)
open PowerPairedClock (even minus)
open PowerSixShort (turn)
open PowerShortWitness (Missing)
open CatalanMiddle (Gap Prior)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65000

structure Word (h c W B : ℕ) : Prop where
  nonzero : 0<B
  pos : 0<c
  left : shortcutStep^[h] (3*c-1)=B
  right : shortcutStep^[h] (c-1)=3*B-1
  slope : 3*shortcutSlope h (3*c-1)=W
  slope' : shortcutSlope h (c-1)=3*W
  intercept : W*c ≤ 2^h*B

/-- U is the smaller member of the two pairs, M the caller. -/
structure Move (h c W B k q v U M : ℕ) : Prop extends Word h c W B where
  positive : 0<v
  lift : U+1=2^(k+2)*v
  matchOdd : 3^(k+1)*v=2^h*q+c
  endpoint : M=W*q+B
  price : 2^h*2^(k+2) ≤ W*3^(k+1)

variable {P : ℕ → Prop} {h c W B k q v U M i j n d b a x y z m w u l e f : ℕ}
    {t : Slot → ℕ}

theorem Word.run (p : Word h c W B) (q : ℕ) :
    shortcutStep^[h] (3*(2^h*q+c)-1)=W*q+B ∧
    shortcutStep^[h] (2^h*q+c-1)=3*(W*q+B)-1 := by
  have r:=p.pos
  have bp:=p.nonzero
  have s:=p.slope
  have r₁ : 3*(2^h*q+c)-1=(3*c-1)+2^h*(3*q) := by
    rw [←mul_assoc (2^h),mul_comm (2^h) 3,mul_assoc]
    omega
  rw [r₁,show 2^h*q+c-1=c-1+2^h*q by omega, shortcutIterate_add_pow,
    shortcutIterate_add_pow,p.left,p.right,p.slope',
    ←mul_assoc (shortcutSlope h (3*c-1)),mul_comm _ 3,s,mul_assoc]
  omega

theorem Move.lower (p : Move h c W B k q v U M) :
    0 < 2^(k+1)*v-1 ∧ 2^(k+1)*v-1 < U := by
  have r:=p.lift
  rw [pow_succ' _ (k+1),mul_assoc] at r
  have a:=p.positive
  have l : 2≤2^(k+1)*v := by
    rw [pow_succ',mul_assoc]
    have : 0<2^k*v := by positivity
    omega
  omega

theorem Move.cost (p : Move h c W B k q v U M) :
    W*(3^(k+1)*v) ≤ 2^h*M := by
  rw [p.matchOdd,p.endpoint,mul_add,mul_add (2^h),mul_left_comm W]
  have u:=p.intercept
  omega

theorem Move.cheaper (p : Move h c W B k q v U M) : U<M := by
  have a:=Nat.mul_le_mul_right v p.price
  rw [mul_assoc,mul_assoc W,←p.lift] at a
  exact Nat.le_of_mul_le_mul_left (a.trans p.cost) (by positivity)

theorem Move.extra (p : Move h c W B k q v U M)
    (g : 3*(2^h*2^(k+2)) ≤ 2*(W*3^(k+1))) : 3*(U+1) ≤ 2*M := by
  have s : 2^h*(3*(U+1)) ≤ 2^h*(2*M) := by
    calc
      _ = 3*(2^h*2^(k+2))*v := by rw [p.lift];ring
      _ ≤ 2*(W*3^(k+1))*v := Nat.mul_le_mul_right v g
      _ = 2*(W*(3^(k+1)*v)) := by ring
      _ ≤ 2*(2^h*M) := Nat.mul_le_mul_left 2 p.cost
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left s (by positivity)

/-- The negative target can be met by a smaller start independently
of the first arm. -/
theorem Move.visitor (p : Move h c W B k q v U M) :
    shortcutStep^[h+(k+1)] (2^(k+1)*v-1)=3*M-1 := by
  have a:=p.lower
  have r:=minus (t:=2^(k+1)*v-1) (u:=v) (j:=k+1) (by omega)
  rw [p.matchOdd] at r
  rw [Function.iterate_add_apply,show shortcutStep^[k+1] (2^(k+1)*v-1)=2^h*q+c-1 by omega,
    p.endpoint]
  exact (p.run q).2

theorem Move.both (p : Move h c W B k q v U M) :
    shortcutStep^[h+(k+2)] U=M ∧ shortcutStep^[h+(k+2)] (3*U-1)=3*M-1 := by
  have a:=p.lift
  have b:=minus (t:=U) (u:=v) (j:=k+2) a
  rw [show 3^(k+2)*v=3*(2^h*q+c) by rw [←p.matchOdd];ring] at b
  have e : shortcutStep (3*U-1)=(3*U-1)/2 := by
    rw [pow_succ',mul_assoc] at a
    exact even (by omega)
  have z : shortcutStep^[2] (3*U-1)+1=2^k*(3*v) := by
    rw [show 2^(k+2)*v=4*(2^k*v) by ring] at a
    change shortcutStep (shortcutStep (3*U-1))+1=_
    rw [e,even (x:=(3*U-1)/2) (y:=(3*U-1)/4) (by omega),mul_left_comm (2^k)]
    omega
  have r:=minus z
  rw [show 3^k*(3*v)=2^h*q+c by rw [←p.matchOdd];ring] at r
  constructor
  · rw [Function.iterate_add_apply,show shortcutStep^[k+2] U=3*(2^h*q+c)-1 by omega,p.endpoint]
    exact (p.run q).1
  rw [Function.iterate_add_apply,Function.iterate_add_apply shortcutStep k 2 (3*U-1),
    show shortcutStep^[k] (shortcutStep^[2] (3*U-1))=2^h*q+c-1 by omega,p.endpoint]
  exact (p.run q).2

theorem Move.bridge (p : Move h c W B k q v U M) (r : 2*M=m+1) :
    Bridge d b x z m t := by
  by_contra no
  have a:=p.lower
  have b₀:=p.cheaper
  have hi : 1 < m := by omega
  have s:=(Common.strict hi (d:=d) (b:=b) (x:=x) (z:=z) (t:=t)).1.inv
  have g:=Common.first hi no
  apply g.missing
  apply (turn s (y:=3*M-1) (by omega) (by omega)).mpr
  rw [←p.visitor]
  exact (iterate s _ _).mp (g.earlier _ a.1 (by omega))

theorem Move.shift (p : Move h c W B k q v (27*i+20) (27*j+20)) (g : Inv P) :
    Gap P i ↔ Gap P j := by
  have r:=p.both.2
  rw [show 3*(27*i+20)-1=81*i+59 by omega,show 3*(27*j+20)-1=81*j+59 by omega] at r
  rw [labels g,labels g,iterate g (h+(k+2)) (27*i+20),
    iterate g (h+(k+2)) (81*i+59),p.both.1,r]

theorem Move.exclude (p : Move h c W B k q v (27*i+20) (27*j+20))
    (g : Inv P) (s : Prior P j) : ¬Gap P j := by
  intro r
  have e:=(p.shift g).mpr r
  have a:=p.cheaper
  exact e.2 (s _ (by omega) e.1)

theorem Move.cross (p : Move h c W B k q v (27*i+20) (27*j+20))
    (r : Chosen w u l e f (32*j+23)) (s : Earlier m w u l (32*i+23)) :
    Cross d b a y x z m t w u l e f := by
  by_contra no
  have g : Missing (Tree d b a x z m t w u l e f) (32*j+23) :=
    ⟨by omega,.start r,fun n => no ⟨_,.inr (.inr ⟨_,r,rfl⟩),n⟩,.last r⟩
  have o:=(CatalanMiddle.gap_iff inv j).mpr g
  have n:=(CatalanMiddle.gap_iff inv i).mp ((p.shift inv).mpr o)
  exact n.middle (.join n.odd s n.start n.last)

theorem Move.first (p : Move h c W B k q v (27*i+20) (27*j+20)) (r : w=32*j+23) :
    Cross d b a y x z m t w u l e f := by
  have v:=p.cheaper
  exact p.cross (.inl r.symm) (.inl (by omega))

theorem Move.close (p : Move h c W B k q v (27*i+20) (27*j+20))
    (g : 3*(2^h*2^(k+2)) ≤ 2*(W*3^(k+1)))
    (r : Chosen w u l e f (32*j+23)) (s : 2*(32*j+23)<3*w) :
    Cross d b a y x z m t w u l e f := by
  have a₀:=p.extra g
  exact p.cross r (.inl (by omega))

#print axioms Word.run
#print axioms Move.lower
#print axioms Move.cost
#print axioms Move.cheaper
#print axioms Move.extra
#print axioms Move.visitor
#print axioms Move.both
#print axioms Move.bridge
#print axioms Move.shift
#print axioms Move.exclude
#print axioms Move.cross
#print axioms Move.first
#print axioms Move.close
end CollatzConjecture.PowerPairedExchange
