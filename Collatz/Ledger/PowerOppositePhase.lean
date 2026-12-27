import Collatz.Ledger.PowerRightReplay

/-!
# Joining opposite signs on the same cofactor

Under a left prefix at index N, the positive phase at 1 and the
negative phase at -1 have the same label for every cofactor w
with 2^300 w < N. No assumption that w is a ternary unit is used.
-/
namespace CollatzConjecture.PowerOppositePhase
open PowerCofactorJoins (A)
open PowerDoorDrop (Ladder ladder ladder_down)
open PowerRightReplay (left_prior)
open PowerLeftFocus (Prior)
open PowerSignedHome (H)
open PowerPositiveContact (one scale)
open PowerLeftAdjacent (ask)
open Row314CriticalTransfer (Inv)
set_option maxHeartbeats 5200000
set_option maxRecDepth 60000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {N w a b j : ℕ}

theorem odd (i : Inv P) (l : Prior P 0 N) (o : w%2=1)
    (m : 2^300*w<N) : H P 40 w ↔ one P w := by
  obtain ⟨j,t,g⟩:=PowerSignedClock.choose
    (PowerRayUnit.odd w 170 o) (d:=3) (.inl (by decide))
  have p : 0<w := by omega
  rw [←mul_assoc,←pow_add] at g
  have f : 9*(3^(j+170-(40+0+2))*w)<N := by
    have h:=Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<3)
      (show j+170-(40+0+2)≤131 by omega))
    omega
  have y:=PowerSignedHome.height (n:=j+170) i l p (by omega) f
  have d:=PowerUnitFee.ordinary i g
  have e : ask (3^(j+1)*w)<N := by
    have h:=Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<3)
      (show j+1≤4 by omega))
    unfold ask
    omega
  have b:=scale (a:=0) (b:=j+1) i l (w:=w) (by simpa using e)
  rw [pow_zero,one_mul] at b
  unfold one at b
  rw [show 3*(3^(j+170)*w)=3^170*(3^(j+1)*w) by ring] at d
  exact y.symm.trans (d.trans b)

theorem link (i : Inv P) (l : Prior P 0 N) (p : 0<w) (m : 2^300*w<N) :
    H P 40 w ↔ one P w := by
  obtain ⟨a,u,o,rfl⟩:=Nat.exists_eq_two_pow_mul_odd p.ne'
  have q : 0<u := by have:=Nat.odd_iff.mp o;omega
  have r:=Nat.le_mul_of_pos_left u (by positivity : 0<2^a)
  have h:=PowerSignedHome.scale (a:=2) i l q (.inl rfl) a (by omega)
  have c:=odd i l (Nat.odd_iff.mp o) (by omega)
  have b:=scale (a:=a) (b:=0) i l (w:=u) (by
    rw [pow_zero,one_mul]
    unfold ask
    omega)
  rw [pow_zero,one_mul] at b
  exact h.trans (c.trans b.symm)

theorem via_A (i : Inv P) (l : Ladder P N) (p : 0<w) (m : 2^300*w<N) :
    P (A w) ↔ one P w := by
  have a:=PowerSignedHome.first (k:=0) i p
  rw [pow_zero,one_mul] at a
  have b:=ladder (k:=2) i (ladder_down l (by omega : 2^2*w≤N)) p
  exact b.1.symm.trans (a.symm.trans (link i (left_prior l) p m))

/-- Zero needs the extra, individual transfer from a unit. -/
theorem via_unit (i : Inv P) (l : Prior P 0 N) (z : w%3≠0) (m : 2^300*w<N)
    (f : PowerUnitFee.fee 40*w<N) : P w ↔ one P w :=
  (PowerUnitFee.unit i l z f).trans (link i l (by omega) m)

#print axioms odd
#print axioms link
#print axioms via_A
#print axioms via_unit
end CollatzConjecture.PowerOppositePhase
