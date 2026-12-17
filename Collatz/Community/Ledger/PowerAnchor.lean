import Collatz.Community.Ledger.PowerCycleBudget
import Collatz.Community.Ledger.Row314LowerAnchor

/-!
# Independent clocks for the zero and positive phases

Every positive ternary unit has a short link to each large signed
tower. Two fixed height-one purchases bridge the low negative clocks.
-/
namespace CollatzConjecture.PowerAnchor
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (L old)
open Row314CostedPointed (K)
open Row314PositiveFloor (Pool)
open Row314TowerZero (minus_line)
open Row314DyadicAnchor (align)
open Row314TowerLog (atUnit)
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
set_option maxRecDepth 95000
set_option maxHeartbeats 55000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {R c i j w u k : ℕ}

def clock0 (t : ℕ) : ℕ := if atUnit t ≤ 178 then atUnit t else atUnit t - 162

def clock1 (t : ℕ) : ℕ :=
  let k := atUnit t+47
  if k ≤ 249 then k else k-162

theorem picks (unit : w%3≠0) :
    (∃ i, 17 ≤ i ∧ i ≤ 178 ∧ (2^i*w)%243=50) ∧
    (∃ k, 88 ≤ k ∧ k ≤ 249 ∧ (2^k*w)%243=70) := by
  have tab : ∀ t : Fin 243, t.val%3≠0 →
      (17 ≤ clock0 t.val ∧ clock0 t.val ≤ 178 ∧ (2^(clock0 t.val)*t.val)%243=50) ∧
      (88 ≤ clock1 t.val ∧ clock1 t.val ≤ 249 ∧ (2^(clock1 t.val)*t.val)%243=70) := by
    decide +kernel
  have r : (w%243)%3≠0 := by omega
  obtain ⟨⟨a,b,e⟩,c,d,f⟩ := tab ⟨w%243,Nat.mod_lt _ (by decide)⟩ r
  exact ⟨⟨_,a,b,(Nat.mul_mod_mod _ w 243).symm.trans e⟩,
    ⟨_,c,d,(Nat.mul_mod_mod _ w 243).symm.trans f⟩⟩

theorem one (pool : Pool P R) (cash : K*(2^500*w) ≤ R)
    (ad : c%576=82) (s : c < 2^148*w) : Q P c := by
  apply pool c (by omega) (by omega)
  refine (Row314SignedClock.cap ad).trans_lt (lt_of_lt_of_le ?_ cash)
  rw [show 500=352+148 by decide,pow_add,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left s (Nat.two_pow_pos _))
    (show 0 < K from Nat.succ_pos _)

theorem adjacent (inv : Inv P) (pool : Pool P R) (cash : K*(2^500*w) ≤ R)
    (pos : 0 < u) (le : u ≤ 3^66*w) : P (3^19*u-1) ↔ P (3^20*u-1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have a := align inv ⟨1391569401106,1391569403904⟩
    ⟨3^19-1,3^19⟩ ⟨3^20-7,3^20⟩ 34 34 0 0 t (by decide +kernel)
    (one pool cash (by norm_num [value];omega) (by norm_num [value] at le ⊢;omega))
  have b := align inv ⟨1236950578450,1236950581248⟩
    ⟨3^20-1,3^20⟩ ⟨3^20-7,3^20⟩ 37 37 0 0 t (by decide +kernel)
    (one pool cash (by norm_num [value];omega) (by norm_num [value] at le ⊢;omega))
  rw [show 3^19*(t+1)-1=value ⟨3^19-1,3^19⟩ t by norm_num [value];omega,
      show 3^20*(t+1)-1=value ⟨3^20-1,3^20⟩ t by norm_num [value];omega]
  exact a.trans b.symm

theorem chain (inv : Inv P) (pool : Pool P R) (cash : K*(2^500*w) ≤ R)
    (wp : 0 < w) (lo : 19 ≤ j) (hi : j ≤ 86) :
    P (3^j*w-1) ↔ P (3^19*w-1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
  clear lo
  induction d with
  | zero => rfl
  | succ d ih =>
    have a := adjacent inv pool cash (u:=3^d*w) (by positivity)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [←Nat.mul_assoc (3^19),←Nat.mul_assoc (3^20),←pow_add,←pow_add,
      show 20+d=19+d.succ by omega] at a
    exact a.symm.trans (ih (by omega))

theorem normalize (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (cash : K*(2^500*w) ≤ R) (lo : 19 ≤ j)
    (room : K*(2^68*(2^j*w)) ≤ R) :
    P (2^j*w-1) ↔ P (2^86*w-1) := by
  rcases le_total 86 j with big|small
  · exact Row314MinusSpan.descend inv pool wp big room
  exact (minus_line inv j w wp).trans ((chain inv pool cash wp lo small).trans
    ((chain inv pool cash wp (by decide : 19 ≤ 86) le_rfl).symm.trans
      (minus_line inv 86 w wp).symm))

theorem subcost (cash : K*(2^602*w) ≤ R) (lt : i+j ≤ 602) :
    K*(2^i*(2^j*w)) ≤ R := by
  rw [←Nat.mul_assoc (2^i),←pow_add]
  exact (Nat.mul_le_mul_left K (Nat.mul_le_mul_right w
    (Nat.pow_le_pow_right (by decide) lt))).trans cash

theorem local_cash (cash : K*(2^602*w) ≤ R) : K*(2^500*w) ≤ R :=
  (Nat.mul_le_mul_left K (Nat.mul_le_mul_right w (by decide +kernel : (2:ℕ)^500 ≤ 2^602))).trans cash

theorem anchor (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (u : w%3≠0)
    (cash : K*(2^602*w) ≤ R) : P w ↔ P (2^86*w-1) := by
  obtain ⟨i,lo,hi,res⟩ := (picks u).1
  have fit : K*(2^416*(32*(2^i*w))) ≤ R := by
    rw [←Nat.mul_assoc (2^416),show (2:ℕ)^416*32=2^421 by decide +kernel]
    exact subcost cash (by omega)
  have first := Row314LowerAnchor.lift_zero inv pool wp (by omega : 1 ≤ i) res fit
  exact first.trans ((minus_line inv (i+2) w wp).symm.trans
    (normalize inv pool wp (local_cash cash) (by omega) (subcost cash (by omega))))

theorem bridge (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (u : w%3≠0)
    (cash : K*(2^602*w) ≤ R) : P (1+3^65*w) ↔ P (2^86*w-1) := by
  obtain ⟨k,lo,hi,res⟩ := (picks u).2
  have even : 2 ∣ 2^k*w := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : k≠0)) _
  obtain ⟨n,e⟩ : ∃ n, 2^k*w=70+486*n := ⟨(2^k*w)/486,by omega⟩
  have price : old (82+576*n) < R :=
    Row314SignedClock.cost (k:=k) (w:=w) (by omega) (by omega) (subcost cash (by omega))
  have cap : L*(8*(2^249*w)) ≤ R := by
    apply le_trans _ cash
    rw [←Nat.mul_assoc 8,←Nat.mul_assoc L,←Nat.mul_assoc K]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  have le : 2^k*w ≤ 2^249*w :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi)
  have fit : L*(8*(2^k*w)) ≤ R :=
    (Nat.mul_le_mul_left L (Nat.mul_le_mul_left 8 le)).trans cap
  have base : L*(2^249*w) ≤ R :=
    (Nat.mul_le_mul_left L (Nat.le_mul_of_pos_left _ (by decide : 0 < 8))).trans cap
  have funds : Pool P (L*(2^249*w)) := fun c p a lt => pool c p a (lt.trans_le base)
  have turn : 3^43*w ≤ 2^249*w := Nat.mul_le_mul_right _ (by decide +kernel)
  have large : 3^65*w ≤ 88*(2^249*w) := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  have upper:=PowerCycleBudget.one inv funds wp turn (by decide : 40 ≤ 65) large
  have lift := (PowerCycleBudget.lift inv funds wp turn k 0).1
  rw [pow_zero,one_mul] at lift
  have low:=lift (by omega) (le.trans (Nat.le_mul_of_pos_left _ (by decide)))
  have flip:=Row314SignStart.flip inv pool wp lo fit e price
  exact upper.trans (low.symm.trans (flip.trans
    (normalize inv pool wp (local_cash cash) (by omega) (subcost cash (by omega)))))

theorem high (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (u : w%3≠0)
    (cash : K*(2^602*w) ≤ R) :
    (P (3^86*w-1) ↔ P w) ∧ (P (1+3^65*w) ↔ P w) := by
  have h:=(anchor inv pool wp u cash).symm
  exact ⟨(minus_line inv 86 w wp).symm.trans h,(bridge inv pool wp u cash).trans h⟩

/-- One unit is shared by the two endpoints, even if the original
cofactor has an arbitrary power of three. -/
theorem both (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (cash : K*(2^602*w) ≤ R) :
    ∃ v, 0 < v ∧ v%3≠0 ∧ v ≤ w ∧
      (P (3^86*w-1) ↔ P v) ∧ (P (1+3^65*w) ↔ P v) := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases unit : w%3≠0
    · exact ⟨w,wp,unit,le_rfl,high inv pool wp unit cash⟩
    obtain ⟨v,rfl⟩ : ∃ v, w=3*v := ⟨w/3,by omega⟩
    have vp : 0 < v := by omega
    have l : v < 3*v := by omega
    have h : K*(2^602*v) ≤ R :=
      (Nat.mul_le_mul_left K (Nat.mul_le_mul_left _ l.le)).trans cash
    obtain ⟨z,p,u,le,a,b⟩:=ih v l vp h
    have pay : L*(3^66*v) ≤ R := by
      apply le_trans _ h
      rw [←Nat.mul_assoc L,←Nat.mul_assoc K]
      exact Nat.mul_le_mul_right _ (by decide +kernel)
    have m := Row314MinusSpan.descend inv pool vp (by decide : 86 ≤ 87)
      (subcost h (by decide))
    have n := (minus_line inv 87 v vp).symm.trans (m.trans (minus_line inv 86 v vp))
    have q := (Row314PositiveFloor.descend inv pool vp (by decide : 65 ≤ 66) pay).1
    rw [←Nat.mul_assoc (3^86),←Nat.mul_assoc (3^65),←pow_succ,←pow_succ]
    exact ⟨z,p,u,le.trans l.le,n.trans a,q.trans b⟩

#print axioms picks
#print axioms one
#print axioms adjacent
#print axioms chain
#print axioms normalize
#print axioms subcost
#print axioms local_cash
#print axioms anchor
#print axioms bridge
#print axioms high
#print axioms both
end CollatzConjecture.PowerAnchor
