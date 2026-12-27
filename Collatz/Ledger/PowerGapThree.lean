import Collatz.Ledger.PowerSixRouted

/-!
# A gap of three at two equal slopes

The whole family is a single sixfold test or a comparison with
27z−2. When z is divisible by four the latter further reduces to
4z−1. The bounds use earlier calls at the ordinary index and earlier
units at the price index, with the very same invariant in both.
-/
namespace CollatzConjecture.PowerGapThree
open PowerPairTransfer (Inv)
open PowerSixShort (turn)
open PowerSixOrder (Below shift)
open PowerSixOrbit (head middle right left)
open PowerSixFunds (unit ones)
open PowerBoundaryQuartet (halves)
open Row314UnitCore (First)
open ThreeLowPairRank (Q)
set_option maxRecDepth 78000
set_option maxHeartbeats 118000000

variable {P : ℕ → Prop} {z v m : ℕ}

def Test (P : ℕ → Prop) (z : ℕ) := P (81*z-1) ↔ P (81*z-4)

def High (z : ℕ) := head (27*z-1)%4=1

instance (z : ℕ) : Decidable (High z) := by unfold High;infer_instance

theorem source (inv : Inv P) (p : 0 < z) :
    P (16*z-1) ↔ P (81*z-1) :=
  (turn inv (y:=24*z-1) (by omega) (by omega)).trans
    ((turn inv (y:=36*z-1) (by omega) (by omega)).trans
    ((turn inv (y:=54*z-1) (by omega) (by omega)).trans
      (turn inv (by omega) (by omega))))

theorem target (inv : Inv P) (p : 0 < z) :
    P (3*(18*z-1)) ↔ P (81*z-4) :=
  turn inv (by omega) (by omega)

theorem high (inv : Inv P) (p : 0 < z) (r : High z) :
    P (81*z-4) ↔ P (6*(16*z-1)+1) := by
  have a:=shift inv (z-1)
  rw [show 16*(z-1)+15=16*z-1 by omega,show 18*(z-1)+17=18*z-1 by omega] at a
  apply (target inv p).symm.trans
  apply Iff.trans _ a.symm
  apply right inv (by omega)
  rwa [show middle (18*z-1)=27*z-1 by unfold middle;omega]

theorem low (inv : Inv P) (p : 0 < z) (r : ¬High z) :
    P (81*z-4) ↔ P (27*z-2) := by
  have h : middle (18*z-1)=27*z-1 := by unfold middle;omega
  have a:=left inv (v:=18*z-1) (by omega) (by rw [h];exact r)
  rw [h,show 27*z-1-1=27*z-2 by omega] at a
  exact (target inv p).symm.trans a

theorem either (inv : Inv P) (p : 0 < z) :
    Test P z ↔ (if _h : High z then P (16*z-1) ↔ P (6*(16*z-1)+1)
      else P (16*z-1) ↔ P (27*z-2)) := by
  unfold Test
  split
  · exact iff_congr (source inv p).symm (high inv p ‹_›)
  exact iff_congr (source inv p).symm (low inv p ‹_›)

theorem fourth (p : 0 < z) (r : z%4=0) : ¬High z := by
  unfold High
  rw [head,dite_eq_right (by omega)]
  omega

theorem seven (r : z%16=7) : ¬High z := by
  unfold High
  rw [head,dite_eq_left (by omega),head,dite_eq_left (by omega),head,dite_eq_right (by omega)]
  omega

theorem tower (inv : Inv P) (p : 0 < z) (r : z%4=0) :
    P (81*z-4) ↔ P (4*z-1) := by
  have a:=halves inv ((27*z-2)/2)
  rw [show 2*((27*z-2)/2)=27*z-2 by omega] at a
  have g:=turn inv (x:=4*z-1) (y:=6*z-1) (by omega) (by omega)
  have b:=turn inv (x:=6*z-1) (y:=9*z-1) (by omega) (by omega)
  have w:=turn inv (x:=9*z-1) (y:=(27*z-2)/2) (by omega) (by omega)
  exact (low inv p (fourth p r)).trans (a.trans (g.trans (b.trans w)).symm)

theorem buyer (inv : Inv P) (n : ℕ) :
    Q P (7570+73728*n) ↔ Test P (25+243*n) := by
  have a:=PowerThirtySecondRank.normalize inv (4*n)
  rw [show 7570+18432*(4*n)=7570+73728*n by omega] at a
  apply a.trans
  have b:=turn inv (x:=899+2187*(4*n)) (y:=1349+13122*n) (by omega) (by omega)
  have g:=turn inv (x:=1349+13122*n) (y:=81*(25+243*n)-1) (by omega) (by omega)
  have h:=(halves inv (2*(81*(25+243*n)-4))).trans (halves inv _)
  rw [show 2*(2*(81*(25+243*n)-4))=8084+19683*(4*n) by omega] at h
  exact iff_congr (b.trans g) h

def Bounds (P : ℕ → Prop) (z v m : ℕ) :=
  v ≤ 16*z-1 ∧ m ≤ 81*z-4 ∧
  (¬P (16*z-1) → 3*v ≤ 16*z-1 ∧ m ≤ 24*z-1) ∧
  (¬High z → v ≤ (16*z-1)/3 ∧ m ≤ 27*z-2) ∧
  (81*z-4 < 6*v+1 → High z ∧ (z%8=3 ∨ z%16=15))

theorem source_small (inv : Inv P) (one : P 1) (p : 0 < z)
    (l : Below P v) (f : First P m) (n : ¬P (16*z-1)) :
    3*v ≤ 16*z-1 ∧ m ≤ 24*z-1 := by
  constructor
  · by_contra! h
    exact n (PowerSixTriple.interval inv one l (by omega) h)
  by_contra! h
  exact n ((turn inv (y:=24*z-1) (by omega) (by omega)).mpr
    ((f.prior _ (by omega) (by omega) h).mpr one))

theorem limits (inv : Inv P) (one : P 1) (p : 0 < z)
    (l : Below P v) (f : First P m) (n : ¬Test P z) : Bounds P z v m := by
  have q:=source_small inv one p l f
  by_cases w : P (16*z-1)
  · have u : ¬P (81*z-4) := fun a => n (iff_of_true ((source inv p).mp w) a)
    have h : m ≤ 81*z-4 := by
      by_contra! y
      exact u ((f.prior _ (by omega) (by omega) y).mpr one)
    have r : ¬High z → 6*v+1 ≤ 27*z-2 ∧ m ≤ 27*z-2 := by
      intro e
      have t : ¬P (27*z-2) := fun a => u ((low inv p e).mpr a)
      constructor
      · by_contra! y
        exact t (ones inv one l (by omega) y)
      by_contra! y
      exact t ((f.prior _ (by omega) (by omega) y).mpr one)
    refine ⟨?_,h,q,fun e => by have:=r e;omega,?_⟩
    · by_contra! y
      have k : High z := by by_contra j;have:=r j;omega
      exact u ((high inv p k).mpr (ones inv one l (by omega) (by omega)))
    intro y
    have k : High z := by by_contra j;have:=r j;omega
    have a : (81*z-4)%36=23 := by
      by_contra j
      exact u (unit inv one l (by omega) y (.inl j))
    have b : z%16≠7 := fun e => seven e k
    exact ⟨k,by omega⟩
  have:=q w
  exact ⟨by omega,by omega,q,fun _ => by omega,fun _ => by omega⟩

theorem smaller (inv : Inv P) (one : P 1) (p : 0 < z)
    (l : Below P (16*z-1)) (f : First P m) (n : ¬Test P z) :
    High z ∧ z%8=3 ∧ P (16*z-1) ∧ ¬P (6*(16*z-1)+1) := by
  have ⟨r,d⟩:=(limits inv one p l f n).2.2.2.2 (by omega)
  have w:=PowerSixTriple.source inv one l (by omega)
  have h : ¬P (6*(16*z-1)+1) := fun t =>
    n (iff_of_true ((source inv p).mp w) ((high inv p r).mpr t))
  refine ⟨r,?_,w,h⟩
  exact d.resolve_right (fun e => h (PowerSixReturn.pay_one inv one l (by omega)))

theorem needed (inv : Inv P) (one : P 1) (p : 0 < z)
    (l : Below P (16*z-1)) (n : ¬Test P z) :
    High z ∧ z%8=3 ∧ P (16*z-1) ∧ ¬P (6*(16*z-1)+1) := by
  have w:=PowerSixTriple.source inv one l (by omega)
  have y : ¬(P (81*z-4) ↔ P 1) := fun h =>
    n (iff_of_true ((source inv p).mp w) (h.mpr one))
  obtain ⟨_,_,f⟩:=Row314UnitCore.minimum (by omega) (by omega) y
  exact smaller inv one p l f n

theorem pay (inv : Inv P) (one : P 1) (i : ℕ) (l : Below P (399+3888*i))
    (buy : i%8=6 → High (25+243*i) → P (6*(399+3888*i)+1)) :
    Q P (7570+73728*i) := by
  apply (buyer inv i).mpr
  by_contra n
  rw [show 399+3888*i=16*(25+243*i)-1 by omega] at l buy
  obtain ⟨h,r,_,g⟩:=needed inv one (by omega) l n
  exact g (buy (by omega) h)

theorem need_at_index (inv : Inv P) (one : P 1) (i : ℕ)
    (l : Below P (399+3888*i)) (g : ¬Q P (7570+73728*i)) :
    ∃ j, i=6+8*j ∧ High (1483+1944*j) ∧ ¬P (6*(23727+31104*j)+1) := by
  rw [show 399+3888*i=16*(25+243*i)-1 by omega] at l
  obtain ⟨h,r,_,a⟩:=needed inv one (by omega) l (fun q => g ((buyer inv i).mpr q))
  refine ⟨i/8,by omega,?_,?_⟩
  · rwa [show 1483+1944*(i/8)=25+243*i by omega]
  rwa [show 23727+31104*(i/8)=16*(25+243*i)-1 by omega]

#print axioms needed
#print axioms pay
#print axioms need_at_index
#print axioms source
#print axioms target
#print axioms high
#print axioms low
#print axioms either
#print axioms fourth
#print axioms seven
#print axioms tower
#print axioms buyer
#print axioms source_small
#print axioms limits
#print axioms smaller
end CollatzConjecture.PowerGapThree
