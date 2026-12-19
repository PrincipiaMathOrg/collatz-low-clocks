import Collatz.Ledger.PowerPairedFiveBand

/-!
# A moving threshold on every rejection and on the first column

The two bounds on m use the actual start and the penultimate
join in a variable-length chain. The contact conclusion uses
the complete price including the right-buyer clause.
-/
namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U Reverse Pinned)
open PowerCofactorJoins (A B left)
open PowerPairedLists (Earlier)
open PowerPairedHeight (odd_three)
open PowerShortWitness (Missing)
open PowerPairedColumn (Exit)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)
open PowerPairedThird (inv early minfail)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (minus_line zero_line)
open PowerSixShort (turn)
open PowerPairedSlide (half)

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z n e X M : ℕ}

open PowerPairedGaps (Price Affordable)

theorem raw_band (d : U s) (g : ¬s.P y)
    (e : y+5=16*(8^(i+2)*v)) (left : 3*(8^(i+2)*v) ≤ s.m)
    (right : s.m < 64*9^i*(3*v)) : NarrowBand s := by
  have w : 0<v := by
    by_contra! z₀
    rw [show v=0 by omega,mul_zero] at right
    omega
  have h:=shortcut_signedFive_periods_of_positive (by decide : 0<1)
    (by positivity : 0<2*(8^(i+2)*v))
  have a : y=2^(3*1)*(2*(8^(i+2)*v))-5 := by omega
  rw [a,iterate d.frame.inv (3*1) _,h,
      show 3^(2*1)*(2*(8^(i+2)*v))=6*(8^(i+2)*(3*v)) by ring] at g
  have b:=FiveChain.of_size d (by omega : 0<3*v) (l:=i+2) (by omega)
    (by rw [mul_left_comm];exact left) g
  exact b.band (by rw [mul_left_comm];exact left) (j:=i) (by omega)
    (by simpa only [fiveAt,show i+2-i=2 by omega,show (8:ℕ)^2=64 by decide] using right)

theorem raw_near (d : U s) (p : 0<y) (g : ¬s.P y)
    (e : 2^55 ∣ y+5) (left : 3*(y+5) ≤ 16*s.m) : NarrowBand s := by
  have l : s.m ≤ y := le_of_not_gt (fun h => g (d.frame.first.earlier _ p h))
  obtain ⟨v,b⟩:=e
  exact raw_band d g (i:=15) (v:=v) (by omega) (by omega) (by omega)

theorem FirstColumn.point (f : FirstColumn s t k) (d : U s) :
    3*(3^(k-1)*toll t+1)=4*(t+1) ∧
    ¬s.P (4*(3^(k-1)*toll t+1)-5) := by
  have p:=f.positive d
  have x:=f.pos
  have h : 3*(3^(k-1)*toll t+1)=4*(t+1) := by
    have e:=f.scale
    rw [add_comm _ 1] at e
    rw [mul_add,←mul_assoc,←pow_succ',show k-1+1=k by omega]
    omega
  refine ⟨h,?_⟩
  rw [ten_clock d.frame.inv (by omega : 3≤3^(k-1)*toll t+1),
    show 9*(3^(k-1)*toll t+1)-10=2*(6*t+1) by omega,halves d.frame.inv]
  exact f.high

theorem FirstColumn.proximity (f : FirstColumn s t k) (d : U s) :
    3*s.m < 16*(t+1) := by
  have p:=f.positive d
  have u:=toll_pos t
  have pos : 1<2^(k+1)*toll t := by
    have a : 0<2^k*toll t := by positivity
    rw [pow_succ',mul_assoc]
    omega
  have lo : s.m ≤ 2^(k+1)*toll t-1 := le_of_not_gt
    (fun h => f.physical.2.1 (d.frame.first.earlier _ (by omega) h))
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero p.ne'
  have c:=Nat.mul_le_mul_right (toll t) (Nat.pow_le_pow_left (by decide : 2≤3) j)
  have e:=f.scale
  rw [pow_succ',mul_assoc] at e
  rw [pow_succ',pow_succ',mul_assoc,mul_assoc] at lo
  omega

theorem FirstColumn.tall (f : FirstColumn s t k) (d : U s)
    (a : t < s.m) (p : 2^51 ∣ t+1) : NarrowBand s := by
  obtain ⟨v,b⟩:=p
  have lo:=f.proximity d
  have e : t+1=8^17*v := by omega
  have g:=f.high
  rw [show 6*t+1=6*(8^17*v)-5 by omega] at g
  have q:=FiveChain.of_size d (by omega : 0<v) (l:=17) (by decide) (by omega) g
  exact q.band (by omega) (j:=15) (by decide) (by unfold fiveAt;omega)

theorem FirstColumn.one_band (f : FirstColumn s t 1) (d : U s)
    (a : 2^53 ∣ toll t+1) : NarrowBand s := by
  have p:=f.toLowest.start d
  have b:=f.scale
  have m:=d.anchor.price.high
  obtain ⟨w,e⟩:=a
  exact f.tall d (by omega) ⟨3*w,by omega⟩

theorem FirstColumn.b_bad (f : FirstColumn s t k) (d : U s)
    (e : 3^(k-1)*toll t+1=2^61*v) : 0<v ∧ ¬s.P (B v) := by
  have g:=(f.point d).2
  rw [show 4*(3^(k-1)*toll t+1)-5=B v by unfold B;omega] at g
  exact ⟨by omega,g⟩

theorem FirstColumn.purchase (f : FirstColumn s t k) (d : U s)
    (e : 2^61 ∣ 3^(k-1)*toll t+1) (l : 3^(k-1)*toll t+1 ≤ 18504*s.m) :
    Affordable s := by
  obtain ⟨v,b⟩:=e
  obtain ⟨p,g⟩:=f.b_bad d b
  exact d.affordable_iff.mpr ⟨v,Price.scale d.frame p (by omega),g⟩

theorem FirstColumn.one_contact (f : FirstColumn s t 1) (d : U s)
    (a : 2^61 ∣ toll t+1) : Affordable s ∧ NarrowBand s := by
  have p:=f.toLowest.start d
  have m:=d.hi
  obtain ⟨w,e⟩:=a
  exact ⟨f.purchase d ⟨w,by norm_num;omega⟩ (by norm_num;omega),
    f.one_band d ⟨256*w,by omega⟩⟩

theorem FirstColumn.b_floor (f : FirstColumn s t k) (d : U s) (g : Reverse s q)
    (e : 2^61 ∣ 3^(k-1)*toll t+1) : 2^61*q ≤ 3^(k-1)*toll t+1 := by
  obtain ⟨v,b⟩:=e
  obtain ⟨p,z₀⟩:=f.b_bad d b
  exact (Nat.mul_le_mul_left _ ((d.pin g).minimum p z₀)).trans b.ge

#print axioms raw_band
#print axioms raw_near
#print axioms FirstColumn.point
#print axioms FirstColumn.proximity
#print axioms FirstColumn.tall
#print axioms FirstColumn.one_band
#print axioms FirstColumn.b_bad
#print axioms FirstColumn.purchase
#print axioms FirstColumn.one_contact
#print axioms FirstColumn.b_floor
end CollatzConjecture.PowerPairedPropagation
