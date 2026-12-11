import Collatz.Community.Ledger.TowerDescentDynamics
import Collatz.Community.Ledger.TowerDescentClockRate

/-!
# First simultaneous affordable time on the three ordinary tower arms

Within each six-step block the minimum of the simultaneous maximum is
18u−1 at step five. Thus the previously determined first successful block
gives a six-tick interval for the first original-wallet visit of all arms.
-/
namespace CollatzConjecture.TowerDescentPhysicalClock

open Function
open TriplingProfile214ThickOriginalS (T)
open TowerDescentPlacement (Chain Witness)
open TowerDescentDynamics (crest)
open TowerDescentClockRate (R affordable)
open private first_eq from Collatz.Community.Ledger.TowerDescentDynamics
open private split positive_source from Collatz.Community.Ledger.TowerDescentClockRate

/-- Largest of the three physical orbit states at time t. -/
def maximum (k w t : ℕ) : ℕ :=
  max (T^[t] (crest k w-1)) (max (T^[t] (3*crest k w-1)) (T^[t] (9*crest k w-1)))

private def pair (y t : ℕ) := max (T^[t] (9*y-1)) (T^[t] (27*y-1))

private theorem pass {r y z : ℕ} (h : Chain r y z) (zp : 0<z) (j : ℕ) :
    pair y (6*r+j)=pair z j := by
  induction h with
  | nil => simp
  | @cons r y u z eqn tail ih =>
    have up:=positive_source tail zp
    have step:=ShortCanonicalTowerChart.relay (c:=9*y) (n:=0) (v:=u) up eqn
    change T^[6] (9*y-1)=27*u-1 ∧ T^[6] (3*(9*y)-1)=9*u-1 ∧ _ at step
    have at6 (x : ℕ) : T^[6*(r+1)+j] x=T^[6*r+j] (T^[6] x) := by
      rw [show 6*(r+1)+j=(6*r+j)+6 by omega,iterate_add_apply]
    calc pair y (6*(r+1)+j)=pair u (6*r+j) := by
          unfold pair
          rw [at6,at6,step.1,show 27*y-1=3*(9*y)-1 by omega,step.2.1,max_comm]
         _=pair z j := ih zp

private theorem physical {k w y z a v : ℕ} (h : Witness k w y z)
    (path : Chain a y v) (vp : 0<v) (j : ℕ) :
    maximum k w (8+6*a+j)=pair v j := by
  have yp:=positive_source h.chain (by have e:=h.terminal;omega)
  have seed:=ShortSevenTowerChart.relay_values (n:=1) (v:=y) yp (first_eq h)
  change T^[8] (crest k w-1)=27*y-1 ∧ T^[8] (3*crest k w-1)=9*y-1 ∧
    T^[8] (9*crest k w-1)=9*y-1 at seed
  have at8 (x : ℕ) : T^[8+6*a+j] x=T^[6*a+j] (T^[8] x) := by
    rw [show 8+6*a+j=(6*a+j)+8 by omega,iterate_add_apply]
  calc maximum k w (8+6*a+j)=pair y (6*a+j) := by
         unfold maximum pair
         rw [at8,at8,at8,seed.1,seed.2.1,seed.2.2,max_self,max_comm]
       _=pair v j := pass path vp j

/-- The block minimum and a clock attaining it. Its two trajectories are
computed on the entire affine family by the ordinary binary prefix law. -/
theorem block_minimum {y u : ℕ} (eqn : 9*y+7=64*u) :
    (∀ j<6, 18*u-1 ≤ max (T^[j] (9*y-1)) (T^[j] (27*y-1))) ∧
      max (T^[5] (9*y-1)) (T^[5] (27*y-1))=18*u-1 := by
  have up : 0<u := by omega
  obtain ⟨v,rfl⟩:=Nat.exists_eq_succ_of_ne_zero up.ne'
  have normal (n m j : ℕ) (le : j≤6) :
      T^[j] (n+64*m)=T^[j] n+shortcutSlope j n*(2^(6-j)*m) := by
    have coeff : 2^j*(2^(6-j)*m)=64*m := by
      rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le le];rfl
    exact coeff ▸ shortcutIterate_add_pow j n (2^(6-j)*m)
  have low : 9*y-1=56+64*v := by omega
  have high : 27*y-1=170+64*(3*v) := by omega
  have floor := (show ∀ i : Fin 6,
      (17 ≤ T^[i.val] 56 ∧ 18 ≤ shortcutSlope i.val 56*2^(6-i.val)) ∨
      (17 ≤ T^[i.val] 170 ∧ 18 ≤ shortcutSlope i.val 170*2^(6-i.val)*3) by decide +kernel)
  rw [low,high]
  constructor
  · intro j jl
    rw [normal 56 v j jl.le,normal 170 (3*v) j jl.le]
    rcases floor ⟨j,jl⟩ with ⟨lo,s⟩|⟨lo,s⟩
    · apply le_trans ?_ (le_max_left ..)
      calc 18*(v+1)-1=17+18*v := by omega
           _ ≤ T^[j] 56+(shortcutSlope j 56*2^(6-j))*v := Nat.add_le_add lo (Nat.mul_le_mul_right _ s)
           _ = _ := by ring
    · apply le_trans ?_ (le_max_right ..)
      calc 18*(v+1)-1=17+18*v := by omega
           _ ≤ T^[j] 170+(shortcutSlope j 170*2^(6-j)*3)*v := Nat.add_le_add lo (Nat.mul_le_mul_right _ s)
           _ = _ := by ring
  · rw [normal 56 v 5 (by decide),normal 170 (3*v) 5 (by decide)]
    have tab : T^[5] 56=17 ∧ T^[5] 170=16 ∧ shortcutSlope 5 56=9 ∧ shortcutSlope 5 170=3 := by decide +kernel
    rw [tab.1,tab.2.1,tab.2.2.1,tab.2.2.2]
    norm_num
    omega

private theorem single {a u : ℕ} (h : Chain 1 a u) : 9*a+7=64*u := by
  cases h with
  | cons e rest => cases rest;exact e

private theorem last {i y u : ℕ} (h : Chain (i+1) y u) :
    ∃ v, Chain i y v ∧ 9*v+7=64*u := by
  obtain ⟨v,prev,edge⟩:=split h i (by omega)
  have e : i+1-i=1 := by omega
  rw [e] at edge
  exact ⟨v,prev,single edge⟩

def paid (B k w t : ℕ) : Prop := 196609*maximum k w t≤B

/-- I is the actual first simultaneous original-wallet visit on the
three ordinary paths. The index of its six-step block has two possibilities. -/
theorem first_time {B k w y z : ℕ} (h : Witness k w y z) (deep : 4≤k)
    (near : B<8*(2^(4*k)*w)) (room : 4*(2^(4*k)*w)≤B) :
    ∃ f I, (f=R k+6 ∨ f=R k+7) ∧ 8+6*(f-1)≤I ∧ I≤8+6*(f-1)+5 ∧
      paid B k w I ∧ ∀ t<I, ¬paid B k w t := by
  classical
  obtain ⟨f,which,⟨u,up,path,ok⟩,early⟩:=TowerDescentClockRate.first_block h near room
  let a:=f-1
  have fa : f=a+1 := by dsimp only [a];omega
  obtain ⟨v,prev,edge⟩:=last (fa ▸ path)
  have vp : 0<v := by omega
  have at5 : paid B k w (8+6*a+5) := by
    unfold paid
    rw [physical h prev vp 5,pair,(block_minimum edge).2]
    exact ok
  have before (t : ℕ) (lim : t<8+6*a) : ¬paid B k w t := by
    intro hit
    by_cases lt : t<8
    · have bigger:=TowerDescentDynamics.early_floor near 1 (by decide) (show t≤2*k by omega)
      rw [one_mul] at bigger
      have start : T^[t] (crest k w-1) ≤ maximum k w t := le_max_left ..
      change 196609*maximum k w t≤B at hit
      change B<T^[t] (crest k w-1) at bigger
      omega
    · let b:=(t-8)/6
      let j:=(t-8)%6
      have bs : b+1<f := by dsimp only [b];omega
      have jt : j<6 := Nat.mod_lt _ (by decide)
      have time : t=8+6*b+j := by dsimp only [b,j];omega
      obtain ⟨p,part,rest⟩:=split path (b+1) bs.le
      have pp:=positive_source rest up
      obtain ⟨x,pre,mass⟩:=last part
      have xp : 0<x := by omega
      change 196609*maximum k w t≤B at hit
      rw [time,physical h pre xp j] at hit
      have bound:=Nat.mul_le_mul_left 196609 ((block_minimum mass).1 j jt)
      exact early _ bs ⟨p,pp,part,bound.trans hit⟩
  have existsPay : ∃ I, paid B k w I := ⟨_,at5⟩
  let I:=Nat.find existsPay
  have yes : paid B k w I := Nat.find_spec existsPay
  have bot : 8+6*a≤I := Nat.le_of_not_gt (fun j => before I j yes)
  exact ⟨f,I,which,bot,Nat.find_min' existsPay at5,yes,fun _ t => Nat.find_min existsPay t⟩

#print axioms block_minimum
#print axioms first_time
end CollatzConjecture.TowerDescentPhysicalClock
