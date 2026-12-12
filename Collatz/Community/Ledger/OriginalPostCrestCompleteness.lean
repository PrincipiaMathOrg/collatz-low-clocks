import Collatz.Community.Ledger.OriginalNonzeroTowerOffset
import Collatz.Community.Ledger.OriginalPairShiftedDivisor

/-! # Bounded-excess contacts after an arbitrarily high odd crest

Pulling back the same fixed number of ordinary steps on two paths leaves
a ternary main term and a bounded integer offset. At sufficient height,
a source smaller than the tower base cannot retain a nonzero offset
within the prescribed clock. Every possible incoming contact then
passes through a neighboring crest with the same cofactor.
-/
namespace CollatzConjecture.OriginalPostCrestCompleteness

open Function
open OriginalNonzeroTowerOffset (gap)
open OriginalSharpTowerExitFork (Reach)
open TriplingPhysicalBitHorizonWords (Route odds offset odds_le itinerary route_iff)
open private words from Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 240000

/-- Both shifted word intercepts lie between zero and 3^r. -/
private def rest (s : List Bool) := offset s+2^s.length-3^(odds s)

private theorem word_line {s : List Bool} {x z : ℕ} (path : Route s x z) :
    2^s.length*(z+1)=3^(odds s)*(x+1)+rest s := by
  have sum : rest s+3^(odds s)=offset s+2^s.length :=
    Nat.sub_add_cancel (OriginalPairShiftedDivisor.intercept_bounds s).1
  rw [Nat.mul_add,(route_iff ..).mp path,Nat.mul_add,Nat.mul_one,Nat.mul_one]
  omega

private theorem rest_le (s : List Bool) : rest s≤3^s.length :=
  (Nat.sub_le ..).trans (OriginalPairShiftedDivisor.intercept_bounds s).2

private theorem gap_of_equal_sums {a x y l s cap : ℕ} (positive : 0<a)
    (left : l≤cap) (right : s≤cap) (same : a*x+l=a*y+s) : gap x y≤cap := by
  by_cases xy : x≤y
  · have prod : a*(y-x)≤cap := by rw [Nat.mul_sub];omega
    have one:=(Nat.le_mul_of_pos_left (y-x) positive).trans prod
    unfold gap;omega
  · have prod : a*(x-y)≤cap := by rw [Nat.mul_sub];omega
    have one:=(Nat.le_mul_of_pos_left (x-y) positive).trans prod
    unfold gap;omega

/-- Compare the two physical r-letter endings directly, with their actual
odd counts p and q. The plus-one error is bounded independently of height. -/
theorem fork_gap {h r w z : ℕ} (positive : 0<w) (room : r≤h)
    (hit : T^[r] z=T^[r] (3^h*w-1)) :
    gap (z+1) (3^(h+shortcutOddCount r (3^h*w-1)-shortcutOddCount r z)*w)≤3^r := by
  obtain ⟨U,lu,pu⟩:=words r (3^h*w-1)
  obtain ⟨W,lw,pw⟩:=words r z
  rw [hit] at pw
  have lhs:=word_line pu
  have rhs:=word_line pw
  rw [lu,Nat.sub_add_cancel (Nat.mul_pos (by positivity) positive)] at lhs
  rw [lw] at rhs
  have oq:=odds_le W
  rw [lw] at oq
  have merge : 3^(odds W)*(3^(h+odds U-odds W)*w)=3^(odds U)*(3^h*w) := by
    rw [←Nat.mul_assoc,←pow_add,show odds W+(h+odds U-odds W)=odds U+h by omega,pow_add,Nat.mul_assoc]
  have ow : shortcutOddCount r z=odds W := by simpa only [lw] using (itinerary pw).2
  have ou : shortcutOddCount r (3^h*w-1)=odds U := by simpa only [lu] using (itinerary pu).2
  rw [ow,ou]
  apply gap_of_equal_sums (a:=3^(odds W)) (by positivity)
    (show rest W≤3^r from lw ▸ rest_le W) (show rest U≤3^r from lu ▸ rest_le U)
  rw [merge]
  exact rhs.symm.trans lhs

private theorem odd_shortfall {o h r : ℕ} (cap : 3^h*2^o≤3^o*2^(h+r)) : h≤o+2*r := by
  by_contra! bad
  let n:=h-(o+2*r)
  have pos : 0<n := by dsimp only [n];omega
  have sum : h=o+2*r+n := by dsimp only [n];omega
  have strict : (8:ℕ)^r*2^n<9^r*3^n :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 8≤9) r)).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by decide : 2<3) pos.ne') (by positivity))
  have l : 3^o*2^(h+r)=(3^o*2^o)*(8^r*2^n) := by
    rw [show h+r=o+3*r+n by omega,pow_add,pow_add,pow_mul];ring
  have hi : 3^h*2^o=(3^o*2^o)*(9^r*3^n) := by
    rw [sum,pow_add,pow_add,pow_mul];ring
  exact cap.not_gt (l.trans_lt ((Nat.mul_lt_mul_of_pos_left strict (by positivity)).trans_eq hi.symm))

/-- The physical size and the price already force at least h−2r odd
letters on the entire incoming path. -/
theorem contact_odds {h r w y j : ℕ} (positive : 0<w) (small : y+1≤2^h*w)
    (hit : T^[j] y=T^[r] (3^h*w-1)) : h≤ shortcutOddCount j y+2*r := by
  let o:=shortcutOddCount j y
  let t:=3^h*w-1
  have main : t+1=3^h*w := Nat.sub_add_cancel (Nat.mul_pos (by positivity) positive)
  have floor : t+1≤2^r*(T^[r] t+1) := by
    have raw:=(Nat.le_mul_of_pos_left t (shortcutSlope_pos r t)).trans (shortcutSlope_mul_le_shortcutIterate r t)
    have unit : 0<(2:ℕ)^r := by positivity
    rw [Nat.mul_add,Nat.mul_one];omega
  have growth:=OriginalOddTowerFirstContact.growth j y
  change 2^o*(T^[j] y+1)≤3^o*(y+1) at growth
  change T^[j] y=T^[r] t at hit
  apply odd_shortfall
  apply Nat.le_of_mul_le_mul_right (a:=3^h*2^o) (c:=w) _ positive
  calc
    (3^h*2^o)*w = 2^o*(t+1) := by rw [main];ring
    _ ≤ 2^o*(2^r*(T^[r] t+1)) := Nat.mul_le_mul_left _ floor
    _ = 2^r*(2^o*(T^[j] y+1)) := by rw [hit];ring
    _ ≤ 2^r*(3^o*(y+1)) := Nat.mul_le_mul_left _ growth
    _ ≤ 2^r*(3^o*(2^h*w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small)
    _ = (3^o*2^(h+r))*w := by rw [pow_add];ring

/-- Every bounded-excess arrival comes from an actual neighboring crest.
The last r letters and the original r-letter suffix determine its height. -/
theorem crest_only {h r d w y j : ℕ} (positive : 0<w) (small : y+1≤2^h*w)
    (tall : 3*d+15*r<h) (time : j≤h+r+d) (hit : T^[j] y=T^[r] (3^h*w-1)) :
    r≤j ∧ T^[j-r] y+1=3^(h+shortcutOddCount r (3^h*w-1)-shortcutOddCount r (T^[j-r] y))*w := by
  have many:=contact_odds positive small hit
  have possible:=shortcutOddCount_le j y
  have room : r≤j := by omega
  refine ⟨room,?_⟩
  let n:=j-r
  let z:=T^[n] y
  let p:=shortcutOddCount r (3^h*w-1)
  let q:=shortcutOddCount r z
  let K:=h+p-q
  have nj : n+r=j := Nat.sub_add_cancel room
  have arrive : T^[r] z=T^[r] (3^h*w-1) := by
    dsimp only [z];rw [←iterate_add_apply,show r+n=j by omega,hit]
  have bounded : gap (z+1) (3^K*w)≤3^r := fork_gap positive (by omega) arrive
  have split:=shortcutOddCount_add n r y
  rw [nj] at split
  change shortcutOddCount j y=shortcutOddCount n y+q at split
  have qr : q≤r := shortcutOddCount_le ..
  have avail : h-3*r≤ shortcutOddCount n y := by omega
  have depth : h-3*r≤K := by dsimp only [K];omega
  change z+1=3^K*w
  by_contra off
  have few:=OriginalNonzeroTowerOffset.suffix (k:=h-3*r) avail depth off bounded
  omega

/-- For a fixed exit depth there are only r+1 heights to inspect. A height
qualifies only when its actual r ordinary steps reach the desired target. -/
theorem reach_iff {h r d w cash : ℕ} (positive : 0<w) (small : cash<2^h*w)
    (tall : 3*d+15*r<h) :
    Reach cash (h+r+d) (T^[r] (3^h*w-1)) ↔
    ∃ q≤r, let z:=3^(h+shortcutOddCount r (3^h*w-1)-q)*w-1
      T^[r] z=T^[r] (3^h*w-1) ∧ Reach cash (h+d) z := by
  constructor
  · rintro ⟨y,yp,j,clock,cost,hit⟩
    obtain ⟨rj,center⟩:=crest_only positive (by omega : y+1≤2^h*w) tall clock hit
    let q:=shortcutOddCount r (T^[j-r] y)
    refine ⟨q,shortcutOddCount_le ..,?_⟩
    dsimp only
    have eqn : 3^(h+shortcutOddCount r (3^h*w-1)-q)*w-1=T^[j-r] y := by
      change T^[j-r] y+1=3^(h+shortcutOddCount r (3^h*w-1)-q)*w at center
      rw [←center,Nat.add_sub_cancel]
    rw [eqn]
    refine ⟨?_,y,yp,j-r,by omega,cost,rfl⟩
    rw [←iterate_add_apply,show r+(j-r)=j by omega,hit]
  · rintro ⟨q,_,ending,y,yp,j,time,cost,hit⟩
    exact ⟨y,yp,r+j,by omega,cost,(iterate_add_apply T r j y).trans ((congrArg (T^[r]) hit).trans ending)⟩

#print axioms fork_gap
#print axioms crest_only
#print axioms reach_iff
end CollatzConjecture.OriginalPostCrestCompleteness
