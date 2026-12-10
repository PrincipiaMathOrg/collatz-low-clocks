import Collatz.Community.Ledger.DeepMersenneOriginalFork
import Collatz.Community.Ledger.WidePaidSeparation
import Collatz.Community.Ledger.TriplingDelayedTwentyOneVisitor

/-!
# Two ordinary clock budgets and unavoidable odd moves on the genuine wide residual

Let h be the parent binary length. On every sufficiently large complete wide
block the previously published sparse delayed visitors admit a paid meeting
within h steps on each leg. Every meeting with the specified donor costs strictly
more than 5h/4 in total. Independently, every paid donor to any admissible upper
iterate uses more than h/125 odd moves, even with arbitrary total donor time.
These assertions hold on the whole block and hence on its historical Residual4
members. Their abundance uses the earlier WidePaidSeparation theorem, and the
original 21-level visitor and ternary phase are those of the WidePaidProgression
and DelayedTwentyOneVisitor modules.
-/

namespace CollatzConjecture.WideVisitorSumObstruction

open Function
open private odd_tower from Collatz.Community.Ledger.TriplingForwardEndpointResidual

private theorem step_bounds (n : ℕ) :
    n+1 ≤ 2*(shortcutStep n+1) ∧ shortcutStep n+1 ≤ 2*(n+1) := by
  rw [shortcutStep]
  split <;> omega

private theorem iter_bounds (d x : ℕ) :
    x+1 ≤ 2^d*(shortcutStep^[d] x+1) ∧
    shortcutStep^[d] x+1 ≤ 2^d*(x+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [iterate_succ_apply',pow_succ]
    obtain ⟨lo,hi⟩ := step_bounds (shortcutStep^[d] x)
    exact ⟨ih.1.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2^d) lo),
      hi.trans (by simpa only [← Nat.mul_assoc, Nat.mul_comm 2 (2^d)] using
        Nat.mul_le_mul_left 2 ih.2)⟩

private theorem tower_prefix {a i w : ℕ} (wp : 0<w) (hi : i ≤ a) :
    shortcutStep^[i] (2^a*w-1)+1=3^i*2^(a-i)*w := by
  have split : 2^a*w=2^i*(2^(a-i)*w) := by
    rw [← Nat.mul_assoc,← pow_add]; congr 2; omega
  rw [split,odd_tower i _ (by positivity),Nat.sub_add_cancel (by positivity : 0<3^i*(2^(a-i)*w)),
    Nat.mul_assoc]

private theorem third_order (a b : ℕ) : (3^a*2^b).factorization 3=a := by
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_pow_self (by decide : Nat.Prime 3), Nat.factorization_pow]
  simp [Finsupp.smul_apply, show (2:ℕ).factorization 3=0 from Nat.factorization_eq_zero_of_not_dvd (by decide)]

private theorem after_tower {a b i j w : ℕ} (wp : 0<w) (past : a ≤ i)
    (meet : shortcutStep^[i] (2^a*w-1)=shortcutStep^[j] (2^b*w-1)) :
    3^a ≤ 2^(i-a+j+b) := by
  have enter : shortcutStep^[i-a] (3^a*w-1) = shortcutStep^[j] (2^b*w-1) := by
    rw [← odd_tower a w wp,← iterate_add_apply,Nat.sub_add_cancel past]
    exact meet
  have lo := (iter_bounds (i-a) (3^a*w-1)).1
  have hi := (iter_bounds j (2^b*w-1)).2
  rw [Nat.sub_add_cancel (by positivity : 0<3^a*w),enter] at lo
  rw [Nat.sub_add_cancel (by positivity : 0<2^b*w)] at hi
  have scaled : 3^a*w ≤ 2^(i-a+j+b)*w := calc
    _ ≤ 2^(i-a)*(shortcutStep^[j] (2^b*w-1)+1) := lo
    _ ≤ 2^(i-a)*(2^j*(2^b*w)) := Nat.mul_le_mul_left _ hi
    _ = _ := by rw [pow_add,pow_add]; ring
  exact Nat.le_of_mul_le_mul_right scaled wp

/-- Two Mersenne towers with the same positive cofactor and different heights
have disjoint clock pairs whenever the displayed power bound holds. -/
theorem tower_sum_miss {r δ w H i j : ℕ} (wp : 0<w) (gap : 0<δ)
    (scale : 2^(H+δ)<3^r) (sum : i+j ≤ H) :
    shortcutStep^[i] (2^(r+δ)*w-1) ≠ shortcutStep^[j] (2^r*w-1) := by
  intro meet
  by_cases upper : r+δ ≤ i
  · have h := after_tower wp upper meet
    have small : 3^r ≤ 3^(r+δ) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (not_le_of_gt scale) (small.trans (h.trans (Nat.pow_le_pow_right (by decide) (by omega))))
  by_cases lower : r ≤ j
  · have h := after_tower wp lower meet.symm
    exact (not_le_of_gt scale) (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have eq := congrArg (·+1) meet
  change shortcutStep^[i] (2^(r+δ)*w-1)+1 = shortcutStep^[j] (2^r*w-1)+1 at eq
  rw [tower_prefix wp (by omega : i ≤ r+δ),tower_prefix wp (by omega : j ≤ r)] at eq
  have eq' := Nat.eq_of_mul_eq_mul_right wp eq
  have orders := congrArg (fun n:ℕ => n.factorization 3) eq'
  simp only [third_order] at orders
  subst j
  have binary := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^i) eq'
  have strict : r-i < r+δ-i := by omega
  exact (Nat.ne_of_gt (Nat.pow_lt_pow_right (by decide : 1<2) strict)) binary

/-- A meeting after an arbitrary common-tower entry prefix forces a
quantitative sum of clocks. The displacement from the entry clock is
given exactly; the original endpoint can lie on either side of it. -/
theorem prefixed_meeting_requires {x w r δ p i j : ℕ} (wp : 0<w) (gap : 0<δ)
    (entry : shortcutStep^[p] x=2^(r+δ)*w-1)
    (meet : shortcutStep^[i] x=shortcutStep^[j] (2^r*w-1)) :
    3^r ≤ 2^(j+(i-p)+(p-i)+δ) := by
  by_contra! small
  by_cases later : p ≤ i
  · have post : shortcutStep^[i-p] (2^(r+δ)*w-1)=shortcutStep^[j] (2^r*w-1) := by
      rw [←entry,←iterate_add_apply,Nat.sub_add_cancel later]
      exact meet
    exact tower_sum_miss wp gap small (by omega) post
  · have head := congrArg (shortcutStep^[p-i]) meet
    change shortcutStep^[p-i] (shortcutStep^[i] x)=shortcutStep^[p-i] (shortcutStep^[j] (2^r*w-1)) at head
    rw [←iterate_add_apply,←iterate_add_apply,show p-i+i=p by omega,entry] at head
    exact tower_sum_miss (i:=0) wp gap small (by omega) head

private theorem wide_prefix {m w k : ℕ} (hm : 1 ≤ m) (address : 77+2187*k=2^(1000*m)*w) :
    shortcutStep^[5] (9*(10+288*k)-1)=2^(1000*m-21+21)*w-1 := by
  rw [show 1000*m-21+21=1000*m by omega,←address,show 10+288*k=10+144*(2*k) by omega,
    DelayedTwentyOneVisitor.upper_five]
  omega

private theorem wide_log_bound {m w k : ℕ} (cap : w<2^(250*m+1))
    (address : 77+2187*k=2^(1000*m)*w) : (10+288*k).log2 < 1250*m+1 := by
  apply (Nat.log2_lt (by omega : 10+288*k≠0)).mpr
  calc
    _ ≤ 2^(1000*m)*w := by omega
    _ < 2^(1000*m)*2^(250*m+1) := Nat.mul_lt_mul_of_pos_left cap (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- On the wide progression, the specified paid visitor cannot meet the
upper endpoint within one parent bit-length shared by their two clocks. -/
theorem wide_visitor_sum_miss {m w k i j : ℕ} (hm : 1 ≤ m) (wp : 0<w)
    (cap : w<2^(250*m+1)) (address : 77+2187*k=2^(1000*m)*w)
    (sum : i+j ≤ (10+288*k).log2+1) :
    shortcutStep^[i] (9*(10+288*k)-1) ≠ shortcutStep^[j] (2^(1000*m-21)*w-1) := by
  intro meet
  have need := prefixed_meeting_requires wp (by decide : 0<21) (wide_prefix hm address) meet
  have clock := wide_log_bound cap address
  have scale : 2^(1250*m+27)<3^(1000*m-21) := by
    have bound := Nat.pow_le_pow_left (by decide : 2^3 ≤ 3^2) (450*m)
    rw [← pow_mul, ← pow_mul] at bound
    exact (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : 1250*m+27<3*(450*m))).trans_le
      (bound.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  exact (not_le_of_gt scale) (need.trans (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Every meeting between the original upper arm and this specific donor
costs strictly more than five quarters of the parent bit-length. Neither
clock has an individual upper bound in this assertion. -/
theorem wide_visitor_five_quarters {m w k i j : ℕ} (hm : 3 ≤ m) (wp : 0<w)
    (cap : w<2^(250*m+1)) (address : 77+2187*k=2^(1000*m)*w)
    (meet : shortcutStep^[i] (9*(10+288*k)-1)=shortcutStep^[j] (2^(1000*m-21)*w-1)) :
    5*((10+288*k).log2+1)<4*(i+j) := by
  have need := prefixed_meeting_requires wp (by decide : 0<21) (wide_prefix (by omega) address) meet
  have power : 2^(1573*m)<3^(1000*m-21) := calc
    2^(1573*m) = (2^1573)^m := pow_mul ..
    _ < (3^993)^m := Nat.pow_lt_pow_left (by decide +kernel : 2^1573<3^993) (by omega)
    _ = 3^(993*m) := (pow_mul ..).symm
    _ ≤ 3^(1000*m-21) := Nat.pow_le_pow_right (by decide) (by omega)
  have clocks := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (power.trans_le need)
  have bits := wide_log_bound cap address
  omega

end CollatzConjecture.WideVisitorSumObstruction

namespace CollatzConjecture.WidePaidMixedOddCost

open Function TriplingPhysicalBitHorizonWords
open private true_tower prefix_route odds_true from Collatz.Community.Ledger.DeepMersenneMixedPurchase

private def headWord (r : ℕ) : List Bool :=
  true :: false :: true :: true :: false :: List.replicate r true

private theorem head_shape (r : ℕ) :
    (headWord r).length=r+5 ∧ (headWord r).length-odds (headWord r)=2 := by
  simp [headWord,odds,odds_true]

private theorem head_route {r w k B : ℕ} (wp : 0<w) (row : 77+2187*k=2^r*w)
    (parent : B=10+288*k) : Route (headWord r) (9*B-1) (3^r*w-1) := by
  exact ⟨134+3888*k,by omega,67+1944*k,by omega,101+2916*k,by omega,
    152+4374*k,by omega,2^r*w-1,by omega,true_tower r w wp⟩

/-- Before the end of the long odd run, doubling the initial upper lifts the
center by one ternary digit and uses just one additional even letter. -/
theorem early_odd_cost {r w k B N j y : ℕ} {W : List Bool}
    (wp : 0<w) (row : 77+2187*k=2^r*w) (parent : B=10+288*k)
    (center : 6*B-1 ≡ 32 [MOD 3^N]) (early : j ≤ r+5) (yp : 0<y)
    (paid : 196609*y ≤ B) (hit : Route W y (shortcutStep^[j] (9*B-1))) :
    N+1 < odds W := by
  obtain ⟨q,hq⟩:=(Nat.modEq_iff_exists_eq_add (show 32 ≤ 6*B-1 by omega)).mp center.symm
  have lifted : 2*(9*B-1)=97+3^(N+1)*q := by
    rw [show 3^(N+1)*q=3*(3^N*q) by rw [pow_succ];ring];omega
  have shape:=head_shape r
  obtain ⟨V,_,path,evens⟩:=prefix_route (head_route wp row parent) (early.trans_eq shape.1.symm)
  have vcap:=evens.trans_eq shape.2
  have ecap : (false::V).length-odds (false::V) ≤ 3 := by
    change V.length+1-odds V ≤ 3
    omega
  have rate : 3^((false::V).length-odds (false::V)) ≤ 27 :=
    Nat.pow_le_pow_right (n:=3) (by decide) ecap
  have forward : Route (false::V) (2*(9*B-1)) (shortcutStep^[j] (9*B-1)) := ⟨_,rfl,path⟩
  exact TriplingMixedWordOddCost.paid_mixed_odd_cost forward hit lifted yp paid
    (by omega) (by omega) (by omega)

private theorem route_gain {W : List Bool} {y z : ℕ} (path : Route W y z) :
    z+1 ≤ 2^(odds W)*(y+1) := by
  induction W generalizing y with
  | nil => change y=z at path;simp [odds,path]
  | cons b W ih =>
    cases b with
    | false =>
      obtain ⟨v,hv,rest⟩:=path
      exact (ih rest).trans (Nat.mul_le_mul_left _ (show v+1 ≤ y+1 by omega))
    | true =>
      obtain ⟨v,hv,rest⟩:=path
      calc
        z+1 ≤ 2^(odds W)*(v+1) := ih rest
        _ ≤ 2^(odds W)*(2*(y+1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by simp only [odds,pow_succ,Nat.mul_assoc]

/-- After the crest, reaching the upper forces a joint lower bound on the
upper clock and the number of odd letters of the donor. -/
theorem late_clock_odds {r w k B j y : ℕ} {W : List Bool} (wp : 0<w)
    (row : 77+2187*k=2^r*w) (parent : B=10+288*k) (late : r+5 ≤ j)
    (yp : 0<y) (paid : 196609*y ≤ B) (hit : Route W y (shortcutStep^[j] (9*B-1))) :
    3^r ≤ 2^(j-5+odds W) := by
  let s:=j-(r+5)
  let z:=shortcutStep^[j] (9*B-1)
  have crest:=(itinerary (head_route wp row parent)).1
  rw [(head_shape r).1] at crest
  have reached : shortcutStep^[s] (3^r*w-1)=z := by
    rw [←crest,←iterate_add_apply,show s+(r+5)=j by dsimp [s];omega]
  have down:=TriplingProfile214ThickOriginalS.worst_halvings (3^r*w-1) s
  change 3^r*w-1 ≤ 2^s*shortcutStep^[s] (3^r*w-1) at down
  rw [reached] at down
  have lower : 3^r*w ≤ 2^s*(z+1) := by
    have wp' : 0<3^r*w := by positivity
    have ps : 0<(2:ℕ)^s := by positivity
    rw [Nat.mul_add,mul_one];omega
  have upper : z+1 ≤ 2^(odds W)*B :=
    (route_gain hit).trans (Nat.mul_le_mul_left _ (by omega))
  apply Nat.le_of_mul_le_mul_right _ wp
  calc
    3^r*w ≤ 2^s*(z+1) := lower
    _ ≤ 2^s*(2^(odds W)*B) := Nat.mul_le_mul_left _ upper
    _ ≤ 2^s*(2^(odds W)*(2^r*w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = 2^(j-5+odds W)*w := by
      rw [show j-5+odds W=s+(odds W+r) by dsimp [s];omega,pow_add,pow_add];ring

private theorem power_gap {m : ℕ} (hm : 1 ≤ m) :
    2^(1584*m) < 3^(1000*m) := by
  rw [pow_mul,pow_mul]
  exact Nat.pow_lt_pow_left (by decide +kernel : 2^1584 < 3^1000) (by omega)

/-- Every late hit in the wide family costs more than 334m+4 odd letters
inside the original clock. -/
theorem wide_late_odd_cost {m w k B j y : ℕ} {W : List Bool} (hm : 1 ≤ m)
    (wp : 0<w) (row : 77+2187*k=2^(1000*m)*w) (parent : B=10+288*k)
    (late : 1000*m+5 ≤ j) (clock : j ≤ 1250*m+1) (yp : 0<y) (paid : 196609*y ≤ B)
    (hit : Route W y (shortcutStep^[j] (9*B-1))) :
    1584*m+5 < j+odds W ∧ 334*m+4 < odds W := by
  have h:=(power_gap hm).trans_le (late_clock_odds wp row parent late yp paid hit)
  have e:=(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h
  omega

/-- Every paid chronological path to every upper iterate in the original
bit-length horizon has more than 10m+1 odd letters. -/
theorem block_odd_cost {m w j y : ℕ} {W : List Bool} (hm : 1 ≤ m) (wp : 0<w)
    (bound : w < 2^(250*m+1)) (phase : WidePaidProgression.Phase m w)
    (clock : j ≤ (WidePaidProgression.parent m w).log2+1) (yp : 0<y)
    (paid : 196609*y ≤ WidePaidProgression.parent m w)
    (hit : Route W y (shortcutStep^[j] (9*WidePaidProgression.parent m w-1))) :
    10*m+1 < odds W := by
  obtain ⟨run,center⟩:=WidePaidProgression.address hm phase
  by_cases early : j ≤ 1000*m+5
  · exact early_odd_cost wp run.symm rfl center early yp paid hit
  · have limit : (WidePaidProgression.parent m w).log2 < 1250*m+1 := by
      have b:=Nat.mul_lt_mul_of_pos_left bound (by positivity : 0<(2:ℕ)^(1000*m))
      rw [←pow_add,run] at b
      apply (Nat.log2_lt (by unfold WidePaidProgression.parent;omega)).mpr
      change 10+288*WidePaidProgression.index m w < 2^(1250*m+1)
      rw [show 1250*m+1=1000*m+(250*m+1) by omega]
      omega
    have req:=(wide_late_odd_cost hm wp run.symm rfl (by omega) (by omega) yp paid hit).2
    omega

end CollatzConjecture.WidePaidMixedOddCost

namespace CollatzConjecture.WidePaidMixedClocks
open Function WidePaidProgression WidePaidEnumeration

/-- Check a paid meeting with each of its two ordinary paths bounded by the
same given horizon. -/
def separate (B n x : ℕ) : Bool :=
  (List.range (n+1)).any fun j => TriplingResidual4Witness.prunedSearch B n (shortcutStep^[j] x)

theorem separate_iff (B n x : ℕ) : separate B n x=true ↔
    ∃ y i j : ℕ, 0<y ∧ 196609*y ≤ B ∧ i ≤ n ∧ j ≤ n ∧ shortcutStep^[i] y=shortcutStep^[j] x := by
  simp only [separate,List.any_eq_true,List.mem_range,TriplingResidual4Witness.prunedSearch_eq,
    TriplingShortAncestorResidual.search_iff]
  constructor
  · rintro ⟨j,jh,y,i,yp,fee,ih,meeting⟩
    exact ⟨y,i,j,yp,fee,ih,by omega,meeting⟩
  · rintro ⟨y,i,j,yp,fee,ih,jh,meeting⟩
    exact ⟨j,by omega,y,i,yp,fee,ih,meeting⟩

def pair (B : ℕ) : Bool := separate B (B.log2+1) B && separate B (B.log2+1) (9*B-1)

def Remaining (B : ℕ) : Prop := TriplingFullHorizonResidual.Residual4 B ∧ pair B=false

theorem shared_implies_separate {B n x : ℕ} (hit : OriginalPaidJointClock.joined B n x=true) :
    separate B n x=true := by
  obtain ⟨y,i,j,yp,fee,t,eq⟩ := (OriginalPaidJointClock.joined_iff ..).mp hit
  exact (separate_iff ..).mpr ⟨y,i,j,yp,fee,by omega,by omega,eq⟩

theorem step_of_pair : OneFamilyResidual.StepOn (fun B => pair B=true) := by
  intro P hp B _ hit ok below
  have purchased (x : ℕ) (entry : separate B (B.log2+1) x=true) : P x↔P 1 := by
    obtain ⟨y,i,j,yp,fee,_,_,eq⟩ := (separate_iff ..).mp entry
    have yr := TrivialCycleLadder.label_iterate hp i y
    rw [eq] at yr
    exact (TrivialCycleLadder.label_iterate hp j x).trans
      (yr.symm.trans (OneFamilyStepBridge.labels_of_sparse_below hp hit below yp fee))
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  exact (purchased _ left).trans (purchased _ right).symm

theorem collatz_iff_separate_remaining :
    (∀ n, 0<n → ReachesOne n) ↔ OneFamilyResidual.StepOn Remaining := by
  apply OneFamilyResidual.collatz_iff_stepOn_residual
  intro P hp B pos hit miss below
  by_cases old : TriplingFullHorizonResidual.Residual4 B
  · cases flag : pair B with
    | false => exact False.elim (miss ⟨old,flag⟩)
    | true => exact step_of_pair P hp B pos hit flag below
  · exact TriplingFullHorizonResidual.outside_r4_step P hp B pos hit old below

private theorem source_positive {x : ℕ} (p : 0<x) (i : ℕ) : 0<shortcutStep^[i] x := by
  induction i with
  | zero => exact p
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    let v := shortcutStep^[i] x
    change 0<shortcutStep v
    have vp : 0<v := ih
    unfold shortcutStep
    split <;> rename_i par
    · rw [Nat.even_iff] at par
      omega
    · omega

private theorem tower_shift (r : ℕ) : 2^(r+21)*2^121=4096*2^(r+130) := by
  rw [show (4096:ℕ)=2^12 by decide,← pow_add,← pow_add]
  congr 1
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
/-- The published 21-level visitor has explicit individual clocks, and both
fit the binary horizon throughout the entire enumerated cofactor block. -/
theorem separate_receipt {m t : ℕ} (hm : 1000 ≤ m) (ht : t < count m) :
    let w:=term m t
    let B:=parent m w
    let r:=1000*m-21
    let y:=2^r*w-1
    0<y ∧ 196609*y ≤ B ∧ 62 ≤ B.log2+1 ∧ 196609*shortcutStep^[62] B ≤ B ∧
    r+104 ≤ B.log2+1 ∧ r+130 ≤ B.log2+1 ∧
    shortcutStep^[r+104] y=shortcutStep^[r+130] (9*B-1) := by
  intro w B r y
  let j:=index m w
  obtain ⟨wlow,_,phase⟩ := (member_iff (by omega : 4 ≤ m)).mpr ⟨t,ht,rfl⟩
  change firstBound m ≤ w at wlow
  change Phase m w at phase
  have wp : 0<w := (show 0<firstBound m by unfold firstBound;positivity).trans_le wlow
  have run : 77+2187*j=2^(r+21)*w := by
    rw [show r+21=1000*m by dsimp [r];omega]
    exact (address (by omega) phase).1.symm
  have par : B=10+144*(2*j) := by dsimp [B,parent,j];omega
  have hshape : 77+2187*j=2097152*(2^r*w) := by rw [run,pow_add];ring
  have ap : 0<y := by
    have g := (Nat.one_lt_two_pow (by dsimp [r];omega : r≠0)).trans_le (Nat.le_mul_of_pos_right _ wp)
    dsimp [y];omega
  have cost : 196609*y ≤ B := by rw [par];dsimp [y];omega
  obtain ⟨_,_,_,_,z,eq,_,_,_,lower⟩ := WidePaidPopulation.paid (by omega : 1 ≤ m) wp phase
  change 10+144*(2*j)=3833582616141285418+2^62*z at lower
  rw [←par] at lower
  have lp : 196609*shortcutStep^[62] B ≤ B := by
    rw [lower]
    exact (DelayedTwentyOneVisitor.lower_sixty_two z).le
  have wbig : 2^121 ≤ w := (Nat.pow_le_pow_right (by decide : 0<2) (by clear * - hm; omega : 121 ≤ 250*m)).trans wlow
  have spread := Nat.mul_le_mul_left (2^(1000*m)) wbig
  have exp : 1000*m=r+21 := by dsimp [r]; clear * - hm; omega
  have leftPow : 2^(1000*m)*2^121=4096*2^(r+130) := by
    rw [exp];exact tower_shift r
  rw [leftPow,exp,←run] at spread
  have bp : B≠0 := by dsimp [B,parent];positivity
  have H := (Nat.le_log2 bp).mpr
    (by rw [par];clear * - spread;omega : 2^(r+130) ≤ B)
  have cr : 3^r*w % 2^104=8571 := phase.1
  let v := (3^r*w)/2^104
  have residue : 3^r*w=8571+2^104*v := by
    have q:=Nat.mod_add_div (3^r*w) (2^104)
    rw [cr] at q
    exact q.symm
  have head := DelayedTwentyOneVisitor.upper_five j
  rw [←par,show 76+2187*j=2^(r+21)*w-1 by clear * - run;omega] at head
  have two := TriplingProfile214ThickOriginalS.odd_run_endpoint (r+21) w wp
  have small := TriplingProfile214ThickOriginalS.odd_run_endpoint r w wp
  have visit : shortcutStep^[104+((r+21)+5)] (9*B-1)=shortcutStep^[104+r] y := by
    rw [iterate_add_apply,iterate_add_apply,head,two,iterate_add_apply,show y=2^r*w-1 from rfl,small,
      pow_add,show 3^r*3^21*w=3^21*(3^r*w) by ring,residue]
    exact TwentyOneVisitor.tail v
  rw [show 104+((r+21)+5)=r+130 by clear * - exp;omega,show 104+r=r+104 by clear * - exp;omega] at visit
  exact ⟨ap,cost,by clear * - H;omega,lp,by clear * - H;omega,by clear * - H;omega,visit.symm⟩

end CollatzConjecture.WidePaidMixedClocks


namespace CollatzConjecture.WidePaidMixedClocks
open Function Finset Filter WidePaidProgression WidePaidEnumeration WidePaidInfinitude
open TriplingPhysicalBitHorizonWords
open scoped Topology

/-- Separate bit horizons strictly shrink the summed-horizon residual on the
original sparse set. This witness uses the published row-18717 parent. -/
theorem strict_after_shared :
    ∃ B, TriplingMersenneSupport.S B ∧ OriginalPaidJointClock.Remaining B ∧ ¬Remaining B := by
  let B:=SharpRow18717Residual4Deletion.sharpParent
  let U:=SharpRow18717Residual4Deletion.sharpUpper
  have high := OriginalPaidJointClock.sharp_separate_budgets
  have ident : 9*B-1=U := SharpRow18717Residual4Deletion.upper_eq
  have rejected : OriginalPaidJointClock.pair B=false := by
    change (_ && OriginalPaidJointClock.joined B (B.log2+1) (9*B-1))=false
    rw [ident,high.2,Bool.and_false]
  have hi : separate B (B.log2+1) (9*B-1)=true := by
    rw [ident]
    exact (separate_iff ..).mpr high.1
  have lo : separate B (B.log2+1) B=true := by
    exact (separate_iff B (B.log2+1) B).mpr
      ⟨SharpRow18717Residual4Deletion.sharpLower,0,29,by decide +kernel,
        SharpRow18717Residual4Deletion.lower_fee,Nat.zero_le _,by decide +kernel,
        SharpRow18717Residual4Deletion.lower_paid.symm⟩
  have passes : pair B=true := Bool.and_eq_true_iff.mpr ⟨lo,hi⟩
  refine ⟨B,SharpRow18717Residual4Deletion.sharp_sparse,
    ⟨SharpRow18717Residual4Deletion.sharp_residual4,rejected⟩,?_⟩
  exact fun bad => Bool.noConfusion (passes.symm.trans bad.2)

/-- The specified donor fits separately bounded paths but cannot meet with their
sum bounded. The odd-step lower bound applies to every paid donor, at every upper
point allowed by the physical horizon. -/
structure Comparison (B y q : ℕ) : Prop where
  donor_pos : 0 < y
  donor_fee : 196609*y ≤ B
  lower : ∃ j ≤ B.log2+1, 0 < shortcutStep^[j] B ∧ 196609*shortcutStep^[j] B ≤ B
  separate_meeting : ∃ i j : ℕ, i ≤ B.log2+1 ∧ j ≤ B.log2+1 ∧
      shortcutStep^[i] y=shortcutStep^[j] (9*B-1)
  meeting_cost : ∀ i j : ℕ, shortcutStep^[i] y=shortcutStep^[j] (9*B-1) →
      5*(B.log2+1) < 4*(i+j)
  odd_cost : ∀ j ≤ B.log2+1, ∀ (z : ℕ) (W : List Bool), 0<z → 196609*z ≤ B →
      Route W z (shortcutStep^[j] (9*B-1)) → q<odds W ∧ B.log2+1 < 125*odds W

theorem Comparison.weaken {B y q n : ℕ} (w : Comparison B y q) (qn : n ≤ q) :
    Comparison B y n :=
  { w with odd_cost := fun j hj z W hz hzB visit =>
      let cost := w.odd_cost j hj z W hz hzB visit
      ⟨qn.trans_lt cost.1,cost.2⟩ }

theorem Comparison.summed_miss {B y q : ℕ} (w : Comparison B y q) {i j : ℕ}
    (clock : i+j ≤ B.log2+1) : shortcutStep^[i] y≠shortcutStep^[j] (9*B-1) := by
  intro meet
  have cost:=w.meeting_cost i j meet
  omega

theorem Comparison.accepted {B y q : ℕ} (w : Comparison B y q) : pair B=true := by
  obtain ⟨j,clk,yp,fee⟩ := w.lower
  obtain ⟨a,b,t,s,eq⟩ := w.separate_meeting
  exact Bool.and_eq_true_iff.mpr ⟨(separate_iff B (B.log2+1) B).mpr
    ⟨shortcutStep^[j] B,0,j,yp,fee,Nat.zero_le _,clk,rfl⟩,
    (separate_iff ..).mpr ⟨y,a,b,w.donor_pos,w.donor_fee,t,s,eq⟩⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem block_comparison {m t : ℕ} (hm : 1000 ≤ m) (ht : t<count m) :
    let w := term m t
    let y := 2^(1000*m-21)*w-1
    Comparison (parent m w) y (10*m+1) := by
  intro w y
  let B:=parent m w
  let k:=index m w
  have eqB : B=10+288*k := rfl
  obtain ⟨low,cap,phase⟩ := (member_iff (by omega : 4 ≤ m)).mpr ⟨t,ht,rfl⟩
  change firstBound m ≤ w at low
  change w<2^(250*m+1) at cap
  change Phase m w at phase
  have wp : 0<w := (show 0<firstBound m by unfold firstBound;positivity).trans_le low
  have row : 77+2187*k=2^(1000*m)*w := (address (by omega) phase).1.symm
  obtain ⟨yp,fee,cl,lo,ci,cj,mt⟩ := separate_receipt hm ht
  refine ⟨yp,fee,⟨62,cl,source_positive (by rw [eqB];omega : 0<B) 62,lo⟩,
    ⟨1000*m-21+104,1000*m-21+130,ci,cj,mt⟩,?_,?_⟩
  · intro i j eq
    have price := WideVisitorSumObstruction.wide_visitor_five_quarters (by clear * - hm;omega) wp cap row eq.symm
    change 5*(B.log2+1) < 4*(i+j)
    rw [eqB]
    simpa only [Nat.add_comm j i] using price
  · intro j hj z W zp cash route
    have cost:=WidePaidMixedOddCost.block_odd_cost (by omega) wp cap phase hj zp cash route
    have hsize : B.log2+1 ≤ 1250*m+1 := clock_bound (by omega) ht
    refine ⟨cost,?_⟩
    change B.log2+1 < 125*odds W
    omega

/-- Record the certified comparison inside the original published block of
actual sparse parents that fail the old test. -/
noncomputable def certified (m : ℕ) : Finset ℕ := by
  classical
  exact (paidMisses m).filter (fun B => ∃ y, Comparison B y (10*m+1))

private theorem index_of_population {B m : ℕ} (h : B ∈ population m) :
    ∃ t<count m, B=parent m (term m t) := by
  obtain ⟨t,ht,eq⟩ := Finset.mem_image.mp h
  exact ⟨t,Finset.mem_range.mp ht,eq.symm⟩

theorem certified_eq (m : ℕ) (hm : 1000 ≤ m) : certified m=paidMisses m := by
  classical
  apply Finset.filter_eq_self.mpr
  intro B old
  have pop : B∈population m := (Finset.mem_filter.mp old).1
  obtain ⟨t,ht,rfl⟩ := index_of_population pop
  exact ⟨_,block_comparison hm ht⟩

/-- The fraction is relative to the complete wide cofactor blocks. The
historical Residual4 concentration comes from the published wide theorem. -/
theorem certified_share :
    Tendsto (fun m => ((certified m).card : ℝ)/(population m).card) atTop (𝓝 1) := by
  apply WidePaidSeparation.full_clock_separation.2.1.congr'
  filter_upwards [eventually_ge_atTop (1000:ℕ)] with m hm
  rw [certified_eq m hm]

theorem certified_counts : ∃ m₀ : ℕ, ∀ m ≥ m₀, 2^(200*m) ≤ (population m).card ∧
    98*(population m).card < 100*(certified m).card := by
  obtain ⟨cut,counts⟩ := WidePaidSeparation.full_clock_separation.2.2.1
  refine ⟨max 1000 cut,?_⟩
  intro m hm
  have early := (le_max_left 1000 cut).trans hm
  have old := (le_max_right 1000 cut).trans hm
  rw [certified_eq m early]
  exact (counts m old).2

/-- Arbitrarily far inside the genuine historical residual there are real
paid comparisons for which every admissible upper meeting costs more than
a prescribed number of odd steps. For the exhibited donor two separate
clocks work while their single sum cannot. -/
theorem cofinal {N bound : ℕ} :
    ∃ B>bound, TriplingMersenneSupport.S B ∧ TriplingFullHorizonResidual.Residual4 B ∧
      pair B=true ∧ ∃ y, Comparison B y N := by
  classical
  obtain ⟨m₀,counts⟩ := WidePaidSeparation.full_clock_separation.2.2.1
  let m:=max (max 1000 N) (max m₀ bound)
  have left : max 1000 N ≤ m := le_max_left .. 
  have right : max m₀ bound ≤ m := le_max_right ..
  have large := (le_max_left 1000 N).trans left
  have deep := (le_max_right 1000 N).trans left
  have mb := (le_max_right m₀ bound).trans right
  have hcount := (counts m ((le_max_left m₀ bound).trans right)).2.2
  have positive : 0<(paidMisses m).card := by omega
  obtain ⟨B,mem⟩ := Finset.card_pos.mp positive
  have pop : B∈population m := (Finset.mem_filter.mp mem).1
  have certifiedOld : Qualifies B := (Finset.mem_filter.mp mem).2
  obtain ⟨t,ht,rfl⟩ := index_of_population pop
  have D := block_comparison large ht
  exact ⟨_,mb.trans_lt (parent_gt_parameter (by omega) t),certifiedOld.1,certifiedOld.2.2,
    D.accepted,_,D.weaken (by omega)⟩

end CollatzConjecture.WidePaidMixedClocks


namespace CollatzConjecture.WidePaidMixedClocks
open Function WidePaidProgression WidePaidEnumeration

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
/-- The actual instances of the common tower comparison bought on the wide
blocks. Both named tower values have the label of one under the original
physical sparse rank and its single Below premise. -/
theorem tower_labels {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {m t : ℕ} (hm : 1000 ≤ m) (ht : t<count m)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (parent m (term m t))) :
    let w:=term m t
    let B:=parent m w
    let r:=1000*m-21
    TriplingMersenneSupport.S B ∧ (P B ↔ P (9*B-1)) ∧
    (P (3^(1000*m)*w-1) ↔ P (3^r*w-1)) ∧
    (P (3^(1000*m)*w-1) ↔ P 1) ∧ (P (3^r*w-1) ↔ P 1) := by
  intro w B r
  let y:=2^r*w-1
  obtain ⟨low,cap,phase⟩ := (member_iff (by omega : 4 ≤ m)).mpr ⟨t,ht,rfl⟩
  change firstBound m ≤ w at low
  change w<2^(250*m+1) at cap
  change Phase m w at phase
  have wp : 0<w := (show 0<firstBound m by unfold firstBound;positivity).trans_le low
  have hit : TriplingMersenneSupport.S B := (WidePaidPopulation.physical (by omega : 1 ≤ m) wp cap phase).1
  have comp : Comparison B y (10*m+1) := block_comparison hm ht
  have py := OneFamilyStepBridge.labels_of_sparse_below hp hit below comp.donor_pos comp.donor_fee
  obtain ⟨i,j,_,_,meet⟩ := comp.separate_meeting
  have lowlab := TrivialCycleLadder.label_iterate hp i y
  rw [meet] at lowlab
  have upper1 : P (9*B-1) ↔ P 1 :=
    (TrivialCycleLadder.label_iterate hp j (9*B-1)).trans (lowlab.symm.trans py)
  have q := step_of_pair P hp B (by dsimp [B,parent];positivity) hit comp.accepted below
  let k:=index m w
  have row : 77+2187*k=2^(1000*m)*w := (address (by omega) phase).1.symm
  have head := DelayedTwentyOneVisitor.upper_five k
  have form : 10+144*(2*k)=B := by dsimp [B,parent,k];omega
  rw [form,show 76+2187*k=2^(1000*m)*w-1 by clear * - row;omega] at head
  have highOrbit : shortcutStep^[1000*m+5] (9*B-1)=3^(1000*m)*w-1 := by
    rw [iterate_add_apply,head,TriplingProfile214ThickOriginalS.odd_run_endpoint (1000*m) w wp]
  have highLabel := TrivialCycleLadder.label_iterate hp (1000*m+5) (9*B-1)
  rw [highOrbit] at highLabel
  have lb := TrivialCycleLadder.label_iterate hp r y
  rw [show y=2^r*w-1 from rfl,TriplingProfile214ThickOriginalS.odd_run_endpoint r w wp] at lb
  have high := highLabel.symm.trans upper1
  have small := lb.symm.trans py
  exact ⟨hit,q,high.trans small.symm,high,small⟩
end CollatzConjecture.WidePaidMixedClocks
