import Collatz.Community.Ledger.Ray40DirectPayment
import Collatz.Community.Ledger.Ray40SourceAudit
import Collatz.Community.Ledger.RayFortyReturns
import Collatz.Community.Ledger.Ray40OffRowTariff

/- Exact direct comparison under an abstract starting margin.
This is a statement about a fee, not a claim that arbitrary starting
pairs can be reached on the physical ray. The abstract counterexamples use E(v)
but a DIFFERENT buyer B(t), and work for each promotion predicate. -/
namespace CollatzConjecture.Ray40H1Boundary
open RayFortyReturns (B E Trace clock travel credit)
open Ray40WordWeight (M clock_bounds right_bound dilation full_fee Universal)
open Ray40IntervalCorePrice (old)
open Row314CostedPointed (K)
open Row314BatchShieldCrossed (cost)
open Row314BatchRetainedShield (stock)
open private left_bound from Collatz.Community.Ledger.Ray40DirectPayment
open private labels_of_meet from Collatz.Community.Ledger.Ray40PricedSelectorFork
open private caller_equation from Collatz.Community.Ledger.Ray40OddAbsoluteBudget
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxHeartbeats 12000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 30000

def Fits (n c : ℕ) : Prop := 485*n+267651 ≤ 153*c

/-- The uniform implication from the starting margin alone. -/
def Robust (extra : ℕ → Prop) (w : List Bool) : Prop :=
  ∀ (b x d : ℕ),
    ¬DirectInteriorWalletPrice.Mark extra b → stock b=2^30*b →
    5387*x<b → Trace w x d → cost extra d<cost extra b

theorem pass_bound {n c : ℕ} (hi : c≤6*n) (fit : Fits n c) :
    2^3832*9^n ≤ 2^c*9^657 := by
  unfold Fits at fit
  by_cases small : n≤657
  · have hn : 619≤n := by omega
    exact left_bound (by decide : 0<206)
      (by decide +kernel : 2^653≤9^206) small (by omega)
  · exact right_bound (by decide : 0<153)
      (by decide +kernel : 9^153≤2^485) (by omega) (by omega)

theorem fail_bound {n c : ℕ} (lo : 5*n≤c) (miss : ¬Fits n c) :
    2^c*9^863 ≤ 2^4485*9^n := by
  unfold Fits at miss
  by_cases big : 863≤n
  · have hn : n≤955 := by omega
    exact left_bound (by decide : 0<206)
      (by decide +kernel : 2^653≤9^206) big (by omega)
  · exact right_bound (by decide : 0<153)
      (by decide +kernel : 9^153≤2^485) (by omega) (by omega)

theorem pass_cut {n c : ℕ} (hi : c≤6*n) (fit : Fits n c) :
    16384*M*9^n < 16383*5387*2^30*2^c := by
  have test : 16384*M*9^657 < 16383*5387*2^30*2^3832 := by decide +kernel
  have r := pass_bound hi fit
  by_contra! bad
  apply not_lt_of_ge (Nat.mul_le_mul_right (9^657) bad)
  calc
    _ = 16384*M*9^657*9^n := by ac_rfl
    _ < 16383*5387*2^30*2^3832*9^n := Nat.mul_lt_mul_of_pos_right test (by positivity)
    _ = 16383*5387*2^30*(2^3832*9^n) := by ac_rfl
    _ ≤ 16383*5387*2^30*(2^c*9^657) := Nat.mul_le_mul_left _ r
    _ = _ := by ac_rfl

theorem fail_cut {n c : ℕ} (lo : 5*n≤c) (miss : ¬Fits n c) :
    53872*2^30*2^c < 10*M*9^n := by
  have test : 53872*2^30*2^4485 < 10*M*9^863 := by decide +kernel
  have r := fail_bound lo miss
  by_contra! bad
  apply not_lt_of_ge (Nat.mul_le_mul_right (9^863) bad)
  calc
    _ = 53872*2^30*(2^c*9^863) := by ac_rfl
    _ ≤ 53872*2^30*(2^4485*9^n) := Nat.mul_le_mul_left _ r
    _ = 53872*2^30*2^4485*9^n := by ac_rfl
    _ < 10*M*9^863*9^n := Nat.mul_lt_mul_of_pos_right test (by positivity)
    _ = _ := by ac_rfl

-- The first return supplies the unit hypothesis for the remaining five.
theorem long {w : List Bool} {x d : ℕ} (tr : Trace w x d)
    (len : 6≤w.length) : 4096≤d := by
  cases w with
  | nil => simp at len
  | cons b w =>
    rw [List.length_cons] at len
    obtain ⟨u,_,tail⟩ := tr
    exact Ray40WordWeight.large_terminal tail (by omega) (by omega)

theorem wallet {w : List Bool} {x d : ℕ} (tr : Trace w x d)
    (fit : Fits w.length (clock w)) : M*d<2^30*(5387*x) := by
  have hi := (clock_bounds w).2
  have cut := pass_cut hi fit
  have dp := long tr (by unfold Fits at fit; omega)
  have approx : 16383*2^clock w*d≤16384*9^w.length*x := by
    calc
      _ = 2^clock w*(16383*d) := by ac_rfl
      _ ≤ 2^clock w*(4096*(4*d-1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 4096*(2^clock w*(4*d-1)) := by ac_rfl
      _ ≤ 4096*(9^w.length*(4*x-1)) := Nat.mul_le_mul_left _ (dilation tr).2
      _ ≤ 4096*(9^w.length*(4*x)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by rw [show (16384:ℕ)=4096*4 by decide]; ac_rfl
  by_contra! bad
  apply not_lt_of_ge (Nat.mul_le_mul_left (16384*9^w.length) bad)
  calc
    _ = 16384*M*9^w.length*d := by ac_rfl
    _ < 16383*5387*2^30*2^clock w*d := Nat.mul_lt_mul_of_pos_right cut (by omega)
    _ = 5387*2^30*(16383*2^clock w*d) := by ac_rfl
    _ ≤ 5387*2^30*(16384*9^w.length*x) := Nat.mul_le_mul_left _ approx
    _ = _ := by ac_rfl

theorem suffices_for_all (extra : ℕ → Prop) {w : List Bool} (fit : Fits w.length (clock w)) : Robust extra w := by
  classical
  intro b x d clear active margin tr
  have buy : cost extra b=K*(2^30*b) :=
    (Row314CostlyTerminalLift.at_retained clear).trans (congrArg (K*·) active)
  rw [buy]
  exact (Ray40ExactCeiling.cost_cap extra d).trans_lt
    (Nat.mul_lt_mul_of_pos_left ((wallet tr fit).trans_le
      (Nat.mul_le_mul_left _ margin.le)) (Nat.succ_pos _))

theorem too_dear {w : List Bool} {x d b : ℕ} (tr : Trace w x d)
    (miss : ¬Fits w.length (clock w)) (dp : 0<d) (near : 10*b≤53872*x) :
    2^30*b<M*d := by
  have cut := fail_cut (clock_bounds w).1 miss
  by_contra! bad
  apply not_lt_of_ge (Nat.mul_le_mul_left (10*9^w.length) bad)
  calc
    _ = 2^30*9^w.length*(10*b) := by ac_rfl
    _ ≤ 2^30*9^w.length*(53872*x) := Nat.mul_le_mul_left _ near
    _ = 53872*2^30*(9^w.length*x) := by ac_rfl
    _ ≤ 53872*2^30*(2^clock w*d) := Nat.mul_le_mul_left _ (dilation tr).1
    _ = 53872*2^30*2^clock w*d := by ac_rfl
    _ < 10*M*9^w.length*d := Nat.mul_lt_mul_of_pos_right cut dp
    _ = _ := by ac_rfl

theorem unmarked (extra : ℕ → Prop) (t : ℕ) :
    ¬DirectInteriorWalletPrice.Mark extra (B t) := by
  rintro ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩
  exact Row314BatchShieldGeometry.terminals Row314BatchShieldGeometry.safe used
    (m:=18345885696) (r:=280260370) (by decide +kernel) (by unfold B; omega)

theorem retained (t : ℕ) : stock (B t)=2^30*B t := by
  classical
  have same : old (B t)=K*stock (B t) :=
    Row314CostlyTerminalLift.at_retained (unmarked Extra t)
  exact Nat.eq_of_mul_eq_mul_left (by decide +kernel : 0<K)
    (same.symm.trans (Ray40ExactCeiling.actual t))

theorem off_fee (extra : ℕ → Prop) {d : ℕ} (row : d%36=1) : cost extra d=old d := by
  classical
  have safe (e : ℕ → Prop) : ¬DirectInteriorWalletPrice.Mark e d := by
    intro hit
    have h := hit.1.1
    omega
  have first : cost extra d=K*stock d := Row314CostlyTerminalLift.at_retained (safe extra)
  have last : old d=K*stock d := Row314CostlyTerminalLift.at_retained (safe Extra)
  exact first.trans last.symm

private theorem actual (v : ℕ) : old (B v)=K*(2^30*B v) :=
  Ray40ExactCeiling.actual v

theorem buyer_fee (extra : ℕ → Prop) (t : ℕ) : cost extra (B t)=old (B t) := by
  classical
  have eq : cost extra (B t)=K*stock (B t) :=
    Row314CostlyTerminalLift.at_retained (unmarked extra t)
  rw [eq,retained,actual]

private theorem bounded_round {e k : ℕ} (big : 10^16 ≤ e)
    (below : k*169075682574336 ≤ 5387*e) : 10*B (k+1) ≤ 53872*e := by
  have rounding : 2172339127867060 ≤ 2*e :=
    le_trans (by decide +kernel : 2172339127867060 ≤ 2*(10^16))
      (Nat.mul_le_mul_left 2 big)
  calc
    10*B (k+1) = 10*(k*169075682574336) + 2172339127867060 := by unfold B; ring
    _ ≤ 10*(5387*e) + 2*e := Nat.add_le_add (Nat.mul_le_mul_left 10 below) rounding
    _ = 53872*e := by ring

/-- There are arbitrarily large, genuine unmarked active H1 buyers and
    unit starting points witnessing failure under the bare margin. -/
theorem witnesses {w : List Bool} (miss : ¬Fits w.length (clock w)) (N : ℕ) :
    ∃ t v d : ℕ, N≤E v ∧ (E v)%9=1 ∧ 5387*E v<B t ∧
      Trace w (E v) d ∧ d%36=1 ∧ old (B t)<old d := by
  obtain ⟨p,_,all⟩ := RayFortyReturns.occurs w 2 1 (by decide)
  let z := N+10^15
  let v := p+2^(clock w+2)*z
  obtain ⟨d,tr,phase⟩ := all z
  have big : N+10^15 ≤ v := by
    have h := Nat.le_mul_of_pos_left z (by positivity : 0<(2:ℕ)^(clock w+2))
    change z≤p+2^(clock w+2)*z
    omega
  let t := 5387*E v/169075682574336+1
  have ample : N+10^16 ≤ E v := by unfold E; omega
  have margin : 5387*E v<B t := by unfold B; dsimp only [t]; omega
  have near : 10*B t≤53872*E v :=
    bounded_round (show 10^16 ≤ E v by omega)
      (Nat.div_mul_le_self (5387*E v) 169075682574336)
  have unit := (RayFortyReturns.physical v).1
  have du : d%9=1 := (travel tr unit).2.2.2
  have row : d%36=1 := by omega
  refine ⟨t,v,d,by omega,unit,margin,tr,row,?_⟩
  rw [actual,full_fee row]
  exact Nat.mul_lt_mul_of_pos_left (too_dear tr miss (by omega) near) (Nat.succ_pos _)

theorem robust_iff (extra : ℕ → Prop) (w : List Bool) : Robust extra w ↔ Fits w.length (clock w) := by
  refine ⟨?_,suffices_for_all extra⟩
  intro all
  by_contra miss
  obtain ⟨t,v,d,_,_,margin,tr,row,excess⟩ := witnesses miss 0
  have h := all _ _ _ (unmarked extra t) (retained t) margin tr
  rw [off_fee extra row,buyer_fee] at h
  exact (not_lt_of_ge excess.le) h

def score : List Bool → ℕ
  | [] => 0
  | b::w => (if b then 433 else 280)+score w

theorem score_eq (w : List Bool) : score w+485*w.length=153*clock w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [score,clock,List.length_cons]
    cases b <;> norm_num [RayFortyReturns.width] <;> omega

theorem exact_score (extra : ℕ → Prop) (w : List Bool) : Robust extra w ↔ 267651 ≤ score w := by
  rw [robust_iff]
  unfold Fits
  have := score_eq w
  omega

theorem margin_gap (extra : ℕ → Prop) (w : List Bool) :
    Universal w ∧ ¬ Robust extra w ↔ w.length=863 ∧ clock w=4485 := by
  rw [Ray40WordWeight.universal_iff,robust_iff]
  unfold Ray40WordWeight.Wins Fits
  obtain ⟨lo,hi⟩ := clock_bounds w
  constructor
  · rintro ⟨good,bad⟩
    have small : w.length≤955 := by omega
    have upper : 153*clock w=485*w.length+267650 := by omega
    have lower : 206*clock w=653*w.length+360371 := by omega
    omega
  · rintro ⟨len,c⟩
    omega

theorem credit_margin {w : List Bool} (h : 7^618 < credit w) :
    3090+7*w.length < 2*clock w := by
  have strict : (7^618)^5 < credit w ^ 5 := by
    change (7^618)^(4+1) < credit w ^ (4+1)
    rw [pow_succ (7^618:ℕ) 4,pow_succ (credit w) 4]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.le 4))
      (Nat.mul_lt_mul_of_pos_left h (by have p : 0<credit w := lt_trans (by positivity) h; positivity))
  have bound := (Nat.mul_lt_mul_of_pos_right strict (by positivity : 0<(7:ℕ)^(7*w.length))).trans_le
    (Ray40SharpCredit.fifth_power w)
  rw [←pow_mul,←pow_add] at bound
  by_contra! bad
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<(7:ℕ)) bad)) bound

theorem relative (extra : ℕ → Prop) {w : List Bool} (h : 7^618 < credit w) : Robust extra w ∧ Universal w := by
  have cut := credit_margin h
  have hi := (clock_bounds w).2
  have len : 619≤w.length := by omega
  rw [robust_iff,Ray40WordWeight.universal_iff]
  unfold Fits Ray40WordWeight.Wins
  constructor <;> omega

/-- Sharp integer thresholds, quantifying over every natural lower bound. -/
theorem exact_credit (extra : ℕ → Prop) (g : ℕ) :
    ((∀ w, g≤credit w → Robust extra w) ↔ 7^618 < g) ∧
    ((∀ w, g≤credit w → Universal w) ↔ 7^618 < g) := by
  have witness := Ray40SharpCredit.credit_G 618
  have fail : ¬ Universal (List.replicate 618 true) := by
    rw [Ray40WordWeight.pure]
    decide
  constructor
  · refine ⟨?_,fun h w ok => (relative extra (h.trans_le ok)).1⟩
    intro all
    by_contra! bad
    have rb := all (List.replicate 618 true) (bad.trans witness.ge)
    rw [robust_iff] at rb
    apply fail
    rw [Ray40WordWeight.universal_iff]
    unfold Fits at rb
    unfold Ray40WordWeight.Wins
    rw [List.length_replicate] at rb ⊢
    omega
  · refine ⟨?_,fun h w ok => (relative extra (h.trans_le ok)).2⟩
    intro all
    by_contra! bad
    exact fail (all (List.replicate 618 true) (bad.trans witness.ge))

/-- On the matched chart the exact score is unchanged by the Batch
    predicate. Every failing word has a witness off the markable rows. -/
def Matched (extra : ℕ → Prop) (w : List Bool) : Prop :=
  ∀ v d, Trace w (E v) d → cost extra d < cost extra (B v)

theorem matched_iff (extra : ℕ → Prop) (w : List Bool) :
    Matched extra w ↔ Universal w := by
  rw [Ray40WordWeight.universal_iff]
  constructor
  · intro all
    by_contra miss
    obtain ⟨v,d,_,tr,row,exp⟩ := Ray40WordWeight.expensive miss 0
    have fit := all _ _ tr
    rw [off_fee extra row,buyer_fee] at fit
    exact (not_lt_of_ge exp.le) fit
  · intro pass v d tr
    rw [buyer_fee,actual]
    exact (Ray40ExactCeiling.cost_cap extra d).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Ray40WordWeight.wallet tr pass) (Nat.succ_pos _))

theorem fixed_gap (extra : ℕ → Prop) (w : List Bool) :
    Matched extra w ∧ ¬Robust extra w ↔ w.length=863 ∧ clock w=4485 := by
  rw [matched_iff,margin_gap]

theorem strict_credit_paid {w : List Bool} {v d : ℕ} (tr : Trace w (E v) d)
    (gain : 7^618 < credit w) : Row314CommonRank.Paid old (RayFortyReturns.ix v) :=
  Ray40WordWeight.paid tr ((Ray40WordWeight.universal_iff w).mp (relative Extra gain).2)

/-- A direct price comparison on the chart discharges the Source guard
    at the matched parent. Use the existing Ray40SourceAudit wall. -/
theorem excludes {v d : ℕ} {w : List Bool} (tr : Trace w (E v) d)
    (pay : old d<old (B v)) : ¬Row314ResidualBuyerRank.Live (B v) := by
  have ok : Row314CertifiedBudgetRank.Supports old (B v) (old (B v)) := by
    intro P inv below
    have unit := (RayFortyReturns.physical v).1
    obtain ⟨l,r,_,ud⟩ := travel tr unit
    have link := below _ (by omega : 0<d) ud pay
    have left : P (B v) ↔ P (E v) :=
      labels_of_meet inv (j:=0) (RayFortyReturns.initial v).1
    have right : P (9*B v-1) ↔ P (9*E v-1) :=
      labels_of_meet inv (j:=0) (RayFortyReturns.initial v).2
    have a : P (E v) ↔ P d := labels_of_meet inv (j:=0) l
    have b : P (9*E v-1) ↔ P (9*d-1) := labels_of_meet inv (j:=0) r
    exact (left.trans a).trans (link.trans (right.trans b).symm)
  change ¬Row314ResidualBuyerRank.Live (Ray40IntervalGeometry.buyer v)
  change Row314CertifiedBudgetRank.Supports old (Ray40IntervalGeometry.buyer v)
    (old (Ray40IntervalGeometry.buyer v)) at ok
  rw [←caller_equation] at ok ⊢
  exact Ray40SourceAudit.wall _ ok

theorem no_live {v d : ℕ} {w : List Bool} (tr : Trace w (E v) d)
    (win : 360371 ≤ Ray40WordWeight.score w) :
    ¬Row314ResidualBuyerRank.Live (B v) :=
  excludes tr ((Ray40WordWeight.exact_score w).mpr win v d tr)

#print axioms excludes
#print axioms no_live
#print axioms matched_iff
#print axioms fixed_gap
#print axioms strict_credit_paid
#print axioms wallet
#print axioms witnesses
#print axioms exact_score
#print axioms margin_gap
#print axioms exact_credit
end CollatzConjecture.Ray40H1Boundary

/- What is lost by insisting on direct payments? Even access to any
    unshortened F/G ancestor of the endpoint, and to ordinary meetings
    within a fixed relative horizon, does not lower the uniform score.
    This does not restrict paths using other paid comparisons. -/
namespace CollatzConjecture.Ray40DirectObstruction
open Function
open RayFortyReturns (B E Trace input clock travel)
open Ray40IntervalCorePrice (old A)
open Row314CostedPointed (K)
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 16000

/-- Meet up to H clocks after the given horizon, with skew at most H. -/
def Close (x c H : ℕ) : Prop :=
  ∃ i j : ℕ, i ≤ c+H ∧ j ≤ c+H ∧ i ≤ j+H ∧ j ≤ i+H ∧
    shortcutStep^[i] x=shortcutStep^[j] (9*x-1)

def neg (a : ℕ) : ℕ := if a%2=0 then a/2 else (3*a-1)/2

theorem advance_neg {x a m : ℕ} (h : 2*m ∣ x+a) : m ∣ shortcutStep x + neg a := by
  obtain ⟨u,hu⟩ := h
  rw [Nat.mul_assoc] at hu
  by_cases even : a%2=0
  · have e : Even x := Nat.even_iff.mpr (by omega)
    rw [shortcutStep,if_pos e,neg,if_pos even]
    exact ⟨u,by omega⟩
  · have e : ¬ Even x := fun p => even (by have := Nat.even_iff.mp p; omega)
    rw [shortcutStep,if_neg e,neg,if_neg even]
    refine ⟨3*u,?_⟩
    rw [show m*(3*u)=3*(m*u) by ac_rfl]
    omega

theorem shadow {A : ℕ → Prop} (step : ∀ z, A z → A (neg z))
    {i a x : ℕ} (ha : A a) (modulus : 2^(i+3) ∣ x+a) :
    ∃ b, A b ∧ 8 ∣ shortcutStep^[i] x+b := by
  induction i generalizing a x with
  | zero => exact ⟨a,ha,modulus⟩
  | succ i ih =>
    rw [iterate_succ_apply]
    rw [show i.succ+3=(i+3)+1 by omega,pow_succ'] at modulus
    exact ih (step a ha) (advance_neg modulus)

theorem cannot_meet {H d i j : ℕ} (phase : 2^(H+3)∣d+1)
    (hi : i≤H) (hj : j≤H) :
    shortcutStep^[i] d ≠ shortcutStep^[j] (9*d-1) := by
  have e : 8 ∣ d+1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 3≤H+3)) phase
  have upper : 2^(H+3)∣(9*d-1)+10 := by
    rw [show 9*d-1+10=9*(d+1) by omega]
    exact dvd_mul_of_dvd_right phase 9
  have first : 2^(i+3)∣d+1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega : i+3≤H+3)) phase
  have second : 2^(j+3)∣(9*d-1)+10 := dvd_trans (Nat.pow_dvd_pow 2 (by omega : j+3≤H+3)) upper
  obtain ⟨b,one,left⟩ := shadow (A:=fun z => z=1)
    (by intro z hz; subst z; decide) rfl first
  obtain ⟨a,cycle,right⟩ := shadow (A:=fun z => z=10 ∨ z=5 ∨ z=7)
    (by rintro z (rfl|rfl|rfl) <;> decide) (.inl rfl) second
  intro eq
  rw [eq] at left
  omega

theorem transport {H x d c : ℕ} (phase : 2^(H+3)∣d+1)
    (l : shortcutStep^[c] x=d) (r : shortcutStep^[c] (9*x-1)=9*d-1) :
    ¬ Close x c H := by
  rintro ⟨i,j,ic,jc,ij,ji,hit⟩
  let k := c-min i j
  have lo : c≤k+i := by unfold k; omega
  have hi : c≤k+j := by unfold k; omega
  have lift := congrArg (shortcutStep^[k]) hit
  rw [←iterate_add_apply,←iterate_add_apply,
    show k+i=(k+i-c)+c by omega,show k+j=(k+j-c)+c by omega,
    iterate_add_apply,iterate_add_apply, l,r] at lift
  exact cannot_meet phase (i:=k+i-c) (j:=k+j-c)
    (by unfold k; omega) (by unfold k; omega) lift

def Full (x : ℕ) : Prop := x%72=55 ∨ x%144=19 ∨ x%288=262

theorem cost {x : ℕ} (full : Full x) : old x=K*(152*A*x) := by
  have off : ¬TriplingNineStackedThree.Bottom x := by
    unfold TriplingNineStackedThree.Bottom
    unfold Full at full
    omega
  have charged : ¬TriplingNineStackedThree.Free x := by
    intro cheap
    rcases full with a | a | a
    · exact cheap.1 (72,55) (by decide +kernel) a
    · exact cheap.1 (144,19) (by decide +kernel) a
    · exact cheap.1 (288,262) (by decide +kernel) a
  rw [Ray40OffRowTariff.charged_formula off charged]
  ac_rfl

theorem terminal {d y : ℕ} {w : List Bool} (last : d%72=55) (tr : Trace w d y) :
    w=[] := by
  cases w with
  | nil => rfl
  | cons b w =>
    obtain ⟨u,rfl,_⟩ := tr
    cases b <;> norm_num [input,RayFortyReturns.residue,RayFortyReturns.width] at last <;> omega

theorem ancestors {x d : ℕ} {w : List Bool} (tr : Trace w x d)
    (unit : x%9=1) (hd : d%72=55) : Full x ∧ d≤x := by
  induction w generalizing x with
  | nil =>
    change x=d at tr
    subst x
    exact ⟨Or.inl hd,le_rfl⟩
  | cons b w ih =>
    obtain ⟨u,rfl,tail⟩ := tr
    have le := (ih tail (by omega)).2
    cases b <;> norm_num [input,RayFortyReturns.residue,RayFortyReturns.width,Full] at unit ⊢ <;> omega

theorem blocked {x d H : ℕ} {w : List Bool} (tr : Trace w x d) (unit : x%9=1)
    (phase : 2^(H+3)∣d+1) :
    old d≤old x ∧ ¬ Close x (clock w) H := by
  obtain ⟨l,r,_,ud⟩ := travel tr unit
  have e : 8∣d+1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 3≤H+3)) phase
  have hd : d%72=55 := by omega
  obtain ⟨full,le⟩ := ancestors tr unit hd
  refine ⟨?_,transport phase l r⟩
  rw [cost (x:=d) (.inl hd),cost full]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)

theorem original {v d H : ℕ} {w : List Bool} (tr : Trace w (E v) d)
    (phase : 2^(H+3)∣d+1) : ¬Close (B v) (clock w+33) H := by
  obtain ⟨l,r,_,_⟩ := travel tr (RayFortyReturns.physical v).1
  apply transport phase
  · rw [iterate_add_apply,(RayFortyReturns.initial v).1,l]
  · rw [iterate_add_apply,(RayFortyReturns.initial v).2,r]

theorem progression (w : List Bool) (H : ℕ) :
    ∃ p, p < 2^(clock w+(H+3)) ∧ ∀ z : ℕ,
      let v := p+2^(clock w+(H+3))*z
      ∃ d, Trace w (E v) d ∧ d%72=55 ∧
        ¬Close (B v) (clock w+33) H ∧
        ∀ (u : List Bool) (x : ℕ), Trace u x d → x%9=1 →
          old d≤old x ∧ ¬ Close x (clock u) H := by
  have pos : 0<(2:ℕ)^(H+3) := by positivity
  obtain ⟨p,small,all⟩ := RayFortyReturns.occurs w (H+3) (2^(H+3)-1) (by omega)
  refine ⟨p,small,?_⟩
  intro z
  obtain ⟨d,tr,res⟩ := all z
  have phase : 2^(H+3)∣d+1 := by
    refine ⟨d/2^(H+3)+1,?_⟩
    rw [Nat.mul_succ]
    have dec := Nat.mod_add_div d (2^(H+3))
    omega
  have e : 8∣d+1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 3≤H+3)) phase
  have du := (travel tr (RayFortyReturns.physical _).1).2.2.2
  exact ⟨d,tr,by omega,original tr phase,fun _ _ t un => blocked t un phase⟩

#print axioms cannot_meet
#print axioms transport
#print axioms cost
#print axioms terminal
#print axioms blocked
#print axioms original
#print axioms progression
end CollatzConjecture.Ray40DirectObstruction

/- Allow the helper to depend on the individual buyer. Test the whole
   ancestor family and all H-short meetings, including the buyer itself.
   Changing the Extra predicate in the price cannot improve this test. -/
namespace CollatzConjecture.Ray40EnlargedMenu
open RayFortyReturns (B E Trace clock)
open Ray40DirectObstruction (Full Close)
open Row314BatchShieldCrossed (cost)
open Ray40IntervalCorePrice (old)
open Row314CostedPointed (K)
open Row314BatchRetainedShield (stock)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxHeartbeats 8000000
set_option maxRecDepth 40000

private theorem same {x : ℕ} (off : Full x) (extra : ℕ → Prop) : cost extra x=old x := by
  classical
  have safe (e : ℕ → Prop) : ¬DirectInteriorWalletPrice.Mark e x := by
    intro hit
    have row := hit.1.1
    unfold Full at off
    omega
  have a : cost extra x=K*stock x := Row314CostlyTerminalLift.at_retained (safe extra)
  have b : old x=K*stock x := Row314CostlyTerminalLift.at_retained (safe Extra)
  exact a.trans b.symm

def Menu (extra : ℕ → Prop) (w : List Bool) (H : ℕ) : Prop :=
  ∀ v d, Trace w (E v) d →
    Close (B v) (clock w+33) H ∨
    ∃ u x, Trace u x d ∧ x%9=1 ∧
      (cost extra x < cost extra (B v) ∨ Close x (clock u) H)

/-- One progression rules out all the options simultaneously, even
    when the promotion predicate may vary with the buyer. -/
theorem obstruction {w : List Bool} (fail : ¬Ray40WordWeight.Wins w.length (clock w)) (H : ℕ) :
    ∃ p, p < 2^(clock w+(H+3)) ∧ ∀ z : ℕ,
      let v := p+2^(clock w+(H+3))*z
      ∃ d, Trace w (E v) d ∧ ¬Close (B v) (clock w+33) H ∧
        ∀ (u : List Bool) (x : ℕ), Trace u x d → x%9=1 →
          ¬Close x (clock u) H ∧ ∀ extra, cost extra (B v) < cost extra x := by
  obtain ⟨p,hp,all⟩ := Ray40DirectObstruction.progression w H
  refine ⟨p,hp,?_⟩
  intro z
  let v := p+2^(clock w+(H+3))*z
  obtain ⟨d,tr,row,no,test⟩ := all z
  refine ⟨d,tr,no,?_⟩
  intro u x hx cu
  obtain ⟨le,miss⟩ := test u x hx cu
  refine ⟨miss,?_⟩
  intro extra
  have full := (Ray40DirectObstruction.ancestors hx cu row).1
  rw [Ray40H1Boundary.buyer_fee,same full]
  refine lt_of_lt_of_le ?_ le
  have bv : old (B v) = K*(2^30*B v) := Ray40ExactCeiling.actual v
  rw [bv,Ray40DirectObstruction.cost (x:=d) (.inl row)]
  exact Nat.mul_lt_mul_of_pos_left (Ray40WordWeight.reverse_wallet tr fail) (Nat.succ_pos _)

theorem exact_score (extra : ℕ → Prop) (w : List Bool) (H : ℕ) :
    Menu extra w H ↔ 360371 ≤ Ray40WordWeight.score w := by
  rw [← Ray40WordWeight.exact_score]
  constructor
  · intro ok
    by_contra bad
    obtain ⟨p,_,all⟩ := obstruction (mt (Ray40WordWeight.universal_iff w).mpr bad) H
    obtain ⟨d,tr,no,test⟩ := all 0
    obtain ⟨u,x,hx,cu,alt⟩ := (ok _ _ tr).resolve_left no
    obtain ⟨miss,costly⟩ := test u x hx cu
    exact (not_lt_of_ge (costly extra).le) (alt.resolve_right miss)
  · intro pass v d tr
    exact Or.inr ⟨[],d,by change d=d; rfl,
      (RayFortyReturns.travel tr (RayFortyReturns.physical v).1).2.2.2,
      Or.inl ((Ray40H1Boundary.matched_iff extra w).mpr pass v d tr)⟩

#print axioms obstruction
#print axioms exact_score
end CollatzConjecture.Ray40EnlargedMenu
