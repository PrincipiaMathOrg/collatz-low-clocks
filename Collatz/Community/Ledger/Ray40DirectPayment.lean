import Collatz.Community.Ledger.Row314GlobalLinearPrice
import Collatz.Community.Ledger.Ray40OffRowTariff
import Collatz.Community.Ledger.RayFortyReturns
import Collatz.Community.Ledger.DirectInteriorWalletPrice

/- lean-312bc721b2a7, n-7261906362. Keep the exact coefficient in
@anton's Row314GlobalLinearPrice.upper_price. @JulianJuan identified it
with 152*A and checked the two consecutive powers in the part thread.
Use @kelvinleung's RayFortyReturns with the original wallet throughout. -/
namespace CollatzConjecture.Ray40ExactCeiling
open RayFortyReturns (B E ix Trace credit)
open Ray40IntervalCorePrice (A)
open private old_buyer from Collatz.Community.Ledger.Ray40OddAbsoluteBudget
open Row314BatchRetainedShield (stock K)
open Row314BatchShieldCrossed (cost)
open Row314PrepaidFrontier (old rank)
open ThreeRow224Closed (scale)
open ThreeRow303Closed (budget)
open ThreeLowPairRank (Q)
open Row314TwoFamilyIndependentPointed (fee)
open private cap cap_bound from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_bound from Collatz.Community.Ledger.ThreeLowPairRank
open private rank_cap from Collatz.Community.Ledger.TriplingNineStackedThree
open private bound from Collatz.Community.Ledger.ThreeRow224Price
open private tariff from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

set_option exponentiation.threshold 8192
set_option maxRecDepth 30000

set_option maxHeartbeats 10000000

abbrev M : ℕ := 152*A

theorem coefficient :
    Row314TariffBottom.ceiling Row314FootRank.high * scale^4 *
      (ThreeLowPairRank.step budget * ThreeLowPairRank.step budget * cap *
        (TriplingNineStackedThree.weight 5 * 152)) = M := by decide +kernel

theorem boundaries :
    2^1791 < M ∧ M < 2^1792 ∧
    2^30*5387*7^623 < M ∧ M ≤ 2^30*5387*7^624 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem stock_cap (x : ℕ) : stock x ≤ M*x := by
  classical
  let base := TriplingNineStackedThree.weight 5*152
  have baseline : TriplingNineStackedThree.rank x ≤ base*x := by
    unfold TriplingNineStackedThree.rank
    split
    · exact Nat.mul_le_mul_right x ((rank_cap x).trans (Nat.le_mul_of_pos_right _ (by decide : 0<152)))
    · exact (Nat.mul_assoc ..).symm.le
  let s := ThreeLowPairRank.step budget
  let m := Row314TariffBottom.ceiling Row314FootRank.high
  have oldRow : ThreeRow303Closed.weight x ≤ (s*s*cap*base)*x := by
    have h := Nat.mul_le_mul (factor_bound budget x) ((cap_bound x).trans (Nat.mul_le_mul_left _ baseline))
    exact h.trans_eq (by simp only [Nat.mul_assoc,s])
  have row224 : Row224FourHeights.weight scale x ≤ scale^4*ThreeRow303Closed.weight x :=
    bound _ _ (fun w => Nat.pow_le_pow_right (by decide : 0<scale) (Row224FourHeights.grade_le w)) x
  have row314 : stock x ≤ m*Row224FourHeights.weight scale x :=
    ThreeRow314Price.weight_le tariff.bounded x
  calc
    _ ≤ m*(scale^4*((s*s*cap*base)*x)) :=
      row314.trans (Nat.mul_le_mul_left m (row224.trans (Nat.mul_le_mul_left _ oldRow)))
    _ = (m*scale^4*(s*s*cap*base))*x := by ac_rfl
    _ = _ := congrArg (fun t : ℕ => t*x) coefficient

theorem cost_cap (extra : ℕ → Prop) (x : ℕ) : cost extra x ≤ K*(M*x) :=
  (Row314BatchMixedPrice.ceiling extra x).trans (Nat.mul_le_mul_left K (stock_cap x))

theorem old_cap (d : ℕ) : old d ≤ K*(M*d) := cost_cap _ d

theorem actual (v : ℕ) : old (B v)=K*(2^30*B v) := old_buyer v

theorem cheaper {W : ℕ → ℕ} {b x d g : ℕ}
    (buy : W b=K*(2^30*b)) (price : W d≤K*(M*d))
    (margin : 5387*x<b) (depletion : g*d≤x)
    (fits : M≤2^30*5387*g) : W d<W b := by
  rw [buy]
  apply price.trans_lt
  apply Nat.mul_lt_mul_of_pos_left _ (by decide +kernel : 0<K)
  calc
    M*d ≤ 2^30*5387*g*d := Nat.mul_le_mul_right _ fits
    _ = 2^30*(5387*(g*d)) := by ac_rfl
    _ ≤ 2^30*(5387*x) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ depletion)
    _ < 2^30*b := Nat.mul_lt_mul_of_pos_left margin (by decide)

/-- Arbitrary unmarked active H1 buyer, arbitrary Batch promotion predicate. -/
theorem h1 {extra : ℕ → Prop} {b x d g : ℕ}
    (clear : ¬DirectInteriorWalletPrice.Mark extra b)
    (active : stock b=2^30*b) (margin : 5387*x<b)
    (depletion : g*d≤x) (gain : 7^624≤g) : cost extra d<cost extra b := by
  classical
  have buy : cost extra b=K*(2^30*b) :=
    (Row314CostlyTerminalLift.at_retained clear).trans (congrArg (K*·) active)
  exact cheaper buy (cost_cap extra d) margin depletion
    (boundaries.2.2.2.trans (Nat.mul_le_mul_left _ gain))

theorem paid_credit {v d : ℕ} {w : List Bool} (tr : Trace w (E v) d)
    (gain : 7^624≤credit w) : Row314CommonRank.Paid old (ix v) := by
  apply RayFortyReturns.paid tr (by decide +kernel : 0<K) (actual v) (old_cap d)
  rw [←Nat.mul_assoc (2^30:ℕ) 5387 (credit w)]
  exact boundaries.2.2.2.trans (Nat.mul_le_mul_left _ gain)

#print axioms coefficient
#print axioms boundaries
#print axioms stock_cap
#print axioms cost_cap
#print axioms old_cap
#print axioms actual
#print axioms cheaper
#print axioms h1
#print axioms paid_credit
end CollatzConjecture.Ray40ExactCeiling

/- Exact saturation, n-7261906362. Use the word language of @kelvinleung,
the price bound of @JulianJuan and the ray-40 charged residue argument of
n-1c97f9bdde. The decision concerns direct terminal payment, not all paths. -/
namespace CollatzConjecture.Ray40WordWeight
open RayFortyReturns (B E Trace width input clock ix travel)
open Ray40IntervalCorePrice (old A)
open Row314CostedPointed (K)
open private old_buyer from Collatz.Community.Ledger.Ray40OddAbsoluteBudget

set_option maxRecDepth 30000
set_option exponentiation.threshold 50000
set_option maxHeartbeats 12000000

abbrev M := 152*A
def Wins (n c : ℕ) : Prop := 653*n+360371 ≤ 206*c

-- Compare ratios without logarithms. A lower or upper rational
-- approximation is chosen according to the direction of comparison.
private theorem unpower {x y a : ℕ} (ha : 0<a) (h : x^a≤y^a) : x≤y := by
  by_contra! bad
  have strict : y^a<x^a := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    have hx : 0<x := by omega
    rw [pow_succ,pow_succ]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right y (Nat.pow_le_pow_left bad.le k))
      (Nat.mul_lt_mul_of_pos_left bad (by positivity : 0<x^k))
  exact (not_lt_of_ge h) strict

private theorem left_bound {a b c n d m : ℕ} (ha : 0<a)
    (slope : 2^b≤9^a) (order : m≤n) (gap : a*c+b*m≤a*d+b*n) :
    2^c*9^m ≤ 2^d*9^n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le order
  have fit : a*c≤a*d+b*i := by rw [Nat.mul_add] at gap; omega
  have key : 2^c ≤ 2^d*9^i := by
    apply unpower ha
    calc
      _ = 2^(a*c) := by rw [Nat.mul_comm a c,pow_mul]
      _ ≤ 2^(a*d+b*i) := Nat.pow_le_pow_right (by decide) fit
      _ = (2^d)^a*(2^b)^i := by rw [pow_add,Nat.mul_comm a d,pow_mul,pow_mul]
      _ ≤ (2^d)^a*(9^a)^i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left slope i)
      _ = _ := by rw [mul_pow,←pow_mul (9:ℕ) a i,Nat.mul_comm a i,pow_mul]
  calc
    _ ≤ 2^d*9^i*9^m := Nat.mul_le_mul_right _ key
    _ = _ := by rw [pow_add]; ac_rfl

theorem right_bound {a b c n d m : ℕ} (ha : 0<a)
    (slope : 9^a≤2^b) (order : n ≤ m) (gap : a*c+b*m≤a*d+b*n) :
    2^c*9^m ≤ 2^d*9^n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le order
  have fit : a*c+b*i≤a*d := by rw [Nat.mul_add] at gap; omega
  have key : 2^c*9^i ≤ 2^d := by
    apply unpower ha
    calc
      _ = (2^c)^a*(9^a)^i := by rw [mul_pow,←pow_mul (9:ℕ) i a,Nat.mul_comm i a,pow_mul]
      _ ≤ (2^c)^a*(2^b)^i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left slope i)
      _ = 2^(a*c+b*i) := by rw [pow_add,Nat.mul_comm a c,pow_mul,pow_mul]
      _ ≤ 2^(a*d) := Nat.pow_le_pow_right (by decide) fit
      _ = _ := by rw [Nat.mul_comm a d,pow_mul]
  calc
    _ = 2^c*9^i*9^n := by rw [pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ key

theorem passing_ratio {n c : ℕ} (lo : 5*n≤c) (pass : Wins n c) :
    2^4485*9^n≤2^c*9^863 := by
  unfold Wins at pass
  by_cases small : n≤863
  · exact left_bound (by decide : 0<206)
      (by decide +kernel : 2^653≤9^206) small (by omega)
  · exact right_bound (by decide : 0<153)
      (by decide +kernel : 9^153≤2^485) (by omega) (by omega)

theorem failing_ratio {n c : ℕ} (hi : c≤6*n) (fail : ¬Wins n c) :
    2^c*9^710≤2^4000*9^n := by
  unfold Wins at fail
  by_cases big : 710≤n
  · exact left_bound (by decide : 0<206)
      (by decide +kernel : 2^653≤9^206) big (by omega)
  · exact right_bound (by decide : 0<153)
      (by decide +kernel : 9^153≤2^485) (by omega) (by omega)

theorem passing_cut {n c : ℕ} (lo : 5*n≤c) (pass : Wins n c) :
    163840*M*9^n < 16383*53878*2^30*2^c := by
  have test : 163840*M*9^863 < 16383*53878*2^30*2^4485 := by decide +kernel
  have r := passing_ratio lo pass
  by_contra! bad
  apply not_lt_of_ge (Nat.mul_le_mul_right (9^863) bad)
  calc
    _ = 163840*M*9^863*9^n := by ac_rfl
    _ < 16383*53878*2^30*2^4485*9^n := Nat.mul_lt_mul_of_pos_right test (by positivity)
    _ = 16383*53878*2^30*(2^4485*9^n) := by ac_rfl
    _ ≤ 16383*53878*2^30*(2^c*9^863) := Nat.mul_le_mul_left _ r
    _ = _ := by ac_rfl

theorem failing_cut {n c : ℕ} (hi : c≤6*n) (fail : ¬Wins n c) :
    5388*2^30*2^c < M*9^n := by
  have test : 5388*2^30*2^4000 < M*9^710 := by decide +kernel
  have r := failing_ratio hi fail
  by_contra! bad
  apply not_lt_of_ge (Nat.mul_le_mul_right (9^710) bad)
  calc
    _ = 5388*2^30*(2^c*9^710) := by ac_rfl
    _ ≤ 5388*2^30*(2^4000*9^n) := Nat.mul_le_mul_left _ r
    _ = 5388*2^30*2^4000*9^n := by ac_rfl
    _ < M*9^710*9^n := Nat.mul_lt_mul_of_pos_right test (by positivity)
    _ = _ := by ac_rfl

theorem clock_bounds (w : List Bool) :
    5*w.length≤clock w ∧ clock w≤6*w.length := by
  induction w with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons b w ih =>
    rw [clock,List.length_cons]
    cases b <;> norm_num [width] <;> omega

-- A last letter can be recovered from the last two base-nine digits.
private def history : ℕ → ℕ → Bool
  | 0, _ => true
  | j+1, d => if d%81=46 then history j (3+32*(d/9))
              else if d%81=37 then history j (6+64*(d/9))
              else false

private theorem histories {w : List Bool} {x d : ℕ} (tr : Trace w x d) (unit : x%9=1)
    {n : ℕ} (past : ∀ i, i≤n → history i x=true) :
    ∀ i, i≤n+w.length → history i d=true := by
  induction w generalizing x n with
  | nil =>
    change x=d at tr
    subst x
    exact past
  | cons b w ih =>
    obtain ⟨u,rfl,tail⟩ := tr
    rw [List.length_cons,show n+(w.length+1)=n+1+w.length by omega]
    apply ih (x:=1+9*u) (n:=n+1) tail (by omega)
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      have prev := past i (by omega)
      have div : (1+9*u)/9=u := by omega
      cases b
      · change (3+32*u)%9=1 at unit
        rw [history,ite_eq_left (show (1+9*u)%81=46 by omega),div]
        exact prev
      · change (6+64*u)%9=1 at unit
        rw [history,ite_eq_right (show ¬(1+9*u)%81=46 by omega),
          ite_eq_left (show (1+9*u)%81=37 by omega),div]
        exact prev

theorem large_terminal {w : List Bool} {x d : ℕ} (tr : Trace w x d)
    (unit : x%9=1) (long : 5≤w.length) : 4096≤d := by
  have ok := histories tr unit (n:=0) (by
    intro i hi
    rw [show i=0 by omega]
    rfl) 5 (by omega)
  have du := (travel tr unit).2.2.2
  have checked : ∀ i : Fin 456, history 5 (1+9*i.val)=false := by decide +kernel
  by_contra! bad
  have off := checked ⟨d/9,by omega⟩
  change history 5 (1+9*(d/9))=false at off
  rw [show 1+9*(d/9)=d by omega,ok] at off
  contradiction

theorem dilation {w : List Bool} {x d : ℕ} (tr : Trace w x d) :
    9^w.length*x ≤ 2^clock w*d ∧
    2^clock w*(4*d-1) ≤ 9^w.length*(4*x-1) := by
  induction w generalizing x with
  | nil =>
    change x=d at tr
    subst x
    simp [clock]
  | cons b w ih =>
    obtain ⟨u,rfl,tail⟩ := tr
    obtain ⟨l,h⟩ := ih tail
    have fst : 9*input b u ≤ 2^width b*(1+9*u) := by
      cases b <;> norm_num [input,RayFortyReturns.residue,width] <;> omega
    have snd : 2^width b*(4*(1+9*u)-1) ≤ 9*(4*input b u-1) := by
      cases b <;> norm_num [input,RayFortyReturns.residue,width] <;> omega
    rw [clock,List.length_cons,pow_add (2:ℕ),pow_succ (9:ℕ)]
    constructor
    · calc
        _ = 9^w.length*(9*input b u) := by ac_rfl
        _ ≤ 9^w.length*(2^width b*(1+9*u)) := Nat.mul_le_mul_left _ fst
        _ = 2^width b*(9^w.length*(1+9*u)) := by ac_rfl
        _ ≤ 2^width b*(2^clock w*d) := Nat.mul_le_mul_left _ l
        _ = _ := by ac_rfl
    · calc
        _ = 2^width b*(2^clock w*(4*d-1)) := by ac_rfl
        _ ≤ 2^width b*(9^w.length*(4*(1+9*u)-1)) := Nat.mul_le_mul_left _ h
        _ = 9^w.length*(2^width b*(4*(1+9*u)-1)) := by ac_rfl
        _ ≤ 9^w.length*(9*(4*input b u-1)) := Nat.mul_le_mul_left _ snd
        _ = _ := by ac_rfl

theorem accurate {w : List Bool} {x d : ℕ} (tr : Trace w x d) (unit : x%9=1)
    (long : 5≤w.length) : 16383*2^clock w*d≤16384*9^w.length*x := by
  have big := large_terminal tr unit long
  calc
    _ = 2^clock w*(16383*d) := by ac_rfl
    _ ≤ 2^clock w*(4096*(4*d-1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 4096*(2^clock w*(4*d-1)) := by ac_rfl
    _ ≤ 4096*(9^w.length*(4*x-1)) := Nat.mul_le_mul_left _ (dilation tr).2
    _ ≤ 4096*(9^w.length*(4*x)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by rw [show (16384:ℕ)=4096*4 by decide]; ac_rfl

theorem wallet {w : List Bool} {v d : ℕ} (tr : Trace w (E v) d)
    (pass : Wins w.length (clock w)) : M*d<2^30*B v := by
  obtain ⟨lo,hi⟩ := clock_bounds w
  have cut := passing_cut lo pass
  have un := (RayFortyReturns.physical v).1
  have big : 5≤w.length := by unfold Wins at pass; omega
  have dp : 0<d := by have h := large_terminal tr un big; omega
  have margin : 53878*E v≤10*B v := by unfold E B; omega
  by_contra! bad
  apply not_lt_of_ge (Nat.mul_le_mul_left (163840*9^w.length) bad)
  calc
    _ = 163840*M*9^w.length*d := by ac_rfl
    _ < 16383*53878*2^30*2^clock w*d := Nat.mul_lt_mul_of_pos_right cut dp
    _ = 53878*2^30*(16383*2^clock w*d) := by ac_rfl
    _ ≤ 53878*2^30*(16384*9^w.length*E v) := Nat.mul_le_mul_left _ (accurate tr un big)
    _ = 16384*9^w.length*2^30*(53878*E v) := by ac_rfl
    _ ≤ 16384*9^w.length*2^30*(10*B v) := Nat.mul_le_mul_left _ margin
    _ = _ := by rw [show (163840:ℕ)=16384*10 by decide]; ac_rfl

private theorem actual (v : ℕ) : old (B v)=K*(2^30*B v) := old_buyer v

theorem cheaper {w : List Bool} {v d : ℕ} (tr : Trace w (E v) d)
    (pass : Wins w.length (clock w)) : old d<old (B v) := by
  rw [actual]
  calc
    _ ≤ K*152*A*d := Ray40PricedSelectorFork.old_le d
    _ = K*(M*d) := by unfold M; ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_left (wallet tr pass) (Nat.succ_pos _)

theorem paid {w : List Bool} {v d : ℕ} (tr : Trace w (E v) d)
    (pass : Wins w.length (clock w)) : Row314CommonRank.Paid old (ix v) := by
  obtain ⟨un,_,form⟩ := RayFortyReturns.physical v
  obtain ⟨l,r,_,du⟩ := travel tr un
  right; right; left
  rw [form]
  refine ⟨d,by omega,du,cheaper tr pass,⟨clock w+33,0,?_⟩,⟨clock w+33,0,?_⟩⟩
  · rw [Function.iterate_add_apply,(RayFortyReturns.initial v).1,l,Function.iterate_zero_apply]
  · rw [Function.iterate_add_apply,(RayFortyReturns.initial v).2,r,Function.iterate_zero_apply]

theorem reverse_wallet {w : List Bool} {v d : ℕ} (tr : Trace w (E v) d)
    (fail : ¬Wins w.length (clock w)) : 2^30*B v<M*d := by
  have cut := failing_cut (clock_bounds w).2 fail
  have dp : 0<d := by
    have du := (travel tr (RayFortyReturns.physical v).1).2.2.2
    omega
  have margin : B v≤5388*E v := by unfold E B; omega
  by_contra! bad
  apply not_lt_of_ge (Nat.mul_le_mul_left (9^w.length) bad)
  calc
    _ ≤ 9^w.length*(2^30*(5388*E v)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ margin)
    _ = 5388*2^30*(9^w.length*E v) := by ac_rfl
    _ ≤ 5388*2^30*(2^clock w*d) := Nat.mul_le_mul_left _ (dilation tr).1
    _ = 5388*2^30*2^clock w*d := by ac_rfl
    _ < M*9^w.length*d := Nat.mul_lt_mul_of_pos_right cut dp
    _ = _ := by ac_rfl

theorem full_fee {d : ℕ} (row : d%36=1) : old d=K*(M*d) := by
  have off : ¬TriplingNineStackedThree.Bottom d := by
    unfold TriplingNineStackedThree.Bottom
    rintro (a|b|c) <;> omega
  have charged : ¬TriplingNineStackedThree.Free d := by
    intro free
    have member : (36,1)∈TriplingClockTwoNine.marks := by decide +kernel
    exact free.1 (36,1) member row
  rw [Ray40OffRowTariff.charged_formula off charged]
  unfold M
  ac_rfl

/-- Every failing word has cofinally many genuinely over-budget terminals. -/
theorem expensive {w : List Bool} (fail : ¬Wins w.length (clock w)) (N : ℕ) :
    ∃ v d : ℕ, N≤v ∧ Trace w (E v) d ∧ d%36=1 ∧ old (B v)<old d := by
  obtain ⟨p,_,all⟩ := RayFortyReturns.occurs w 2 1 (by decide)
  let v := p+2^(clock w+2)*N
  obtain ⟨d,tr,phase⟩ := all N
  have big : N≤v := by
    have h := Nat.le_mul_of_pos_left N (by positivity : 0<(2:ℕ)^(clock w+2))
    dsimp only [v]
    omega
  have du : d%9=1 := (travel tr (RayFortyReturns.physical v).1).2.2.2
  have row : d%36=1 := by omega
  refine ⟨v,d,big,tr,row,?_⟩
  rw [actual,full_fee row]
  exact Nat.mul_lt_mul_of_pos_left (reverse_wallet tr fail) (Nat.succ_pos _)

def Universal (w : List Bool) : Prop :=
  ∀ v d, Trace w (E v) d → old d<old (B v)

theorem universal_iff (w : List Bool) : Universal w ↔ Wins w.length (clock w) := by
  refine ⟨?_,fun h _ _ tr => cheaper tr h⟩
  intro un
  by_contra bad
  obtain ⟨v,d,_,tr,_,rev⟩ := expensive bad 0
  exact (not_lt_of_ge rev.le) (un v d tr)

def score : List Bool → ℕ
  | [] => 0
  | b::w => (if b then 583 else 377)+score w

theorem score_eq (w : List Bool) :
    score w+653*w.length=206*clock w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [score,clock,List.length_cons]
    cases b <;> norm_num [width] <;> omega

theorem exact_score (w : List Bool) : Universal w ↔ 360371 ≤ score w := by
  rw [universal_iff]
  unfold Wins
  have := score_eq w
  omega

theorem pure (b : Bool) (n : ℕ) :
    Universal (List.replicate n b) ↔ (if b then 619 else 956)≤n := by
  have eq : score (List.replicate n b)=(if b then 583 else 377)*n := by
    induction n with
    | zero => simp [score]
    | succ n ih =>
      rw [List.replicate_succ,score,ih,Nat.mul_succ,Nat.add_comm]
  rw [exact_score,eq]
  cases b <;> norm_num <;> omega

theorem every_word {w : List Bool} (len : 956≤w.length) : Universal w := by
  rw [universal_iff]
  have h := (clock_bounds w).1
  unfold Wins
  omega

#print axioms passing_ratio
#print axioms failing_ratio
#print axioms passing_cut
#print axioms failing_cut
#print axioms large_terminal
#print axioms dilation
#print axioms accurate
#print axioms wallet
#print axioms paid
#print axioms reverse_wallet
#print axioms expensive
#print axioms exact_score
#print axioms pure
#print axioms every_word
end CollatzConjecture.Ray40WordWeight

/- Sharp pure-power threshold for the official multiplicative credit.
The price argument works at any retained H1 buyer and does not need
the starting residue or the physical chart. For sharpness we use actual
physical terminal prices, not just a failure of an upper bound. -/
namespace CollatzConjecture.Ray40SharpCredit
open RayFortyReturns (B E Trace ix clock credit gain width)
open Ray40WordWeight (M Universal right_bound)
open Ray40IntervalCorePrice (old)
open Row314CostedPointed (K)
open Row314BatchShieldCrossed (cost)
open Row314BatchRetainedShield (stock)
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000
set_option exponentiation.threshold 10000

theorem fifth_power (w : List Bool) :
    credit w ^ 5 * 7^(7*w.length) ≤ 7^(2*clock w) := by
  induction w with
  | nil => simp [clock,credit]
  | cons b w ih =>
    have digit : gain b^5 * 7^7 ≤ 7^(2*width b) := by
      cases b <;> decide +kernel
    rw [clock,credit,List.length_cons,Nat.mul_succ,Nat.mul_add 2,pow_add,pow_add,mul_pow]
    calc
      _ = gain b^5 * 7^7 * (credit w^5 * 7^(7*w.length)) := by ring
      _ ≤ _ := Nat.mul_le_mul digit ih

theorem credit_ratio {w : List Bool} (h : 7^619 ≤ credit w) :
    2^3714 * 9^w.length ≤ 2^clock w * 9^619 := by
  have bound := (Nat.mul_le_mul_right (7^(7*w.length)) (Nat.pow_le_pow_left h 5)).trans
    (fifth_power w)
  rw [←pow_mul,←pow_add] at bound
  have gap : 619*5+7*w.length≤2*clock w := by
    by_contra! bad
    have lift := Nat.pow_le_pow_right (by decide : 0<7)
      (show 2*clock w+1≤619*5+7*w.length by omega)
    rw [pow_succ] at lift
    have pos : 0<7^(2*clock w) := by positivity
    have := lift.trans bound
    omega
  have hi := (Ray40WordWeight.clock_bounds w).2
  exact right_bound (by decide : 0<2) (by decide : 9^2≤2^7) (by omega) (by omega)

theorem limit_test : 4*M*9^619 < 3*2^30*5387*2^3714 := by decide +kernel

theorem enough {w : List Bool} {x d : ℕ} (tr : Trace w x d)
    (h : 7^619≤credit w) : M*d<2^30*(5387*x) := by
  have dp : 0<d := by
    have nonzero : w≠[] := by
      rintro rfl
      exact (by decide +kernel : ¬7^619≤credit []) h
    have last : ∀ {a : ℕ} {l : List Bool}, Trace l a d → 0<a → 0<d := by
      intro a l t
      induction l generalizing a with
      | nil => change a=d at t; subst a; exact fun p => p
      | cons b l ih =>
        obtain ⟨u,_,tail⟩ := t
        exact fun _ => ih tail (by omega)
    cases w with
    | nil => contradiction
    | cons b w =>
      obtain ⟨u,_,tail⟩ := tr
      exact last tail (by omega)
  have fit := credit_ratio h
  have dil := (Ray40WordWeight.dilation tr).2
  by_contra! bad
  apply not_lt_of_ge (Nat.mul_le_mul_left (4*9^619*9^w.length) bad)
  calc
    _ = 4*M*9^619*(9^w.length*d) := by ac_rfl
    _ < 3*2^30*5387*2^3714*(9^w.length*d) :=
      Nat.mul_lt_mul_of_pos_right limit_test (by positivity)
    _ = 2^30*5387*(2^3714*9^w.length)*(3*d) := by ac_rfl
    _ ≤ 2^30*5387*(2^clock w*9^619)*(4*d-1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ fit) (by omega)
    _ = 2^30*5387*9^619*(2^clock w*(4*d-1)) := by ac_rfl
    _ ≤ 2^30*5387*9^619*(9^w.length*(4*x)) :=
      Nat.mul_le_mul_left _ (dil.trans (Nat.mul_le_mul_left _ (by omega)))
    _ = _ := by ac_rfl

theorem active_h1 {extra : ℕ → Prop} {b x d : ℕ} {w : List Bool}
    (clear : ¬DirectInteriorWalletPrice.Mark extra b) (active : stock b=2^30*b)
    (margin : 5387*x≤b) (tr : Trace w x d) (gainOK : 7^619≤credit w) :
    cost extra d < cost extra b := by
  classical
  have buyer : cost extra b=K*(2^30*b) :=
    (Row314CostlyTerminalLift.at_retained clear).trans (congrArg (K*·) active)
  rw [buyer]
  exact (Ray40ExactCeiling.cost_cap extra d).trans_lt
    (Nat.mul_lt_mul_of_pos_left ((enough tr gainOK).trans_le
      (Nat.mul_le_mul_left _ margin)) (by decide +kernel : 0<K))

theorem physical {w : List Bool} (h : 7^619≤credit w) : Universal w := by
  intro v d tr
  rw [show old (B v)=K*(2^30*B v) from Ray40ExactCeiling.actual v]
  exact (Ray40ExactCeiling.old_cap d).trans_lt
    (Nat.mul_lt_mul_of_pos_left ((enough tr h).trans_le
      (Nat.mul_le_mul_left _ (RayFortyReturns.physical v).2.1.le)) (by decide +kernel : 0<K))

theorem paid {w : List Bool} {v d : ℕ} (tr : Trace w (E v) d)
    (gainOK : 7^619≤credit w) : Row314CommonRank.Paid old (ix v) :=
  Ray40WordWeight.paid tr ((Ray40WordWeight.universal_iff w).mp (physical gainOK))

theorem credit_G (n : ℕ) : credit (List.replicate n true)=7^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,credit,ih,pow_succ']; rfl

theorem sharp (n : ℕ) : (∀ w, 7^n≤credit w → Universal w) ↔ 619≤n := by
  constructor
  · intro all
    have paid := all (List.replicate n true) (credit_G n).ge
    exact (Ray40WordWeight.pure true n).mp paid
  · intro h w ok
    exact physical ((Nat.pow_le_pow_right (by decide) h).trans ok)

#print axioms fifth_power
#print axioms credit_ratio
#print axioms enough
#print axioms active_h1
#print axioms physical
#print axioms paid
#print axioms sharp
end CollatzConjecture.Ray40SharpCredit
