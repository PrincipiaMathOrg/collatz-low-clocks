import Collatz.Community.Ledger.Ray40IntervalOriginalCore
import Collatz.Community.Ledger.ThreeGradeLadder
import Mathlib.Tactic.IntervalCases

namespace CollatzConjecture.Row314PostBoundaryGradeClocks
open Function
open ThreeGradeLadder (oddc step_even_add step_odd_add)

set_option exponentiation.threshold 8192
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

private abbrev B0 := 5576921113398906744762130
private abbrev Y0 := 262304718786913582738
private abbrev U0 := 3*Y0+50
abbrev buyer (z : ℕ) : ℕ := B0+2^69*3^9*z
abbrev rightSeed (z : ℕ) : ℕ := Y0+3^34*2^15*z
abbrev leftSeed (z : ℕ) : ℕ := 3*rightSeed z+50
abbrev postSeed (left : Bool) (z : ℕ) : ℕ := if left then leftSeed z else rightSeed z
abbrev baseOdds (left : Bool) : ℕ := if left then 26 else 25
abbrev firstOdds (left : Bool) : ℕ := if left then 8 else 7

def firstClock (left : Bool) (g : ℕ) : ℕ :=
  if left then [0,100,132,162,196,228,258,292,324][g]?.getD 0
  else [0,96,129,161,192,225,257,288,321][g]?.getD 0

/-- A perturbation by a multiple of the full binary word length preserves
its odd count as well as transporting its exit. -/
private theorem affine_trace (k n t : ℕ) :
    shortcutStep^[k] (n+2^k*t) = shortcutStep^[k] n+3^(oddc k n)*t ∧
    oddc k (n+2^k*t)=oddc k n := by
  induction k generalizing n t with
  | zero => simp [oddc]
  | succ k ih =>
    have move : n+2^(k+1)*t=n+2*(2^k*t) := by rw [pow_succ]; ring
    have parity : (n+2^(k+1)*t)%2=n%2 := by rw [move]; omega
    rcases Nat.mod_two_eq_zero_or_one n with even | odd
    · have step : shortcutStep (n+2^(k+1)*t)=shortcutStep n+2^k*t := by
        rw [move,step_even_add _ _ even]
      obtain ⟨output,count⟩ := ih (shortcutStep n) t
      refine ⟨?_,?_⟩
      · rw [iterate_succ_apply,step,output,iterate_succ_apply]
        simp [oddc,even]
      · simp only [oddc,parity,step,count]
    · have step : shortcutStep (n+2^(k+1)*t)=shortcutStep n+2^k*(3*t) := by
        rw [move,step_odd_add _ _ odd]
        ring
      obtain ⟨output,count⟩ := ih (shortcutStep n) (3*t)
      refine ⟨?_,?_⟩
      · rw [iterate_succ_apply,step,output,iterate_succ_apply]
        simp only [oddc,odd,ite_true,pow_add,pow_one]; ring
      · simp only [oddc,parity,step,count]

/-- Both literal starting states are the real 54-clock arms of the buyer. -/
theorem actual_boundary (z : ℕ) :
    shortcutStep^[54] (buyer z)=rightSeed z ∧
    shortcutStep^[54] (9*buyer z-1)=leftSeed z := by
  have lo : buyer z=B0+2^54*(2^15*3^9*z) := by unfold buyer; ring
  have hi : 9*buyer z-1=(9*B0-1)+2^54*(9*2^15*3^9*z) := by
    rw [lo,Nat.mul_add,Nat.add_comm (9*B0),Nat.add_sub_assoc (by decide : 1≤9*B0),
      Nat.add_comm _ (9*B0-1)]
    ring
  have b₁ : shortcutStep^[54] B0=Y0 := by decide +kernel
  have o₁ : oddc 54 B0=25 := by decide +kernel
  have b₂ : shortcutStep^[54] (9*B0-1)=U0 := by decide +kernel
  have o₂ : oddc 54 (9*B0-1)=24 := by decide +kernel
  constructor
  · rw [lo,(affine_trace 54 B0 _).1,b₁,o₁]; unfold rightSeed; ring
  · rw [hi,(affine_trace 54 (9*B0-1) _).1,b₂,o₂]; unfold leftSeed rightSeed; ring

private theorem prefix15 (left : Bool) (z : ℕ) :
    (shortcutStep^[15] (postSeed left z))%9=8 ∧
    oddc 15 (postSeed left z)=firstOdds left := by
  cases left with
  | false =>
    have eq : postSeed false z=Y0+2^15*(3^34*z) := by unfold postSeed rightSeed; simp only [Bool.false_eq_true,ite_false]; ring
    obtain ⟨last,count⟩ := affine_trace 15 Y0 (3^34*z)
    have state : shortcutStep^[15] Y0=17506726684172973800 := by decide +kernel
    have odds : oddc 15 Y0=7 := by decide +kernel
    rw [eq,last,count,state,odds]
    constructor
    · have factor : (3:ℕ)^7*(3^34*z)=9*(3^5*3^34*z) := by ring
      rw [factor,Nat.add_mul_mod_self_left]
    · rfl
  | true =>
    have eq : postSeed true z=U0+2^15*(3^35*z) := by unfold postSeed leftSeed rightSeed; simp only [ite_true]; ring
    obtain ⟨last,count⟩ := affine_trace 15 U0 (3^35*z)
    have state : shortcutStep^[15] U0=157560540157556764208 := by decide +kernel
    have odds : oddc 15 U0=8 := by decide +kernel
    rw [eq,last,count,state,odds]
    constructor
    · have factor : (3:ℕ)^8*(3^35*z)=9*(3^6*3^35*z) := by ring
      rw [factor,Nat.add_mul_mod_self_left]
    · rfl

private theorem oddc_add (k l n : ℕ) :
    oddc (k+l) n=oddc k n+oddc l (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => simp [oddc]
  | succ k ih => simp [Nat.succ_add,oddc,iterate_succ_apply,ih,Nat.add_assoc]

private theorem all_halves {k n : ℕ} (zero : oddc k n=0) : 2^k*shortcutStep^[k] n=n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [oddc] at zero
    have even : n%2=0 := by
      rcases Nat.mod_two_eq_zero_or_one n with h|h
      · exact h
      · simp [h] at zero
    have tail : oddc k (shortcutStep n)=0 := by simpa [even] using zero
    have halve : 2*shortcutStep n=n := by rw [shortcutStep,ite_eq_left (Nat.even_iff.mpr even)]; omega
    rw [iterate_succ_apply,pow_succ]
    calc
      2^k*2*shortcutStep^[k] (shortcutStep n)=2*(2^k*shortcutStep^[k] (shortcutStep n)) := by ring
      _ = n := by rw [ih tail,halve]

private theorem pow64_mod9 (k : ℕ) : (64:ℕ)^k%9=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ,Nat.mul_mod,ih]

private theorem phase_from_eight {k c n : ℕ} (product : 2^k*c=n) (target : c%9=1)
    (source : n%9=8) : k%6=3 := by
  have power := congrArg (·%9) product
  rw [Nat.mul_mod,target,Nat.mul_one,source] at power
  have reduce : (2:ℕ)^k%9=2^(k%6)%9 := by
    conv_lhs => rw [show k=6*(k/6)+k%6 by omega]
    rw [pow_add,pow_mul,show (2:ℕ)^6=64 by decide,Nat.mul_mod,pow64_mod9,Nat.one_mul,Nat.mod_mod]
  rw [Nat.mod_mod,reduce] at power
  have small : k%6<6 := Nat.mod_lt _ (by decide)
  interval_cases h : k%6 <;> simp_all

/-- The complete odd-count restriction follows from the actual 15-step arm,
including the extra odd at every clock outside the period-six class. -/
theorem actual_odd_floor (left : Bool) (z s : ℕ) (long : 15 ≤ s)
    (phase : (shortcutStep^[s] (postSeed left z))%576=82) :
    firstOdds left+(if s%6=0 then 0 else 1) ≤ oddc s (postSeed left z) := by
  let k := s-15
  let a := shortcutStep^[15] (postSeed left z)
  have sum : s=15+k := by dsimp [k]; omega
  have known := prefix15 left z
  have actual : oddc s (postSeed left z) = firstOdds left+oddc k a := by
    rw [sum,oddc_add,known.2]
  rw [sum,Nat.add_comm 15 k,iterate_add_apply] at phase
  change (shortcutStep^[k] a)%576=82 at phase
  have unit : (shortcutStep^[k] a)%9=1 := by omega
  by_cases zeros : oddc k a=0
  · have period := phase_from_eight (all_halves zeros) unit known.1
    have stable : s%6=0 := by dsimp [k] at period; omega
    rw [actual,zeros,ite_eq_left stable]
  · rw [actual]
    split <;> omega

private theorem step_grows (n : ℕ) : 3^(if n%2=1 then 1 else 0)*n ≤ 2*shortcutStep n := by
  rcases Nat.mod_two_eq_zero_or_one n with even|odd
  · rw [ite_eq_right (by omega),pow_zero,Nat.one_mul,shortcutStep,ite_eq_left (Nat.even_iff.mpr even)]
    omega
  · rw [ite_eq_left odd,pow_one,shortcutStep,ite_eq_right (Nat.not_even_iff.mpr odd)]
    omega

private theorem grows (k n : ℕ) : 3^(oddc k n)*n ≤ 2^k*shortcutStep^[k] n := by
  induction k generalizing n with
  | zero => simp [oddc]
  | succ k ih =>
    rw [oddc,pow_add,iterate_succ_apply,pow_succ]
    calc
      3 ^ (if n%2=1 then 1 else 0) * 3^(oddc k (shortcutStep n))*n
          = 3^(oddc k (shortcutStep n))*(3^(if n%2=1 then 1 else 0)*n) := by ring
      _ ≤ 3^(oddc k (shortcutStep n))*(2*shortcutStep n) := Nat.mul_le_mul_left _ (step_grows _)
      _ = 2*(3^(oddc k (shortcutStep n))*shortcutStep n) := by ring
      _ ≤ 2*(2^k*shortcutStep^[k] (shortcutStep n)) := Nat.mul_le_mul_left _ (ih _)
      _ = 2^k*2*shortcutStep^[k] (shortcutStep n) := by ring

private theorem starting_gap (left : Bool) (z : ℕ) : 3^(baseOdds left)*buyer z < 2^54*postSeed left z := by
  cases left <;> simp only [baseOdds,postSeed,Bool.false_eq_true,ite_false,ite_true]
  · unfold buyer rightSeed
    have eq : (3:ℕ)^25*(2^69*3^9)=2^54*(3^34*2^15) := by decide +kernel
    have slope : (3:ℕ)^25*(2^69*3^9*z)=2^54*(3^34*2^15*z) := by
      calc
        _ = (3^25*(2^69*3^9))*z := by ring
        _ = (2^54*(3^34*2^15))*z := congrArg (·*z) eq
        _ = _ := by ring
    rw [Nat.mul_add,Nat.mul_add,slope]
    exact Nat.add_lt_add_right (by decide +kernel) _
  · unfold buyer leftSeed rightSeed
    have eq : (2:ℕ)^54*(3*(Y0+3^34*2^15*z)+50) = 2^54*U0+(2^54*3*(3^34*2^15))*z := by ring
    rw [eq,Nat.mul_add,←Nat.mul_assoc]
    have slopes : (3:ℕ)^26*(2^69*3^9)=2^54*3*(3^34*2^15) := by decide +kernel
    rw [slopes]
    exact Nat.add_lt_add_right (by decide +kernel) _

/-- The strict ratio is retained at every actual post-boundary shortcut clock. -/
theorem actual_growth (left : Bool) (z s : ℕ) :
    3^(baseOdds left+oddc s (postSeed left z))*buyer z <
      2^(54+s)*shortcutStep^[s] (postSeed left z) := by
  rw [pow_add,pow_add]
  calc
    3^(baseOdds left)*3^(oddc s (postSeed left z))*buyer z
        = 3^(oddc s (postSeed left z))*(3^(baseOdds left)*buyer z) := by ring
    _ < 3^(oddc s (postSeed left z))*(2^54*postSeed left z) :=
      Nat.mul_lt_mul_of_pos_left (starting_gap left z) (by positivity)
    _ = 2^54*(3^(oddc s (postSeed left z))*postSeed left z) := by ring
    _ ≤ 2^54*(2^s*shortcutStep^[s] (postSeed left z)) := Nat.mul_le_mul_left _ (grows _ _)
    _ = 2^54*2^s*shortcutStep^[s] (postSeed left z) := by ring

private theorem clock_cut (left multiple : Bool) {g : ℕ} (low : 1≤g) (high : g≤8) :
    2^(if multiple then ((firstClock left g-1)/6)*6 else firstClock left g-1) ≤
      3^(baseOdds left+firstOdds left+(if multiple then 0 else 1))*2^(12+32*g) := by
  cases left <;> cases multiple <;> interval_cases g <;> decide +kernel

private theorem key_bound {s odds B c g : ℕ}
    (afford : 2^(66+32*g)*c<B) (drop : 3^odds*B<2^(54+s)*c) :
    3^odds*2^(12+32*g)<2^s := by
  have weighted := (Nat.mul_lt_mul_of_pos_left afford (by positivity : 0<3^odds)).trans drop
  rw [←Nat.mul_assoc] at weighted
  have factors := Nat.lt_of_mul_lt_mul_right weighted
  have splitPow : (2:ℕ)^(66+32*g)=2^54*2^(12+32*g) := by
    exact (congrArg (fun n : ℕ => (2:ℕ)^n) (by omega : 66+32*g=54+(12+32*g))).trans (pow_add _ _ _)
  rw [splitPow,pow_add (2:ℕ) 54 s] at factors
  have reorder : (3:ℕ)^odds*(2^54*2^(12+32*g)) = 2^54*(3^odds*2^(12+32*g)) := by ring
  rw [reorder] at factors
  exact Nat.lt_of_mul_lt_mul_left factors

/-- An actual post-boundary arm cannot meet a grade-size cutoff before this table. -/
theorem actual_clock_ge (left : Bool) (z s : ℕ) {g : ℕ} (low : 1≤g) (high : g≤8)
    (phase : (shortcutStep^[s] (postSeed left z))%576=82)
    (afford : 2^(66+32*g)*shortcutStep^[s] (postSeed left z)<buyer z) : firstClock left g ≤ s := by
  have key := key_bound afford (actual_growth left z s)
  have long : 15 ≤ s := by
    by_contra! short
    have tiny : 2^s≤2^15 := Nat.pow_le_pow_right (by decide) short.le
    have step : (2:ℕ)^15≤2^(12+32*g) := Nat.pow_le_pow_right (by decide) (by omega)
    have lower : 2^(12+32*g)≤3^(baseOdds left+oddc s (postSeed left z))*2^(12+32*g) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    exact (not_lt_of_ge (tiny.trans (step.trans lower))) key
  have minOdds := actual_odd_floor left z s long phase
  by_contra! short
  let multiple := decide (s%6=0)
  let cap := if multiple then ((firstClock left g-1)/6)*6 else firstClock left g-1
  have upper : s≤cap := by
    by_cases rem : s%6=0 <;> simp [cap,multiple,rem] <;> omega
  have count : baseOdds left+firstOdds left+(if multiple then 0 else 1) ≤
      baseOdds left+oddc s (postSeed left z) := by
    simpa only [multiple,decide_eq_true_eq,Nat.add_assoc] using Nat.add_le_add_left minOdds (baseOdds left)
  have bound := clock_cut left multiple low high
  have power : 2^s≤2^cap := Nat.pow_le_pow_right (by decide) upper
  have bridge : 3^(baseOdds left+firstOdds left+(if multiple then 0 else 1))*2^(12+32*g) ≤
      3^(baseOdds left+oddc s (postSeed left z))*2^(12+32*g) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) count)
  exact (not_lt_of_ge (power.trans (bound.trans bridge))) key

-- BEGIN literal tariff integration.
open Ray40IntervalCorePrice (old rayBuyer)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314OwnOneFullGradeTable (grade)
open private Mark stock from Collatz.Community.Ledger.Ray40IntervalOriginalCore

/-- No alternate charge is introduced on the physical buyer. -/
theorem buyer_old (z : ℕ) : old (buyer z)=K*(2^30*buyer z) := by
  have rebase : buyer z=rayBuyer (1+8*(32984761785+2^36*z)) := by unfold buyer rayBuyer; ring
  rw [rebase,Ray40IntervalCorePrice.buyer_fee]

/-- Exact original retained price on phase 82 in grades 1 through 8. -/
theorem retained_grade_price {c g : ℕ} (phase : c%576=82) (clear : ¬Mark c)
    (off : ¬Shield c) (grade_eq : grade (Row314FootRank.idx c)=g) (high : g≤8) :
    old c=K*(2^(96+32*g)*c) := by
  classical
  have row : c%288=82 := by omega
  have live : ThreeRow224Price.Live c := by
    have addr : c=82+576*(c/576) := by omega
    rw [addr]
    exact Original54HeightOneRank.live _
  have stock_eq : stock c=fee c*c := ThreeRow314Price.at_open314 live row
  have fee_eq : fee c=Row314FootRank.factor (grade (Row314FootRank.idx c)) := by
    change Row314TwoFamilyPrice.price _ _ _ _ grade c = _
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_grade grade phase off]
  have kept : old c=K*stock c := Row314CostlyTerminalLift.at_retained clear
  rw [kept,stock_eq,fee_eq,grade_eq]
  change K * (2^(96+32*min 15 g)*c)=_
  rw [min_eq_right (by omega : g≤15)]

/-- Both physical arm clocks at the original tariff, with actual candidate
phase, unmarked status, and non-Shield grade made explicit. -/
theorem first_affordable_clock (left : Bool) (z s : ℕ) {g : ℕ} (low : 1≤g) (high : g≤8)
    (phase : (shortcutStep^[s] (postSeed left z))%576=82)
    (clear : ¬Mark (shortcutStep^[s] (postSeed left z)))
    (off : ¬Shield (shortcutStep^[s] (postSeed left z)))
    (stratum : grade (Row314FootRank.idx (shortcutStep^[s] (postSeed left z)))=g)
    (affordable : old (shortcutStep^[s] (postSeed left z))<old (buyer z)) : firstClock left g ≤ s := by
  rw [retained_grade_price phase clear off stratum high,buyer_old] at affordable
  have cut := Nat.lt_of_mul_lt_mul_left affordable
  have factor : (2:ℕ)^(96+32*g)=2^30*2^(66+32*g) := by
    exact (congrArg (fun n : ℕ => (2:ℕ)^n) (by omega : 96+32*g=30+(66+32*g))).trans (pow_add _ _ _)
  rw [factor,Nat.mul_assoc] at cut
  exact actual_clock_ge left z s low high phase (Nat.lt_of_mul_lt_mul_left cut)

#print axioms buyer_old
#print axioms retained_grade_price
#print axioms first_affordable_clock
-- END literal tariff integration.

#print axioms actual_boundary
#print axioms actual_odd_floor
#print axioms actual_growth
#print axioms actual_clock_ge
end CollatzConjecture.Row314PostBoundaryGradeClocks
