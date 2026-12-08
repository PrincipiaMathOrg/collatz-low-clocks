import Collatz.Community.Ledger.Minima181Lattice
import Collatz.Community.Ledger.Minima181CostData
import Collatz.Community.Ledger.Minima181PeriodBootstrap

/-! Exact lattice/population arithmetic for the frozen 181 argument.
The actual suffix-profile and incoming-rise conclusions remain explicit
until their physical and literal-certificate prerequisites are established.
This is NOT the full 181-27 certificate or an F71-only 181 theorem.
Original lattice, actual-cycle, marked-budget and 181-certificate authors
retain their mathematics and credit. GPT-6.1-Sol. -/
namespace CollatzConjecture.Minima181Numerical
open Finset HeavyCyclic HercherFloor HercherThreeRise
open Minima181Lattice Minima181Costs
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
noncomputable section

def defect (w : List ℕ) : ℝ :=
  (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
include ha hd hi

theorem actual_gap (p : Bracket) (hK : w.length<threshold p) :
    (gap p:ℝ)≤defect w := by
  have hk : 0<w.length := by
    have hc := Nat.pos_of_ne_zero (NeZero.ne (heavy w).card)
    have hh := List.countP_le_length (p:=fun a:ℕ=>decide (2≤a)) (l:=w)
    rw [card_heavy] at hc
    omega
  apply Minima181Lattice.gap_le p w.length w.sum hk hK
  rw [defect_eq_sum_cost w ha hd hi]
  exact sum_nonneg fun i _ => actualCost_nonneg w hd i

theorem clock_from_gap (p : Bracket) (hK : w.length<threshold p)
    (hc : (heavy w).card≤180)
    (s : Fin (heavy w).card) (hs : ∀ i,endpoint w s≤endpoint w i)
    (B : ℕ) (hnum : (180:ℚ)<gap p*((2:ℚ)^B-1)) :
    actualClock w s≤(B:ℝ) := by
  have hg := actual_gap w ha hd hi p hK
  have hp : (0:ℝ)<(gap p:ℝ) := Rat.cast_pos.mpr (signs p).2.2.1
  have hn : (0:ℝ)<endpoint w s := by exact_mod_cast BinaryAlphabet.phaseHeight_pos w hd _
  have hmass := defect_le_min w ha hd hi s hs
  change defect w≤(heavy w).card/(endpoint w s:ℝ) at hmass
  have hcount : ((heavy w).card:ℝ)≤180 := by exact_mod_cast hc
  have hmul := ((le_div_iff₀ hn).mp hmass).trans hcount
  have hgap := mul_le_mul_of_nonneg_right hg hn.le
  have hnumR : (180:ℝ)<(gap p:ℝ)*((2:ℝ)^B-1) := by exact_mod_cast hnum
  have hN : endpoint w s<2^B := by
    have hNR : (endpoint w s:ℝ)<(2:ℝ)^B := by nlinarith only [hmul,hgap,hnumR,hp]
    exact_mod_cast hNR
  exact clock_le_nat w s (by omega)

theorem floor_contradiction (p : Bracket) (hK : w.length<threshold p)
    (hc : (heavy w).card≤180)
    (s : Fin (heavy w).card) (hs : ∀ i,endpoint w s≤endpoint w i)
    (b : ℕ) (hfloor : 2^b≤endpoint w s)
    (hnum : (180:ℚ)<gap p*(2:ℚ)^b) : False := by
  have hg := actual_gap w ha hd hi p hK
  have hp : (0:ℝ)<(gap p:ℝ) := Rat.cast_pos.mpr (signs p).2.2.1
  have hn : (0:ℝ)<endpoint w s := by exact_mod_cast BinaryAlphabet.phaseHeight_pos w hd _
  have hmass := defect_le_min w ha hd hi s hs
  change defect w≤(heavy w).card/(endpoint w s:ℝ) at hmass
  have hcount : ((heavy w).card:ℝ)≤180 := by exact_mod_cast hc
  have hmul := ((le_div_iff₀ hn).mp hmass).trans hcount
  have hgap := mul_le_mul_of_nonneg_right hg hn.le
  have hfloorR : (2:ℝ)^b≤(endpoint w s:ℝ) := by exact_mod_cast hfloor
  have hf := mul_le_mul_of_nonneg_left hfloorR hp.le
  have hnumR : (180:ℝ)<(gap p:ℝ)*(2:ℝ)^b := by exact_mod_cast hnum
  linarith only [hmul,hgap,hf,hnumR]

/- No primitive-period or gcd condition is needed. Every small mark and
every large complement member is counted in the actual finite cycle. -/
omit [NeZero (heavy w).card] in
theorem marked_mass (s : Fin (heavy w).card) (hs : ∀ i,endpoint w s≤endpoint w i)
    (b B : ℕ) (hfloor : 2^b≤endpoint w s) :
    (2:ℝ)^b*defect w≤((Minima181.smallMarks w B).card:ℝ)+
      (((heavy w).card-(Minima181.smallMarks w B).card:ℕ):ℝ)*((2:ℝ)^b/(2:ℝ)^B) := by
  classical
  have hcost (i : Fin (heavy w).card) : actualCost w i≤
      if endpoint w i<2^B then 1/(2:ℝ)^b else 1/(2:ℝ)^B := by
    by_cases hsmall : endpoint w i<2^B
    · rw [ite_eq_left hsmall]
      have hf : (2:ℝ)^b≤(endpoint w i:ℝ) := by exact_mod_cast hfloor.trans (hs i)
      exact (actual_cost_le_inverse w hd i).trans
        (one_div_le_one_div_of_le (by positivity) hf)
    · rw [ite_eq_right hsmall]
      have hf : (2:ℝ)^B≤(endpoint w i:ℝ) := by exact_mod_cast (show 2^B≤endpoint w i by omega)
      exact (actual_cost_le_inverse w hd i).trans
        (one_div_le_one_div_of_le (by positivity) hf)
  have hm : (Minima181.smallMarks w B).card≤(heavy w).card := by
    simpa only [Fintype.card_fin] using card_le_univ (Minima181.smallMarks w B)
  have hcomp : ((univ:Finset (Fin (heavy w).card)).filter
      (fun i=>¬endpoint w i<2^B)).card=(heavy w).card-(Minima181.smallMarks w B).card := by
    have hh := card_filter_add_card_filter_not (s:=univ) (fun i : Fin (heavy w).card=>endpoint w i<2^B)
    change (Minima181.smallMarks w B).card+_= (univ:Finset (Fin (heavy w).card)).card at hh
    simp only [card_univ,Fintype.card_fin] at hh
    omega
  have hsum : defect w≤((Minima181.smallMarks w B).card:ℝ)*(1/(2:ℝ)^b)+
      (((heavy w).card-(Minima181.smallMarks w B).card:ℕ):ℝ)*(1/(2:ℝ)^B) := by
    have hh := sum_le_sum (s:=univ) (fun i _=>hcost i)
    rw [sum_ite] at hh
    simp only [sum_const,nsmul_eq_mul,hcomp] at hh
    change (∑ i,actualCost w i)≤_ at hh
    change _≤_ at hh
    rw [defect,defect_eq_sum_cost w ha hd hi]
    exact hh
  have hh := mul_le_mul_of_nonneg_left hsum (show (0:ℝ)≤2^b by positivity)
  have he : (2:ℝ)^b*( ((Minima181.smallMarks w B).card:ℝ)*(1/(2:ℝ)^b)+
      (((heavy w).card-(Minima181.smallMarks w B).card:ℕ):ℝ)*(1/(2:ℝ)^B))=
      ((Minima181.smallMarks w B).card:ℝ)+
      (((heavy w).card-(Minima181.smallMarks w B).card:ℕ):ℝ)*((2:ℝ)^b/(2:ℝ)^B) := by
    field_simp
  exact he ▸ hh

omit ha hd hi in
def ProfileInputs : Prop :=
  ∀ p : Profile,Minima181.SuffixCosts w (root p:ℝ) (cost p)

omit ha hd hi in
def IncomingInputs : Prop :=
  ∀ (s : Fin (heavy w).card),(∀ i,endpoint w s≤endpoint w i) →
    ∀ p : Profile,actualClock w s≤(root p:ℝ) →
      ActualTrueTrough.rise w s ((heavy w).card-1)≤72*root p*(129+5)^2

theorem global_budget
    (verified : ∀ n:ℕ,0<n → n<2^71 → ReachesOne n) (hne : cycleRoot w≠1)
    (hm : (heavy w).card≤180) (hprofiles : ProfileInputs w) (hincoming : IncomingInputs w)
    (s : Fin (heavy w).card) (hs : ∀ i,endpoint w s≤endpoint w i)
    (p : Profile) (hroot : actualClock w s≤(root p:ℝ)) :
    w.length ≤ Minima181Costs.globalCap p := by
  have hroot' : ActualTrueTrough.height w s 0≤(root p:ℝ) := by
    change actualClock w (s+0)≤(root p:ℝ)
    rw [add_zero]
    exact hroot
  have hh := Minima181.global_budget w 180 hm verified ha hd hi hne
    (root p) (cost p) (finiteCost p) (hprofiles p) s hroot' (hincoming s hs p hroot)
  norm_num only [Nat.reduceSub] at hh
  have hc := ceil_le_ceilValue p 178
  unfold Minima181Costs.globalCap
  omega

theorem marked_budget (hm : (heavy w).card≤180) (hprofiles : ProfileInputs w)
    (s : Fin (heavy w).card) (hs : ∀ i,endpoint w s≤endpoint w i)
    (b : ℕ) (hfloor : 2^b≤endpoint w s) (p : Profile) (hbB : b≤root p)
    (forced : ℕ) (hpos : 0<forced) (br : Bracket) (hK : w.length<threshold br)
    (hnum : (forced:ℚ)-1+(181-(forced:ℚ))*((2:ℚ)^b/(2:ℚ)^(root p)) <
      (2:ℚ)^b*gap br) : w.length ≤ markedCap p forced := by
  have hg := actual_gap w ha hd hi br hK
  have hmul := mul_le_mul_of_nonneg_left hg (show (0:ℝ)≤2^b by positivity)
  have hmass := marked_mass w ha hd hi s hs b (root p) hfloor
  have hnumR : (forced:ℝ)-1+(181-(forced:ℝ))*((2:ℝ)^b/(2:ℝ)^(root p)) <
      (2:ℝ)^b*(gap br:ℝ) := by
    have hh := (Rat.cast_lt (K:=ℝ)).mpr hnum
    norm_num only [Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,
      Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one] at hh
    exact hh
  have hq0 : (0:ℝ)≤(2:ℝ)^b/(2:ℝ)^(root p) := by positivity
  have hq1 : (2:ℝ)^b/(2:ℝ)^(root p)≤1 :=
    (div_le_one (by positivity)).2 (pow_le_pow_right₀ (by norm_num) hbB)
  have hstrict := hnumR.trans_le (hmul.trans hmass)
  have hh := Minima181.budget_of_mass w 180 hm ha hd hi (root p) (cost p)
    (finiteCost p) (hprofiles p) forced hpos
    ((2:ℝ)^b/(2:ℝ)^(root p))
    ((forced:ℝ)-1+(181-(forced:ℝ))*((2:ℝ)^b/(2:ℝ)^(root p))) hq0 hq1 hstrict
    (by apply le_of_eq;norm_num only [Nat.cast_ofNat];ring)
  have hc := ceil_le_ceilValue p (180-forced)
  unfold markedCap
  omega

#print axioms actual_gap
#print axioms clock_from_gap
#print axioms floor_contradiction
#print axioms marked_mass
#print axioms global_budget
#print axioms marked_budget
end
end CollatzConjecture.Minima181Numerical
