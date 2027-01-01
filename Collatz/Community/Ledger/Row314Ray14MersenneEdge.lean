-- Row314Ray14MersenneEdge (part lean-1f64f89ae7dc).
-- The ray-14 family b = 82+288h of the height-one Shield meets the adjacent Mersenne edge:
-- T^35 b = 81v-1, T^39(9b-1) = T^4(v-1), and when 6561v+70247 = 2048*2^(770+54s) the landed words
-- AdjacentReverseWords.heads carry 81v-1 to X-1 and v-1 to 4X-1 with X = 2^(765+54s).
-- So Q(b) <-> the adjacent edge P(2^(a-4)-1) <-> P(2^(a-3)-1), a = a (9s), for every invariant P,
-- and under the original 224 Below at B (9s) it is the named comparison at c (9s).
-- Task statement and numbers: kelvinleung (part thread).
import Collatz.Community.Ledger.AdjacentReversePurchase
import Collatz.Community.Ledger.MersenneAdjacentPrice
import Collatz.Community.Ledger.Row314CarrySixShield

namespace CollatzConjecture.Row314Ray14MersenneEdge
open Function MixedNamedEvenHelper MersenneFiveWords TriplingNineStackedThree EvenCoverActualParent

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

/-- The caller b and its contact v. -/
def ray (q : ℕ) : ℕ := 18122410868333393457428513662162+102679698618486581521232959635456*q
def contact (q : ℕ) : ℕ := 204337798072625822047305859321+1157756750738093858028716556288*q

/-- The height index: ray q = 82+288*height q. -/
def height (q : ℕ) : ℕ := 62925037737268727282737894660+356526731314189519170947776512*q

theorem ray_height (q : ℕ) : ray q=82+288*height q := by
  unfold ray height
  omega

theorem height_even (q : ℕ) : height q%2=0 := by
  unfold height
  omega

theorem contact_mod (q : ℕ) : contact q%9=7 ∧ contact q%65536=249 := by
  unfold contact
  omega

/-- Exact orbit contacts on the actual shortcut dynamics, for every q. -/
theorem contacts (q : ℕ) :
    shortcutStep^[35] (ray q)=81*contact q-1 ∧
      shortcutStep^[39] (9*ray q-1)=shortcutStep^[4] (contact q-1) := by
  have l : ray q=18122410868333393457428513662162+2^35*(2^65*81*q) := by
    unfold ray
    omega
  have r : 9*ray q-1=163101697815000541116856622959457+2^39*(2^61*729*q) := by
    unfold ray
    omega
  have c : contact q-1=204337798072625822047305859320+2^4*(2^61*3^22*q) := by
    unfold contact
    omega
  rw [r,l,c,shortcutIterate_add_pow,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[35] 18122410868333393457428513662162=
      16551361643882691585831774605000 by decide +kernel,
    show shortcutSlope 35 18122410868333393457428513662162=3^22 by decide +kernel,
    show shortcutStep^[39] 163101697815000541116856622959457=
      38313337138617341633869848623 by decide +kernel,
    show shortcutSlope 39 163101697815000541116856622959457=3^17 by decide +kernel,
    show shortcutStep^[4] 204337798072625822047305859320=
      38313337138617341633869848623 by decide +kernel,
    show shortcutSlope 4 204337798072625822047305859320=3 by decide +kernel]
  unfold contact
  constructor <;> omega

/-- Invariance along any number of shortcut steps. -/
theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k n, P n ↔ P (shortcutStep^[k] n)
  | 0, _ => Iff.rfl
  | k+1, n => by
    rw [iterate_succ_apply']
    exact (along inv k n).trans (inv _)

/-- The exponent of the matching Mersenne edge: X = 2^(765+54s), a (9s) = 770+54s. -/
def Matches (q s : ℕ) : Prop := 6561*contact q+70247=2048*2^(770+54*s)

/-- Q(b) is exactly the Mersenne link P(X-1) <-> P(4X-1), for every invariant P. -/
theorem shield_link {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {q s : ℕ}
    (m : Matches q s) :
    (P (ray q) ↔ P (9*ray q-1)) ↔
      (P (2^(a (9*s)-5)-1) ↔ P (4*2^(a (9*s)-5)-1)) := by
  have ex : 2048*2^(770+54*s)=65536*2^(a (9*s)-5) := by
    rw [show a (9*s)-5=765+54*s by unfold a; omega,
      show 770+54*s=5+(765+54*s) by omega, pow_add]
    ring
  unfold Matches at m
  rw [ex] at m
  obtain ⟨lo,up⟩:=AdjacentReverseWords.heads m.symm
  obtain ⟨c35,c39⟩:=contacts q
  have left : P (ray q) ↔ P (2^(a (9*s)-5)-1) := by
    rw [← lo, ← c35, ← iterate_add_apply]
    exact along inv _ _
  have right : P (9*ray q-1) ↔ P (4*2^(a (9*s)-5)-1) := by
    rw [← up]
    refine (along inv 39 _).trans ?_
    rw [c39]
    exact (along inv 4 _).symm.trans (along inv 14 _)
  rw [left,right]

/-- The Mersenne link is the adjacent edge (odd Mersenne successor, landed). -/
theorem link_edge {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) :
    (P (2^(a j-5)-1) ↔ P (4*2^(a j-5)-1)) ↔ (P (2^(a j-4)-1) ↔ P (2^(a j-3)-1)) := by
  have next:=TriplingProfile214MersennePurchase.odd_mersenne_successor
    (TriplingProfile214LowFive.ordinary_of_hp inv) (a j-5) (by unfold a; omega)
  rw [show a j-5+1=a j-4 by unfold a; omega] at next
  have scale : (2:ℕ)^(a j-3)=4*2^(a j-5) := by
    calc _=2^(2+(a j-5)) := congrArg (fun n:ℕ=>2^n) (by unfold a; omega)
         _=_ := by rw [pow_add]; rfl
  rw [scale, next]

/-- The current ray-14 Shield comparison is exactly the adjacent Mersenne edge. -/
theorem shield_iff_edge {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {q s : ℕ}
    (m : Matches q s) :
    (P (ray q) ↔ P (9*ray q-1)) ↔ (P (2^(a (9*s)-4)-1) ↔ P (2^(a (9*s)-3)-1)) :=
  (shield_link inv m).trans (link_edge inv (9*s))

/-- Under the original 224 Below at B (9s), the Shield comparison at b is the named comparison at c (9s). -/
theorem shield_iff_named {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {q s : ℕ}
    (m : Matches q s) (below : TriplingAgreementBelowWith W P (B (9*s))) :
    (P (ray q) ↔ P (9*ray q-1)) ↔ (P (c (9*s)) ↔ P (9*c (9*s)-1)) :=
  (shield_iff_edge inv m).trans (MersenneAdjacentPrice.source inv s below).symm

/-- The caller is much larger than the original 224 buyer O = B (9s): 27(O+12) < b < 28(O+12). -/
theorem sizes {q s : ℕ} (m : Matches q s) :
    27*(B (9*s)+12)<ray q ∧ ray q<28*(B (9*s)+12) := by
  have big : 2^12≤2^(a (9*s)) := Nat.pow_le_pow_right (by decide) (by unfold a; omega)
  have hB : B (9*s)+12=2^(a (9*s)) := by unfold B; omega
  have ha : a (9*s)=770+54*s := by unfold a; omega
  rw [hB, ha]
  unfold Matches contact at m
  unfold ray
  constructor <;> omega

private theorem dbl {e r r' : ℕ} (h : 2^e%205891132094649=r) (s : r*r%205891132094649=r') :
    2^(e*2)%205891132094649=r' := by
  rw [pow_mul, sq, Nat.mul_mod, h, s]

private theorem dbl1 {e r r' : ℕ} (h : 2^e%205891132094649=r) (s : r*r*2%205891132094649=r') :
    2^(e*2+1)%205891132094649=r' := by
  rw [pow_succ, Nat.mul_mod, pow_mul, sq, Nat.mul_mod (2^e), h, ← Nat.mul_mod, s]

private theorem unit0 : 2^(137260754729766)%205891132094649=1 := by
  have h0 : 2^1%205891132094649=2 := by norm_num
  have h1 := dbl1 h0 (show 2*2*2%205891132094649=8 by norm_num)
  have h2 := dbl1 h1 (show 8*8*2%205891132094649=128 by norm_num)
  have h3 := dbl1 h2 (show 128*128*2%205891132094649=32768 by norm_num)
  have h4 := dbl1 h3 (show 32768*32768*2%205891132094649=2147483648 by norm_num)
  have h5 := dbl h4 (show 2147483648*2147483648%205891132094649=136441771439602 by norm_num)
  have h6 := dbl h5 (show 136441771439602*136441771439602%205891132094649=52098981092323 by norm_num)
  have h7 := dbl1 h6 (show 52098981092323*52098981092323*2%205891132094649=107534705416253 by norm_num)
  have h8 := dbl1 h7 (show 107534705416253*107534705416253*2%205891132094649=10602331699880 by norm_num)
  have h9 := dbl h8 (show 10602331699880*10602331699880%205891132094649=77875667856913 by norm_num)
  have h10 := dbl1 h9 (show 77875667856913*77875667856913*2%205891132094649=61867553113013 by norm_num)
  have h11 := dbl h10 (show 61867553113013*61867553113013%205891132094649=94560042199813 by norm_num)
  have h12 := dbl1 h11 (show 94560042199813*94560042199813*2%205891132094649=110075634106955 by norm_num)
  have h13 := dbl1 h12 (show 110075634106955*110075634106955*2%205891132094649=3023232927257 by norm_num)
  have h14 := dbl h13 (show 3023232927257*3023232927257%205891132094649=52907252560078 by norm_num)
  have h15 := dbl1 h14 (show 52907252560078*52907252560078*2%205891132094649=36958952524892 by norm_num)
  have h16 := dbl h15 (show 36958952524892*36958952524892%205891132094649=5146619418223 by norm_num)
  have h17 := dbl h16 (show 5146619418223*5146619418223%205891132094649=108649600204189 by norm_num)
  have h18 := dbl h17 (show 108649600204189*108649600204189%205891132094649=125012161964950 by norm_num)
  have h19 := dbl h18 (show 125012161964950*125012161964950%205891132094649=74260353795088 by norm_num)
  have h20 := dbl h19 (show 74260353795088*74260353795088%205891132094649=136865206173445 by norm_num)
  have h21 := dbl1 h20 (show 136865206173445*136865206173445*2%205891132094649=166613489831870 by norm_num)
  have h22 := dbl h21 (show 166613489831870*166613489831870%205891132094649=190943269556473 by norm_num)
  have h23 := dbl1 h22 (show 190943269556473*190943269556473*2%205891132094649=149339521883108 by norm_num)
  have h24 := dbl h23 (show 149339521883108*149339521883108%205891132094649=137514294043960 by norm_num)
  have h25 := dbl h24 (show 137514294043960*137514294043960%205891132094649=20370758986906 by norm_num)
  have h26 := dbl h25 (show 20370758986906*20370758986906%205891132094649=181103416399804 by norm_num)
  have h27 := dbl h26 (show 181103416399804*181103416399804%205891132094649=78195797250091 by norm_num)
  have h28 := dbl1 h27 (show 78195797250091*78195797250091*2%205891132094649=69814945847879 by norm_num)
  have h29 := dbl1 h28 (show 69814945847879*69814945847879*2%205891132094649=154804039589882 by norm_num)
  have h30 := dbl h29 (show 154804039589882*154804039589882%205891132094649=173023511980054 by norm_num)
  have h31 := dbl1 h30 (show 173023511980054*173023511980054*2%205891132094649=104323697565890 by norm_num)
  have h32 := dbl1 h31 (show 104323697565890*104323697565890*2%205891132094649=109360441915781 by norm_num)
  have h33 := dbl1 h32 (show 109360441915781*109360441915781*2%205891132094649=65672538254780 by norm_num)
  have h34 := dbl1 h33 (show 65672538254780*65672538254780*2%205891132094649=127641576101378 by norm_num)
  have h35 := dbl1 h34 (show 127641576101378*127641576101378*2%205891132094649=149326632978143 by norm_num)
  have h36 := dbl h35 (show 149326632978143*149326632978143%205891132094649=205511826000139 by norm_num)
  have h37 := dbl1 h36 (show 205511826000139*205511826000139*2%205891132094649=21923560747385 by norm_num)
  have h38 := dbl1 h37 (show 21923560747385*21923560747385*2%205891132094649=137977430710781 by norm_num)
  have h39 := dbl h38 (show 137977430710781*137977430710781%205891132094649=182434798204501 by norm_num)
  have h40 := dbl h39 (show 182434798204501*182434798204501%205891132094649=123609063151762 by norm_num)
  have h41 := dbl1 h40 (show 123609063151762*123609063151762*2%205891132094649=38527911320219 by norm_num)
  have h42 := dbl h41 (show 38527911320219*38527911320219%205891132094649=163405757343241 by norm_num)
  have h43 := dbl h42 (show 163405757343241*163405757343241%205891132094649=11542319127469 by norm_num)
  have h44 := dbl1 h43 (show 11542319127469*11542319127469*2%205891132094649=33670401061574 by norm_num)
  have h45 := dbl1 h44 (show 33670401061574*33670401061574*2%205891132094649=205891132094648 by norm_num)
  have h46 := dbl h45 (show 205891132094648*205891132094648%205891132094649=1 by norm_num)
  rwa [show ((((((((((((((((((((((((((((((((((((((((((((((1)*2+1)*2+1)*2+1)*2+1)*2)*2)*2+1)*2+1)*2)*2+1)*2)*2+1)*2+1)*2)*2+1)*2)*2)*2)*2)*2)*2+1)*2)*2+1)*2)*2)*2)*2)*2+1)*2+1)*2)*2+1)*2+1)*2+1)*2+1)*2+1)*2)*2+1)*2+1)*2)*2)*2+1)*2)*2)*2+1)*2+1)*2=137260754729766 by norm_num] at h46

private theorem start0 : 2^(92991385936850)%205891132094649=36338670060079 := by
  have h0 : 2^1%205891132094649=2 := by norm_num
  have h1 := dbl h0 (show 2*2%205891132094649=4 by norm_num)
  have h2 := dbl1 h1 (show 4*4*2%205891132094649=32 by norm_num)
  have h3 := dbl h2 (show 32*32%205891132094649=1024 by norm_num)
  have h4 := dbl1 h3 (show 1024*1024*2%205891132094649=2097152 by norm_num)
  have h5 := dbl h4 (show 2097152*2097152%205891132094649=4398046511104 by norm_num)
  have h6 := dbl h5 (show 4398046511104*4398046511104%205891132094649=160018753827826 by norm_num)
  have h7 := dbl1 h6 (show 160018753827826*160018753827826*2%205891132094649=151142039516873 by norm_num)
  have h8 := dbl h7 (show 151142039516873*151142039516873%205891132094649=104931167188279 by norm_num)
  have h9 := dbl h8 (show 104931167188279*104931167188279%205891132094649=169887148878697 by norm_num)
  have h10 := dbl1 h9 (show 169887148878697*169887148878697*2%205891132094649=18041318399690 by norm_num)
  have h11 := dbl h10 (show 18041318399690*18041318399690%205891132094649=21704044253689 by norm_num)
  have h12 := dbl h11 (show 21704044253689*21704044253689%205891132094649=2081407692025 by norm_num)
  have h13 := dbl1 h12 (show 2081407692025*2081407692025*2%205891132094649=73121247576623 by norm_num)
  have h14 := dbl1 h13 (show 73121247576623*73121247576623*2%205891132094649=27322990008047 by norm_num)
  have h15 := dbl h14 (show 27322990008047*27322990008047%205891132094649=199789375689640 by norm_num)
  have h16 := dbl h15 (show 199789375689640*199789375689640%205891132094649=75640926780262 by norm_num)
  have h17 := dbl1 h16 (show 75640926780262*75640926780262*2%205891132094649=146951045158601 by norm_num)
  have h18 := dbl1 h17 (show 146951045158601*146951045158601*2%205891132094649=25278142049963 by norm_num)
  have h19 := dbl1 h18 (show 25278142049963*25278142049963*2%205891132094649=147683564925545 by norm_num)
  have h20 := dbl1 h19 (show 147683564925545*147683564925545*2%205891132094649=6276557439161 by norm_num)
  have h21 := dbl1 h20 (show 6276557439161*6276557439161*2%205891132094649=199402145268842 by norm_num)
  have h22 := dbl h21 (show 199402145268842*199402145268842%205891132094649=51524348592235 by norm_num)
  have h23 := dbl1 h22 (show 51524348592235*51524348592235*2%205891132094649=116158539802514 by norm_num)
  have h24 := dbl h23 (show 116158539802514*116158539802514%205891132094649=171434521393630 by norm_num)
  have h25 := dbl h24 (show 171434521393630*171434521393630%205891132094649=61823058462985 by norm_num)
  have h26 := dbl h25 (show 61823058462985*61823058462985%205891132094649=123532903593934 by norm_num)
  have h27 := dbl h26 (show 123532903593934*123532903593934%205891132094649=200612863056316 by norm_num)
  have h28 := dbl1 h27 (show 200612863056316*200612863056316*2%205891132094649=69636010948115 by norm_num)
  have h29 := dbl1 h28 (show 69636010948115*69636010948115*2%205891132094649=156867033338312 by norm_num)
  have h30 := dbl h29 (show 156867033338312*156867033338312%205891132094649=144712492245214 by norm_num)
  have h31 := dbl1 h30 (show 144712492245214*144712492245214*2%205891132094649=116409640524263 by norm_num)
  have h32 := dbl h31 (show 116409640524263*116409640524263%205891132094649=67837746135412 by norm_num)
  have h33 := dbl1 h32 (show 67837746135412*67837746135412*2%205891132094649=34298358579362 by norm_num)
  have h34 := dbl h33 (show 34298358579362*34298358579362%205891132094649=201168938863462 by norm_num)
  have h35 := dbl h34 (show 201168938863462*201168938863462%205891132094649=120102989619931 by norm_num)
  have h36 := dbl h35 (show 120102989619931*120102989619931%205891132094649=152716980446320 by norm_num)
  have h37 := dbl1 h36 (show 152716980446320*152716980446320*2%205891132094649=28375113200198 by norm_num)
  have h38 := dbl1 h37 (show 28375113200198*28375113200198*2%205891132094649=97020645869939 by norm_num)
  have h39 := dbl1 h38 (show 97020645869939*97020645869939*2%205891132094649=76965188583776 by norm_num)
  have h40 := dbl1 h39 (show 76965188583776*76965188583776*2%205891132094649=85832954470607 by norm_num)
  have h41 := dbl h40 (show 85832954470607*85832954470607%205891132094649=182610635347573 by norm_num)
  have h42 := dbl1 h41 (show 182610635347573*182610635347573*2%205891132094649=93865032956384 by norm_num)
  have h43 := dbl h42 (show 93865032956384*93865032956384%205891132094649=121820457304657 by norm_num)
  have h44 := dbl h43 (show 121820457304657*121820457304657%205891132094649=72988135134229 by norm_num)
  have h45 := dbl1 h44 (show 72988135134229*72988135134229*2%205891132094649=1987008049298 by norm_num)
  have h46 := dbl h45 (show 1987008049298*1987008049298%205891132094649=36338670060079 by norm_num)
  rwa [show ((((((((((((((((((((((((((((((((((((((((((((((1)*2)*2+1)*2)*2+1)*2)*2)*2+1)*2)*2)*2+1)*2)*2)*2+1)*2+1)*2)*2)*2+1)*2+1)*2+1)*2+1)*2+1)*2)*2+1)*2)*2)*2)*2)*2+1)*2+1)*2)*2+1)*2)*2+1)*2)*2)*2)*2+1)*2+1)*2+1)*2+1)*2)*2+1)*2)*2)*2+1)*2=92991385936850 by norm_num] at h46

private theorem unit : 2^(54*2541865828329)%3^30=1 := by
  rw [show 54*2541865828329=137260754729766 by norm_num, show (3:ℕ)^30=205891132094649 by norm_num]
  exact unit0

private theorem start : 2^(716+54*1722062702521)%3^30=36338670060079 := by
  rw [show 716+54*1722062702521=92991385936850 by norm_num, show (3:ℕ)^30=205891132094649 by norm_num]
  exact start0

/-- Chinese remainder step, with the two large powers kept abstract. -/
private theorem crt (A U z : ℕ) (hA : A%3^30=36338670060079) (hU : U%3^30=1) :
    ∃ q, 6561*contact q+70247=2^65*(A*U^z) := by
  have r : (A*U^z)%3^30=36338670060079 := by
    rw [Nat.mul_mod, Nat.pow_mod, hU, one_pow, hA]
    norm_num
  refine ⟨(A*U^z)/3^30, ?_⟩
  generalize A*U^z=Y at r ⊢
  unfold contact
  omega

private theorem exponent (z : ℕ) :
    2048*2^(770+54*(1722062702521+2541865828329*z))=
      2^65*(2^(716+54*1722062702521)*(2^(54*2541865828329))^z) := by
  rw [← pow_mul, ← pow_add, ← pow_add, show (2048:ℕ)=2^11 by norm_num, ← pow_add]
  congr 1
  ring

/-- For every s = 1722062702521+2541865828329z some q matches. -/
theorem every (z : ℕ) : ∃ q, Matches q (1722062702521+2541865828329*z) := by
  obtain ⟨q,hq⟩:=crt _ _ z start unit
  exact ⟨q, by unfold Matches; rw [exponent, hq]⟩

/-- The family is the certified even ray 14 of the named direct images. -/
theorem on_ray14 (q : ℕ) : Row314RepriceLower.DirectImages (ray q) := by
  have e : ray q=280554874066+173946175488*(104184014494665343367+590295810358705651712*q) := by
    unfold ray
    omega
  rw [e]
  exact .ray14 _

/-- So every caller of the family is in the actual Shield, for any label R. -/
theorem in_shield {R : ℕ → Prop} (q : ℕ) : Row314CarrySixShield.Shield R (ray q) :=
  Row314CarrySixShield.direct (on_ray14 q)

/-- Packaged: an actual Shield caller on ray 14 whose contact matches the exponent 9s has its comparison
equal to the named original comparison at c (9s), under the original 224 Below at B (9s). -/
theorem named_callback {R P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {q s : ℕ}
    (m : Matches q s) (below : TriplingAgreementBelowWith W P (B (9*s))) :
    Row314CarrySixShield.Shield R (ray q) ∧ Row314RepriceLower.DirectImages (ray q) ∧
      ((P (ray q) ↔ P (9*ray q-1)) ↔ (P (c (9*s)) ↔ P (9*c (9*s)-1))) :=
  ⟨in_shield q, on_ray14 q, shield_iff_named inv m below⟩

#print axioms contacts
#print axioms shield_link
#print axioms shield_iff_edge
#print axioms shield_iff_named
#print axioms sizes
#print axioms every
#print axioms on_ray14
#print axioms in_shield
#print axioms named_callback
end CollatzConjecture.Row314Ray14MersenneEdge
