import Collatz.Community.Ledger.PairedDistortion
import Collatz.Community.Ledger.PairedJointOrder

/-!
## A binomial recurrence for visits to dyadic intervals

Each low-weight word whose endpoint is still in the segment advances
to a distinct visit in the smaller interval. Every high-weight word is
charged only once, since the original visits are distinct.
-/
namespace CollatzConjecture.PairedPacking
open Finset
set_option maxHeartbeats 800000

def visits (x N k : ℕ) := ((range N).filter (fun i => shortcutStep^[i] x < 2^k)).card

private theorem block_boundary (k y m : ℕ) (h : y<2^k*m) :
    shortcutStep^[k] y < 3^shortcutOddCount k y*m := by
  induction k generalizing y m with
  | zero => simpa [shortcutOddCount] using h
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc] at h
    rw [Function.iterate_succ_apply,shortcutOddCount,pow_add,
        Nat.mul_assoc]
    apply ih
    unfold shortcutStep
    split <;> simp only [pow_zero,pow_one,one_mul] <;>
      first | rw [Nat.mul_left_comm _ 3]; omega | omega

theorem pack_raw {x N : ℕ}
    (inj : Set.InjOn (fun i : ℕ => shortcutStep^[i] x) (range N))
    (k l w : ℕ) (cut : 3^w ≤ 2^l) :
    visits x N k ≤ k + visits x N l +
      ((range (2^k)).filter fun y => w < shortcutOddCount k y).card := by
  let A := (range N).filter fun i => shortcutStep^[i] x < 2^k
  let L := A.filter fun i => k+i<N ∧ shortcutOddCount k (shortcutStep^[i] x)≤w
  let H := A.filter fun i => w < shortcutOddCount k (shortcutStep^[i] x)
  have cov : A ⊆ Ico (N-k) N ∪ L ∪ H := by
    intro i hi
    have a := mem_range.mp (mem_filter.mp hi).1
    by_cases h : w < shortcutOddCount k (shortcutStep^[i] x)
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi,h⟩))
    apply mem_union.mpr
    apply Or.inl
    by_cases b : k+i<N
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi,b,Nat.le_of_not_gt h⟩))
    exact mem_union.mpr (.inl (mem_Ico.mpr ⟨by omega,a⟩))
  have last : (Ico (N-k) N).card ≤ k := by rw [Nat.card_Ico]; omega
  have low : L.card ≤ visits x N l := by
    unfold visits
    apply card_le_card_of_injOn (fun i => k+i)
    · intro i hi
      obtain ⟨ha,sz,j⟩ := mem_filter.mp hi
      apply mem_filter.mpr
      refine ⟨mem_range.mpr sz,?_⟩
      rw [Function.iterate_add_apply]
      have b := block_boundary k (shortcutStep^[i] x) 1
        (by simpa using (mem_filter.mp ha).2)
      rw [Nat.mul_one] at b
      exact b.trans_le ((Nat.pow_le_pow_right (by decide) j).trans cut)
    intro i _ j _ e
    exact Nat.add_left_cancel e
  have high : H.card ≤ ((range (2^k)).filter fun y => w < shortcutOddCount k y).card := by
    apply card_le_card_of_injOn (fun i => shortcutStep^[i] x)
    · intro i hi
      obtain ⟨ha,j⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp ha).2,j⟩
    intro i hi j hj e
    exact inj (mem_filter.mp (mem_filter.mp hi).1).1 (mem_filter.mp (mem_filter.mp hj).1).1 e
  exact (card_le_card cov).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add last low)) high))

#print axioms pack_raw
end CollatzConjecture.PairedPacking


namespace CollatzConjecture.PairedPacking

/-- The existing dyadic moment identity at a polynomial indeterminate
    gives the exact count for each possible number of odd steps. -/
theorem layer_card (k j : ℕ) :
    ((Finset.range (2^k)).filter fun y => shortcutOddCount k y = j).card = Nat.choose k j := by
  have g := sum_shortcutOddCount_pow_dyadic (Polynomial.X : Polynomial ℕ) k 1
  rw [Nat.mul_one, one_smul, add_comm 1] at g
  have h := congrArg (fun p : Polynomial ℕ => p.coeff j) g
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
    Polynomial.coeff_X_add_one_pow, Nat.cast_id] at h
  rw [Finset.card_filter]
  simpa only [eq_comm] using h

theorem tail_card (k w : ℕ) :
    ((Finset.range (2^k)).filter fun y => w < shortcutOddCount k y).card =
      ∑ j ∈ (Finset.range (k+1)).filter (fun j => w < j), Nat.choose k j := by
  have m : Set.MapsTo (shortcutOddCount k)
      ↑((Finset.range (2^k)).filter fun y => w < shortcutOddCount k y)
      ↑((Finset.range (k+1)).filter fun j => w < j) := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (shortcutOddCount_le k y)), (Finset.mem_filter.mp hy).2⟩
  rw [Finset.card_eq_sum_card_fiberwise m]
  refine Finset.sum_congr rfl fun j hj => ?_
  have up := (Finset.mem_filter.mp hj).2
  rw [← layer_card]
  congr 1
  ext y
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [h.2]; exact up⟩,h.2⟩⟩

/-- Descend the binomial row from the top, stopping at the cutoff.
    Each update requires only multiplication and an exact division. -/
private def tailGo (k w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, c => if w ≤ i then c + tailGo k w i (c*(i+1)/(k-i)) else 0

def fastTail (k w : ℕ) : ℕ := tailGo k w k 1

private theorem tailGo_correct (k w i : ℕ) (le : i ≤ k) :
    tailGo k w i (Nat.choose k i) =
      ∑ j ∈ Finset.range (i+1), if w < j then Nat.choose k j else 0 := by
  induction i with
  | zero => simp [tailGo]
  | succ i ih =>
    rw [tailGo, Finset.sum_range_succ]
    by_cases e : w ≤ i
    · rw [ite_eq_left e, ite_eq_left (Nat.lt_succ_of_le e), Nat.choose_succ_right_eq,
        Nat.mul_div_cancel _ (by omega), ih (by omega), Nat.add_comm]
    rw [ite_eq_right e, ite_eq_right (show ¬w < i+1 by omega), Nat.add_zero]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have := Finset.mem_range.mp hj
    exact ite_eq_right (by omega)

theorem tail_fast (k w : ℕ) :
    ((Finset.range (2^k)).filter fun y => w < shortcutOddCount k y).card = fastTail k w := by
  rw [tail_card, Finset.sum_filter]
  simpa only [fastTail, Nat.choose_self] using (tailGo_correct k w k le_rfl).symm

#print axioms tail_card
#print axioms tail_fast
end CollatzConjecture.PairedPacking


/-!
# Reciprocal mass from a finite visit table and analytic tail

Cap each reciprocal at 2^(-k). Raising the cap to 2^(1-k) costs
at most one unit of 2^(-k) for each visit below 2^k. At large k the
count has a geometric bound plus the k steps leaving the prefix.
-/
namespace CollatzConjecture.PairedPacking
open Finset PairedDistortion
local notation "T" => shortcutStep
set_option maxHeartbeats 3000000


theorem packing_visits {x N : ℕ} (pos : 0<x)
    (inj : Set.InjOn (fun i : ℕ => T^[i] x) (Finset.range N)) (k : ℕ) :
    25*visits x N k*64^k ≤ 32*125^k + 25*k*64^k := by
  let S := (range (N-k)).filter fun i => T^[i] x < 2^k
  have p {i} (h : i∈S) : k+i<N := by
    have := mem_range.mp (mem_filter.mp h).1
    omega
  have bound : 25*S.card*64^k ≤ 32*125^k := by
    apply moment_count_on (f:=fun i => T^[i] x) k
    · exact fun i h => (mem_filter.mp h).2
    · exact fun i h => shortcutIterate_pos (shortcutIterate_pos pos i) _
    intro i h j g e
    have a : k+i=k+j := inj (mem_range.mpr (p h)) (mem_range.mpr (p g))
      (by dsimp; rw [Function.iterate_add_apply,Function.iterate_add_apply]; exact e)
    omega
  have c : ((range N).filter fun i => T^[i] x<2^k).card ≤ S.card+k := by
    apply le_trans _ (show S.card+(Ico (N-k) N).card≤S.card+k by rw [Nat.card_Ico]; omega)
    apply le_trans _ (Finset.card_union_le _ _)
    apply card_le_card
    intro i h
    obtain ⟨hi,u⟩ := mem_filter.mp h
    rw [Finset.mem_union,Finset.mem_Ico]
    by_cases o : i<N-k
    · exact .inl (mem_filter.mpr ⟨mem_range.mpr o,u⟩)
    exact .inr ⟨le_of_not_gt o,mem_range.mp hi⟩
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 25 c)).trans
  rw [Nat.mul_add,Nat.add_mul]
  exact Nat.add_le_add_right bound _

private theorem hmScale {n k : ℕ} (h : 25*n*64^k ≤ 32*125^k+25*k*64^k) :
    (n:ℚ)/2^k ≤ (32/25)*((125:ℚ)/128)^k + (k:ℚ)/2^k := by
  rw [←sub_le_iff_le_add,←sub_div,div_pow,←mul_div_assoc,
    div_le_div_iff₀ (pow_pos (by decide) _) (pow_pos (by decide) _)]
  have a : 25*(n:ℚ)*64^k ≤ 32*(125:ℚ)^k+25*(k:ℚ)*64^k := by exact_mod_cast h
  rw [show (128:ℚ)=64*2 by norm_num,mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by decide) _)

private def hmCost (b : ℚ) (k : ℕ) : ℚ :=
  54*(125/128)^k+b*(k+2:ℚ)/2^k

private theorem hmSum {x N a : ℕ} {b : ℚ} (pb : 0≤b) (pos : 0<x)
    (cnt : ∀ k : ℕ, (((range N).filter fun i => T^[i] x<2^k).card:ℚ)/2^k ≤
      (32/25)*((125:ℚ)/128)^k + b*k/2^k) :
    (∑ i ∈ range N, (1:ℚ)/(T^[i] x:ℚ)) ≤
      (∑ k ∈ range (a+1), (visits x N k:ℚ)/2^k) + hmCost b a := by
  let f (k i : ℕ) := min ((1:ℚ)/(T^[i] x:ℚ)) (1/2^k)
  let F (k : ℕ) := ∑ i ∈ range N, f k i
  have start : (∑ i ∈ range N, (1:ℚ)/(T^[i] x:ℚ)) = F 0 := by
    refine sum_congr rfl fun i h => ?_
    exact (min_eq_left (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (show 2^0 ≤ T^[i] x from shortcutIterate_pos pos i)))).symm
  have inc (k : ℕ) : F k ≤ F (k+1) +
      (((range N).filter fun i => T^[i] x<2^(k+1)).card:ℚ)/2^(k+1) := by
    have p (i) (_hi : i∈range N) : f k i ≤ f (k+1) i +
        if T^[i] x<2^(k+1) then (1:ℚ)/2^(k+1) else 0 := by
      unfold f
      split
      · rename_i e
        have h := shortcutIterate_pos pos i
        rw [min_eq_right (one_div_le_one_div_of_le
          (by exact_mod_cast h : (0:ℚ)<(T^[i] x:ℚ)) (by exact_mod_cast e.le : (T^[i] x:ℚ)≤2^(k+1))),
          ←add_div,show (1:ℚ)+1=2 by norm_num,pow_succ' _ k,div_mul_eq_div_div,div_self (by norm_num)]
        exact min_le_right _ _
      rename_i e
      rw [add_zero,min_eq_left (one_div_le_one_div_of_le (by positivity : (0:ℚ)<2^(k+1))
        (by exact_mod_cast le_of_not_gt e : (2:ℚ)^(k+1)≤(T^[i] x:ℚ)))]
      exact min_le_left _ _
    have h := sum_le_sum p
    rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one] at h
    exact h
  have tail (k : ℕ) : a≤k → F a + hmCost b k ≤ F k + hmCost b a := by
    intro h
    induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      have v := cnt (k+1)
      have d : b*((k+1:ℕ):ℚ)/2^(k+1)+hmCost b (k+1) ≤
          hmCost b k - (32/25)*((125:ℚ)/128)^(k+1) := by
        unfold hmCost
        rw [Nat.cast_add,Nat.cast_one,pow_succ,pow_succ]
        have t := pow_nonneg (by norm_num : (0:ℚ)≤125/128) k
        simp only [div_mul_eq_div_div,mul_add,add_div,mul_one,mul_two b]
        linarith only [t]
      linarith only [v,d,ih,inc k]
  let L := a + ∑ i ∈ range N, T^[i] x
  have all : ((range N).filter fun i => T^[i] x<2^L) = range N := by
    apply filter_true_of_mem
    intro i h
    exact lt_of_le_of_lt ((single_le_sum (f:=fun i => T^[i] x)
      (fun i _ => Nat.zero_le _) h).trans (Nat.le_add_left _ a)) Nat.lt_two_pow_self
  have last : F L ≤ hmCost b L := by
    have u := cnt L
    rw [all] at u
    have t := pow_nonneg (by norm_num : (0:ℚ)≤125/128) L
    calc
      F L ≤ ∑ _i ∈ range N, (1:ℚ)/2^L := sum_le_sum fun _ _ => min_le_right _ _
      _ = ((range N).card:ℚ)/2^L := by rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
      _ ≤ _ := by
        have g := div_nonneg (mul_nonneg pb (show (0:ℚ)≤2 by norm_num))
          (pow_pos (by decide : (0:ℚ)<2) L).le
        unfold hmCost
        rw [mul_add b,add_div]
        linarith only [t,u,g]
  have front (k : ℕ) : F 0 ≤ (∑ j ∈ range (k+1), (visits x N j:ℚ)/2^j) + F k := by
    induction k with
    | zero => exact le_add_of_nonneg_left (sum_nonneg fun i _ => by positivity)
    | succ k ih =>
      rw [sum_range_succ]
      unfold visits at *
      linarith only [ih,inc k]
  rw [start]
  linarith only [front a,last,tail L (Nat.le_add_right _ _)]

theorem packing_of_visits {x N M : ℕ} {c : ℚ} (pos : 0<x)
    (cnt : ∀ k, 25*visits x N k*64^k ≤ 32*125^k + 25*k*64^k)
    (small : (∑ k ∈ range (M+1), (visits x N k:ℚ)/2^k) ≤ c) :
    (∑ i ∈ range N, (1:ℚ)/(T^[i] x:ℚ)) ≤
      c + 54*((125:ℚ)/128)^M + (M+2:ℚ)/2^M := by
  have h := hmSum (N:=N) (a:=M) (b:=1) (by norm_num) pos (by
    intro k
    rw [one_mul]
    exact hmScale (cnt k))
  rw [hmCost,one_mul] at h
  linarith only [small,h]

theorem packing {x N M : ℕ} {c : ℚ} (pos : 0<x)
    (inj : Set.InjOn (fun i : ℕ => T^[i] x) (Finset.range N))
    (small : (∑ k ∈ range (M+1), (visits x N k:ℚ)/2^k) ≤ c) :
    (∑ i ∈ range N, (1:ℚ)/(T^[i] x:ℚ)) ≤
      c + 54*((125:ℚ)/128)^M + (M+2:ℚ)/2^M :=
  packing_of_visits pos (packing_visits pos inj) small

#print axioms packing_visits
#print axioms packing_of_visits
#print axioms packing
end CollatzConjecture.PairedPacking


namespace CollatzConjecture.PairedPacking
open Finset


set_option maxRecDepth 45000
set_option maxHeartbeats 6000000

private def weights : List ℕ := [
  0,0,0,
  0,0,0,
  0,0,0,
  0,0,0,
  0,0,0,
  0,0,0,
  0,0,0,
  0,0,0,
  0,0,0,
  0,0,0,
  0,0,0,
  0,0,0,
  0,0,0,
  0,0,0,
  0,0,0,
  0,0,0,
  0,0,0,
  0,0,0,
  0,0,0,
  0,0,0,
  0,83214920995151889,212105150415113907,
  410207250809879282,764965042123185920,1620035720069663763,
  2932806542900953585,5294635573015041054,10970337662526094458,
  21022879671799443011,45456066602772935929,83149006631500108856,
  150223939332768271033,312748496516693358258,563192899055135107580,
  1010806897142727694477,2092291365071683328041,3998329534123280028730,
  8650653245866814651860,15849743896844282601443,28593467382097033965328,
  59607683119717019129177,107546224098445681015547,192754798003430062004492,
  399560321369332596110416,762523699039234453283395,1651619659302542434695707,
  3030959757690012677177556,5461818296262503455108229,11399786065886392639214930,
  20601860428663690217286730,36881802611509907533968331,76546081814576732126746973,
  137950892673941779965769986,246981661300434825668440871,511974175694014880562287750,
  977202002168787506511867265,2117266184575584754509547590,3887943394717030282835240608,
  7007977717233356860664377273,14634782167627720042315311853,26468361520922508261714443314,
  47392019408345921547802429875,98419181226014828358741302843,187707707258249173851824852284,
  407120900214750976568438214479,748554722672497101719842125665,1348078838286675549618076491461,
  2817820664165774568345549184804,5102674941974075344680570792918,9127885360283322498139292202209,
  18973533948821257466660010437760,34265297280034486562152715112957,61289150866881424568442037910163,
  127248184718683320646372038660497,242710260389375959662029531925998,526485120973636759879223108301204,
  968393560204562753238023360337301,1744393590042277065411452416545132,3647469883698462789717448885839921,
  6608340648434163684672681884216567,11823296273374319389379274723160598,24586208683189992694230366651635148,
  46867084681775163110508682254725565,101750641739893108413734399759702565,187347262906426639722235782241310946,
  337227110003019637248689432085540203,705652369729431014621612336133541354,1279740202262505101895991026771211055,
  2287861866581575635760948697297767229,4761041794848907574210180822025399451,8611534840324980603574166075284242766,
  15391794258223000592673187012251884951,31993911701119415561104925775240259820,60989999851061541571731432360684459917,
  132415076813594274962537222007441507356,243863699913665776372537687868430968940,439049738547054518773501122882819452149,
  918923411687644052723778613307811783679,1667077657451194711352060686537619768522,2980836537290713617842764570521361565787,
  6204837234285085081026883604203566428064,11822713462295668639580686716848604364801,25687025453830273991567821580146659663888,
  47346980706210945019065586324543108787160,85190052573761055183834031021471988509649,178409822097143840921067014814922619421827,
  323927648441671353803079531064615143096438,578818052372180586923103999070120112370743,1205579228161767040268836366936856582690188,
  2183205436875912619725270267607509110337890,3899839171121381397132679619339287744211443,8113726042775033238327763038773307519463003,
  15459967619136890072943121352529574088823212,33588034204539205716300441706084065949935698,61918421933727135321854373966025869800726717,
  111429681101718319420165371903742033652763082,233396485666961162125139086934437559260516695,423860510868445681895362124851935637362180765,
  757514269303526543548236924781892863802610678,1578078160735239122801016298876993427028160546,3005766521077400191636239143904920779210078095,
  6534478554381759301448150524525381431589614529,12054820462368625695670178429537416276480701796,21682447482738473197113395868406967399379684421,
  45438630403230455341994613900319336717549194282,82575423508863087596525030846688475047419426240,147491975873662189493773434462374220649448024833,
  307415621135660891794151039645761384566098569049,585160721541298970103008740671075492341808091018,1272650798543788997873996936132953002592745513140,
  2349181789590141009620907804790920587274591752415,4223131637916577325882759365752788977038076919970,8854129951364241941376489789101063347465388847409,
  16100496649850958484193157632043375564703868635265,28742549618231499761497794438881644014391718694208,59935342613498566960509544023153784069347652956082,
  108710188463759990316581409769257814223531380254855,193986564690207320557887201511906151077167849929052,404077648067186511452895741244902969088320849742165,
  769154307249874039924839695437107502992059574178150,1672610114094627825881325439016205880621263992303167,3087546098242916826279271634831366819719104368048521,
  5551593326163290826908609051594064796187877976320444,11640104466732864176421049377328919341765620887377466,21169025263592127357620487360751741842039992481182427,
  37797928300911947796757706410677086361343438455235704,78826424715204613755581214679343770011273365601838995,150007739479643690281632061294175376843849112662215400,
  326387278363992555025628740475756656467017968332196805,602847400028331770037427697320906678288076426490547627,1083487826760672643506648292031160673500727252318000260,
  2272701937987463514090624621540011549919861301749619630,4135448332104009661666940482776095333597215123260150979,7380508516068442886509727204732349506830908604896688936,
  15398016137554253328153708215545606932342102440170783755,27948229923112468364914241697851580277505744985931099199,49854896936794348414268966874771610268536703209204062448,
  103903970745432909493910324807425478559991540324125525638,197726128099863937605074028123701392789622109273948726631,430149841421101508472500576770834660698217156322274487903,
  794491317262145527168967048905218185192271115369460031048,1428188741251024955608309676468088180032329916349214398249,2995842119447385607611731156204687604449429624825307584884,
  5451694519925359199271355880595423596307234199978347968321,9731345454700813492494566393891717783206940718908043376354,20304067632719424736519654801625162404415064469288908136735,
  38630641829602690166292274455254280294184500923353266473601,84082716364752724925812775440283987111584300334839995972698,155383233460640783251574522840567469551364763528348011668397,
  279211431103350769005481965177814665064978551677731381853352,585902096074239245347315829980433750172486764660985180563031,1066707581573678558230280908488789821600675061851300196675039,
  1903286219247492296907536645636880132811237578035954798066756,3972534455048164424698247603141837128882427946235190065427554,7214576984006482971238466820411764049838507872782915051435321,
  12865839483817933110826918287857906224607771225804518699610717,26826041352355437952948831965833702542355166460543486328063195,51037237998836659573334792669069081410641008823612486695543338,
  111068233119445424486222349814655015753383531654440487380050129,205244102939178297249272290453021267696680565954585200109125426,368870539743382201156219038452573320655603972200248004311205074,
  774053747929614762533613894672136102945991413004384633745212514,1409323364847192026604854523722027455325910125013942137019776494,2515033780300190886898160762359861329643068907150169682430960751,
  5249626902687198188437589983212622953860331869141214322791088266,9986095763522808027092192010822586799087127044437237865860238957,21742135808211815734325120322345729977776973740089365556576264944,
  40196586175641135819376882818914227093443330107510432340215628892,72217384503121073964504097795917264763352519903700522656757731653,151593620206470204759880951229035960814214661847672098044379503453,
  276124848938079095985492221210958829400997852024252007944240514964,492575927180683854122125618172842801847680956704609925311698792055,1028476122728076624604442805078600483260526011042619157021114316508,
  1868759442479725804477743095578738647770553563646686079499285696902,3331743850671534852113941954985339621543397646375312318990265840023,6949530956670359625212121581197339788806695750964540267942014432119,
  13218961364641793908916133104795122158290187710030738404357704516130,28775681878706416357999829768975557151742251437938624572213695065158,53197015878152573468461068555773007411647172873368357516691175768963,
  95589288977096011267256812235083461208100523959048241185944449665444
  ]
private def bands : List (ℕ × ℕ) := [
  (0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),
  (0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),
  (0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),
  (0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),
  (0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),
  (0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),
  (0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),
  (0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),
  (0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(59, 37),(61, 38),
  (62, 39),(62, 39),(64, 40),(65, 41),(65, 41),(67, 42),(67, 42),
  (69, 43),(70, 44),(70, 44),(72, 45),(73, 46),(73, 46),(75, 47),
  (75, 47),(77, 48),(78, 49),(78, 49),(80, 50),(81, 51),(81, 51),
  (83, 52),(83, 52),(85, 53),(86, 54),(86, 54),(88, 55),(89, 56),
  (89, 56),(91, 57),(92, 58),(92, 58),(94, 59),(94, 59),(96, 60),
  (97, 61),(97, 61),(99, 62),(100, 63),(100, 63),(102, 64),(102, 64),
  (104, 65),(105, 66),(105, 66),(107, 67),(108, 68),(108, 68),(110, 69),
  (111, 70),(111, 70),(113, 71),(113, 71),(115, 72),(116, 73),(116, 73),
  (118, 74),(119, 75),(119, 75),(121, 76),(121, 76),(123, 77),(124, 78),
  (124, 78),(126, 79),(127, 80),(127, 80),(129, 81),(130, 82),(130, 82),
  (132, 83),(132, 83),(134, 84),(135, 85),(135, 85),(137, 86),(138, 87),
  (138, 87),(140, 88),(140, 88),(142, 89),(143, 90),(143, 90),(145, 91),
  (146, 92),(146, 92),(148, 93),(149, 94),(149, 94),(151, 95),(151, 95),
  (153, 96),(154, 97),(154, 97),(156, 98),(157, 99),(157, 99),(159, 100),
  (159, 100),(161, 101),(162, 102),(162, 102),(164, 103),(165, 104),(165, 104),
  (167, 105),(167, 105),(169, 106),(170, 107),(170, 107),(172, 108),(173, 109),
  (173, 109),(175, 110),(176, 111),(176, 111),(178, 112),(178, 112),(180, 113),
  (181, 114),(181, 114),(183, 115),(184, 116),(184, 116),(186, 117),(186, 117),
  (188, 118),(189, 119),(189, 119),(191, 120),(192, 121),(192, 121),(194, 122),
  (195, 123),(195, 123),(197, 124),(197, 124),(199, 125),(200, 126),(200, 126),
  (202, 127),(203, 128),(203, 128),(205, 129),(205, 129),(207, 130),(208, 131),
  (208, 131),(210, 132),(211, 133),(211, 133),(213, 134),(214, 135),(214, 135),
  (216, 136),(216, 136),(218, 137),(219, 138),(219, 138),(221, 139),(222, 140),
  (222, 140),(224, 141),(224, 141),(226, 142),(227, 143),(227, 143),(229, 144),
  (230, 145),(230, 145),(232, 146),(233, 147),(233, 147),(235, 148),(235, 148),
  (237, 149),(238, 150),(238, 150)
  ]
private def cap (k : ℕ) : ℕ := weights.getD k 0
private def lowCut (k : ℕ) : ℕ := (bands.getD k (0,0)).1
private def odds (k : ℕ) : ℕ := (bands.getD k (0,0)).2

private def ok (k : ℕ) : Bool := decide (lowCut k < k) &&
    decide (3^odds k ≤ 2^lowCut k) &&
    decide (k + cap (lowCut k) + fastTail k (odds k) ≤ cap k)

private def scan : ℕ → Bool
  | 0 => true
  | n+1 => ok (n+61) && scan n

private def total : ℕ → ℕ
  | 0 => cap 0
  | n+1 => 2*total n + cap (n+1)

private theorem scanned : scan 180 = true := by decide +kernel
private theorem summed : 10*total 240 < 13*2^240 := by decide +kernel

private theorem safe {k n : ℕ} (h : scan n = true) (a : 60<k) (b : k≤60+n) :
    lowCut k < k ∧ 3^odds k ≤ 2^lowCut k ∧
      k + cap (lowCut k) + fastTail k (odds k) ≤ cap k := by
  have m : ok k = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [scan,Bool.and_eq_true] at h
      by_cases z : k=n+61
      · rw [z]; exact h.1
      exact ih h.2 (by omega)
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at m
  exact ⟨m.1.1,m.1.2,m.2⟩


private theorem visits_cap {x N : ℕ} (inj : Set.InjOn (fun i : ℕ => shortcutStep^[i] x) (range N))
    (low : ∀ i, i<N → 2^60 ≤ shortcutStep^[i] x)
    (k : ℕ) (small : k≤240) : visits x N k ≤ cap k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases high : 60<k
    · obtain ⟨a,t,h⟩ := safe scanned high (by omega)
      have g := pack_raw inj k (lowCut k) (odds k) t
      rw [tail_fast] at g
      exact g.trans ((Nat.add_le_add_right (Nat.add_le_add_left (ih _ a (a.le.trans small)) _) _).trans h)
    unfold visits
    rw [show ((range N).filter (fun i => shortcutStep^[i] x < 2^k)) = ∅ by
      apply eq_empty_of_forall_notMem
      intro i h
      obtain ⟨p,t⟩ := mem_filter.mp h
      exact (not_lt.mpr ((Nat.pow_le_pow_right (by decide : 0<2) (by omega : k≤60)).trans
        (low _ (mem_range.mp p)))) t]
    simp

private theorem weight_total (k : ℕ) :
    (∑ j ∈ range (k+1), (cap j:ℚ)/2^j) = (total k:ℚ)/2^k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [sum_range_succ,ih,total,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_div,pow_succ']
    rw [mul_div_mul_left _ _ (by norm_num : (2:ℚ) ≠ 0)]

theorem prefix60 {x N : ℕ} (pos : 0<x)
    (inj : Set.InjOn (fun i : ℕ => shortcutStep^[i] x) (range N))
    (low : ∀ i, i<N → 2^60 ≤ shortcutStep^[i] x) :
    (∑ i ∈ range N, (1:ℚ)/(shortcutStep^[i] x:ℚ)) ≤ 3/2 := by
  have h : (∑ k ∈ range (240+1), (visits x N k:ℚ)/2^k) ≤ 13/10 := by
    apply le_trans _ (show (∑ k ∈ range (240+1), (cap k:ℚ)/2^k) ≤ 13/10 from ?_)
    · apply sum_le_sum
      intro i hi
      exact div_le_div_of_nonneg_right (by exact_mod_cast visits_cap inj low i (Nat.le_of_lt_succ (mem_range.mp hi))) (by positivity)
    rw [weight_total,div_le_div_iff₀ (by positivity) (by norm_num),mul_comm _ 10]
    exact_mod_cast summed.le
  exact (packing pos inj h).trans (by norm_num)

#print axioms prefix60
end CollatzConjecture.PairedPacking


/-!
# Paying at the center using the actual sum of a finite prefix

A local correction that vanishes for high, simple prefixes. In this
test we do not assume absence of cycles or divergence.
-/
namespace CollatzConjecture.PairedLocal
open PairedOrbitCover PairedDistortion Function
local notation "T" => shortcutStep
local notation "S" => shortcutSlope
set_option maxHeartbeats 4000000
variable {x i j b p q : ℕ}

def loss (x i : ℕ) : ℚ :=
  (∑ k ∈ Finset.range i, (1:ℚ)/(T^[k] x:ℚ))/3

private theorem cost_step {y : ℕ} {s : ℚ} (o : 0<y) (p : 0 ≤ s)
    (h : s+1/(y:ℚ)/3 ≤ 1) :
    2*(T y:ℚ)*(1-(s+1/(y:ℚ)/3)) ≤ (S 1 y:ℚ)*y*(1-s) := by
  have e : 6 * T y ≤ S 1 y * (3*y+1) := by
    simp only [shortcutStep,shortcutSlope,mul_one]
    split <;> omega
  have t : 6 * (T y:ℚ) ≤ (S 1 y:ℚ)*(3*y+1) := by exact_mod_cast e
  have c : 2*(T y:ℚ) ≤ (S 1 y:ℚ)*(y+1/3) := by linarith
  apply (mul_le_mul_of_nonneg_right c (sub_nonneg.mpr h)).trans
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have r : (y:ℚ)*(1/(y:ℚ))=1 := mul_div_cancel₀ _ (by positivity)
  have g : 0 ≤ (1:ℚ)/y := by positivity
  linarith only [p,g,r]

theorem paid_ratio (o : 0<x) (h : loss x i ≤ 1) :
    (2:ℚ)^i*(T^[i] x:ℚ)*(1-loss x i) ≤ (S i x:ℚ)*x := by
  induction i with
  | zero => simp [loss,shortcutSlope]
  | succ i ih =>
    let y := T^[i] x
    have e : loss x (i+1) = loss x i + 1/(y:ℚ)/3 := by
      unfold loss y; rw [Finset.sum_range_succ,add_div]
    rw [e] at h ⊢
    have n : 0 ≤ loss x i := by unfold loss; positivity
    have c := cost_step (shortcutIterate_pos o i) n h
    have g := ih ((le_add_of_nonneg_right (by positivity)).trans h)
    rw [iterate_succ_apply',shortcutSlope_add i 1 x,Nat.cast_mul]
    calc
      _ = (2:ℚ)^i*(2*(T y:ℚ)*(1-(loss x i+1/(y:ℚ)/3))) := by unfold y; ring
      _ ≤ (2:ℚ)^i*((S 1 y:ℚ)*y*(1-loss x i)) :=
        mul_le_mul_of_nonneg_left c (by positivity)
      _ = (S 1 y:ℚ)*((2:ℚ)^i*y*(1-loss x i)) := by ring
      _ ≤ (S 1 y:ℚ)*((S i x:ℚ)*x) :=
        mul_le_mul_of_nonneg_left g (by positivity)
      _ = _ := by unfold y; ring

private theorem identify (k : 0<p) (h : Samples x p i j b) :
    T^[i] x=T^[j] (B p) ∧ S i x*2^j=S j (B p)*(2^63*b) := by
  have t (u : ℕ) (r : u=1 ∨ u=2) :
      T^[i] x+S i x*2^j*u=T^[j] (B p)+S j (B p)*(2^63*b)*u := by
    have g := h (2^j*u) (by rcases r with rfl|rfl; simp; exact .inr rfl)
    have e : B (p+b*(2^j*u)) = B p+2^j*((2^63*b)*u) := by
      unfold B
      rw [Nat.mul_add,show 2^63*(b*(2^j*u))=2^j*((2^63*b)*u) by ring]
      omega
    rw [e,shortcutIterate_add_pow,shortcutIterate_add_pow] at g
    simpa only [Nat.mul_assoc] using g
  have := t 1 (.inl rfl)
  have z := t 2 (.inr rfl)
  omega

theorem sample_cost (o : 0<x) (pos : 0<p) (h : Samples x p i j b)
    (e : loss x i ≤ 1) :
    (B p:ℚ)*2^i*(1-loss x i) ≤ (2:ℚ)^63*b*x := by
  obtain ⟨r,s⟩ := identify pos h
  have c := paid_ratio o e
  rw [r] at c
  have a : (S j (B p):ℚ)*B p ≤ (2:ℚ)^j*T^[j] (B p) := by
    exact_mod_cast shortcutSlope_mul_le_shortcutIterate j (B p)
  have w : (S i x:ℚ)*2^j=(S j (B p):ℚ)*(2^63*b) := by exact_mod_cast s
  have z : 0<(S j (B p):ℚ) := by exact_mod_cast shortcutSlope_pos j (B p)
  apply le_of_mul_le_mul_left _ z
  calc
    _ = ((S j (B p):ℚ)*B p)*2^i*(1-loss x i) := by ring
    _ ≤ ((2:ℚ)^j*T^[j] (B p))*2^i*(1-loss x i) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (by positivity))
        (sub_nonneg.mpr e)
    _ = (2:ℚ)^j*(2^i*T^[j] (B p)*(1-loss x i)) := by ring
    _ ≤ (2:ℚ)^j*((S i x:ℚ)*x) := mul_le_mul_of_nonneg_left c (by positivity)
    _ = (S i x:ℚ)*2^j*x := by ring
    _ = _ := by rw [w]; ring

theorem recover_budget (o : 0<x) (pos : 0<p) (h : Samples x p i j b)
    {d : ℚ} (bound : loss x i ≤ d)
    (l : (2:ℚ)^63*b*x < (B q:ℚ)*2^i*(1-d)) :
    p<q ∧ Hit x q := by
  have r : d < 1 := by
    by_contra! t
    have g := mul_nonpos_of_nonneg_of_nonpos
      (by positivity : (0:ℚ)≤(B q:ℚ)*2^i) (sub_nonpos.mpr t)
    exact (not_lt.mpr (by positivity : (0:ℚ)≤2^63*b*x)) (l.trans_le g)
  have ep : p<q := by
    by_contra! k
    have ss : (B q:ℚ)≤B p := by exact_mod_cast (show B q ≤ B p by unfold B; omega)
    apply (not_le.mpr l)
    apply le_trans _ (sample_cost o pos h (bound.trans r.le))
    exact mul_le_mul (mul_le_mul_of_nonneg_right ss (by positivity))
      (sub_le_sub_left bound _) (sub_nonneg.mpr r.le) (by positivity)
  exact ⟨ep,Or.inr ⟨p,pos,ep,i,j,(identify pos h).1⟩⟩

#print axioms sample_cost
#print axioms recover_budget
end CollatzConjecture.PairedLocal


namespace CollatzConjecture.PairedLocal
open PairedOrbitCover PairedDistortion PairedGapTransfer
local notation "T" => shortcutStep
set_option maxHeartbeats 3000000
variable {x v i j b p q : ℕ}

/-- All conditions can be checked on the finite prefix. -/
def High (x i : ℕ) :=
  Set.InjOn (fun k : ℕ => T^[k] x) (Finset.range i) ∧
    ∀ k, k < i → 2^60 ≤ T^[k] x

theorem high_loss (o : 0<x) (g : High x i) : loss x i ≤ 1/2 := by
  have h := PairedPacking.prefix60 o g.1 g.2
  unfold loss
  apply (div_le_iff₀ (by norm_num : (0:ℚ)<3)).2
  exact h.trans (by norm_num)

private theorem high_budget (o : 0<x) (pos : 0<p) (g : High x i)
    (h : Samples x p i j b) (l : 2^64*b*x < B q*2^i) : p<q ∧ Hit x q := by
  apply recover_budget o pos h (high_loss o g)
  have e : (2:ℚ)^64*b*x < (B q:ℚ)*2^i := by exact_mod_cast l
  linarith

/-- On a high simple prefix one extra binary place suffices, and
    the conclusion includes the actual price at the center. -/
theorem high_H (o : 0<x) (pos : 0<p) (g : High x i) (h : Samples x p i j b)
    (rate : 2^41*b ≤ 2^i) : 2^40*p ≤ x ∧ Hit x (x/2^40+1) := by
  have small : 2^64*b*x < B (x/2^40+1)*2^i := by
    calc
      _ = (2^23*x)*(2^41*b) := by ring
      _ ≤ 2^23*x*2^i := Nat.mul_le_mul_left _ rate
      _ < _ := Nat.mul_lt_mul_of_pos_right (by unfold B; omega) (Nat.two_pow_pos _)
  obtain ⟨m,t⟩ := high_budget o pos g h small
  exact ⟨by omega,t⟩

theorem high_J (o : 0<v) (pos : 0<p) (g : High (C v) i)
    (h : Samples (C v) p i j b) (rate : 2^48*b ≤ 2^i) :
    p<threshold v ∧ Hit (C v) (threshold v) := by
  apply high_budget (by unfold C; omega) pos g h
  have lo := Nat.mul_le_mul_right v (Nat.mul_le_mul_left 4608 (band v).1)
  calc
    _ = (2^16*C v)*(2^48*b) := by ring
    _ ≤ 2^16*C v*2^i := Nat.mul_le_mul_left _ rate
    _ < _ := Nat.mul_lt_mul_of_pos_right (by unfold B C threshold; omega) (Nat.two_pow_pos _)

#print axioms high_loss
#print axioms high_H
#print axioms high_J
end CollatzConjecture.PairedLocal

namespace CollatzConjecture.PairedLocal
open PairedOrbitCover PairedOrbitTurns
local notation "T" => shortcutStep

/-- The first visit to any fixed endpoint has a simple prefix. -/
private theorem first_to {x z : ℕ} (pos : 0 < x) (f : Floor x (2^60))
    (vis : ∃ i : ℕ, T^[i] x=z) : ∃ i : ℕ, T^[i] x=z ∧ High x i := by
  let i := Nat.find vis
  have toZ : T^[i] x=z := Nat.find_spec vis
  have no {a b : ℕ} (lt : a < b) (r : b < i) (eq : T^[a] x=T^[b] x) : False := by
    have early : T^[i-b+a] x=z := by
      rw [Function.iterate_add_apply,eq,←Function.iterate_add_apply,
        Nat.sub_add_cancel r.le,toZ]
    have le : i ≤ i-b+a := Nat.find_min' vis early
    omega
  refine ⟨i,toZ,?_,?_⟩
  · intro a ha b hb eq
    have l : a < i := Finset.mem_range.mp ha
    have r : b < i := Finset.mem_range.mp hb
    exact le_antisymm (le_of_not_gt fun g => no g l eq.symm)
      (le_of_not_gt fun g => no g r eq)
  intro k _
  exact f _ (shortcutIterate_pos pos k) ⟨k,0,rfl⟩

/-- A single meeting and a component floor yield two simple high
    prefixes, independently shortened to their first visits. -/
theorem first_pair {x y : ℕ} (o : 0<x) (p : 0<y)
    (f : PairedOrbitTurns.Floor x (2^60)) (e : PairedOrbitCover.Same x y) :
    ∃ i j, shortcutStep^[i] x=shortcutStep^[j] y ∧ High x i ∧ High y j := by
  obtain ⟨a,b,meet⟩ := e
  have fy : Floor y (2^60) := by
    intro z pos g
    obtain ⟨c,d,r⟩ := g
    refine f z pos ⟨c+a,b+d,?_⟩
    rw [Function.iterate_add_apply,meet,←Function.iterate_add_apply,Nat.add_comm c b,
      Function.iterate_add_apply,r,←Function.iterate_add_apply]
  obtain ⟨i,u,h⟩ := first_to (z:=T^[b] y) o f ⟨a,meet⟩
  obtain ⟨j,v,k⟩ := first_to (z:=T^[b] y) p fy ⟨b,rfl⟩
  exact ⟨i,j,u.trans v.symm,h,k⟩

#print axioms first_pair
end CollatzConjecture.PairedLocal

/-!
# A price estimate in both directions at a high floor

Mesh x y i j a b asks only for agreement at two off-center inputs.
A pair of ordinary measurements gives the relative tariff with a
factor of two on a simple prefix. Conversely every affordable hit
at a high floor admits such measurements within a factor of two.
-/
namespace CollatzConjecture.PairedLocal
open Function PairedOrbitCover PairedOrbitTurns PairedGapTransfer PairedJointOrder
local notation "T" => shortcutStep
local notation "S" => shortcutSlope
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
variable {x y p i j a b q v : ℕ}

def Mesh (x y i j a b : ℕ) :=
  ∀ t : ℕ, (t=1 ∨ t=2) →
    T^[i] (x+2^i*(a*t))=T^[j] (y+2^j*(b*t))

theorem Mesh.flip (m : Mesh x y i j a b) : Mesh y x j i b a :=
  fun t s => (m t s).symm

theorem Mesh.read (m : Mesh x y i j a b) :
    T^[i] x=T^[j] y ∧ S i x*a=S j y*b := by
  have h := m 1 (.inl rfl)
  have e := m 2 (.inr rfl)
  rw [shortcutIterate_add_pow,shortcutIterate_add_pow,←Nat.mul_assoc,←Nat.mul_assoc] at h e
  omega

theorem twice (o : 0<x) (g : High x i) :
    2^i*T^[i] x ≤ 2*S i x*x := by
  have e := high_loss o g
  have z : 0 ≤ (2:ℚ)^i*(T^[i] x:ℚ) := by positivity
  have a := (mul_le_mul_of_nonneg_left (show (1:ℚ)/2 ≤ 1-loss x i by linarith) z).trans
    (paid_ratio o (by linarith))
  have q : (2:ℚ)^i*(T^[i] x:ℚ) ≤ 2*S i x*x := by linarith
  exact_mod_cast q

theorem Mesh.rate (o : 0<x) (g : High x i) (m : Mesh x y i j a b) :
    y*(2^i*a) ≤ 2*x*(2^j*b) := by
  obtain ⟨meet,slope⟩ := m.read
  have delta := twice o g
  rw [meet] at delta
  apply Nat.le_of_mul_le_mul_left _ (shortcutSlope_pos j y)
  calc
    _ = S j y*y*(2^i*a) := by ring
    _ ≤ 2^j*T^[j] y*(2^i*a) :=
      Nat.mul_le_mul_right _ (shortcutSlope_mul_le_shortcutIterate j y)
    _ = 2^i*T^[j] y*(2^j*a) := by ring
    _ ≤ 2*S i x*x*(2^j*a) := Nat.mul_le_mul_right _ delta
    _ = (S i x*a)*(2*x*2^j) := by ring
    _ = _ := by rw [slope]; ring

def Test (x q : ℕ) := ∃ p i j a b, 0<p ∧ 0<a ∧ 0<b ∧
    High x i ∧ Mesh x (B p) i j a (2^63*b) ∧
    2*x*(2^j*(2^63*b)) < B q*(2^i*a)

def Outer (x q : ℕ) := ∃ p i j a b, 0<p ∧ 0<a ∧ 0<b ∧
    High x i ∧ High (B p) j ∧ Mesh x (B p) i j a (2^63*b) ∧
    x*(2^j*(2^63*b)) < 2*B q*(2^i*a)

theorem test_pays (o : 0<x) (h : Test x q) : Hit x q := by
  obtain ⟨p,i,j,a,b,k,_,_,g,m,l⟩ := h
  have u := Nat.lt_of_mul_lt_mul_right ((m.rate o g).trans_lt l)
  exact .inr ⟨p,k,by unfold B at u; omega,i,j,m.read.1⟩

theorem extend_pair (meet : T^[i] x=T^[j] y) :
    ∃ a b, 0<a ∧ 0<b ∧ Mesh x y i j a (2^63*b) := by
  refine ⟨2^63*S j y,S i x,Nat.mul_pos (Nat.two_pow_pos _) (shortcutSlope_pos _ _),
    shortcutSlope_pos _ _,?_⟩
  intro t _
  rw [shortcutIterate_add_pow,shortcutIterate_add_pow,meet]
  ring

theorem necessary (o : 0<x) (f : Floor x (2^60)) (h : Hit x q) : Outer x q := by
  rcases h with m | ⟨p,k,z,e⟩
  · have sm := f 1 (by decide) m
    omega
  have g : 0<B p := by unfold B; omega
  obtain ⟨i,j,r,s,t⟩ := first_pair o g f e
  obtain ⟨a,b,da,db,l⟩ := extend_pair r
  exact ⟨p,i,j,a,b,k,da,db,s,t,l,(l.flip.rate g t).trans_lt
    (Nat.mul_lt_mul_of_pos_right (by unfold B; omega) (Nat.mul_pos (Nat.two_pow_pos _) da))⟩

/-- At a class floor above 2^60 only prefix injectivity is required.
    The initial price p is never tested. -/
def Pairs (x q : ℕ) := ∃ p i j a b, 0<p ∧ 0<a ∧ 0<b ∧
    Set.InjOn (fun k : ℕ => T^[k] x) (Finset.range i) ∧
    Mesh x (B p) i j a (2^63*b) ∧
    2*x*(2^j*(2^63*b)) < B q*(2^i*a)

theorem pays (o : 0<x) (f : Floor x (2^60)) (h : Pairs x q) : Hit x q := by
  obtain ⟨p,i,j,a,b,z,r,t,s,m,l⟩ := h
  exact test_pays o ⟨p,i,j,a,b,z,r,t,⟨s,fun k _ =>
    f _ (shortcutIterate_pos o k) ⟨k,0,rfl⟩⟩,m,l⟩

theorem floor_J (h : HardJ v) : Floor (C v) (2^60) := by
  intro y p m
  have u := Nat.mul_le_mul_right v (Nat.mul_le_mul_left 4608 (band v).1)
  have z := h.pos
  have b := h.floor y p m
  unfold threshold at b
  omega

theorem J_compare (h : HardJ v) :
    (Pairs (C v) (threshold v) → Hit (C v) (threshold v)) ∧
    (Hit (C v) (threshold v) → Outer (C v) (threshold v)) := by
  have o : 0<C v := by have := h.pos; unfold C; omega
  exact ⟨pays o (floor_J h),necessary o (floor_J h)⟩

theorem H_compare (h : HardH x) (z : 2^60≤x) :
    (Pairs x (x/2^40+1) → Hit x (x/2^40+1)) ∧
    (Hit x (x/2^40+1) → Outer x (x/2^40+1)) := by
  have o : 0<x := by omega
  have g : Floor x (2^60) := fun y p e => z.trans (h.least y p e)
  exact ⟨pays o g,necessary o g⟩

def Tests : Prop :=
  (∀ n, HardH n → (∀ v, 0<v → Same n (C v) → n<2^40*threshold v) →
    NoPurchase n (n/2^40+1) →
    if 2^60≤n then Pairs n (n/2^40+1) else Hit n (n/2^40+1)) ∧
  (∀ v, HardJ v →
    (∀ u, 0<u → Same (C v) (C u) → threshold u=threshold v → v≤u) →
    NoPurchase (C v) (threshold v) → Pairs (C v) (threshold v))

theorem of_tests (h : Tests) : Covers threshold := by
  apply physical.mpr
  constructor
  · intro n g b r
    have e := h.1 n g b r
    split at e
    · exact (H_compare g (by assumption)).1 e
    exact e
  intro v g b r
  exact (J_compare g).1 (h.2 v g b r)

theorem gapA_of_tests {α : Type} {rank fee : ℕ → ℕ} {d m : α → ℕ}
    {label : α → ℕ → Prop} {U Affordable : α → Prop}
    (r : Costs rank fee) (s : Sites rank d m label U Affordable) (h : Tests) :
    ∀ w, U w → Affordable w :=
  of_cover r s (of_tests h)

#print axioms Mesh.rate
#print axioms H_compare
#print axioms J_compare
#print axioms of_tests
#print axioms gapA_of_tests
end CollatzConjecture.PairedLocal

namespace CollatzConjecture.PairedLocal
open PairedOrbitCover PairedOrbitTurns PairedGapTransfer
local notation "T" => shortcutStep
local notation "S" => shortcutSlope
variable {x v i : ℕ}

/-- Every simple cycle in a residual class above the floor lies
    in a single binary interval for its odd count. -/
theorem period (o : 0<x) (p : 0 < i) (h : High x i) (e : T^[i] x=x) :
    2^(i-1) ≤ 3^shortcutOddCount i x ∧ 3^shortcutOddCount i x < 2^i := by
  rw [←shortcutSlope_eq_three_pow]
  have a := twice o h
  have b := shortcutSlope_mul_le_shortcutIterate i x
  rw [e] at a b
  have lo := Nat.le_of_mul_le_mul_right a o
  have hi := Nat.le_of_mul_le_mul_right b o
  have odd := shortcutSlope_mod_two i x
  have even : 2∣2^i := Nat.pow_dvd_pow 2 p
  have w : 2^i=2*2^(i-1) := by
    rw [←pow_succ',Nat.sub_add_cancel p]
  omega

theorem critical_H (r : HardH x) (p : 2^60≤x)
    (inj : Set.InjOn (fun k : ℕ => T^[k] x) (Finset.range i)) :
    2^i ≤ 2*3^shortcutOddCount i x := by
  have pos : 0<x := by omega
  have l (k) := r.least _ (shortcutIterate_pos pos k) ⟨k,0,rfl⟩
  have u := twice pos (show High x i from ⟨inj,fun k _ => p.trans (l k)⟩)
  rw [←shortcutSlope_eq_three_pow]
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ (l i)).trans u) pos

theorem critical_J (r : HardJ v)
    (inj : Set.InjOn (fun k : ℕ => T^[k] (C v)) (Finset.range i)) :
    2^i < 227*3^shortcutOddCount i (C v) := by
  have z := r.pos
  have pos : 0<C v := by unfold C; omega
  have l (k) := r.floor _ (shortcutIterate_pos pos k) ⟨k,0,rfl⟩
  have h : High (C v) i :=
    ⟨inj,fun k _ => floor_J r _ (shortcutIterate_pos pos k) ⟨k,0,rfl⟩⟩
  have upper := twice pos h
  have b := Nat.mul_le_mul_right v (Nat.mul_le_mul_left 4608 (band v).1)
  have c : 2*C v < 227*(2^40*threshold v) := by unfold C threshold; omega
  rw [←shortcutSlope_eq_three_pow]
  apply Nat.lt_of_mul_lt_mul_right (a:=2^40*threshold v)
  calc
    _ ≤ 2^i*T^[i] (C v) := Nat.mul_le_mul_left _ (l i)
    _ ≤ 2 * S i (C v) * C v := upper
    _ = S i (C v) * (2*C v) := by ring
    _ < S i (C v) * (227*(2^40*threshold v)) :=
      Nat.mul_lt_mul_of_pos_left c (shortcutSlope_pos _ _)
    _ = _ := by ring

#print axioms period
#print axioms critical_H
#print axioms critical_J
end CollatzConjecture.PairedLocal
