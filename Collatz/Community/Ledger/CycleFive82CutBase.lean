import Mathlib
import Mathlib.Lean.Linter
import Collatz.Community.Ledger.Paper206ExceptionConvergence
import Collatz.Community.Ledger.PeriodicStateConvergence
import Collatz.Community.Ledger.RunMITMCompleteness
import Collatz.Community.Ledger.TwoRiseCertificateCore


/- BEGIN unchanged owned CycleFive82Exceptions.lean -/

/-!
Canonical convergence reuse for all 57 starts listed in paper206's unpruned
(5,82,97) cycle-only exception census. The original computation and its
Run/MITM/cylinder authors retain credit. This module IMPORTS the already-accepted actual convergence proof
Paper206ExceptionConvergence.row5_82_reachesOne: no F71 is needed here.
Our independent 1474-clock replay is historical audit only, not new coverage.

IMPORTANT: this is the convergence half only. Completeness of the 57-start
census remains separate and is not assumed or asserted by this module.
-/
namespace CollatzConjecture.CycleFive82Exceptions
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

/-- The unchanged published set of exceptional starts, in increasing order. -/
def starts : List Nat := [
  204117995299870997479423,
  306176992949806496219135,
  311610573120111532679167,
  400123255642955854905343,
  408235990599741994958847,
  425854231197279783485439,
  467415859680167299018751,
  481040072224165958743279,
  600184883464433782358015,
  612353985899612992438271,
  623221146240223065358335,
  659195430341233428398079,
  674578120825332360544255,
  701123789520250948528127,
  721560108336248938114919,
  800246511285911709810687,
  851708462394559566970879,
  900277325196650673537023,
  929782517106942219911167,
  934831719360334598037503,
  962080144448331917486559,
  1011867181237998540816383,
  1033073606462015050612735,
  1200369766928867564716031,
  1318390860682466856796159,
  1350415987794976010305535,
  1380410913107031313350655,
  1402247579040501897056255,
  1443120216672497876229839,
  1517800771856997811224575,
  1702371785955409194385407,
  1800554650393301347074047,
  1859565034213884439822335,
  1896446042199183969590271,
  1949261385133138231100799,
  2568311991059733728885119,
  2572280666979648464224255,
  2618801056014895719184543,
  2700831975589952020611071,
  2844669063298775954385407,
  2993548563815956262647023,
  3291384690013708866289663,
  3491734741353194292246057,
  3610581668736233761669119,
  3763107090102338903646207,
  3788709901079569644912639,
  3792892084398367939180543,
  3846617093370334026924031,
  3928201584022343578776815,
  4161558656659908055048191,
  4218937328609174977960959,
  4219783394757992160096255,
  4267003594948163931578111,
  4438185869709207702339583,
  4445593746143570589177855,
  4490322845723934393970535,
  4646941055171764888231935]

/-- The finite set is exactly the already-accepted published exception list.
This checks list identity only and does NOT redo its convergence proof. -/
theorem starts_eq_published : starts=Paper206ExceptionConvergence.row5_82 := by
  decide +kernel

/-- Reuse the canonical full convergence theorem, with its original credit. -/
theorem listed_reachesOne {n : Nat} (hn : n ∈ starts) : ReachesOne n := by
  exact Paper206ExceptionConvergence.row5_82_reachesOne n (by
    simpa only [starts_eq_published] using hn)

/-- A listed start cannot be a nontrivial odd periodic point. -/
theorem listed_odd_periodic_eq_one {n p : Nat} (hn : n ∈ starts)
    (hp : 0 < p) (hperiod : collatzStep^[p] n=n) (hodd : ¬Even n) :
    n=1 :=
  PeriodicStateConvergence.odd_periodic_eq_one_of_reachesOne hp hperiod
    (listed_reachesOne hn) hodd

/-- No listed start is a nontrivial odd periodic point. -/
theorem listed_not_nontrivial_odd_periodic {n p : Nat} (hn : n ∈ starts)
    (hp : 0 < p) (hperiod : collatzStep^[p] n=n) (hodd : ¬Even n)
    (hne : n ≠ 1) : False :=
  hne (listed_odd_periodic_eq_one hn hp hperiod hodd)

#print axioms starts_eq_published
#print axioms listed_reachesOne
#print axioms listed_odd_periodic_eq_one
#print axioms listed_not_nontrivial_odd_periodic
end CollatzConjecture.CycleFive82Exceptions
/- END owned CycleFive82Exceptions.lean -/

/- BEGIN unchanged owned CycleFive82Theory.lean -/
/-
Additive five-rise specialization of C1's exact four85 sparse decoder
(SHA256 1ad3f51610b783b623e689d41559ed931e97f2730df9b7769884c70c876dd769). The original Joshua Alsalihi cylinder,
Alick/Marshall/table, and C1 decoder/finite-check authors retain credit.
This module proves decoder and score semantics, not a complete row census.
No F71, prime, Growth, or external numeric row is assumed. GPT-6.1-Sol.
-/

/-!
Shared100-bit Nat decoder and actual five-run score at the fixed82-bit
source cutoff. C1's four85 Nat-decoder proof is adapted with fresh checked
inverse coefficients; all original RunCylinder, ThreeRise76/Batch, table
and actual-dynamics authors retain credit. The finite cut census is
supplied by later modules; the full join census remains open.
-/
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

namespace CollatzConjecture.CycleFive82Theory
open ThreeRiseArithmetic RunCylinder

abbrev R := ZMod (2^100)

def coefficientData : Array ℕ := #[
  1,
  845100400152152934331135470251,
  704250333460127445275946225209,
  657300311229452282257549810195,
  1064200503895303695083652073649,
  777283701374511032193451759675,
  1104194967276989945062286056809,
  368064989092329981687428685603,
  122688329697443327229142895201,
  463446309975224242908615366859,
  999582503477227681967340592537,
  1178294567977895494986915667763,
  815315056068708298827872957713,
  1116872085508389033940426456155,
  372290695169463011313475485385,
  969197298541973938102293965379,
  323065766180657979367431321793,
  952788988879038927453612577515,
  317596329626346309151204192505,
  528415643284858570215969132627,
  176138547761619523405323044209,
  903813249406026108799576484987,
  723821283211418503432093230121,
  1086374161222625768808499880291,
  784674920483618390101734361889,
  684108506903949263866145855755,
  1073136569120136022286517422169,
  357712189706712007428839140723,
  964337796721056936807415183825,
  1166546332392505246600273864859,
  811398977540244882698992356745,
  1115566725998901228564132922499,
  794405775409043543353612042625,
  687352125212424314950105082667,
  229117375070808104983368360889,
  921472858509088969325591590547,
  729707819579106123607431598641,
  243235939859702041202477199547,
  926179046772053614731961203433,
  1153826749076170805908455871395,
  384608916358723601969485290465,
  128202972119574533989828430155,
  887834724192011112327744946969,
  1141045308216156638440383785907,
  380348436072052212813461261969,
  549333012100093871436721489115,
  605661204109441090977808231497,
  201887068036480363659269410499,
  489845889421569921718657538625,
  163281963140523307239552512875,
  899527721198994036744319641209,
  722392773809074479413674282195,
  1085897991421844427469026897649,
  1207066397292767743487477769467,
  824905665840332381661393658281,
  274968555280110793887131219427,
  91656185093370264629043739809,
  30552061697790088209681246603,
  10184020565930029403227082201,
  425944873598053143633310095859,
  987082024684837315542238835537,
  751577541637688905679647346971,
  1095626247364715902891017919241,
  787758949197648434795907041539,
  1107686716551369079263104484097,
  1214329305669275960752170298283,
  827326635299168454082957834553,
  698325745175799285193220346643,
  1077875648544086029395542252465,
  781842082924105143630748485947,
  683164227717444848375817230441,
  650271609315224749957506811939,
  1061857603257227850983637740897,
  776502734495152417493446982091,
  258834244831717472497815660697,
  931378481762725425163740690483,
  310459493920908475054580230161,
  103486497973636158351526743387,
  34495499324545386117175581129,
  11498499774848462039058527043,
  3832833258282820679686175681,
  423827811162170740725463127019,
  141275937054056913575154375673,
  892192379170171905522853595475,
  297397459723390635174284531825,
  521682686650540012223662579067,
  596444428959589804573455261481,
  1043915209805349535855620557411,
  770521936677859645784107920929,
  679390845635363015760270375435,
  226463615211787671920090125145,
  498038071813339024472264443507,
  1011113090756599275821890284753,
  337037696918866425273963428251,
  957446299125108409422456613001,
  741698966451112603639719939459,
  247232988817037534546573313153,
  82410996272345844848857771051,
  872570732242934882614088060601,
  290856910747644960871362686867,
  519502503658624787456021964081]

def coeff (j : ℕ) : R := (coefficientData[j]!:ℕ)

theorem coeff_zero : coeff 0=1 := by decide

theorem coefficient_recurrence_checked :
    (List.range 100).all (fun j=>decide (coeff (j+1)*3=coeff j))=true := by
  decide +kernel

theorem coeff_eq (j : ℕ) (hj : j≤100) : coeff j=(invThree 100)^j := by
  induction j with
  | zero => simpa using coeff_zero
  | succ j ih =>
    have hj' : j<100 := by omega
    have hrec := (List.all_eq_true.mp coefficient_recurrence_checked) j
      (List.mem_range.mpr hj')
    have hrec' := of_decide_eq_true hrec
    have hinv : (3:R)*invThree 100=1 := by
      simpa only [mul_comm] using invThree_mul 100
    calc
      coeff (j+1)=coeff (j+1)*(3*invThree 100) := by rw [hinv,mul_one]
      _=(coeff (j+1)*3)*invThree 100 := by ring
      _=coeff j*invThree 100 := by rw [hrec']
      _=(invThree 100)^j*invThree 100 := by rw [ih (by omega)]
      _=(invThree 100)^(j+1) := (pow_succ _ _).symm

def term (a p : ℕ) : R := coeff a*((2^p:ℕ):R)

def zDecode : List ℕ → ℕ
  | [] => 0
  | [p] => (term p p).val
  | [p,q] => (term p p-term p q).val
  | [p,q,r] => (term p p-term p q+term (p+(r-q)) r).val
  | [p,q,r,s] =>
      (term p p-term p q+term (p+(r-q)) r-term (p+(r-q)) s).val
  | _ => 0

theorem zDecode_eq (ps : List ℕ)
    (hpair : ps.Pairwise (· < ·)) (hb : ∀ p∈ps,p<100)
    (hl : ps.length≤4) : zDecode ps=decode 100 ps := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    have hp : p≤100 := by have:=hb p (by simp);omega
    cases ps with
    | nil => simp [zDecode,decode,evalBits,term,coeff_eq p hp]
    | cons q ps =>
      have hpq : p<q := (List.pairwise_cons.mp hpair).1 q (by simp)
      cases ps with
      | nil => simp [zDecode,decode,evalBits,term,coeff_eq p hp,sub_eq_add_neg]
      | cons r ps =>
        have hqr : q<r := by
          have ht := (List.pairwise_cons.mp hpair).2
          exact (List.pairwise_cons.mp ht).1 r (by simp)
        have hr : r<100 := hb r (by simp)
        have hA : p+(r-q)≤100 := by omega
        cases ps with
        | nil =>
          simp [zDecode,decode,evalBits,term,coeff_eq p hp,coeff_eq _ hA,sub_eq_add_neg,add_assoc]
        | cons s ps =>
          cases ps with
          | nil =>
            simp [zDecode,decode,evalBits,term,coeff_eq p hp,coeff_eq _ hA,sub_eq_add_neg,add_assoc]
          | cons t ps => simp at hl;omega

def liftedDiff (p q : ℕ) : ℕ := 2^100+2^p-2^q

theorem liftedDiff_cast (p q : ℕ) (hq : q<100) :
    ((liftedDiff p q:ℕ):R)=((2^p:ℕ):R)-((2^q:ℕ):R) := by
  have hp : (2:ℕ)^q≤2^100 := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hq)
  have hsub : (2:ℕ)^q≤2^100+2^p := hp.trans (Nat.le_add_right _ _)
  unfold liftedDiff
  rw [Nat.cast_sub hsub,Nat.cast_add,ZMod.natCast_self,zero_add]

/-- Nat-only evaluation shares the same proved inverse coefficient array. -/
def fastDecode : List ℕ → ℕ
  | [] => 0
  | [p] => (coefficientData[p]!*2^p)%2^100
  | [p,q] => (coefficientData[p]!*liftedDiff p q)%2^100
  | [p,q,r] =>
      (coefficientData[p]!*liftedDiff p q+coefficientData[p+(r-q)]!*2^r)%2^100
  | [p,q,r,s] =>
      (coefficientData[p]!*liftedDiff p q+
        coefficientData[p+(r-q)]!*liftedDiff r s)%2^100
  | _ => 0

theorem fastDecode_eq_zDecode (ps : List ℕ) (hb : ∀ p∈ps,p<100) :
    fastDecode ps=zDecode ps := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    cases ps with
    | nil =>
      have hc : ((coefficientData[p]!*2^p:ℕ):R)=term p p := by
        simp only [Nat.cast_mul,term,coeff]
      simpa only [ZMod.val_natCast,fastDecode,zDecode] using congrArg ZMod.val hc
    | cons q ps =>
      have hq : q<100 := hb q (by simp)
      cases ps with
      | nil =>
        have hc : ((coefficientData[p]!*liftedDiff p q:ℕ):R)=term p p-term p q := by
          rw [Nat.cast_mul,liftedDiff_cast p q hq]
          dsimp only [term,coeff]
          ring
        simpa only [ZMod.val_natCast,fastDecode,zDecode] using congrArg ZMod.val hc
      | cons r ps =>
        cases ps with
        | nil =>
          have hc : ((coefficientData[p]!*liftedDiff p q+
              coefficientData[p+(r-q)]!*2^r:ℕ):R)=
              term p p-term p q+term (p+(r-q)) r := by
            rw [Nat.cast_add,Nat.cast_mul,liftedDiff_cast p q hq,Nat.cast_mul]
            dsimp only [term,coeff]
            ring
          simpa only [ZMod.val_natCast,fastDecode,zDecode] using congrArg ZMod.val hc
        | cons s ps =>
          have hs : s<100 := hb s (by simp)
          cases ps with
          | nil =>
            have hc : ((coefficientData[p]!*liftedDiff p q+
                coefficientData[p+(r-q)]!*liftedDiff r s:ℕ):R)=
                term p p-term p q+term (p+(r-q)) r-term (p+(r-q)) s := by
              rw [Nat.cast_add,Nat.cast_mul,liftedDiff_cast p q hq,
                Nat.cast_mul,liftedDiff_cast r s hs]
              dsimp only [term,coeff]
              ring
            simpa only [ZMod.val_natCast,fastDecode,zDecode] using congrArg ZMod.val hc
          | cons t ps => rfl

theorem fastDecode_eq (ps : List ℕ)
    (hpair : ps.Pairwise (· < ·)) (hb : ∀ p∈ps,p<100)
    (hl : ps.length≤4) : fastDecode ps=decode 100 ps :=
  (fastDecode_eq_zDecode ps hb).trans (zDecode_eq ps hpair hb hl)

#print axioms fastDecode_eq



def jump (z : ℕ) : ℕ × ℕ :=
  let v:=peel 2048 z
  let y:=(peel 2048 (3^v.1*v.2-1)).2
  (v.1,y+1)

def score (z : ℕ) : ℕ :=
  let first:=jump z
  let second:=jump first.2
  let third:=jump second.2
  let fourth:=jump third.2
  first.1+second.1+third.1+fourth.1+(peel 2048 fourth.2).1

/-- Exact exception membership is tested only after a genuine score violation.
The whole published list's convergence was separately proved, with no F71. -/
def good (n : ℕ) : Bool :=
  if n=0 then true else decide (score (n+1)≤97) || decide (n ∈ CycleFive82Exceptions.starts)

theorem jump_of_run {a e x y : ℕ} (r : Run a e x y)
    (ha : a≤2048) (he : e≤2048) : jump (x+1)=(a,y+1) := by
  obtain ⟨t,ht,hto,hxt,hyt⟩:=run_quotient r
  have hodd : y%2=1 := by obtain ⟨k,hk⟩:=r.yodd;omega
  have htop : 3^a*t-1=2^e*y := by omega
  unfold jump
  rw [hxt,peel_eq ha hto]
  dsimp only
  rw [htop,peel_eq he hodd]

theorem score_of_runs {a b c d j e f g h k x y z u v t : ℕ}
    (r1 : Run a e x y) (r2 : Run b f y z) (r3 : Run c g z u)
    (r4 : Run d h u v) (r5 : Run j k v t)
    (hx : x+1≤2^82) : score (x+1)=a+b+c+d+j := by
  have ha:=run_source_bound r1 hx
  have he:=run_fall_bound r1 hx (Q:=164) (by norm_num)
  have hy : y+1≤2^164 := (run_output_bound r1 hx).trans (by norm_num)
  have hb:=run_source_bound r2 hy
  have hf:=run_fall_bound r2 hy (Q:=328) (by norm_num)
  have hz : z+1≤2^328 := (run_output_bound r2 hy).trans (by norm_num)
  have hc:=run_source_bound r3 hz
  have hg:=run_fall_bound r3 hz (Q:=656) (by norm_num)
  have hu : u+1≤2^656 := (run_output_bound r3 hz).trans (by norm_num)
  have hd:=run_source_bound r4 hu
  have hh:=run_fall_bound r4 hu (Q:=1312) (by norm_num)
  have hv : v+1≤2^1312 := (run_output_bound r4 hu).trans (by norm_num)
  have hj:=run_source_bound r5 hv
  obtain ⟨q,hq,hqo,hvq,hqt⟩:=run_quotient r5
  have h1:=jump_of_run r1 (by omega) (by omega)
  have h2:=jump_of_run r2 (by omega) (by omega)
  have h3:=jump_of_run r3 (by omega) (by omega)
  have h4:=jump_of_run r4 (by omega) (by omega)
  simp only [score,h1,h2,h3,h4]
  rw [hvq,peel_eq (by omega : j≤2048) hqo]

/-- A successful concrete test excludes every nonconvergent five-run
violation. Every actual run is quantified; there is no cap on its fall. -/
theorem rise_le_of_good {a b c d j e f g h k x y z u v t : ℕ}
    (r1 : Run a e x y) (r2 : Run b f y z) (r3 : Run c g z u)
    (r4 : Run d h u v) (r5 : Run j k v t) (hx : x+1≤2^82)
    (hgood : good x=true) (hbad : ¬ReachesOne x) : a+b+c+d+j≤97 := by
  have hp := RunJoinReplay.run_source_pos r1
  simp only [good,show x≠0 by omega,ite_false,Bool.or_eq_true,decide_eq_true_eq] at hgood
  rcases hgood with hscore | hlisted
  · rwa [score_of_runs r1 r2 r3 r4 r5 hx] at hscore
  · exact (hbad (CycleFive82Exceptions.listed_reachesOne hlisted)).elim

#print axioms score_of_runs
#print axioms rise_le_of_good
end CollatzConjecture.CycleFive82Theory
/- END owned CycleFive82Theory.lean -/

/- BEGIN unchanged owned CycleFive82Cut.lean -/

/-!
Five-rise cut coverage, using the unchanged canonical RunCylinder and
RunJoinCut theorems. The Nat/ZMod decoder projection and complete increasing
tree argument are adapted from C1's FourRise85Core/Cut/Cover, with credit.
This theory assumes no finite census truth. Its finite clients come next.
-/
namespace CollatzConjecture.CycleFive82Cut
open RunCylinder RunJoinCut RunJoinReplay CycleFive82Theory
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

def source (ps : List ℕ) : ℕ :=
  (fastDecode ps%2^82+(2^82-1))%2^82

theorem evalBits_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (v : R) (A q : ℕ) (pos : Bool) (ps : List ℕ) :
    f (evalBits v A q pos ps)=evalBits (f v) A q pos ps := by
  induction ps generalizing A q pos with
  | nil => simp only [evalBits,map_zero]
  | cons p ps ih => cases pos <;> simp only [evalBits,map_add,map_neg,map_mul,map_pow,
      map_ofNat,ih]

theorem decode_mod (small big : ℕ) (h : small ≤ big) (ps : List ℕ) :
    (evalBits (invThree big) 0 0 true ps).val%2^small=decode small ps := by
  let f : ZMod (2^big) →+* ZMod (2^small) :=
    ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2^small))
  have hm : f (invThree big)*3=1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg f (invThree_mul big)
  have hv : f (invThree big)=invThree small := by
    calc
      _ = f (invThree big)*(3*invThree small) := by rw [mul_comm 3,invThree_mul,mul_one]
      _ = (f (invThree big)*3)*invThree small := by ring
      _ = _ := by rw [hm,one_mul]
  have he := evalBits_map f (invThree big) 0 0 true ps
  rw [hv] at he
  have hc : ((evalBits (invThree big) 0 0 true ps).val : ZMod (2^small))=
      evalBits (invThree small) 0 0 true ps := by
    simpa only [f,ZMod.castHom_apply,ZMod.natCast_val] using he
  have hh := congrArg ZMod.val hc
  simpa only [ZMod.val_natCast,decode] using hh

theorem source_eq (ps : List ℕ) (hpair : ps.Pairwise (· < ·))
    (hb : ∀ p∈ps,p<100) (hl : ps.length≤4) :
    sourceDecode 82 ps=source ps := by
  have he := decode_mod 82 100 (by decide) ps
  change decode 100 ps%2^82=decode 82 ps at he
  rw [←fastDecode_eq ps hpair hb hl] at he
  unfold sourceDecode
  rw [sub_eq_add_neg,ZMod.val_add]
  have hm : (-1 : ZMod (2^82)).val=2^82-1 := ZMod.val_neg_one ((2:ℕ)^82-1)
  rw [hm]
  change (decode 82 ps+(2^82-1))%2^82=source ps
  rw [←he]
  rfl

def test (ps : List ℕ) : Bool := good (source ps)

def tree (test : List ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0,_,stem => test stem
  | fuel+1,lo,stem => test stem &&
      (List.range' (lo+1) (81-lo)).all
        (fun p => tree test fuel p (stem++[p]))

theorem tree_sound (test : List ℕ → Bool) (fuel lo : ℕ) (stem : List ℕ)
    (hc : tree test fuel lo stem=true) (tail : List ℕ)
    (hlen : tail.length ≤ fuel) (hpair : tail.Pairwise (· < ·))
    (hlo : ∀ p ∈ tail,lo < p) (hhi : ∀ p ∈ tail,p < 82) :
    test (stem++tail)=true := by
  induction fuel generalizing lo stem tail with
  | zero =>
    cases tail with
    | nil => simpa only [tree,List.append_nil] using hc
    | cons p tail => simp at hlen
  | succ fuel ih =>
    have hb : test stem=true ∧
        (List.range' (lo+1) (81-lo)).all
          (fun p => tree test fuel p (stem++[p]))=true := by
      simpa only [tree,Bool.and_eq_true] using hc
    cases tail with
    | nil => simpa only [List.append_nil] using hb.1
    | cons p tail =>
      have hpLo := hlo p (by simp)
      have hpHi := hhi p (by simp)
      have hpMem : p ∈ List.range' (lo+1) (81-lo) := by
        simp only [List.mem_range'_1]
        omega
      have hchild := (List.all_eq_true.mp hb.2) p hpMem
      have ht := ih p (stem++[p]) hchild tail (by simpa using hlen)
        (List.pairwise_cons.mp hpair).2 (List.pairwise_cons.mp hpair).1
        (fun q hq => hhi q (by simp [hq]))
      simpa only [List.append_assoc,List.singleton_append] using ht

theorem all_cut_of_root (hc : tree test 3 0 []=true) :
    ∀ ps∈candidateWords 82 2,ps.length<4 → good (sourceDecode 82 ps)=true := by
  intro ps hp hl
  obtain ⟨j,hj,hps⟩ := List.mem_flatMap.mp hp
  have hs := (List.mem_sublistsLen.mp hps).1
  have hpair := (List.pairwise_lt_range' 1).sublist hs
  have hb : ∀ p∈ps,0<p ∧ p<82 := by
    intro p hp
    have hh := hs.subset hp
    simp only [List.mem_range'_1] at hh
    omega
  rw [source_eq ps hpair (fun p hp => by have := (hb p hp).2;omega) (by omega)]
  have ht := tree_sound test 3 0 [] hc ps (by omega) hpair
    (fun p hp => (hb p hp).1) (fun p hp => (hb p hp).2)
  simpa only [List.nil_append,test] using ht

/-- The full mathematical cut branch: every actual five-rise prefix whose
first two complete blocks reach span82 satisfies the row at any
nonconvergent source. All falls/cofactors are arbitrary. -/
theorem cut_rise_le_of_root (hc : tree test 3 0 []=true)
    {a b c d j e f g h k x y z u v t : ℕ}
    (r1 : ThreeRiseArithmetic.Run a e x y) (r2 : ThreeRiseArithmetic.Run b f y z)
    (r3 : ThreeRiseArithmetic.Run c g z u) (r4 : ThreeRiseArithmetic.Run d h u v)
    (r5 : ThreeRiseArithmetic.Run j k v t) (hx : x+1≤2^82)
    (hspan : 82≤a+e+b+f) (hbad : ¬ReachesOne x) : a+b+c+d+j≤97 := by
  have hp : ActualRuns [(a,e),(b,f)] x z := .cons r1 (.cons r2 (.nil z))
  have hsp : 82 ≤ span [(a,e),(b,f)] := by
    simpa only [span,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] using hspan
  obtain ⟨ps,hps,hlen,heq⟩ := actual_cut_coverage hp.chain (by decide : 0<82)
    hsp (by omega : x<2^82)
  have hg := all_cut_of_root hc ps hps (by simpa using hlen)
  rw [heq] at hg
  exact rise_le_of_good r1 r2 r3 r4 r5 hx hg hbad

#print axioms source_eq
#print axioms all_cut_of_root
#print axioms cut_rise_le_of_root
end CollatzConjecture.CycleFive82Cut
/- END owned CycleFive82Cut.lean -/

/- BEGIN unchanged owned CycleFive82CutPilot.lean -/
namespace CollatzConjecture.CycleFive82CutPilot
open CycleFive82Cut
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

theorem empty_ok : test []=true := by decide +kernel
theorem first_band : tree test 2 1 [1]=true := by decide +kernel
#print axioms empty_ok
#print axioms first_band
end CollatzConjecture.CycleFive82CutPilot
/- END owned CycleFive82CutPilot.lean -/

/- BEGIN unchanged owned CycleFive82CutData0.lean -/

/- Complete original cut-code bands; literal kernel reduction, no numeric hypothesis. -/
namespace CollatzConjecture.CycleFive82CutData
open CycleFive82Cut
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem band_2 : tree test 2 2 [2]=true := by decide +kernel
theorem band_3 : tree test 2 3 [3]=true := by decide +kernel
theorem band_4 : tree test 2 4 [4]=true := by decide +kernel
theorem band_5 : tree test 2 5 [5]=true := by decide +kernel
theorem band_6 : tree test 2 6 [6]=true := by decide +kernel
theorem band_7 : tree test 2 7 [7]=true := by decide +kernel
theorem band_8 : tree test 2 8 [8]=true := by decide +kernel
theorem band_9 : tree test 2 9 [9]=true := by decide +kernel
theorem band_10 : tree test 2 10 [10]=true := by decide +kernel
theorem band_11 : tree test 2 11 [11]=true := by decide +kernel
#print axioms band_11
end CollatzConjecture.CycleFive82CutData
/- END owned CycleFive82CutData0.lean -/

/- BEGIN unchanged owned CycleFive82CutData1.lean -/

/- Complete original cut-code bands; literal kernel reduction, no numeric hypothesis. -/
namespace CollatzConjecture.CycleFive82CutData
open CycleFive82Cut
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem band_12 : tree test 2 12 [12]=true := by decide +kernel
theorem band_13 : tree test 2 13 [13]=true := by decide +kernel
theorem band_14 : tree test 2 14 [14]=true := by decide +kernel
theorem band_15 : tree test 2 15 [15]=true := by decide +kernel
theorem band_16 : tree test 2 16 [16]=true := by decide +kernel
theorem band_17 : tree test 2 17 [17]=true := by decide +kernel
theorem band_18 : tree test 2 18 [18]=true := by decide +kernel
theorem band_19 : tree test 2 19 [19]=true := by decide +kernel
theorem band_20 : tree test 2 20 [20]=true := by decide +kernel
theorem band_21 : tree test 2 21 [21]=true := by decide +kernel
#print axioms band_21
end CollatzConjecture.CycleFive82CutData
/- END owned CycleFive82CutData1.lean -/
