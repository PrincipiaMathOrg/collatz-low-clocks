import Collatz.Community.Ledger.PowerThreadTernary

/-!
# Uniform coverage from a tree of ternary choices

All gates in any leaf are evaluated against the original unmarked
caller. Splitting changes the affine parameter, not the price definition.
-/
namespace CollatzConjecture.PowerThreadLine
open ThreeLowPairRank (Q)
open Row314CommonRank (Below parent)
open Row314PrepaidFrontier (old)
open Row314ExternalBudget (previous)
open Row314ResidualBuyerRank (rank Source Purchased)
open ThreeHeightSixGateCertificates (Form value)
open PowerThreadPair (ray free)
open PowerThreadTernary (Token joint paired Route Covered)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 60000
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 500

def Active (r m : ℕ) := ∀ t, Covered (ray (r+m*t))

theorem trits (t : ℕ) : ∃ k, t=3*k ∨ t=1+3*k ∨ t=2+3*k :=
  ⟨t/3,by omega⟩

theorem branch {r m : ℕ}
    (a : Active r (3*m)) (b : Active (r+m) (3*m)) (c : Active (r+2*m) (3*m)) :
    Active r m := by
  intro t
  obtain ⟨k,h|h|h⟩:=trits t
  · rw [h,show r+m*(3*k)=r+3*m*k by ring]
    exact a k
  · rw [h,show r+m*(1+3*k)=r+m+3*m*k by ring]
    exact b k
  rw [h,show r+m*(2+3*k)=r+2*m+3*m*k by ring]
  exact c k

theorem center : Active 1 3 := fun t => PowerThreadTernary.third (by omega)

theorem leaf {b : Form} {r m : ℕ} {rs : List Token}
    (origin : b.constant=ray r) (step : b.slope=184884258895036416*m)
    (pos : 0< b.slope) (ok : Route b 32 32 rs) : Active r m := by
  intro t
  refine ⟨by unfold ray;omega,free _,b,t,32,32,rs,pos,?_,ok⟩
  unfold value
  rw [origin,step]
  unfold ray
  ring

def a9r0 : Form := ⟨126768278387294290,1663958330055327744⟩

def a9r0List : List Token := [
  joint .b41472_33508Path 0 (by decide) ⟨6631324733275478680179250,87042659012253300578844672⟩ true 83 (by decide +kernel),
  joint .b124416_103090Path 7 (by decide) ⟨35009362772868639052594,459532317997325522829312⟩ false 58 (by decide +kernel),
  joint .b124416_103090Path 20 (by decide) ⟨1366010801684860782898,17930235239645684170752⟩ true 66 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨466265020308433258401586,6120186961799060196950016⟩ false 76 (by decide +kernel),
  joint .b13824_12978Path 5 (by decide) ⟨11190360487402367977867570,146884487083177444726800384⟩ true 79 (by decide +kernel),
  joint .b13824_12978Path 3 (by decide) ⟨50356622193310655900411698,660980191874298501270601728⟩ true 78 (by decide +kernel),
  joint .b4608_1202Path 2 (by decide) ⟨21244199987802932979245362,278851018446969680223535104⟩ true 72 (by decide +kernel),
  joint .b4608_1202Path 21 (by decide) ⟨134284325848828415868810034,1762613844998129336721604608⟩ true 81 (by decide +kernel)]

theorem a9r0Valid : Route a9r0 32 32 a9r0List := by decide +kernel

theorem row9r0 : Active 0 9 :=
  leaf (b:=a9r0) (by decide) (by decide) (by decide) a9r0Valid

def a9r3 : Form := ⟨681421055072403538,1663958330055327744⟩

def a9r3List : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨32117214225972983611428658,78426848938210222562869248⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨10705738075324327870476850,26142282979403407520956416⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨892144839610360655873074,2178523581616950626746368⟩ true 65 (by decide +kernel),
  paired .of729_185 0 (by decide) ⟨236071112447490816,576460752303423488⟩
      .of81_28 1 (by decide) false 87 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨38064846490042054705189426,92950339482323226741178368⟩ true 72 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨240607424727179407519420978,587537948332709778907201536⟩ true 81 (by decide +kernel),
  paired .of729_357 0 (by decide) ⟨2832853349369889804,6917529027641081856⟩
      .of81_73 0 (by decide) false 83 (by decide +kernel)]

theorem a9r3Valid : Route a9r3 32 32 a9r3List := by decide +kernel

theorem row9r3 : Active 3 9 :=
  leaf (b:=a9r3) (by decide) (by decide) (by decide) a9r3Valid

def a9r5 : Form := ⟨1051189572862476370,1663958330055327744⟩

def a9r5List : List Token := [
  paired .of729_76 0 (by decide) ⟨93228416473152407636,147573952589676412928⟩
      .of81_28 0 (by decide) true 86 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨4370082022179019105,6917529027641081856⟩
      .of81_73 0 (by decide) false 83 (by decide +kernel)]

theorem a9r5Valid : Route a9r5 32 32 a9r5List := by decide +kernel

theorem row9r5 : Active 5 9 :=
  leaf (b:=a9r5) (by decide) (by decide) (by decide) a9r5Valid

def a9r8 : Form := ⟨1605842349547585618,1663958330055327744⟩

def a9r8List : List Token := [
  joint .b41472_12772Path 0 (by decide) ⟨84002577188611745794265650,87042659012253300578844672⟩ true 83 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨2953215604287131685898546,3060093480899530098475008⟩ false 75 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨53407400251141704384,55340232221128654848⟩
      .of729_557 13 (by decide) true 84 (by decide +kernel)]

theorem a9r8Valid : Route a9r8 32 32 a9r8List := by decide +kernel

theorem row9r8 : Active 8 9 :=
  leaf (b:=a9r8) (by decide) (by decide) (by decide) a9r8Valid

def a27r6 : Form := ⟨1236073831757512786,4991874990165983232⟩

def a27r6List : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨58259497205376391132385074,235280546814630667688607744⟩ true 67 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨344852075065480954848202546,1392682544196052809261514752⟩ false 87 (by decide +kernel),
  paired .of729_170 0 (by decide) ⟨36541840772149928952,147573952589676412928⟩
      .of243_22 0 (by decide) false 87 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨436453407504749333821821490,1762613844998129336721604608⟩ true 81 (by decide +kernel),
  paired .of729_357 0 (by decide) ⟨5138696358583583756,20752587082923245568⟩
      .of81_73 0 (by decide) false 83 (by decide +kernel)]

theorem a27r6Valid : Route a27r6 32 32 a27r6List := by decide +kernel

theorem row27r6 : Active 6 27 :=
  leaf (b:=a27r6) (by decide) (by decide) (by decide) a27r6Valid

def a27r11 : Form := ⟨2160495126232694866,4991874990165983232⟩

def a27r11List : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨101829968837715403667312434,235280546814630667688607744⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨33943322945905134555771442,78426848938210222562869248⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨2828610245492094546314290,6535570744850851880239104⟩ true 65 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨2034302343468531229086844978,4700303586661678231257612288⟩ false 84 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨1205512499833203691294543666,2785365088392105618523029504⟩ true 88 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨904134374874902768613838642,2089023816294079213892272128⟩ false 86 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨7983793813872361788,18446744073709551616⟩
      .of81_64 0 (by decide) true 84 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨8981768040606407009,20752587082923245568⟩
      .of81_73 0 (by decide) false 83 (by decide +kernel)]

theorem a27r11Valid : Route a27r11 32 32 a27r11List := by decide +kernel

theorem row27r11 : Active 11 27 :=
  leaf (b:=a27r11) (by decide) (by decide) (by decide) a27r11Valid

def a27r15 : Form := ⟨2900032161812840530,4991874990165983232⟩

def a27r15List : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨136686346143586613695254322,235280546814630667688607744⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨45562115381195537898418738,78426848938210222562869248⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨3796842948432961491534898,6535570744850851880239104⟩ true 65 (by decide +kernel),
  paired .of729_656 0 (by decide) ⟨85733158302042066595,147573952589676412928⟩
      .of243_22 0 (by decide) false 87 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨1023991355837459112729023026,1762613844998129336721604608⟩ true 81 (by decide +kernel),
  paired .of729_357 0 (by decide) ⟨12056225386224665612,20752587082923245568⟩
      .of81_73 0 (by decide) false 83 (by decide +kernel)]

theorem a27r15Valid : Route a27r15 32 32 a27r15List := by decide +kernel

theorem row27r15 : Active 15 27 :=
  leaf (b:=a27r15) (by decide) (by decide) (by decide) a27r15Valid

def a27r20 : Form := ⟨3824453456288022610,4991874990165983232⟩

def a27r20List : List Token := [
  joint .b41472_28338Path 0 (by decide) ⟨533491882324309724133680434,696341272098026404630757376⟩ true 86 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨266745941162154863942160178,348170636049013202315378688⟩ false 85 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨3601070205689090663271666226,4700303586661678231257612288⟩ true 84 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨320456564934978889159840306,418276527670454520335302656⟩ true 71 (by decide +kernel),
  joint .b124416_8370Path 1 (by decide) ⟨1350401327133408981558581554,1762613844998129336721604608⟩ true 81 (by decide +kernel),
  joint .b4608_1202Path 2 (by decide) ⟨640913129869957777920434482,836553055340909040670605312⟩ true 72 (by decide +kernel),
  joint .b4608_1202Path 21 (by decide) ⟨4051203981400226941916820274,5287841534994388010164813824⟩ true 81 (by decide +kernel)]

theorem a27r20Valid : Route a27r20 32 32 a27r20List := by decide +kernel

theorem row27r20 : Active 20 27 :=
  leaf (b:=a27r20) (by decide) (by decide) (by decide) a27r20Valid

def a27r24 : Form := ⟨4563990491868168274,4991874990165983232⟩

def a27r24List : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨215113195081796836258123570,235280546814630667688607744⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨71704398360598945419375154,78426848938210222562869248⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨5975366530049912118281266,6535570744850851880239104⟩ true 65 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨159163388066189520138965554,174085318024506601157689344⟩ true 84 (by decide +kernel)]

theorem a27r24Valid : Route a27r24 32 32 a27r24List := by decide +kernel

theorem row27r24 : Active 24 27 :=
  leaf (b:=a27r24) (by decide) (by decide) (by decide) a27r24Valid

def a81r2 : Form := ⟨496536796177367122,14975624970497949696⟩

def a81r2List : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨23403119899505181104443186,705841640443892003065823232⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨7801039966501727034815026,235280546814630667688607744⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨650086663875143919567922,19606712234552555640717312⟩ true 65 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨2886015316345505053804594,87042659012253300578844672⟩ false 83 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨913153283687444953581874,27540841328095770886275072⟩ false 75 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨16513912103722601152,498062089990157893632⟩
      .of729_557 13 (by decide) true 84 (by decide +kernel)]

theorem a81r2Valid : Route a81r2 32 32 a81r2List := by decide +kernel

theorem row81r2 : Active 2 81 :=
  leaf (b:=a81r2) (by decide) (by decide) (by decide) a81r2Valid

def a81r29 : Form := ⟨5488411786343350354,14975624970497949696⟩

def a81r29List : List Token := [
  paired .of729_76 0 (by decide) ⟨865349256377403571136,2361183241434822606848⟩
      .of729_663 0 (by decide) false 90 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨5167838067909650049925253170,14100910759985034693772836864⟩ true 84 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨432674628188701785676,1180591620717411303424⟩
      .of81_64 0 (by decide) true 89 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨43316318291413458492,118192468620711297024⟩
      .of81_64 0 (by decide) true 74 (by decide +kernel),
  joint .b41472_40420Path 0 (by decide) ⟨1020807519587091368186627890,2785365088392105618523029504⟩ true 88 (by decide +kernel),
  joint .b41472_34660Path 0 (by decide) ⟨2452704395511806567389937458,6692424442727272325364842496⟩ true 75 (by decide +kernel),
  joint .b13824_12978Path 5 (by decide) ⟨484484818866529689875335474,1321960383748597002541203456⟩ true 79 (by decide +kernel),
  joint .b13824_12978Path 3 (by decide) ⟨2180181684899383604439017266,5948821726868686511435415552⟩ true 78 (by decide +kernel),
  joint .b4608_1202Path 2 (by decide) ⟨919764148316927458143969586,2509659166022727122011815936⟩ true 72 (by decide +kernel),
  joint .b4608_1202Path 21 (by decide) ⟨5813817826398356278638424882,15863524604983164030494441472⟩ true 81 (by decide +kernel)]

theorem a81r29Valid : Route a81r29 32 32 a81r29List := by decide +kernel

theorem row81r29 : Active 29 81 :=
  leaf (b:=a81r29) (by decide) (by decide) (by decide) a81r29Valid

def a81r56 : Form := ⟨10480286776509333586,14975624970497949696⟩

def a81r56List : List Token := [
  paired .of729_548 0 (by decide) ⟨51637823026739930405,73786976294838206464⟩
      .of729_86 0 (by decide) false 85 (by decide +kernel),
  joint .b41472_31204Path 18 (by decide) ⟨4163122260522279117597291058,5948821726868686511435415552⟩ true 78 (by decide +kernel),
  joint .b41472_31204Path 3 (by decide) ⟨462569140058031013066366258,660980191874298501270601728⟩ false 78 (by decide +kernel),
  paired .of729_548 0 (by decide) ⟨2420522954378434236,3458764513820540928⟩
      .of81_28 0 (by decide) true 79 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨19273714169084625544431922,27540841328095770886275072⟩ false 75 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨348555305430494530240,498062089990157893632⟩
      .of729_557 13 (by decide) true 84 (by decide +kernel)]

theorem a81r56Valid : Route a81r56 32 32 a81r56List := by decide +kernel

theorem row81r56 : Active 56 81 :=
  leaf (b:=a81r56) (by decide) (by decide) (by decide) a81r56Valid

theorem complete : Active 0 1 :=
  branch (r:=0) (m:=1)
    (branch (r:=0) (m:=3) row9r0 row9r3
      (branch (r:=6) (m:=9) row27r6 row27r15 row27r24))
    center
    (branch (r:=2) (m:=3)
      (branch (r:=2) (m:=9)
        (branch (r:=2) (m:=27) row81r2 row81r29 row81r56)
        row27r11 row27r20)
      row9r5 row9r8)

theorem covered (v : ℕ) : Covered (ray v) := by
  simpa only [one_mul,zero_add] using complete v

theorem entire (v : ℕ) {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) :
    Below rank P (ray v) → Q P (ray v) :=
  PowerThreadTernary.use_covered (covered v) inv

open Row314FundedBasin (Path)
open Row314ExternalFrontier (intervalCost)

theorem connected (v : ℕ) :
    Path previous (previous (ray v)) (ray v) (9*ray v-1) :=
  (Row314FundedBasin.supports_iff_path ..).mp (PowerThreadTernary.paid (covered v))

/-- Either arm in the funded interval precludes Source, independently of Below. -/
theorem no_source {v h x : ℕ} (e : parent h=ray v) (p : 0< x)
    (cost : x≤ previous (ray v)/intervalCost)
    (hit : Path previous (previous (ray v)) (ray v) x ∨
      Path previous (previous (ray v)) (9*ray v-1) x) : ¬Source h := by
  intro source
  have g:=source.gap
  rw [e] at g
  have link:=connected v
  rcases g with a|a
  · apply a _ p cost
    exact hit.elim id (fun z => Relation.EqvGen.trans _ _ _ link z)
  apply a _ p cost
  exact hit.elim (fun z => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ link) z) id

open Row314Ray40Expanded (caller)

/-- A single separation condition absorbs every universally funded purchase. -/
def Joined (b : ℕ) := Path previous (previous b) b (9*b-1)
def Separated (h : ℕ) := Source h ∧ ¬Joined (parent h)

theorem by_rank {b : ℕ} : Joined b ↔
    ∀ P : ℕ → Prop, (∀ z, P z ↔ P (shortcutStep z)) → Below rank P b → Q P b := by
  rw [Joined,←Row314FundedBasin.supports_iff_path]
  constructor
  · exact fun f _ inv => (Row314CertifiedBudgetRank.step_iff
      (W:=previous) (M:=fun c => ¬Row314ResidualBuyerRank.Live c) inv _).mp (f _ inv)
  exact fun f _ inv => (Row314CertifiedBudgetRank.step_iff
    (W:=previous) (M:=fun c => ¬Row314ResidualBuyerRank.Live c) inv _).mpr (f _ inv)

theorem by_old {b : ℕ} : Joined b ↔ Path old (old b) b (9*b-1) := by
  rw [Joined,←Row314FundedBasin.supports_iff_path,←Row314FundedBasin.supports_iff_path]
  constructor
  · exact fun f _ inv => (Row314PrepaidRank.step_iff inv _).mpr (f _ inv)
  exact fun f _ inv => (Row314PrepaidRank.step_iff inv _).mp (f _ inv)

theorem avoids_ray {h : ℕ} (s : Separated h) (v : ℕ) : parent h≠ray v :=
  fun e => s.2 (by rw [e];exact connected v)

theorem no_purchase {h : ℕ} (s : Separated h) : ¬Purchased (parent h) :=
  fun p => s.2 (by_rank.mpr (fun _ inv => Row314ResidualBuyerRank.pay inv p))

theorem no_funded {h : ℕ} (s : Separated h) (t : ℕ)
    (e : parent h=value caller t) : ¬Row314Ray40ThreeGates.Funded t := by
  intro p
  apply s.2
  rw [e]
  exact by_rank.mpr (fun _ inv => Row314Ray40ThreeGates.pay inv p)

theorem keeps_cuts {h : ℕ} (s : Separated h) : ¬PowerThreadTernary.Cut (parent h) :=
  fun p => s.2 (by_rank.mpr (fun _ inv => PowerThreadTernary.apply_cut p inv))

def Remaining (P : ℕ → Prop) :=
  ∀ h, Separated h → Below rank P (parent h) → Q P (parent h)

theorem remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    PowerThreadTernary.Remaining P ↔ Remaining P := by
  constructor
  · exact fun f h s => f h s.1 (no_purchase s) (no_funded s) (keeps_cuts s)
  intro f h src _ _ _
  by_cases hit : Joined (parent h)
  · exact by_rank.mp hit P inv
  exact f h ⟨src,hit⟩

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  PowerThreadTernary.open_steps_iff.trans (remaining invariant)

#print axioms trits
#print axioms branch
#print axioms center
#print axioms leaf
#print axioms a9r0Valid
#print axioms row9r0
#print axioms a9r3Valid
#print axioms row9r3
#print axioms a9r5Valid
#print axioms row9r5
#print axioms a9r8Valid
#print axioms row9r8
#print axioms a27r6Valid
#print axioms row27r6
#print axioms a27r11Valid
#print axioms row27r11
#print axioms a27r15Valid
#print axioms row27r15
#print axioms a27r20Valid
#print axioms row27r20
#print axioms a27r24Valid
#print axioms row27r24
#print axioms a81r2Valid
#print axioms row81r2
#print axioms a81r29Valid
#print axioms row81r29
#print axioms a81r56Valid
#print axioms row81r56
#print axioms complete
#print axioms covered
#print axioms entire
#print axioms connected
#print axioms no_source
#print axioms by_rank
#print axioms by_old
#print axioms avoids_ray
#print axioms no_purchase
#print axioms no_funded
#print axioms keeps_cuts
#print axioms remaining
#print axioms open_steps_iff
end CollatzConjecture.PowerThreadLine
