import Collatz.Ledger.PowerGate504Cascade

/-!
# Binary cover on line A

Every path of comparisons carries an exact parity condition. Each
surviving comparison is replaced by comparisons with physical
height-one Shield inputs at the same sparse caller. The original
caller separately retains the high-coefficient alternative.
-/
namespace CollatzConjecture.PowerGate504Binary
open PowerGate504Price (Inv aligned)
open PowerGate504Demand (A G)
open PowerGate504Four (Route Calls details)
open PowerGate504Cascade (End Pick Proxy)
open PowerGate504Sparse (Ordinary)
open PowerThreadTernary (Token joint paired sub sub_value)
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open Row314BatchRetainedShield (K stock)
open Row314PrepaidFrontier (old)
open Row314ResidualBuyerRank (rank)
open Row314CommonRank (Below parent)
open Row314CriticalOriginal (L)
open Row314CommonSparse (cost)
open ThreeLowPairRank (Q)
open AffineHelperChain (Hop chainOK)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 80000
set_option maxHeartbeats 130000000
set_option exponentiation.threshold 4096

def line : Form := ⟨55305784000594,90275517038592⟩

theorem addr (n : ℕ) : value line n=A n := by unfold line value A G;dsimp;ring

theorem price (n : ℕ) : old (A n)=L*A n := by
  have one : A n%576=82 := by unfold A G;omega
  have off:=PowerGate504Demand.clear (b:=A n) (by unfold PowerGate504Demand.InChart A G;omega)
  exact Row314CriticalOriginal.at_shield one (PowerGate504Demand.first n) off

def scale (r k : ℕ) (s : Token) : Token :=
  let w : Form := ⟨r,2^k⟩
  ⟨⟨sub s.hop.form w,s.hop.backwards,s.hop.inClock+k,s.hop.outClock+k⟩, fun z => by
    dsimp only
    rw [sub_value]
    exact s.duty _⟩

def Indexed (p r k : ℕ) (rs : List Token) :=
  Route (p*2^30) 1 (sub line ⟨r,2^k⟩) (21+k) (rs.map (scale r k))

instance (p r k : ℕ) (rs : List Token) : Decidable (Indexed p r k rs) := by
  unfold Indexed;infer_instance
def g0 : Token :=
  joint .b41472_12772Path 0 (by decide) ⟨9998480186171346742186546,16320498564797493858533376⟩ false 79 (by decide +kernel)

def g1 : Token :=
  paired .of729_90 0 (by decide) ⟨67120738153020266,109561042308169728⟩
    .of729_491 12 (by decide) false 58 (by decide +kernel)

def g2 : Token :=
  paired .of729_548 0 (by decide) ⟨1059477084072043813,1729382256910270464⟩
    .of729_86 0 (by decide) true 78 (by decide +kernel)

def g3 : Token :=
  joint .b41472_37042Path 0 (by decide) ⟨9008792976581296643100466,14705034175914416730537984⟩ false 63 (by decide +kernel)

def g4 : Token :=
  paired .of729_600 0 (by decide) ⟨4655905154613473,7599824371187712⟩
    .of81_73 0 (by decide) false 70 (by decide +kernel)

def g5 : Token :=
  paired .of729_76 0 (by decide) ⟨176579514012007500,288230376151711744⟩
    .of81_64 0 (by decide) true 77 (by decide +kernel)

def g6 : Token :=
  joint .b41472_40420Path 0 (by decide) ⟨3749430069814239715018546,6120186961799060196950016⟩ false 76 (by decide +kernel)

def g7 : Token :=
  joint .b41472_40420Path 6 (by decide) ⟨4745372432108647139320114,7745861623526935561764864⟩ false 70 (by decide +kernel)

def g8 : Token :=
  joint .b41472_12772Path 0 (by decide) ⟨3163581621405764750709298,5163907749017957041176576⟩ true 71 (by decide +kernel)

def g9 : Token :=
  joint .b13824_12978Path 5 (by decide) ⟨833206682180932048341298,1360041547066457821544448⟩ true 77 (by decide +kernel)

def g10 : Token :=
  joint .b13824_12978Path 1 (by decide) ⟨65907950445952632730162,107581411437874105024512⟩ true 67 (by decide +kernel)

def g11 : Token :=
  joint .b41472_37042Path 0 (by decide) ⟨14646211210211694464818,23906980319527578894336⟩ false 68 (by decide +kernel)

def g12 : Token :=
  joint .b41472_12772Path 0 (by decide) ⟨5624145104721291353297458,9180280442698590295425024⟩ true 75 (by decide +kernel)

def g13 : Token :=
  joint .b124416_75954Path 1 (by decide) ⟨6665653457447456064270898,10880332376531662572355584⟩ true 80 (by decide +kernel)

def g14 : Token :=
  joint .b41472_15538Path 0 (by decide) ⟨7498860139628390184836914,12240373923598120393900032⟩ false 77 (by decide +kernel)

def g15 : Token :=
  paired .of729_76 0 (by decide) ⟨39775252238826188,64925062108545024⟩
    .of81_64 0 (by decide) false 59 (by decide +kernel)

def g16 : Token :=
  joint .b41472_22194Path 0 (by decide) ⟨13331306914894914242349106,21760664753063325144711168⟩ false 81 (by decide +kernel)

def g17 : Token :=
  joint .b41472_26596Path 0 (by decide) ⟨3332826728723692945290034,5440166188265831286177792⟩ false 79 (by decide +kernel)

def g18 : Token :=
  joint .b4608_1202Path 3 (by decide) ⟨1666413364361846472644914,2720083094132915643088896⟩ false 78 (by decide +kernel)

def g19 : Token :=
  paired .of729_357 0 (by decide) ⟨227595818932,371504185344⟩
    .of243_0 17 (by decide) false 43 (by decide +kernel)

def g20 : Token :=
  joint .b4608_1202Path 2 (by decide) ⟨41707374891578851926322,68078861925529707085824⟩ true 60 (by decide +kernel)

def g21 : Token :=
  joint .b4608_1202Path 1 (by decide) ⟨4218108828540913024452658,6885210332023942721568768⟩ true 73 (by decide +kernel)

def g22 : Token :=
  paired .of729_170 0 (by decide) ⟨264869271018003167,432345564227567616⟩
    .of243_7 18 (by decide) true 77 (by decide +kernel)

def g23 : Token :=
  paired .of729_90 0 (by decide) ⟨66217317754500778,108086391056891904⟩
    .of729_491 12 (by decide) false 77 (by decide +kernel)

def g24 : Token :=
  paired .of729_548 0 (by decide) ⟨1412636112096016634,2305843009213693952⟩
    .of729_87 5 (by decide) false 80 (by decide +kernel)

def g25 : Token :=
  joint .b41472_31204Path 0 (by decide) ⟨87877267261269002832178,143441881917165473366016⟩ true 69 (by decide +kernel)

def g26 : Token :=
  paired .of729_600 0 (by decide) ⟨3103936769742185,5066549580791808⟩
    .of81_28 0 (by decide) true 71 (by decide +kernel)

def g27 : Token :=
  paired .of729_76 0 (by decide) ⟨2383823439161998284,3891110078048108544⟩
    .of81_64 0 (by decide) false 76 (by decide +kernel)

def g28 : Token :=
  joint .b124416_106674Path 4 (by decide) ⟨2499620046542731423719730,4080124641199373464633344⟩ false 77 (by decide +kernel)

def g29 : Token :=
  joint .b124416_60594Path 0 (by decide) ⟨10677087972244461716010802,17428188652935605013970944⟩ false 68 (by decide +kernel)

def g30 : Token :=
  joint .b13824_11442Path 12 (by decide) ⟨2669271993061115428963378,4357047163233901253492736⟩ true 66 (by decide +kernel)

def g31 : Token :=
  joint .b124416_8370Path 1 (by decide) ⟨1779514662040743553620274,2904698108822600835661824⟩ false 67 (by decide +kernel)

def g32 : Token :=
  joint .b41472_12772Path 0 (by decide) ⟨4218108828541022362178098,6885210332023942721568768⟩ true 73 (by decide +kernel)

def g33 : Token :=
  joint .b41472_28338Path 0 (by decide) ⟨915388200638211515698,1494186269970473680896⟩ true 64 (by decide +kernel)

def g34 : Token :=
  joint .b41472_33508Path 0 (by decide) ⟨13331306914895079943213618,21760664753063325144711168⟩ false 81 (by decide +kernel)

def g35 : Token :=
  paired .of729_220 3 (by decide) ⟨9311810309226912,15199648742375424⟩
    .of2187_20 12 (by decide) false 75 (by decide +kernel)

def g36 : Token :=
  joint .b4608_2738Path 2 (by decide) ⟨4882070403404124583474,7968993439842526298112⟩ false 68 (by decide +kernel)

def g37 : Token :=
  joint .b4608_2738Path 1 (by decide) ⟨171635287619676254770,280159925619463815168⟩ false 60 (by decide +kernel)

def g38 : Token :=
  joint .b41472_37042Path 0 (by decide) ⟨208301670545232575582002,340010386766614455386112⟩ true 75 (by decide +kernel)

def g39 : Token :=
  paired .of729_600 0 (by decide) ⟨2759054906437601,4503599627370496⟩
    .of81_73 0 (by decide) true 74 (by decide +kernel)

def g40 : Token :=
  joint .b124416_23730Path 0 (by decide) ⟨62561062337369830377778,102118292888294560628736⟩ true 59 (by decide +kernel)

def g41 : Token :=
  joint .b124416_65202Path 4 (by decide) ⟨6665653457447534145077554,10880332376531662572355584⟩ true 80 (by decide +kernel)

def branch0 : List Token := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28]
def branch1 : List Token := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g26,g27,g28]
def branch2 : List Token := [g0,g1,g2,g3,g4,g5,g26,g27,g28]
def branch3 : List Token := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g29,g30,g31,g32,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28]
def branch4 : List Token := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28]
def branch5 : List Token := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g33,g26,g27,g28]
def branch6 : List Token := [g33,g26,g27,g28]
def branch7 : List Token := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g34,g35,g31,g32,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28]
def branch8 : List Token := [g36,g37,g33,g26,g27,g28]
def branch9 : List Token := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g38,g26,g27,g28]
def branch10 : List Token := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g39,g40,g41,g32,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28]
def branch11 : List Token := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28]

theorem route0 : Indexed 225 0 2 branch0 := by decide +kernel
theorem route1 : Indexed 225 2 5 branch1 := by decide +kernel
theorem route2 : Indexed 225 18 6 branch2 := by decide +kernel
theorem route3 : Indexed 225 50 6 branch3 := by decide +kernel
theorem route4 : Indexed 225 10 4 branch4 := by decide +kernel
theorem route5 : Indexed 225 6 4 branch5 := by decide +kernel
theorem route6 : Indexed 225 14 7 branch6 := by decide +kernel
theorem route7 : Indexed 225 78 7 branch7 := by decide +kernel
theorem route8 : Indexed 225 46 6 branch8 := by decide +kernel
theorem route9 : Indexed 225 30 5 branch9 := by decide +kernel
theorem route10 : Indexed 225 1 2 branch10 := by decide +kernel
theorem route11 : Indexed 225 3 2 branch11 := by decide +kernel


variable {P : ℕ → Prop} {x y f : Form} {h : Hop} {r k p n z u c : ℕ} {rs : List Token}

/-- True exactly when an even number of tests on the path fail. -/
def Balance (test : ℕ → Prop) (n : ℕ) : List Token → Prop
  | [] => True
  | t::ts => test (value t.hop.form n) ↔ Balance test n ts

theorem across (inv : Inv P) (good : h.Valid) (n : ℕ) :
    (P (value h.entry n) ↔ P (value h.exit n)) ↔ Q P (value h.form n) := by
  obtain ⟨pos,i,j⟩:=good
  obtain ⟨l1,h1⟩:=endpoints_labels inv (k:=n) pos i
  obtain ⟨l2,h2⟩:=endpoints_labels inv (k:=n) pos j
  cases e:h.backwards
  · simp only [Hop.entry,Hop.exit,e,Bool.false_eq_true,ite_false]
    exact iff_congr l1.symm h2.symm
  simp only [Hop.entry,Hop.exit,e,ite_true]
  exact (iff_congr h1.symm l2.symm).trans iff_comm

theorem telescope (inv : Inv P) (n : ℕ)
    (valid : ((rs.map Token.hop).all fun h => decide h.Valid)=true)
    (chain : chainOK x (rs.map Token.hop) y=true) :
    (P (value x n) ↔ P (value y n)) ↔ Balance (Q P) n rs := by
  induction rs generalizing x with
  | nil =>
    have eq : x=y:=of_decide_eq_true chain
    simp [eq,Balance]
  | cons a as ih =>
    obtain ⟨one,rest⟩:=Bool.and_eq_true_iff.mp valid
    obtain ⟨e,tail⟩:=Bool.and_eq_true_iff.mp chain
    rw [Balance,show x=a.hop.entry from of_decide_eq_true e,
      ←across inv (h:=a.hop) (of_decide_eq_true one) n,←ih rest tail]
    tauto

theorem parity (inv : Inv P) (check : Route p 1 f k rs) (n : ℕ) :
    Q P (value f n) ↔ Balance (Q P) n rs := by
  obtain ⟨pos,dvd,hs,chain,_⟩:=check
  obtain ⟨lo,hi⟩:=endpoints_labels inv (k:=n) pos dvd
  exact (iff_congr lo hi).trans (telescope inv n hs chain)

theorem replace {test : ℕ → Prop}
    (eq : ∀ c, Calls rs n c → (Q P c ↔ test c)) :
    Balance (Q P) n rs ↔ Balance test n rs := by
  induction rs with
  | nil => exact Iff.rfl
  | cons t ts ih =>
    rw [Balance,Balance]
    exact iff_congr (eq _ ⟨t,List.mem_cons_self,rfl⟩)
      (ih fun c call => by
        obtain ⟨s,m,e⟩:=call
        exact eq c ⟨s,List.mem_cons_of_mem _ m,e⟩)

theorem unshift (test : ℕ → Prop) (rs : List Token) (r k z : ℕ) :
    Balance test z (rs.map (scale r k)) ↔ Balance test (r+2^k*z) rs := by
  induction rs with
  | nil => exact Iff.rfl
  | cons t ts ih =>
    simp only [List.map_cons,Balance]
    refine iff_congr ?_ ih
    dsimp only [scale]
    rw [sub_value]
    exact Iff.rfl


inductive Code : ℕ → ℕ → List Token → Prop where
  | b0 : Code 0 2 branch0
  | b1 : Code 2 5 branch1
  | b2 : Code 18 6 branch2
  | b3 : Code 50 6 branch3
  | b4 : Code 10 4 branch4
  | b5 : Code 6 4 branch5
  | b6 : Code 14 7 branch6
  | b7 : Code 78 7 branch7
  | b8 : Code 46 6 branch8
  | b9 : Code 30 5 branch9
  | b10 : Code 1 2 branch10
  | b11 : Code 3 2 branch11

theorem valid (h : Code r k rs) : Indexed 225 r k rs := by
  cases h with
  | b0 => exact route0
  | b1 => exact route1
  | b2 => exact route2
  | b3 => exact route3
  | b4 => exact route4
  | b5 => exact route5
  | b6 => exact route6
  | b7 => exact route7
  | b8 => exact route8
  | b9 => exact route9
  | b10 => exact route10
  | b11 => exact route11

def Listed (n : ℕ) (rs : List Token) :=
  ∃ r k z, Code r k rs ∧ n=r+2^k*z

theorem listed (n : ℕ) : ∃ rs, Listed n rs := by
  by_cases h0 : n%4=0
  · exact ⟨_,_,_,n/4,.b0,by omega⟩
  by_cases h1 : n%32=2
  · exact ⟨_,_,_,n/32,.b1,by omega⟩
  by_cases h2 : n%64=18
  · exact ⟨_,_,_,n/64,.b2,by omega⟩
  by_cases h3 : n%64=50
  · exact ⟨_,_,_,n/64,.b3,by omega⟩
  by_cases h4 : n%16=10
  · exact ⟨_,_,_,n/16,.b4,by omega⟩
  by_cases h5 : n%16=6
  · exact ⟨_,_,_,n/16,.b5,by omega⟩
  by_cases h6 : n%128=14
  · exact ⟨_,_,_,n/128,.b6,by omega⟩
  by_cases h7 : n%128=78
  · exact ⟨_,_,_,n/128,.b7,by omega⟩
  by_cases h8 : n%64=46
  · exact ⟨_,_,_,n/64,.b8,by omega⟩
  by_cases h9 : n%32=30
  · exact ⟨_,_,_,n/32,.b9,by omega⟩
  by_cases h10 : n%4=1
  · exact ⟨_,_,_,n/4,.b10,by omega⟩
  by_cases h11 : n%4=3
  · exact ⟨_,_,_,n/4,.b11,by omega⟩
  omega


def Modest (n c : ℕ) := 0<c ∧ c%9=1 ∧ stock c < 225*(2^30*A n)

theorem bound (h : Modest n c) : 2*(K*stock c) ≤ 729*old (A n) := by
  rw [price,L,Nat.mul_assoc,Nat.mul_left_comm 2 K,Nat.mul_left_comm 729 K]
  exact Nat.mul_le_mul_left _ (by have :=h.2.2;omega)

def OldTest (P : ℕ → Prop) (n c : ℕ) : Prop :=
  ∀ u, Pick c u → End (A n) u →
    (2^35*u < 225*A n ∨ (Ordinary u ∧ A n ≤ u ∧ u < 225*A n)) → Q P u

def SparseTest (P : ℕ → Prop) (n c : ℕ) : Prop :=
  ∀ u, Proxy (A n) c u → A n ≤ u → u < 225*A n → Q P u

theorem old_test (inv : Inv P) (lo : Below old P (A n)) (h : Modest n c) :
    Q P c ↔ OldTest P n c := by
  constructor
  · exact fun hit _ m _ _ => (aligned m.pair P inv).mp hit
  intro solve
  by_contra bad
  obtain ⟨u,m,no⟩:=PowerGate504Cascade.minimum inv h.1 h.2.1 bad
  have budget:=bound h
  have cap : K*stock c ≤ 2^178*old (A n) := by omega
  have notFive : ¬PowerGate504Sparse.UnitFloor u := by
    intro five
    obtain ⟨h,rfl,anchor⟩:=PowerGate504Cascade.exceptional inv lo m no five cap
    apply no
    apply PowerGate504Four.anchor inv lo anchor
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left K
      ((PowerGate504Cascade.floor_price _).trans m.le))).trans budget
  have last:=PowerGate504Cascade.endpoint inv lo m no cap notFive
  apply no
  apply solve u m last
  have hi:=m.le.trans_lt h.2.2
  rcases last.shape with tiny|one
  · left;omega
  right
  have start:=(PowerGate504Cascade.window (price n) (x:=c) (u:=u) ⟨m,last,one⟩).1
  have fee:=one.2.2
  exact ⟨one,start,by omega⟩

theorem sparse_test (inv : Inv P) (lo : Below cost P (A n)) (h : Modest n c) :
    Q P c ↔ SparseTest P n c := by
  have prot : A n%144≠10 := by unfold A G;omega
  rw [PowerGate504Cascade.replace_iff inv prot lo h.1 h.2.1 (bound h)]
  constructor
  · exact fun solve u p _ _ => solve u p
  intro solve u m
  obtain ⟨a,b⟩:=PowerGate504Cascade.window (price n) m
  exact solve u m a (by have :=h.2.2;omega)

theorem step {test : ℕ → Prop} (inv : Inv P) (entry : Listed n rs)
    (bridge : ∀ c, Modest n c → (Q P c ↔ test c)) :
    Q P (A n) ↔ Balance test n rs := by
  obtain ⟨r,k,z,code,rfl⟩:=entry
  have chk:=valid code
  have eq : value (sub line ⟨r,2^k⟩) z=A (r+2^k*z) :=
    (sub_value ..).trans (addr _)
  rw [←eq]
  refine (parity inv chk z).trans (Iff.trans (replace ?_) (unshift ..))
  intro c call
  obtain ⟨pos,row,_,_,fee,_,lt⟩:=details chk call
  rw [one_mul,eq,Nat.mul_assoc] at lt
  exact bridge c ⟨pos,row,fee.trans_lt lt⟩


open PowerGate504Demand (InChart)
open PowerThreadLine (Separated)
open Row314CommonSparse (Needed)
open Row314CriticalTransfer (Valid)
open PowerGate504Sparse (Load Main Original)

def Solves (W : ℕ → ℕ) (test : (ℕ → Prop) → ℕ → ℕ → Prop) (P : ℕ → Prop) : Prop :=
  ∀ n rs, Listed n rs → Below W P (A n) → Balance (test P n) n rs

theorem old_iff (inv : Inv P) :
    (∀ n, Below rank P (A n) → Q P (A n)) ↔ Solves old OldTest P := by
  constructor
  · intro pay n rs e lo
    exact (step (test:=OldTest P n) inv e (fun _ m => old_test inv lo m)).mp
      ((Row314CriticalHead.step inv (A n)).mpr (pay n) lo)
  intro solve n
  apply (Row314CriticalHead.step inv (A n)).mp
  intro lo
  obtain ⟨rs,e⟩:=listed n
  exact (step (test:=OldTest P n) inv e (fun _ m => old_test inv lo m)).mpr
    (solve n rs e lo)

theorem sparse_iff (inv : Inv P) :
    (∀ n, Below cost P (A n) → Q P (A n)) ↔ Solves cost SparseTest P := by
  constructor
  · intro pay n rs e lo
    exact (step (test:=SparseTest P n) inv e (fun _ m => sparse_test inv lo m)).mp (pay n lo)
  intro solve n lo
  obtain ⟨rs,e⟩:=listed n
  exact (step (test:=SparseTest P n) inv e (fun _ m => sparse_test inv lo m)).mpr
    (solve n rs e lo)

def AtOld (P : ℕ → Prop) :=
  (∀ h, Separated h → ¬InChart (parent h) → Below rank P (parent h) → Q P (parent h)) ∧
  Solves old OldTest P ∧ ∀ n, Load old Original P n

def Remaining (P : ℕ → Prop) :=
  (∀ b, Valid b → Needed b → ¬InChart b → Below cost P b → Q P b) ∧
  Solves cost SparseTest P ∧ ∀ n, Load cost Main P n

theorem original_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ AtOld ReachesOne :=
  PowerGate504Sparse.original_iff.trans (and_congr Iff.rfl (and_congr (old_iff invariant) Iff.rfl))

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  PowerGate504Sparse.open_steps_iff.trans (and_congr Iff.rfl (and_congr (sparse_iff invariant) Iff.rfl))

#print axioms addr
#print axioms price
#print axioms route0
#print axioms route1
#print axioms route2
#print axioms route3
#print axioms route4
#print axioms route5
#print axioms route6
#print axioms route7
#print axioms route8
#print axioms route9
#print axioms route10
#print axioms route11
#print axioms across
#print axioms telescope
#print axioms parity
#print axioms replace
#print axioms unshift
#print axioms valid
#print axioms listed
#print axioms bound
#print axioms old_test
#print axioms sparse_test
#print axioms step
#print axioms old_iff
#print axioms sparse_iff
#print axioms original_iff
#print axioms open_steps_iff
end CollatzConjecture.PowerGate504Binary
