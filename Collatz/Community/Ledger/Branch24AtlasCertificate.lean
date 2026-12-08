import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic


/-!
Signed inverse-log factoring of the existing C4 dual-root certificates.
The group/order argument is classical. The order and mod-eight proof
presentations adapt C4's exact DualRootExclusion source, with its original
Mathlib/order/Run authors credited. This implementation shares one inverse
log per cofactor and per target; it makes no novelty claim for discrete logs.
No numerical census, native_decide, axiom, or external oracle is assumed.
Harness label GPT-6.1-Sol.
-/
namespace CollatzConjecture.Branch24SignedLogTheory
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def modulus : ℕ := 562949953421312
def period : ℕ := 140737488355328
def exponentCeiling : ℕ := 10260298059
abbrev R := ZMod modulus
abbrev fastPow := Mathlib.Tactic.Primality.powMod

theorem fastPow_def (b e m : ℕ) : fastPow b e m=b^e%m :=
  Mathlib.Tactic.Primality.powMod_def b e m

theorem modulus_eq : modulus=2^49 := by decide
theorem period_eq : period=2^47 := by decide
theorem ceiling_lt_period : exponentCeiling<period := by decide

private theorem fastPow_cast (e : ℕ) :
    ((fastPow 3 e modulus:ℕ):R)=(3:R)^e := by
  rw [fastPow_def,ZMod.natCast_mod]
  simp only [Nat.cast_pow,Nat.cast_ofNat]

theorem exact_order : orderOf (3:R)=period := by
  have hp : fastPow 3 period modulus=1 := by decide +kernel
  have hhalf : fastPow 3 (2^46) modulus≠1 := by decide +kernel
  have hm : 1<modulus := by decide
  have hfin : (3:R)^period=1 := by
    rw [←fastPow_cast,hp,Nat.cast_one]
  have hne : (3:R)^(2^46)≠1 := by
    intro he
    have hc : ((fastPow 3 (2^46) modulus:ℕ):R)=(1:ℕ) := by
      rw [fastPow_cast]
      simpa only [Nat.cast_one] using he
    have hh := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hc
    have hv : fastPow 3 (2^46) modulus<modulus := by
      rw [fastPow_def]
      exact Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hm] at hh
    exact hhalf hh
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hh := orderOf_eq_prime_pow (x:=(3:R)) (p:=2) (n:=46) hne
    (by simpa only [period_eq] using hfin)
  simpa only [period_eq] using hh

structure Log where
  negative : Bool
  exponent : ℕ
  deriving DecidableEq, Inhabited, Repr

def signNat (negative : Bool) : ℕ := if negative then modulus-1 else 1
def sign (negative : Bool) : R := if negative then -1 else 1

theorem sign_cast (negative : Bool) : (signNat negative:R)=sign negative := by
  cases negative with
  | false => rfl
  | true =>
    change ((modulus-1:ℕ):ZMod modulus)= -1
    rw [Nat.cast_sub (by decide : 1≤modulus),ZMod.natCast_self,Nat.cast_one,zero_sub]

def logCheck (value : ℕ) (l : Log) : Bool :=
  decide (l.exponent<period ∧
    (fastPow 3 l.exponent modulus*value)%modulus=signNat l.negative)

def SoundLog (value : ℕ) (l : Log) : Prop :=
  l.exponent<period ∧ (3:R)^l.exponent*(value:R)=sign l.negative

theorem logCheck_sound (value : ℕ) (l : Log) (h : logCheck value l=true) :
    SoundLog value l := by
  have hh : l.exponent<period ∧
      (fastPow 3 l.exponent modulus*value)%modulus=signNat l.negative :=
    of_decide_eq_true h
  refine ⟨hh.1,?_⟩
  have hc := congrArg (fun n : ℕ=>(n:R)) hh.2
  simpa only [ZMod.natCast_mod,Nat.cast_mul,fastPow_cast,sign_cast] using hc

def root (l c : Log) : ℕ := (l.exponent+period-c.exponent)%period

theorem root_lt (l c : Log) : root l c<period := by
  exact Nat.mod_lt _ (by decide)

theorem root_identity {t target : ℕ} {l c : Log}
    (ht : t%2=1) (hl : SoundLog t l) (hc : SoundLog target c)
    (hs : l.negative=c.negative) :
    (3:R)^(root l c)*(t:R)=(target:R) := by
  have hrmod : (root l c+c.exponent)%period=l.exponent := by
    have hlr := hl.1
    have hcr := hc.1
    unfold root period at *
    omega
  have he : (3:R)^(root l c+c.exponent)=(3:R)^l.exponent := by
    calc
      _=(3:R)^((root l c+c.exponent)%orderOf (3:R)) :=
        (pow_mod_orderOf (3:R) _).symm
      _=_ := by rw [exact_order,hrmod]
  have hprod : (3:R)^c.exponent*((3:R)^(root l c)*(t:R))=
      (3:R)^c.exponent*(target:R) := by
    calc
      _=(3:R)^(root l c+c.exponent)*(t:R) := by rw [pow_add];ring
      _=(3:R)^l.exponent*(t:R) := by rw [he]
      _=sign l.negative := hl.2
      _=sign c.negative := by rw [hs]
      _=(3:R)^c.exponent*(target:R) := hc.2.symm
  have hu : IsUnit (3:R) :=
    (ZMod.isUnit_iff_coprime 3 modulus).mpr (by decide)
  exact (hu.pow c.exponent).mul_left_cancel hprod

private theorem pow3_mod8_cases (a : ℕ) :
    (3:ZMod 8)^a=1 ∨ (3:ZMod 8)^a=3 := by
  have hsquare : (3:ZMod 8)^2=1 := by decide
  have hp : (3:ZMod 8)^a=(3:ZMod 8)^(a%2) := by
    calc
      _=(3:ZMod 8)^(a%2+2*(a/2)) := by rw [Nat.mod_add_div]
      _=(3:ZMod 8)^(a%2) := by rw [pow_add,pow_mul,hsquare];simp
  have ha : a%2=0 ∨ a%2=1 := by omega
  rcases ha with ha|ha
  · left;rw [hp,ha,pow_zero]
  · right;rw [hp,ha,pow_one]

def pairCheck (t target : ℕ) (l c : Log) : Bool :=
  if l.negative=c.negative then decide (root l c=0 ∨ exponentCeiling<root l c)
  else decide (target%8≠t%8 ∧ target%8≠(3*t)%8)

theorem pairCheck_sound {t target : ℕ} {l c : Log}
    (ht : t%2=1) (hl : SoundLog t l) (hc : SoundLog target c)
    (h : pairCheck t target l c=true) :
    ∀ a : ℕ,0<a → a≤exponentCeiling → (3^a*t)%modulus≠target%modulus := by
  intro a ha hU heq
  by_cases hs : l.negative=c.negative
  · have hsep : root l c=0 ∨ exponentCeiling<root l c := by
      simpa only [pairCheck,ite_eq_left hs,decide_eq_true_eq] using h
    have hroot := root_identity ht hl hc hs
    have hpow : (3:R)^a*(t:R)=(3:R)^(root l c)*(t:R) := by
      have hz := (ZMod.natCast_eq_natCast_iff' _ _ modulus).mpr heq
      simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hz
      exact hz.trans hroot.symm
    have hodd : Odd t := Nat.odd_iff.mpr ht
    have hcop : Nat.Coprime t modulus := by
      rw [modulus_eq,Nat.coprime_pow_right_iff (by decide : 0<49)]
      exact Nat.coprime_two_right.mpr hodd
    have hu : IsUnit (t:R) := (ZMod.isUnit_iff_coprime t modulus).mpr hcop
    have he := hu.mul_right_cancel hpow
    have haord : a<orderOf (3:R) := by rw [exact_order];exact hU.trans_lt ceiling_lt_period
    have hrord : root l c<orderOf (3:R) := by rw [exact_order];exact root_lt l c
    have har : a=root l c := pow_injOn_Iio_orderOf haord hrord he
    rcases hsep with hzero | hbig <;> omega
  · have hx : target%8≠t%8 ∧ target%8≠(3*t)%8 := by
      simpa only [pairCheck,ite_eq_right hs,decide_eq_true_eq] using h
    have hc8 : Nat.ModEq 8 (3^a*t) target :=
      Nat.ModEq.of_dvd (by norm_num [modulus] : 8∣modulus) heq
    have hz : (3:ZMod 8)^a*(t:ZMod 8)=(target:ZMod 8) := by
      have hc' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc8
      simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hc'
    rcases pow3_mod8_cases a with h0|h1
    · rw [h0,one_mul] at hz
      exact hx.1 ((ZMod.natCast_eq_natCast_iff' _ _ _).mp hz).symm
    · rw [h1] at hz
      have hn : ((3*t:ℕ):ZMod 8)=(target:ZMod 8) := by
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using hz
      exact hx.2 ((ZMod.natCast_eq_natCast_iff' _ _ _).mp hn).symm

#print axioms exact_order
#print axioms root_identity
#print axioms pairCheck_sound
end CollatzConjecture.Branch24SignedLogTheory


/-! Untrusted literal atlas; all log identities, signs, exponent separation,
cofactor coverage and the exact-order argument are checked by Lean below.
C4's dual-root method and original Mathlib/group authors retain credit.
This compresses paired certificates; no new analytic estimate is claimed. -/
namespace CollatzConjecture.Branch24LogAtlas
open Branch24SignedLogTheory
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false

structure Cofactor where
  t : ℕ
  h : ℕ
  inverseLog : Log
  deriving DecidableEq, Inhabited, Repr

def cofactors : List Cofactor := [
  ⟨1,0,⟨false,0⟩⟩,
  ⟨3,2,⟨false,140737488355327⟩⟩,
  ⟨5,3,⟨true,25907951026933⟩⟩,
  ⟨7,3,⟨true,108095681592146⟩⟩,
  ⟨9,4,⟨false,140737488355326⟩⟩,
  ⟨11,4,⟨false,57327424717273⟩⟩,
  ⟨13,4,⟨true,15824746747323⟩⟩,
  ⟨15,4,⟨true,25907951026932⟩⟩,
  ⟨17,5,⟨false,77924081738316⟩⟩,
  ⟨19,5,⟨false,137244211148163⟩⟩,
  ⟨21,5,⟨true,108095681592145⟩⟩,
  ⟨23,5,⟨true,57299199598566⟩⟩,
  ⟨25,5,⟨false,51815902053866⟩⟩,
  ⟨27,5,⟨false,140737488355325⟩⟩,
  ⟨29,5,⟨true,28653250277047⟩⟩,
  ⟨31,5,⟨true,9508882338600⟩⟩,
  ⟨33,6,⟨false,57327424717272⟩⟩,
  ⟨35,6,⟨false,134003632619079⟩⟩,
  ⟨37,6,⟨true,69521427522285⟩⟩,
  ⟨39,6,⟨true,15824746747322⟩⟩,
  ⟨41,6,⟨false,98641801733398⟩⟩,
  ⟨43,6,⟨false,56279207445857⟩⟩,
  ⟨45,6,⟨true,25907951026931⟩⟩,
  ⟨47,6,⟨true,48050134456476⟩⟩,
  ⟨49,6,⟨false,75453874828964⟩⟩,
  ⟨51,6,⟨false,77924081738315⟩⟩,
  ⟨53,6,⟨true,53042138116553⟩⟩,
  ⟨55,6,⟨true,83235375744206⟩⟩,
  ⟨57,6,⟨false,137244211148162⟩⟩,
  ⟨59,6,⟨false,118309264611845⟩⟩,
  ⟨61,6,⟨true,8436745325167⟩⟩,
  ⟨63,6,⟨true,108095681592144⟩⟩,
  ⟨65,7,⟨false,41732697774256⟩⟩,
  ⟨67,7,⟨false,17075819604367⟩⟩,
  ⟨69,7,⟨true,57299199598565⟩⟩,
  ⟨71,7,⟨true,86657737725218⟩⟩,
  ⟨73,7,⟨false,4155513835310⟩⟩,
  ⟨75,7,⟨false,51815902053865⟩⟩,
  ⟨77,7,⟨true,24685617954091⟩⟩,
  ⟨79,7,⟨true,135447479214916⟩⟩,
  ⟨81,7,⟨false,140737488355324⟩⟩,
  ⟨83,7,⟨false,67132553649171⟩⟩,
  ⟨85,7,⟨true,103832032765249⟩⟩,
  ⟨87,7,⟨true,28653250277046⟩⟩,
  ⟨89,7,⟨false,106074528156186⟩⟩,
  ⟨91,7,⟨false,123920428339469⟩⟩,
  ⟨93,7,⟨true,9508882338599⟩⟩,
  ⟨95,7,⟨true,22414673819768⟩⟩,
  ⟨97,7,⟨false,59955163169928⟩⟩,
  ⟨99,7,⟨false,57327424717271⟩⟩,
  ⟨101,7,⟨true,32408684739037⟩⟩,
  ⟨103,7,⟨true,28961024719242⟩⟩,
  ⟨105,7,⟨false,134003632619078⟩⟩,
  ⟨107,7,⟨false,61530416939889⟩⟩,
  ⟨109,7,⟨true,118998315091043⟩⟩,
  ⟨111,7,⟨true,69521427522284⟩⟩,
  ⟨113,7,⟨false,60673428618836⟩⟩,
  ⟨115,7,⟨false,83207150625499⟩⟩,
  ⟨117,7,⟨true,15824746747321⟩⟩,
  ⟨119,7,⟨true,45282274975134⟩⟩,
  ⟨121,7,⟨false,114654849434546⟩⟩,
  ⟨123,7,⟨false,98641801733397⟩⟩,
  ⟨125,7,⟨true,77723853080799⟩⟩,
  ⟨127,7,⟨true,110735642741408⟩⟩,
  ⟨129,8,⟨false,56279207445856⟩⟩,
  ⟨131,8,⟨false,86093530892063⟩⟩,
  ⟨133,8,⟨true,104602404384981⟩⟩,
  ⟨135,8,⟨true,25907951026930⟩⟩,
  ⟨137,8,⟨false,43054653125214⟩⟩,
  ⟨139,8,⟨false,5104154557945⟩⟩,
  ⟨141,8,⟨true,48050134456475⟩⟩,
  ⟨143,8,⟨true,73152171464596⟩⟩,
  ⟨145,8,⟨false,54561201303980⟩⟩,
  ⟨147,8,⟨false,75453874828963⟩⟩,
  ⟨149,8,⟨true,59657482060593⟩⟩,
  ⟨151,8,⟨true,122641639854470⟩⟩,
  ⟨153,8,⟨false,77924081738314⟩⟩,
  ⟨155,8,⟨false,35416833365533⟩⟩,
  ⟨157,8,⟨true,35679430601623⟩⟩,
  ⟨159,8,⟨true,53042138116552⟩⟩,
  ⟨161,8,⟨false,24657392835384⟩⟩,
  ⟨163,8,⟨false,8782785050983⟩⟩,
  ⟨165,8,⟨true,83235375744205⟩⟩,
  ⟨167,8,⟨true,111278820782426⟩⟩,
  ⟨169,8,⟨false,31649493494646⟩⟩,
  ⟨171,8,⟨false,137244211148161⟩⟩,
  ⟨173,8,⟨true,92286384929235⟩⟩,
  ⟨175,8,⟨true,19174095290684⟩⟩,
  ⟨177,8,⟨false,118309264611844⟩⟩,
  ⟨179,8,⟨false,23496876873579⟩⟩,
  ⟨181,8,⟨true,46699800833449⟩⟩,
  ⟨183,8,⟨true,8436745325166⟩⟩,
  ⟨185,8,⟨false,95429378549218⟩⟩,
  ⟨187,8,⟨false,135251506455589⟩⟩,
  ⟨189,8,⟨true,108095681592143⟩⟩,
  ⟨191,8,⟨true,84839147564528⟩⟩,
  ⟨193,8,⟨false,85308044871184⟩⟩,
  ⟨195,8,⟨false,41732697774255⟩⟩,
  ⟨197,8,⟨true,98956057851333⟩⟩,
  ⟨199,8,⟨true,10240488604866⟩⟩,
  ⟨201,8,⟨false,17075819604366⟩⟩,
  ⟨203,8,⟨false,136748931869193⟩⟩,
  ⟨205,8,⟨true,124549752760331⟩⟩,
  ⟨207,8,⟨true,57299199598564⟩⟩,
  ⟨209,8,⟨false,53834147510108⟩⟩,
  ⟨211,8,⟨false,24981352465715⟩⟩,
  ⟨213,8,⟨true,86657737725217⟩⟩,
  ⟨215,8,⟨true,82187158472790⟩⟩,
  ⟨217,8,⟨false,117604563930746⟩⟩,
  ⟨219,8,⟨false,4155513835309⟩⟩,
  ⟨221,8,⟨true,93748828485639⟩⟩,
  ⟨223,8,⟨true,86490039942936⟩⟩,
  ⟨225,8,⟨false,51815902053864⟩⟩,
  ⟨227,8,⟨false,2494953121015⟩⟩,
  ⟨229,8,⟨true,102321331782589⟩⟩,
  ⟨231,8,⟨true,24685617954090⟩⟩,
  ⟨233,8,⟨false,69657876999334⟩⟩,
  ⟨235,8,⟨false,73958085483409⟩⟩,
  ⟨237,8,⟨true,135447479214915⟩⟩,
  ⟨239,8,⟨true,132928225735564⟩⟩,
  ⟨241,8,⟨false,994363935156⟩⟩,
  ⟨243,8,⟨false,140737488355323⟩⟩,
  ⟨245,8,⟨true,101361825855897⟩⟩,
  ⟨247,8,⟨true,12331469540158⟩⟩,
  ⟨249,8,⟨false,67132553649170⟩⟩,
  ⟨251,8,⟨false,93299754456885⟩⟩,
  ⟨253,8,⟨true,114626624315839⟩⟩,
  ⟨255,8,⟨true,103832032765248⟩⟩,
  ⟨257,9,⟨false,45506853558976⟩⟩,
  ⟨259,9,⟨false,36879620759103⟩⟩,
  ⟨261,9,⟨true,28653250277045⟩⟩,
  ⟨263,9,⟨true,125429535857298⟩⟩,
  ⟨265,9,⟨false,78950089143486⟩⟩,
  ⟨267,9,⟨false,106074528156185⟩⟩,
  ⟨269,9,⟨true,36517639908219⟩⟩,
  ⟨271,9,⟨true,53851430796340⟩⟩,
  ⟨273,9,⟨false,123920428339468⟩⟩,
  ⟨275,9,⟨false,109143326771139⟩⟩,
  ⟨277,9,⟨true,5003050572561⟩⟩,
  ⟨279,9,⟨true,9508882338598⟩⟩,
  ⟨281,9,⟨false,42519892790954⟩⟩,
  ⟨283,9,⟨false,101023486377021⟩⟩,
  ⟨285,9,⟨true,22414673819767⟩⟩,
  ⟨287,9,⟨true,65999994970216⟩⟩,
  ⟨289,9,⟨false,15110675121304⟩⟩,
  ⟨291,9,⟨false,59955163169927⟩⟩,
  ⟨293,9,⟨true,127073059731117⟩⟩,
  ⟨295,9,⟨true,3479727283450⟩⟩,
  ⟨297,9,⟨false,57327424717270⟩⟩,
  ⟨299,9,⟨false,73123946345889⟩⟩,
  ⟨301,9,⟨true,23637400682675⟩⟩,
  ⟨303,9,⟨true,32408684739036⟩⟩,
  ⟨305,9,⟨false,34344696352100⟩⟩,
  ⟨307,9,⟨false,127741905755275⟩⟩,
  ⟨309,9,⟨true,28961024719241⟩⟩,
  ⟨311,9,⟨true,19723233910798⟩⟩,
  ⟨313,9,⟨false,50691622151746⟩⟩,
  ⟨315,9,⟨false,134003632619077⟩⟩,
  ⟨317,9,⟨true,132340249885743⟩⟩,
  ⟨319,9,⟨true,85980674994320⟩⟩,
  ⟨321,9,⟨false,61530416939888⟩⟩,
  ⟨323,9,⟨false,74430804531151⟩⟩,
  ⟨325,9,⟨true,67640648801189⟩⟩,
  ⟨327,9,⟨true,118998315091042⟩⟩,
  ⟨329,9,⟨false,15408327693294⟩⟩,
  ⟨331,9,⟨false,127736850161193⟩⟩,
  ⟨333,9,⟨true,69521427522283⟩⟩,
  ⟨335,9,⟨true,42983770631300⟩⟩,
  ⟨337,9,⟨false,43064707628732⟩⟩,
  ⟨339,9,⟨false,60673428618835⟩⟩,
  ⟨341,9,⟨true,66836307055873⟩⟩,
  ⟨343,9,⟨true,42812068065782⟩⟩,
  ⟨345,9,⟨false,83207150625498⟩⟩,
  ⟨347,9,⟨false,111479667776845⟩⟩,
  ⟨349,9,⟨true,3843224923367⟩⟩,
  ⟨351,9,⟨true,15824746747320⟩⟩,
  ⟨353,9,⟨false,50254958319432⟩⟩,
  ⟨355,9,⟨false,112565688752151⟩⟩,
  ⟨357,9,⟨true,45282274975133⟩⟩,
  ⟨359,9,⟨true,87820755636426⟩⟩,
  ⟨361,9,⟨false,133750933940998⟩⟩,
  ⟨363,9,⟨false,114654849434545⟩⟩,
  ⟨365,9,⟨true,30063464862243⟩⟩,
  ⟨367,9,⟨true,95037536031788⟩⟩,
  ⟨369,9,⟨false,98641801733396⟩⟩,
  ⟨371,9,⟨false,20400331353371⟩⟩,
  ⟨373,9,⟨true,112678599044473⟩⟩,
  ⟨375,9,⟨true,77723853080798⟩⟩,
  ⟨377,9,⟨false,44477997024370⟩⟩,
  ⟨379,9,⟨false,34457000745301⟩⟩,
  ⟨381,9,⟨true,110735642741407⟩⟩,
  ⟨383,9,⟨true,125823879663584⟩⟩,
  ⟨385,9,⟨false,50593568981024⟩⟩,
  ⟨387,9,⟨false,56279207445855⟩⟩,
  ⟨389,9,⟨true,22732584107157⟩⟩,
  ⟨391,9,⟨true,135223281336882⟩⟩,
  ⟨393,9,⟨false,86093530892062⟩⟩,
  ⟨395,9,⟨false,20617941886521⟩⟩,
  ⟨397,9,⟨true,120841817787995⟩⟩,
  ⟨399,9,⟨true,104602404384980⟩⟩,
  ⟨401,9,⟨false,114153707192428⟩⟩,
  ⟨403,9,⟨false,25333629085923⟩⟩,
  ⟨405,9,⟨true,25907951026929⟩⟩,
  ⟨407,9,⟨true,126848852239558⟩⟩,
  ⟨409,9,⟨false,126685753002762⟩⟩,
  ⟨411,9,⟨false,43054653125213⟩⟩,
  ⟨413,9,⟨true,85667457848663⟩⟩,
  ⟨415,9,⟨true,93040504676104⟩⟩,
  ⟨417,9,⟨false,5104154557944⟩⟩,
  ⟨419,9,⟨false,113504413441959⟩⟩,
  ⟨421,9,⟨true,111271448721549⟩⟩,
  ⟨423,9,⟨true,48050134456474⟩⟩,
  ⟨425,9,⟨false,129739983792182⟩⟩,
  ⟨427,9,⟨false,116532426917313⟩⟩,
  ⟨429,9,⟨true,73152171464595⟩⟩,
  ⟨431,9,⟨true,118640662037116⟩⟩,
  ⟨433,9,⟨false,135950316114116⟩⟩,
  ⟨435,9,⟨false,54561201303979⟩⟩,
  ⟨437,9,⟨true,53805922391401⟩⟩,
  ⟨439,9,⟨true,89116783855022⟩⟩,
  ⟨441,9,⟨false,75453874828962⟩⟩,
  ⟨443,9,⟨false,130743032735845⟩⟩,
  ⟨445,9,⟨true,131982479183119⟩⟩,
  ⟨447,9,⟨true,59657482060592⟩⟩,
  ⟨449,9,⟨false,89229189009616⟩⟩,
  ⟨451,9,⟨false,15231738095343⟩⟩,
  ⟨453,9,⟨true,122641639854469⟩⟩,
  ⟨455,9,⟨true,9090891011074⟩⟩,
  ⟨457,9,⟨false,65183969119822⟩⟩,
  ⟨459,9,⟨false,77924081738313⟩⟩,
  ⟨461,9,⟨true,24423366618571⟩⟩,
  ⟨463,9,⟨true,58974145972516⟩⟩,
  ⟨465,9,⟨false,35416833365532⟩⟩,
  ⟨467,9,⟨false,92446396712819⟩⟩,
  ⟨469,9,⟨true,125171501196513⟩⟩,
  ⟨471,9,⟨true,35679430601622⟩⟩,
  ⟨473,9,⟨false,113606632163130⟩⟩,
  ⟨475,9,⟨false,48322624846701⟩⟩,
  ⟨477,9,⟨true,53042138116551⟩⟩,
  ⟨479,9,⟨true,22945575664728⟩⟩,
  ⟨481,9,⟨false,85346174269608⟩⟩,
  ⟨483,9,⟨false,24657392835383⟩⟩,
  ⟨485,9,⟨true,85863114196861⟩⟩,
  ⟨487,9,⟨true,58191383901290⟩⟩,
  ⟨489,9,⟨false,8782785050982⟩⟩,
  ⟨491,9,⟨false,130011003550673⟩⟩,
  ⟨493,9,⟨true,106577332015363⟩⟩,
  ⟨495,9,⟨true,83235375744204⟩⟩,
  ⟨497,9,⟨false,54015930962036⟩⟩,
  ⟨499,9,⟨false,138495385053755⟩⟩,
  ⟨501,9,⟨true,111278820782425⟩⟩,
  ⟨503,9,⟨true,55776544183934⟩⟩,
  ⟨505,9,⟨false,58316635765970⟩⟩,
  ⟨507,9,⟨false,31649493494645⟩⟩,
  ⟨509,9,⟨true,20398978499455⟩⟩,
  ⟨511,9,⟨true,112251195427456⟩⟩,
  ⟨513,10,⟨false,137244211148160⟩⟩,
  ⟨515,10,⟨false,54868975746175⟩⟩,
  ⟨517,10,⟨true,105377559173749⟩⟩,
  ⟨519,10,⟨true,92286384929234⟩⟩,
  ⟨521,10,⟨false,127309649193342⟩⟩,
  ⟨523,10,⟨false,46536196756057⟩⟩,
  ⟨525,10,⟨true,19174095290683⟩⟩,
  ⟨527,10,⟨true,87432964076916⟩⟩,
  ⟨529,10,⟨false,114598399197132⟩⟩,
  ⟨531,10,⟨false,118309264611843⟩⟩,
  ⟨533,10,⟨true,114466548480721⟩⟩,
  ⟨535,10,⟨true,87438367966822⟩⟩,
  ⟨537,10,⟨false,23496876873578⟩⟩,
  ⟨539,10,⟨false,132781299546237⟩⟩,
  ⟨541,10,⟨true,125744930144823⟩⟩,
  ⟨543,10,⟨true,46699800833448⟩⟩,
  ⟨545,10,⟨false,4168777762648⟩⟩,
  ⟨547,10,⟨false,48055314778823⟩⟩,
  ⟨549,10,⟨true,8436745325165⟩⟩,
  ⟨551,10,⟨true,25159973069882⟩⟩,
  ⟨553,10,⟨false,102805672451734⟩⟩,
  ⟨555,10,⟨false,95429378549217⟩⟩,
  ⟨557,10,⟨true,116075351604851⟩⟩,
  ⟨559,10,⟨true,72103954193180⟩⟩,
  ⟨561,10,⟨false,135251506455588⟩⟩,
  ⟨563,10,⟨false,14066980607691⟩⟩,
  ⟨565,10,⟨true,86581379645769⟩⟩,
  ⟨567,10,⟨true,108095681592142⟩⟩,
  ⟨569,10,⟨false,7998793094914⟩⟩,
  ⟨571,10,⟨false,116759774225029⟩⟩,
  ⟨573,10,⟨true,84839147564527⟩⟩,
  ⟨575,10,⟨true,109115101652432⟩⟩,
  ⟨577,10,⟨false,86443880803888⟩⟩,
  ⟨579,10,⟨false,85308044871183⟩⟩,
  ⟨581,10,⟨true,34490746885989⟩⟩,
  ⟨583,10,⟨true,110369562833826⟩⟩,
  ⟨585,10,⟨false,41732697774254⟩⟩,
  ⟨587,10,⟨false,103485709743721⟩⟩,
  ⟨589,10,⟨true,6015605131435⟩⟩,
  ⟨591,10,⟨true,98956057851332⟩⟩,
  ⟨593,10,⟨false,23934652169596⟩⟩,
  ⟨595,10,⟨false,71190226002067⟩⟩,
  ⟨597,10,⟨true,10240488604865⟩⟩,
  ⟨599,10,⟨true,35423434519862⟩⟩,
  ⟨601,10,⟨false,134195084458906⟩⟩,
  ⟨603,10,⟨false,17075819604365⟩⟩,
  ⟨605,10,⟨true,140562800461479⟩⟩,
  ⟨607,10,⟨true,21097262789368⟩⟩,
  ⟨609,10,⟨false,136748931869192⟩⟩,
  ⟨611,10,⟨false,63874881203799⟩⟩,
  ⟨613,10,⟨true,120574975623517⟩⟩,
  ⟨615,10,⟨true,124549752760330⟩⟩,
  ⟨617,10,⟨false,139983634913222⟩⟩,
  ⟨619,10,⟨false,91016133559281⟩⟩,
  ⟨621,10,⟨true,57299199598563⟩⟩,
  ⟨623,10,⟨true,73432721393004⟩⟩,
  ⟨625,10,⟨false,103631804107732⟩⟩,
  ⟨627,10,⟨false,53834147510107⟩⟩,
  ⟨629,10,⟨true,6708020905273⟩⟩,
  ⟨631,10,⟨true,56536500384798⟩⟩,
  ⟨633,10,⟨false,24981352465714⟩⟩,
  ⟨635,10,⟨false,136643593768341⟩⟩,
  ⟨637,10,⟨true,91278621576287⟩⟩,
  ⟨639,10,⟨true,86657737725216⟩⟩,
  ⟨641,10,⟨false,116532072168160⟩⟩,
  ⟨643,10,⟨false,5779527418783⟩⟩,
  ⟨645,10,⟨true,82187158472789⟩⟩,
  ⟨647,10,⟨true,9379409428850⟩⟩,
  ⟨649,10,⟨false,34899200973790⟩⟩,
  ⟨651,10,⟨false,117604563930745⟩⟩,
  ⟨653,10,⟨true,38997555430427⟩⟩,
  ⟨655,10,⟨true,112001481918996⟩⟩,
  ⟨657,10,⟨false,4155513835308⟩⟩,
  ⟨659,10,⟨false,702469905187⟩⟩,
  ⟨661,10,⟨true,116810757702321⟩⟩,
  ⟨663,10,⟨true,93748828485638⟩⟩,
  ⟨665,10,⟨false,130510355411914⟩⟩,
  ⟨667,10,⟨false,85952449875613⟩⟩,
  ⟨669,10,⟨true,86490039942935⟩⟩,
  ⟨671,10,⟨true,65764170042440⟩⟩,
  ⟨673,10,⟨false,17634879119544⟩⟩,
  ⟨675,10,⟨false,51815902053863⟩⟩,
  ⟨677,10,⟨true,134813203803213⟩⟩,
  ⟨679,10,⟨true,27313356406746⟩⟩,
  ⟨681,10,⟨false,2494953121014⟩⟩,
  ⟨683,10,⟨false,36749490116097⟩⟩,
  ⟨685,10,⟨true,68962604152147⟩⟩,
  ⟨687,10,⟨true,102321331782588⟩⟩,
  ⟨689,10,⟨false,68866884863876⟩⟩,
  ⟨691,10,⟨false,108028629011435⟩⟩,
  ⟨693,10,⟨true,24685617954089⟩⟩,
  ⟨695,10,⟨true,31012105584878⟩⟩,
  ⟨697,10,⟨false,35828395116386⟩⟩,
  ⟨699,10,⟨false,69657876999333⟩⟩,
  ⟨701,10,⟨true,36812867952335⟩⟩,
  ⟨703,10,⟨true,66028150315120⟩⟩,
  ⟨705,10,⟨false,73958085483408⟩⟩,
  ⟨707,10,⟨false,140504366331183⟩⟩,
  ⟨709,10,⟨true,35778575707461⟩⟩,
  ⟨711,10,⟨true,135447479214914⟩⟩,
  ⟨713,10,⟨false,66808081937166⟩⟩,
  ⟨715,10,⟨false,99060122491529⟩⟩,
  ⟨717,10,⟨true,132928225735563⟩⟩,
  ⟨719,10,⟨true,121087134806628⟩⟩,
  ⟨721,10,⟨false,137056706311388⟩⟩,
  ⟨723,10,⟨false,994363935155⟩⟩,
  ⟨725,10,⟨true,80469152330913⟩⟩,
  ⟨727,10,⟨true,33767808913110⟩⟩,
  ⟨729,10,⟨false,140737488355322⟩⟩,
  ⟨731,10,⟨false,134203289184173⟩⟩,
  ⟨733,10,⟨true,75189626235783⟩⟩,
  ⟨735,10,⟨true,101361825855896⟩⟩,
  ⟨737,10,⟨false,74403244321640⟩⟩,
  ⟨739,10,⟨false,35702659617143⟩⟩,
  ⟨741,10,⟨true,12331469540157⟩⟩,
  ⟨743,10,⟨true,71890987412394⟩⟩,
  ⟨745,10,⟨false,85565433087526⟩⟩,
  ⟨747,10,⟨false,67132553649169⟩⟩,
  ⟨749,10,⟨true,28888610176707⟩⟩,
  ⟨751,10,⟨true,97804486858252⟩⟩,
  ⟨753,10,⟨false,93299754456884⟩⟩,
  ⟨755,10,⟨false,7812102526075⟩⟩,
  ⟨757,10,⟨true,12644671711513⟩⟩,
  ⟨759,10,⟨true,114626624315838⟩⟩,
  ⟨761,10,⟨false,115775629024658⟩⟩,
  ⟨763,10,⟨false,86356508327861⟩⟩,
  ⟨765,10,⟨true,103832032765247⟩⟩,
  ⟨767,10,⟨true,134134011359168⟩⟩,
  ⟨769,10,⟨false,107917551718464⟩⟩,
  ⟨771,10,⟨false,45506853558975⟩⟩,
  ⟨773,10,⟨true,128357198988853⟩⟩,
  ⟨775,10,⟨true,61324784392466⟩⟩,
  ⟨777,10,⟨false,36879620759102⟩⟩,
  ⟨779,10,⟨false,95148524526233⟩⟩,
  ⟨781,10,⟨true,3247674087163⟩⟩,
  ⟨783,10,⟨true,28653250277044⟩⟩,
  ⟨785,10,⟨false,61587381628556⟩⟩,
  ⟨787,10,⟨false,114978126048323⟩⟩,
  ⟨789,10,⟨true,125429535857297⟩⟩,
  ⟨791,10,⟨true,28031621855654⟩⟩,
  ⟨793,10,⟨false,24261492072490⟩⟩,
  ⟨795,10,⟨false,78950089143485⟩⟩,
  ⟨797,10,⟨true,80969461206007⟩⟩,
  ⟨799,10,⟨true,125974216194792⟩⟩,
  ⟨801,10,⟨false,106074528156184⟩⟩,
  ⟨803,10,⟨false,61482938552583⟩⟩,
  ⟨805,10,⟨true,50565343862317⟩⟩,
  ⟨807,10,⟨true,36517639908218⟩⟩,
  ⟨809,10,⟨false,114310142802774⟩⟩,
  ⟨811,10,⟨false,112732502349345⟩⟩,
  ⟨813,10,⟨true,53851430796339⟩⟩,
  ⟨815,10,⟨true,34690736077916⟩⟩,
  ⟨817,10,⟨false,52785930238692⟩⟩,
  ⟨819,10,⟨false,123920428339467⟩⟩,
  ⟨821,10,⟨true,26116012738825⟩⟩,
  ⟨823,10,⟨true,115266697516686⟩⟩,
  ⟨825,10,⟨false,109143326771138⟩⟩,
  ⟨827,10,⟨false,131682355594949⟩⟩,
  ⟨829,10,⟨true,128623964561327⟩⟩,
  ⟨831,10,⟨true,5003050572560⟩⟩,
  ⟨833,10,⟨false,12640468211952⟩⟩,
  ⟨835,10,⟨false,137186771809359⟩⟩,
  ⟨837,10,⟨true,9508882338597⟩⟩,
  ⟨839,10,⟨true,18064045826786⟩⟩,
  ⟨841,10,⟨false,57306500554094⟩⟩,
  ⟨843,10,⟨false,42519892790953⟩⟩,
  ⟨845,10,⟨true,57557444521579⟩⟩,
  ⟨847,10,⟨true,82013042671364⟩⟩,
  ⟨849,10,⟨false,101023486377020⟩⟩,
  ⟨851,10,⟨false,126820627120851⟩⟩,
  ⟨853,10,⟨true,20795861972097⟩⟩,
  ⟨855,10,⟨true,22414673819766⟩⟩,
  ⟨857,10,⟨false,129621460735066⟩⟩,
  ⟨859,10,⟨false,52215831770573⟩⟩,
  ⟨861,10,⟨true,65999994970215⟩⟩,
  ⟨863,10,⟨true,121372495974456⟩⟩,
  ⟨865,10,⟨false,118194335956168⟩⟩,
  ⟨867,10,⟨false,15110675121303⟩⟩,
  ⟨869,10,⟨true,52037415576861⟩⟩,
  ⟨871,10,⟨true,32900566351690⟩⟩,
  ⟨873,10,⟨false,59955163169926⟩⟩,
  ⟨875,10,⟨false,45082046317617⟩⟩,
  ⟨877,10,⟨true,25663313456547⟩⟩,
  ⟨879,10,⟨true,127073059731116⟩⟩,
  ⟨881,10,⟨false,55437720154772⟩⟩,
  ⟨883,10,⟨false,98331889811867⟩⟩,
  ⟨885,10,⟨true,3479727283449⟩⟩,
  ⟨887,10,⟨true,55586381455198⟩⟩,
  ⟨889,10,⟨false,78093835978226⟩⟩,
  ⟨891,10,⟨false,57327424717269⟩⟩,
  ⟨893,10,⟨true,44556857249311⟩⟩,
  ⟨895,10,⟨true,49404827900512⟩⟩,
  ⟨897,10,⟨false,73123946345888⟩⟩,
  ⟨899,10,⟨false,38162132615647⟩⟩,
  ⟨901,10,⟨true,130966219854869⟩⟩,
  ⟨903,10,⟨true,23637400682674⟩⟩,
  ⟨905,10,⟨false,72607751860382⟩⟩,
  ⟨907,10,⟨false,86008788465337⟩⟩,
  ⟨909,10,⟨true,32408684739035⟩⟩,
  ⟨911,10,⟨true,3396343685972⟩⟩,
  ⟨913,10,⟨false,124459978366444⟩⟩,
  ⟨915,10,⟨false,34344696352099⟩⟩,
  ⟨917,10,⟨true,53451724128881⟩⟩,
  ⟨919,10,⟨true,46535440567110⟩⟩,
  ⟨921,10,⟨false,127741905755274⟩⟩,
  ⟨923,10,⟨false,102482484472541⟩⟩,
  ⟨925,10,⟨true,121337329576151⟩⟩,
  ⟨927,10,⟨true,28961024719240⟩⟩,
  ⟨929,10,⟨false,119288435098488⟩⟩,
  ⟨931,10,⟨false,71960597621799⟩⟩,
  ⟨933,10,⟨true,19723233910797⟩⟩,
  ⟨935,10,⟨true,20421969127194⟩⟩,
  ⟨937,10,⟨false,41622423364022⟩⟩,
  ⟨939,10,⟨false,50691622151745⟩⟩,
  ⟨941,10,⟨true,25870327436051⟩⟩,
  ⟨943,10,⟨true,15203512976636⟩⟩,
  ⟨945,10,⟨false,134003632619076⟩⟩,
  ⟨947,10,⟨false,59045005960747⟩⟩,
  ⟨949,10,⟨true,19980260582633⟩⟩,
  ⟨951,10,⟨true,132340249885742⟩⟩,
  ⟨953,10,⟨false,14029104371746⟩⟩,
  ⟨955,10,⟨false,110747098591461⟩⟩,
  ⟨957,10,⟨true,85980674994319⟩⟩,
  ⟨959,10,⟨true,10412846362032⟩⟩,
  ⟨961,10,⟨false,19017764677200⟩⟩,
  ⟨963,10,⟨false,61530416939887⟩⟩,
  ⟨965,10,⟨true,111215995898117⟩⟩,
  ⟨967,10,⟨true,103781473301122⟩⟩,
  ⟨969,10,⟨false,74430804531150⟩⟩,
  ⟨971,10,⟨false,44655959626441⟩⟩,
  ⟨973,10,⟨true,113199836150091⟩⟩,
  ⟨975,10,⟨true,67640648801188⟩⟩,
  ⟨977,10,⟨false,65679383204764⟩⟩,
  ⟨979,10,⟨false,22664464518131⟩⟩,
  ⟨981,10,⟨true,118998315091041⟩⟩,
  ⟨983,10,⟨true,72690413761046⟩⟩,
  ⟨985,10,⟨false,124864008878266⟩⟩,
  ⟨987,10,⟨false,15408327693293⟩⟩,
  ⟨989,10,⟨true,113578407044423⟩⟩,
  ⟨991,10,⟨true,94472114386648⟩⟩,
  ⟨993,10,⟨false,127736850161192⟩⟩,
  ⟨995,10,⟨false,36148439631799⟩⟩,
  ⟨997,10,⟨true,39190963457789⟩⟩,
  ⟨999,10,⟨true,69521427522282⟩⟩,
  ⟨1001,10,⟨false,40510364701414⟩⟩,
  ⟨1003,10,⟨false,55495857994833⟩⟩,
  ⟨1005,10,⟨true,42983770631299⟩⟩,
  ⟨1007,10,⟨true,49548860909388⟩⟩,
  ⟨1009,10,⟨false,38715661377012⟩⟩,
  ⟨1011,10,⟨false,43064707628731⟩⟩,
  ⟨1013,10,⟨true,23184348717273⟩⟩,
  ⟨1015,10,⟨true,21919394540798⟩⟩,
  ⟨1017,10,⟨false,60673428618834⟩⟩,
  ⟨1019,10,⟨false,39202041861109⟩⟩,
  ⟨1021,10,⟨true,101936475473663⟩⟩,
  ⟨1023,10,⟨true,66836307055872⟩⟩]

def targetLogs : Array Log := #[
  ⟨false,0⟩,
  ⟨true,0⟩,
  ⟨true,140737488355327⟩,
  ⟨false,108095681592146⟩,
  ⟨false,25907951026932⟩,
  ⟨false,9508882338600⟩,
  ⟨false,108095681592144⟩,
  ⟨false,110735642741408⟩,
  ⟨false,103832032765248⟩,
  ⟨false,112251195427456⟩,
  ⟨false,66836307055872⟩,
  ⟨false,22636239399424⟩,
  ⟨false,9090891011072⟩,
  ⟨false,10155649968128⟩,
  ⟨false,26277361831936⟩,
  ⟨false,99508715429888⟩,
  ⟨false,8601397968896⟩,
  ⟨false,29594850328576⟩,
  ⟨false,108757918220288⟩,
  ⟨false,134313729982464⟩,
  ⟨false,76556522487808⟩,
  ⟨false,88516736843776⟩,
  ⟨false,59385729515520⟩,
  ⟨false,70392947408896⟩,
  ⟨false,88009336684544⟩,
  ⟨false,105649929191424⟩,
  ⟨false,70562370027520⟩,
  ⟨false,387251699712⟩,
  ⟨false,774503399424⟩,
  ⟨false,1549006798848⟩,
  ⟨false,3098013597696⟩,
  ⟨false,6196027195392⟩,
  ⟨false,12392054390784⟩,
  ⟨false,24784108781568⟩,
  ⟨false,49568217563136⟩,
  ⟨false,99136435126272⟩,
  ⟨false,57535381897216⟩,
  ⟨false,115070763794432⟩,
  ⟨false,89404039233536⟩,
  ⟨false,38070590111744⟩,
  ⟨false,76141180223488⟩,
  ⟨false,11544872091648⟩,
  ⟨false,23089744183296⟩,
  ⟨false,46179488366592⟩,
  ⟨false,92358976733184⟩,
  ⟨false,43980465111040⟩,
  ⟨false,87960930222080⟩,
  ⟨false,35184372088832⟩,
  ⟨false,70368744177664⟩]

def targetValue (e : ℕ) : ℕ :=
  if e=0 then 1 else (1+modulus-(2^e%modulus))%modulus

def cofactorCheck (d : Cofactor) : Bool :=
  decide (d.t%2=1 ∧ d.t≤1023 ∧ (d.h=0 ∨ 2^(d.h-1)<d.t)) &&
    logCheck d.t d.inverseLog &&
      (List.range 49).all (fun e=>pairCheck d.t (targetValue e) d.inverseLog targetLogs[e]!)

def targetCheck (e : ℕ) : Bool := logCheck (targetValue e) targetLogs[e]!

theorem targets_checked : (List.range 49).all targetCheck=true := by decide +kernel

theorem cofactors_checked : cofactors.all cofactorCheck=true := by decide +kernel

theorem cofactor_tags : cofactors.map Cofactor.t=(List.range 512).map (fun i=>2*i+1) := by
  decide +kernel

theorem cofactor_sound (d : Cofactor) (hd : d∈cofactors) :
    d.t%2=1 ∧ d.t≤1023 ∧ (d.h=0 ∨ 2^(d.h-1)<d.t) ∧
      SoundLog d.t d.inverseLog ∧
      ∀ e : ℕ,e<49 → pairCheck d.t (targetValue e) d.inverseLog targetLogs[e]! = true := by
  have h := (List.all_eq_true.mp cofactors_checked) d hd
  have hh : (d.t%2=1 ∧ d.t≤1023 ∧ (d.h=0 ∨ 2^(d.h-1)<d.t)) ∧
      logCheck d.t d.inverseLog=true ∧
      ∀ e : ℕ,e<49 → pairCheck d.t (targetValue e) d.inverseLog targetLogs[e]! = true := by
    simpa only [cofactorCheck,Bool.and_eq_true,decide_eq_true_eq,
      List.all_eq_true,List.mem_range,and_assoc] using h
  exact ⟨hh.1.1,hh.1.2.1,hh.1.2.2,logCheck_sound _ _ hh.2.1,hh.2.2⟩

theorem target_sound (e : ℕ) (he : e<49) : SoundLog (targetValue e) targetLogs[e]! := by
  apply logCheck_sound
  exact (List.all_eq_true.mp targets_checked) e (List.mem_range.mpr he)

theorem target_lt (e : ℕ) : targetValue e<modulus := by
  unfold targetValue
  split
  · decide
  · exact Nat.mod_lt _ (by decide)

/-- Every one of 25088 paired exponent exclusions follows from the shared
signed log atlas and the exact element order, rather than a new power test. -/
theorem no_root (d : Cofactor) (hd : d∈cofactors) (e : ℕ) (he : e<49)
    (a : ℕ) (ha : 0<a) (hU : a≤exponentCeiling) :
    (3^a*d.t)%modulus≠targetValue e := by
  have h := cofactor_sound d hd
  have hn := pairCheck_sound h.1 h.2.2.2.1 (target_sound e he) (h.2.2.2.2 e he) a ha hU
  simpa only [Nat.mod_eq_of_lt (target_lt e)] using hn

theorem exists_cofactor {t : ℕ} (ho : Odd t) (ht : t≤1023) :
    ∃ d∈cofactors,d.t=t := by
  obtain ⟨i,hi⟩ := ho
  have he : t=2*i+1 := by omega
  have hlt : i<512 := by omega
  have hm : t∈cofactors.map Cofactor.t := by
    rw [cofactor_tags]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hlt,he.symm⟩
  exact List.mem_map.mp hm

#print axioms targets_checked
#print axioms cofactors_checked
#print axioms no_root
#print axioms exists_cofactor
end CollatzConjecture.Branch24LogAtlas
