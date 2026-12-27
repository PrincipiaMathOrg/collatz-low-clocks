import Collatz.Community.Ledger.WalletCalledSisterCore
namespace CollatzConjecture.WalletMatchedStock
open WalletWholeCalledExit (O Y)
open Row314FootRank (Foot)
open Row314JointCheap (book729_13)
open Row314FootCallerCheap (Called)
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
structure Tile where
 z : ℕ
 b : ℕ
 d : ℕ
 m : ℕ
 v0 : ℕ
 vstep : ℕ
 c0 : ℕ
 cstep : ℕ
 floor : ℕ
 stride : ℕ
 deriving DecidableEq, Repr
def V (a : Tile) (t : ℕ) :=a.v0+a.vstep*t
def C (a : Tile) (t : ℕ) :=a.c0+a.cstep*t
def Good (a : Tile) :=2^a.d*(Y a.v0+a.z)=3^a.b*a.c0+a.m ∧
  2^a.d*2541865828329*a.vstep=3^a.b*a.cstep ∧ a.c0<O a.v0 ∧
  a.cstep≤146767085568*a.vstep ∧ a.floor≤a.c0 ∧
  a.c0%a.stride=a.floor%a.stride ∧ a.cstep%a.stride=0 ∧ 0<a.stride
instance (a : Tile) : Decidable (Good a) :=by unfold Good;infer_instance
theorem line {a : Tile} (ok : Good a) (t : ℕ) :
    2^a.d*(Y (V a t)+a.z)=3^a.b*C a t+a.m ∧ C a t<O (V a t) ∧
    ∃ k,C a t=a.floor+a.stride*k :=by
  obtain ⟨head,slope,lt,le,lo,res,step,pos⟩:=ok
  unfold Y at head ⊢;unfold O at lt ⊢;unfold V C
  constructor
  · have s:=congrArg (fun x : ℕ=>x*t) slope
    try dsimp only at s
    nlinarith only [head,s]
  constructor
  · have st:=Nat.mul_le_mul_right t le
    nlinarith only [lt,st]
  · have e : a.c0=a.floor+a.stride*(a.c0/a.stride-a.floor/a.stride) :=by
      have p:=Nat.mod_add_div a.c0 a.stride
      have q:=Nat.mod_add_div a.floor a.stride
      have atMost:a.floor/a.stride≤a.c0/a.stride:=Nat.div_le_div_right lo
      rw [Nat.mul_sub];omega
    have m : a.cstep=a.stride*(a.cstep/a.stride) :=by
      have h:=Nat.mod_add_div a.cstep a.stride;omega
    exact ⟨(a.c0/a.stride-a.floor/a.stride)+(a.cstep/a.stride)*t,by
      rw [Nat.mul_add,←Nat.mul_assoc,←m,←Nat.add_assoc,←e]⟩

theorem stock38665594162 (t : ℕ) : Called (38665594162+38654705664*t) :=by
  let x:=63+64*t
  let gate:=Row314FootRank.b243_0[12]'(by decide +kernel)
  have foot : Foot (427474+419904*x) :=by
    refine ⟨Row314FootRank.b243_0,.of243_0,gate,List.getElem_mem (by decide +kernel),?_⟩
    change (427474+419904*(63+64*t))%8957952=8965522%8957952
    omega
  let g:=book729_13[0]'(by decide +kernel)
  refine ⟨⟨427474,419904⟩,book729_13,.of729_13,g,List.getElem_mem (by decide +kernel),x,foot,?_⟩
  change 38665594162+38654705664*t=614868274+603979776*(63+64*t)
  omega

def tile112 : Tile := ⟨112,44,52,160408367290046186319859950,10882573515432484803,14975624970497949696,126505322822339856330794290,174085318024506601157689344,38665594162,38654705664⟩
theorem good112 : Good tile112 :=by decide +kernel
theorem called112 (t : ℕ) : Called (C tile112 t) :=by
  obtain ⟨k,eq⟩:=(line good112 t).2.2
  rw [eq];exact stock38665594162 k
def tile368 : Tile := ⟨368,49,60,180459330306897533923266908650,3560592809474558068419,3639076867831001776128,43604688840339023250464318770,44565841414273689896368472064,38665594162,38654705664⟩
theorem good368 : Good tile368 :=by decide +kernel
theorem called368 (t : ℕ) : Called (C tile368 t) :=by
  obtain ⟨k,eq⟩:=(line good368 t).2.2
  rw [eq];exact stock38665594162 k
def tile496 : Tile := ⟨496,56,84,8524856509144561315029664916335118862,1096601751715154466232899,7958661109946400884391936,103022226008152446748394949714519346,747690747629015178508391471407693824,38665594162,38654705664⟩
theorem good496 : Good tile496 :=by decide +kernel
theorem called496 (t : ℕ) : Called (C tile496 t) :=by
  obtain ⟨k,eq⟩:=(line good496 t).2.2
  rw [eq];exact stock38665594162 k
theorem stock1565526467890 (t : ℕ) : Called (1565526467890+2473901162496*t) :=by
  let x:=2591+4096*t
  let gate:=Row314FootRank.b729_188[0]'(by decide +kernel)
  have foot : Foot (427474+419904*x) :=by
    refine ⟨Row314FootRank.b729_188,.of729_188,gate,List.getElem_mem (by decide +kernel),?_⟩
    change (427474+419904*(2591+4096*t))%21233664=26715538%21233664
    omega
  let g:=book729_13[0]'(by decide +kernel)
  refine ⟨⟨427474,419904⟩,book729_13,.of729_13,g,List.getElem_mem (by decide +kernel),x,foot,?_⟩
  change 1565526467890+2473901162496*t=614868274+603979776*(2591+4096*t)
  omega

def tile272 : Tile := ⟨272,62,94,791616164441055775281031714384858461561310,40824604310709863360332048419,371319292745659279662190166016,5387365075555976259396454372363297236274,49000660836615138738725943470174622449664,1565526467890,2473901162496⟩
theorem good272 : Good tile272 :=by decide +kernel
theorem called272 (t : ℕ) : Called (C tile272 t) :=by
  obtain ⟨k,eq⟩:=(line good272 t).2.2
  rw [eq];exact stock1565526467890 k
theorem stock21754160434 (t : ℕ) : Called (21754160434+77309411328*t) :=by
  let x:=35+128*t
  let gate:=Row314FootRank.b81_64[0]'(by decide +kernel)
  have foot : Foot (427474+419904*x) :=by
    refine ⟨Row314FootRank.b81_64,.of81_64,gate,List.getElem_mem (by decide +kernel),?_⟩
    change (427474+419904*(35+128*t))%663552=1189522%663552
    omega
  let g:=book729_13[0]'(by decide +kernel)
  refine ⟨⟨427474,419904⟩,book729_13,.of729_13,g,List.getElem_mem (by decide +kernel),x,foot,?_⟩
  change 21754160434+77309411328*t=614868274+603979776*(35+128*t)
  omega

def tile68 : Tile := ⟨68,42,62,304842508804693716900396468478,2895048049822387983,3327916660110655488,310152604051801821719000655154,356526731314189519170947776512,21754160434,77309411328⟩
theorem good68 : Good tile68 :=by decide +kernel
theorem called68 (t : ℕ) : Called (C tile68 t) :=by
  obtain ⟨k,eq⟩:=(line good68 t).2.2
  rw [eq];exact stock21754160434 k
def tile196 : Tile := ⟨196,60,90,675723593330116131525286109279954497134,471980961463385692631835279,1289303099811316943271493632,35034944182902137140600883839762834738,95704415696513942849074108340184809472,21754160434,77309411328⟩
theorem good196 : Good tile196 :=by decide +kernel
theorem called196 (t : ℕ) : Called (C tile196 t) :=by
  obtain ⟨k,eq⟩:=(line good196 t).2.2
  rw [eq];exact stock21754160434 k
theorem stock829879100722 (t : ℕ) : Called (829879100722+1236950581248*t) :=by
  let x:=1373+2048*t
  let gate:=Row314FootRank.b243_22[0]'(by decide +kernel)
  have foot : Foot (427474+419904*x) :=by
    refine ⟨Row314FootRank.b243_22,.of243_22,gate,List.getElem_mem (by decide +kernel),?_⟩
    change (427474+419904*(1373+2048*t))%1179648=1287442%1179648
    omega
  let g:=book729_13[0]'(by decide +kernel)
  refine ⟨⟨427474,419904⟩,book729_13,.of729_13,g,List.getElem_mem (by decide +kernel),x,foot,?_⟩
  change 829879100722+1236950581248*t=614868274+603979776*(1373+2048*t)
  omega

def tile182 : Tile := ⟨182,70,106,178371670117738372538005230874679677185473182,183307510495306814994087726913389,1218112939852135266931814839615488,15101656651501190943445236565798416221087026,100353353393387804136910732226917626776911872,829879100722,1236950581248⟩
theorem good182 : Good tile182 :=by decide +kernel
theorem called182 (t : ℕ) : Called (C tile182 t) :=by
  obtain ⟨k,eq⟩:=(line good182 t).2.2
  rw [eq];exact stock829879100722 k
#print axioms line
#print axioms called496
end CollatzConjecture.WalletMatchedStock
