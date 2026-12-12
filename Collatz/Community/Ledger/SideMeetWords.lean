import Collatz.Community.Ledger.SideMeetGuards
import Collatz.Community.Ledger.LaneSevenDirect
namespace CollatzConjecture.SideMeetWords
open Function SideMeetGuards
open LaneSevenDirect (along)
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

def link (a b s t i j : ℕ) : Bool := decide (
  2^i∣s ∧ 2^j∣t ∧ shortcutStep^[i] a=shortcutStep^[j] b ∧
  shortcutSlope i a*(s/2^i)=shortcutSlope j b*(t/2^j))

theorem contact {a b s t i j : ℕ} (h : link a b s t i j=true) (z : ℕ) :
    shortcutStep^[i] (a+s*z)=shortcutStep^[j] (b+t*z) := by
  unfold link at h
  obtain ⟨p,q,e,d⟩:=of_decide_eq_true h
  rw [along _ _ _ _ p,along _ _ _ _ q,e,d]

structure Row where
  r : ℕ
  k : ℕ
  a : ℕ
  n : ℕ
  h : ℕ
  H : ℕ
  x : ℕ
  s : ℕ
  y : ℕ
  w : ℕ
  j : ℕ
  m : ℕ
  u : ℕ
  v : ℕ
  depth : ℕ
  raw : ℕ
  guard : ℕ
  M : ℕ
  deriving DecidableEq

def idx (b : Row) (z : ℕ) := b.h+b.H*z
def C (b : Row) (z : ℕ) := b.x+b.s*z
def D (b : Row) (z : ℕ) := b.y+b.w*z

def checkRow (b : Row) := decide (
  0<b.x ∧ 0<b.y ∧ 0<b.n ∧ b.x=82+288*b.h ∧ b.s=288*b.H ∧
  b.h=2*(b.r+2^b.k*b.a) ∧ b.H=2*(2^b.k*b.n) ∧
  (b.guard,b.M)∈safe ∧ b.h%b.M=b.guard ∧ b.H%b.M=0 ∧
  b.h%2=0 ∧ b.h%512≠226 ∧ b.H%512=0) &&
  link b.x b.y b.s b.w b.j b.m &&
  link (9*b.x-1) (9*b.y-1) (9*b.s) (9*b.w) b.u b.v &&
  link b.y (9*b.y-1) b.w (9*b.w) b.depth b.depth &&
  link b.x (9*b.x-1) b.s (9*b.s) b.raw b.raw

private theorem modA {a s r m : ℕ} (e : a%m=r) (f : s%m=0) (z : ℕ) : (a+s*z)%m=r := by
  rw [Nat.add_mod,Nat.mul_mod s,f,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,e]

theorem certify {b : Row} (ok : checkRow b=true) (z : ℕ) :
    C b z=82+288*idx b z ∧ idx b z=2*(b.r+2^b.k*(b.a+b.n*z)) ∧ Free (idx b z) ∧
    shortcutStep^[b.j] (C b z)=shortcutStep^[b.m] (D b z) ∧
    shortcutStep^[b.u] (9*C b z-1)=shortcutStep^[b.v] (9*D b z-1) ∧
    shortcutStep^[b.depth] (D b z)=shortcutStep^[b.depth] (9*D b z-1) ∧
    shortcutStep^[b.raw] (C b z)=shortcutStep^[b.raw] (9*C b z-1) := by
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨px,py,_,eq,es,eh,em,mem,f,g,even,off,step⟩,lo⟩,hi⟩,ds⟩,cs⟩:=ok
  have x : 9*C b z-1=9*b.x-1+9*b.s*z := by unfold C;rw [mul_add,←mul_assoc];omega
  have y : 9*D b z-1=9*b.y-1+9*b.w*z := by unfold D;rw [mul_add,←mul_assoc];omega
  refine ⟨?_,?_,?_,contact lo z,?_,?_,?_⟩
  · unfold C idx;rw [eq,es];ring
  · unfold idx;rw [eh,em];ring
  · apply excluded (modA f g z) (certified mem)
    · exact modA even (by omega : b.H%2=0) z
    · rw [modA (r:=b.h%512) rfl step z];exact off
  · rw [x,y];exact contact hi z
  · rw [y];exact contact ds z
  rw [x];exact contact cs z

def rows : List Row := [
  ⟨66,7,165207695,27518828544,42293170052,7044820107264,12180432975058,2028908190892032,30831720968116,5135673858195456,13,8,9,4,30,35,800,972⟩,
  ⟨34,8,123776583,429981696,63373610564,220150628352,18251599842514,63403380965376,46199362101364,160489808068608,14,9,9,4,25,30,800,972⟩,
  ⟨98,9,612986260,859963392,627697930436,880602513408,180777003965650,253613523861504,457591791288052,641959232274432,15,10,9,4,24,29,800,972⟩,
  ⟨346,9,74226969,1719926784,76008416948,1761205026816,21890424081106,507227047723008,65671272243316,1521681143169024,9,9,15,15,24,24,800,972⟩,
  ⟨4,10,201053698,644972544,411757973512,1320903770112,118586296371538,380420285792256,355758889114612,1141260857376768,12,12,16,16,26,26,304,324⟩,
  ⟨218,10,3813935389,8707129344,7810939677108,17832200896512,2249550627007186,5135673858195456,6748651881021556,15407021574586368,9,9,16,16,30,30,192,324⟩,
  ⟨482,10,10055354,107495424,20593365956,220150628352,5930889395410,63403380965376,15012563782132,160489808068608,16,11,9,4,25,30,476,972⟩,
  ⟨616,10,106076252,967458816,217244165328,1981355655168,62566319614546,570630428688384,187698958843636,1711891286065152,10,10,16,16,24,24,36,324⟩,
  ⟨841,10,77644340106,2115832430592,159015608538770,4333224817852416,45796495259165842,1247968747541495808,25760528583280786,701982420492091392,8,4,16,12,16,20,146,1728⟩]

theorem valid {b : Row} (mem : b∈rows) : checkRow b=true := by
  have test : rows.all checkRow=true := by decide +kernel
  exact List.all_eq_true.mp test b mem

theorem merged (b : Row) (mem : b∈rows) (z : ℕ) (W : ℕ → ℕ) :
    Free (idx b z) ∧ Row314CommonRank.Paid W (idx b z) := by
  obtain ⟨eq,_,fr,_,_,_,done⟩:=certify (valid mem) z
  refine ⟨fr,.inl ⟨b.raw,?_⟩⟩
  rw [eq] at done
  exact done

#print axioms certify
#print axioms valid
#print axioms merged
end CollatzConjecture.SideMeetWords
