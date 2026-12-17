import Collatz.Community.Ledger.SideMeetWords
namespace CollatzConjecture.SideMeetDouble
open Function SideMeetGuards
open SideMeetWords (link contact)
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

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
  Y : ℕ
  W : ℕ
  p : ℕ
  q : ℕ
  swap : Bool
  raw : ℕ
  guard : ℕ
  M : ℕ
  deriving DecidableEq

def idx (b : Row) (z : ℕ) := b.h+b.H*z
def C (b : Row) (z : ℕ) := b.x+b.s*z
def D (b : Row) (z : ℕ) := b.y+b.w*z

def G (b : Row) (z : ℕ) := b.Y+b.W*z
def Links (b : Row) (z : ℕ) := if b.swap=true then
  shortcutStep^[b.j] (C b z)=shortcutStep^[b.m] (9*G b z-1) ∧
  shortcutStep^[b.u] (9*C b z-1)=shortcutStep^[b.v] (9*D b z-1) ∧
  shortcutStep^[b.p] (D b z)=shortcutStep^[b.q] (G b z)
else
  shortcutStep^[b.j] (C b z)=shortcutStep^[b.m] (D b z) ∧
  shortcutStep^[b.u] (9*C b z-1)=shortcutStep^[b.v] (G b z) ∧
  shortcutStep^[b.p] (9*D b z-1)=shortcutStep^[b.q] (9*G b z-1)

def checkRow (b : Row) := decide (
  0<b.x ∧ 0<b.Y ∧ 0<b.y ∧ 0<b.n ∧ b.x=82+288*b.h ∧ b.s=288*b.H ∧
  b.h=2*(b.r+2^b.k*b.a) ∧ b.H=2*(2^b.k*b.n) ∧
  (b.guard,b.M)∈safe ∧ b.h%b.M=b.guard ∧ b.H%b.M=0 ∧
  b.h%2=0 ∧ b.h%512≠226 ∧ b.H%512=0) &&
  (if b.swap then
    link b.x (9*b.Y-1) b.s (9*b.W) b.j b.m &&
    link (9*b.x-1) (9*b.y-1) (9*b.s) (9*b.w) b.u b.v &&
    link b.y b.Y b.w b.W b.p b.q
  else
    link b.x b.y b.s b.w b.j b.m &&
    link (9*b.x-1) b.Y (9*b.s) b.W b.u b.v &&
    link (9*b.y-1) (9*b.Y-1) (9*b.w) (9*b.W) b.p b.q) &&
  link b.x (9*b.x-1) b.s (9*b.s) b.raw b.raw

private theorem modA {a s r m : ℕ} (e : a%m=r) (f : s%m=0) (z : ℕ) : (a+s*z)%m=r := by
  rw [Nat.add_mod,Nat.mul_mod s,f,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,e]

theorem certify {b : Row} (ok : checkRow b=true) (z : ℕ) :
    C b z=82+288*idx b z ∧ idx b z=2*(b.r+2^b.k*(b.a+b.n*z)) ∧ Free (idx b z) ∧
    Links b z ∧ shortcutStep^[b.raw] (C b z)=shortcutStep^[b.raw] (9*C b z-1) := by
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨px,pY,py,_,eq,es,eh,em,mem,f,g,even,off,step⟩,links⟩,cs⟩:=ok
  have upper : 9*G b z-1=9*b.Y-1+9*b.W*z := by unfold G;rw [mul_add,←mul_assoc];omega
  have x : 9*C b z-1=9*b.x-1+9*b.s*z := by unfold C;rw [mul_add,←mul_assoc];omega
  have y : 9*D b z-1=9*b.y-1+9*b.w*z := by unfold D;rw [mul_add,←mul_assoc];omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold C idx;rw [eq,es];ring
  · unfold idx;rw [eh,em];ring
  · apply excluded (modA f g z) (certified mem)
    · exact modA even (by omega : b.H%2=0) z
    · rw [modA (r:=b.h%512) rfl step z];exact off
  · unfold Links
    cases sw : b.swap <;> simp only [sw,Bool.false_eq_true,ite_false,ite_true,Bool.and_eq_true] at links ⊢
    · rw [x,y,upper]
      exact ⟨contact links.1.1 z,contact links.1.2 z,contact links.2 z⟩
    rw [x,y,upper]
    exact ⟨contact links.1.1 z,contact links.1.2 z,contact links.2 z⟩
  rw [x];exact contact cs z


def rows : List Row := [
  ⟨266,10,42824525,53747712,87704627732,110075314176,25258932786898,31701690482688,75776798360692,95105071448064,9,9,16,13,28416299385259,35664401793024,14,11,false,29,476,972⟩,
  ⟨270,10,12790753,26873856,26195462684,55037657088,7544293253074,15850845241344,8487329909707,17832200896512,16,10,15,12,9548246148427,20061226008576,11,8,true,25,476,972⟩,
  ⟨397,10,68784,995328,140870426,2038431744,40570682770,587068342272,121712048308,1761205026816,8,8,15,7,12836817595,185752092672,16,8,false,26,410,1296⟩,
  ⟨857,10,41047338420,78364164096,84064949085874,160489808068608,24210705336731794,46221064723759104,13618521751911634,25999348907114496,8,4,9,0,34471883184526324,65810851921133568,9,4,false,30,112,486⟩,
  ⟨345,10,21535078,57395628,44103840434,117546246144,12701906045074,33853318889472,7144822150354,19042491875328,8,4,9,0,18085331068084,48201307559424,9,4,false,17,422,486⟩]
theorem valid {b : Row} (mem : b∈rows) : checkRow b=true := by
  have test : rows.all checkRow=true := by decide +kernel
  exact List.all_eq_true.mp test b mem

theorem merged (b : Row) (mem : b∈rows) (z : ℕ) (W : ℕ → ℕ) :
    Free (idx b z) ∧ Row314CommonRank.Paid W (idx b z) := by
  obtain ⟨eq,_,fr,_,done⟩:=certify (valid mem) z
  refine ⟨fr,.inl ⟨b.raw,?_⟩⟩
  rw [eq] at done
  exact done

#print axioms certify
#print axioms valid
#print axioms merged
end CollatzConjecture.SideMeetDouble
