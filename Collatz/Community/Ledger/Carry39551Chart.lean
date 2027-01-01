import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Community.Ledger.LaneSevenDirect
namespace CollatzConjecture.Carry39551Chart
open Function Row314CommonRank
open LaneSevenDirect (along)
set_option maxHeartbeats 2500000
set_option maxRecDepth 40000

def index (v : ℕ) := 39551+65536*(5+9*(2003068+45349632*v))
def C (v : ℕ) := 340259888811826+7703510787293184*v
def x (v : ℕ) := 336818500553+7625597484987*v

theorem chart (v : ℕ) : parent (index v) = C v ∧
    index v=7+8*(147682243407+3343537668096*v) ∧
    (147682243407+3343537668096*v)%4096=847 := by
  unfold index parent C;omega

theorem start (v : ℕ) :
    shortcutStep^[29] (C v)=x v ∧
    shortcutStep^[29] (9*C v-1)+136=243*x v := by
  have upper : 9*C v-1=3062338999306433+69331597085638656*v := by unfold C;omega
  rw [upper]
  unfold C x
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel)]
  have a : shortcutStep^[29] 340259888811826=336818500553 := by decide +kernel
  have b : shortcutStep^[29] 3062338999306433=81846895634243 := by decide +kernel
  have c : shortcutSlope 29 340259888811826*(7703510787293184/2^29)=7625597484987 := by decide +kernel
  have d : shortcutSlope 29 3062338999306433*(69331597085638656/2^29)=243*7625597484987 := by decide +kernel
  rw [a,b,c,d];omega

def good (k a : ℕ) : Bool :=
  let t:=29+k
  let n:=C a
  decide (a<2^k ∧ a%128≠63 ∧ 7≤k ∧ shortcutStep^[t] n=shortcutStep^[t] (9*n-1) ∧
    shortcutSlope t n=9*shortcutSlope t (9*n-1))

theorem first {k a : ℕ} (valid : good k a=true) (z : ℕ) :
    let v:=a+2^k*z
    v%128≠63 ∧ shortcutStep^[29+k] (C v)=shortcutStep^[29+k] (9*C v-1) ∧
    ∀ W, Paid W (index v) := by
  simp only [good,decide_eq_true_eq] at valid
  obtain ⟨_,off,seven,startEq,slope⟩:=valid
  let v:=a+2^k*z
  have rem : v%128≠63 := by
    have dvd : 128 ∣ 2^k := pow_dvd_pow 2 seven
    have eq : v ≡ a [MOD 128] := (Nat.ModEq.of_dvd dvd (by unfold v;rw [Nat.ModEq,Nat.add_mul_mod_self_left]))
    exact fun e => off ((show v%128=a%128 from eq).symm.trans e)
  let s:=14348907
  have low : C v=C a+2^(29+k)*(s*z) := by unfold C v s;rw [pow_add];ring
  have high : 9*C v-1=9*C a-1+2^(29+k)*(9*s*z) := by
    rw [low,show 9*(C a+2^(29+k)*(s*z))=9*C a+2^(29+k)*(9*s*z) by ring];unfold C;omega
  have e : shortcutStep^[29+k] (C v)=shortcutStep^[29+k] (9*C v-1) := by
    rw [high,low,shortcutIterate_add_pow,shortcutIterate_add_pow,startEq,slope];ring
  refine ⟨rem,e,fun _ => .inl ⟨29+k,?_⟩⟩
  change shortcutStep^[29+k] (parent (index v))=shortcutStep^[29+k] (9*parent (index v)-1)
  rw [(chart _).1];exact e

theorem examples : good 14 1298 && good 15 13586 && good 15 23250 := by decide +kernel
#print axioms chart
#print axioms start
#print axioms first
#print axioms examples
end CollatzConjecture.Carry39551Chart
