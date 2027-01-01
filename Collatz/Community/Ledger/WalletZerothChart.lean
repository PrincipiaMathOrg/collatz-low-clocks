import Collatz.Community.Ledger.WalletZerothWord
import Collatz.Community.Ledger.WalletZerothPurchase
namespace CollatzConjecture.WalletZerothChart
open WalletWholeCalledExit (Y O)
open Row314CommonRank (parent)
structure Chart where
  a : ℕ
  stride : ℕ
  b : ℕ
  step : ℕ
  e : ℕ
  d : ℕ
  N : ℕ
  deriving DecidableEq, Repr
def Chart.v (g : Chart) (n : ℕ) := g.a+g.stride*n
def Chart.c (g : Chart) (n : ℕ) := g.b+g.step*n
structure Geometry (g : Chart) : Prop where
  base : (3^g.e*g.b+g.N)*2^199 + 2^g.d*5*2^199=2^g.d*3^130*(Y g.a+112)
  slope : 3^g.e*g.step*2^199=2^g.d*3^130*(2541865828329*g.stride)
  first : 0<g.b
  row : g.b%9=1
  nine : g.step%9=0
  cash : g.b<O g.a
  rate : g.step≤146767085568*g.stride
  horizon : 225≤g.d
theorem Geometry.raw {g : Chart} (hyp : Geometry g) {n U V t : ℕ}
    (head : Y (g.v n)+112=2^199*U) (shell : 3^130*U=5+2^(240+t)*V) :
    3^g.e*g.c n+g.N=2^(240+g.d+t)*V :=by
  have source : (3^g.e*g.c n+g.N)*2^199+2^g.d*5*2^199 =
      2^g.d*3^130*(Y (g.v n)+112) :=by
    calc
      _=((3^g.e*g.b+g.N)*2^199+2^g.d*5*2^199)+(3^g.e*g.step*2^199)*n :=by unfold Chart.c;ring
      _= _ :=by rw [hyp.base,hyp.slope];unfold Y Chart.v;ring
  have total : (3^g.e*g.c n+g.N)*2^199+2^g.d*5*2^199 =
      (2^(240+g.d+t)*V)*2^199+2^g.d*5*2^199 :=by
    rw [source,head,show 2^g.d*3^130*(2^199*U)=2^g.d*(3^130*U)*2^199 by ring,shell]
    simp only [pow_add]; ring
  exact mul_right_cancel₀ (by positivity : (2:ℕ)^199≠0) (Nat.add_right_cancel total)

theorem Geometry.small {g:Chart} (h:Geometry g) (n:ℕ) : g.c n<O (g.v n) :=by
  have v:=Nat.add_lt_add_of_lt_of_le h.cash (Nat.mul_le_mul_right n h.rate)
  convert v using 1 <;> simp only [Chart.c,Chart.v,O] <;> ring

theorem Geometry.bounded {g:Chart} (h:Geometry g) (word:WalletZerothWord.Word g.e (240+g.d) g.N)
    (W:ℕ→ℕ) {n U V t:ℕ} (fee:W (g.c n)≤g.c n) (floor:O (g.v n)≤W (O (g.v n)))
    (head:Y (g.v n)+112=2^199*U) (shell:3^130*U=5+2^(240+t)*V) :
    WalletBoundedPaid.Bounded W (O (g.v n)/288) (240+g.d+t) :=by
  have address (v:ℕ):parent (O v/288)=O v:=by unfold parent O;omega
  have pos : 0<g.c n:=h.first.trans_le (Nat.le_add_right ..)
  have row : g.c n%9=1:=by unfold Chart.c;rw [Nat.add_mod,Nat.mul_mod,h.nine,h.row];norm_num
  have clk:465≤240+g.d:=by have le:=h.horizon;omega
  obtain ⟨lo,up⟩:=WalletStaticOwnerReference.owner head shell
  obtain ⟨dl,du⟩:=WalletZerothWord.arms word pos (h.raw head shell)
  apply Or.inr;apply Or.inr;apply Or.inl
  rw [address]
  exact ⟨g.c n,pos,row,fee.trans_lt ((h.small n).trans_le floor),
    ⟨465,clk.trans (Nat.le_add_right _ _),240+g.d,Nat.le_add_right _ _,lo.trans dl.symm⟩,
    ⟨465+t,Nat.add_le_add_right clk _,240+g.d+t,le_rfl,Nat.add_right_cancel (up.trans du.symm)⟩⟩
#print axioms Geometry.raw
#print axioms Geometry.bounded
end CollatzConjecture.WalletZerothChart
