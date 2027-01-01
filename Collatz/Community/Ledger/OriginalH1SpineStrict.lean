import Collatz.Community.Ledger.OriginalH1PostExit
import Collatz.Community.Ledger.OriginalFixedWalletCensus
namespace CollatzConjecture.OriginalH1SpineStrict
open OriginalEveryH1Clock (lower buyer)
open ThreeHeightSixGateCertificates (value)
open OriginalH1PostExit (passes)
open private halves from Collatz.Community.Ledger.OriginalH1PostExit
open Function Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem wall {q s j : ℕ} (power : 37+243*q=2^(s+6)) (bound : j ≤ s+6) :
    value buyer q≤4*shortcutStep^[j] (lower q) :=by
  let y:=2^(s+4)*3-1
  have pl:=Nat.two_pow_pos s
  have high : 37+243*q=64*2^s :=by rw [power,pow_add];ring
  have yshape : y=48*2^s-1 :=by dsimp [y];rw [pow_add];congr 1;ring
  have lo : lower q=4*y :=by unfold lower;omega
  have bp : value buyer q≤4*y :=by change 82+576*q≤4*y;omega
  apply bp.trans
  apply Nat.mul_le_mul_left 4
  rw [lo]
  by_cases early : j<2
  · interval_cases j
    · exact (show y≤4*y by omega)
    · change y ≤ shortcutStep (4*y)
      have even : shortcutStep (4*y)=2*y :=by
        rw [show 4*y=2*(2*y) by ring]
        simp [shortcutStep]
      rw [even];omega
  have eq : j=(j-2)+2 :=by omega
  rw [eq,iterate_add_apply,show 4*y=2^2*y by rfl,halves]
  let d:=j-2
  let z:=2^(s+4-d)*3
  have split : 2^(s+4)*3=2^d*z :=by unfold z;rw [←Nat.mul_assoc,←pow_add];congr 2;dsimp [d];omega
  have op : 0<z :=Nat.mul_pos (Nat.two_pow_pos _) (by decide)
  change y ≤ shortcutStep^[d] y
  unfold y;rw [split,OriginalWholeSpineExit.odd_run d z op]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) d)) 1

theorem hold {q s : ℕ} (power : 37+243*q=2^(s+6)) (qp : 0<q) :
    OriginalFixedWalletCensus.Keep q :=by
  let n:=OriginalFixedWalletCensus.grade q
  let M:=2^(20*n)
  have small : q.log2<s+6 :=by
    by_contra! no
    have h:=(Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) no).trans (Nat.log2_self_le qp.ne')
    omega
  have bounded : 20*n ≤ s+6 :=by unfold n OriginalFixedWalletCensus.grade;omega
  have cost:=wall power bounded
  change q%M∈OriginalFixedFractionWindow.bad (2^1066) n (q-q%M)
  apply mem_union_left
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
  have sum : q-q%M+q%M=q :=Nat.sub_add_cancel (Nat.mod_le _ _)
  rw [sum]
  apply cost.trans
  exact Nat.mul_le_mul_right _ (by decide +kernel)
def a (z : ℕ):=96+5184*z
def coord (z : ℕ):=(2^(a z)-37)/243
theorem shape (z : ℕ) : 37+243*coord z=2^(a z) :=by
  have rem (u : ℕ) : 2^(a u)%243=37 :=by
    induction u with
    | zero=>decide +kernel
    | succ u ih=>
      have e : a (u+1)=a u+5184 :=by unfold a;omega
      rw [e,pow_add,Nat.mul_mod,ih,show (2:ℕ)^5184%243=1 by decide +kernel]
  have v:=Nat.mod_add_div (2^(a z)) 243
  rw [rem] at v;unfold coord;omega
private theorem receipt (z : ℕ) : passes 8 (3^(a z-3))=true :=by
  have rem (u : ℕ) : 3^(a u-3)%256=147 :=by
    induction u with
    | zero=>decide +kernel
    | succ u ih=>
      have e : a (u+1)-3=a u-3+5184 :=by unfold a;omega
      rw [e,pow_add,Nat.mul_mod,ih,show (3:ℕ)^5184%256=1 by decide +kernel]
  apply decide_eq_true
  change 0<3^(a z-3)%256 ∧
    ThreeHeightSixGateCertificates.endpoint (OriginalH1PostExit.first (3^(a z-3)%256) 256) 8=
    ThreeHeightSixGateCertificates.endpoint (OriginalH1PostExit.second (3^(a z-3)%256) 256) 8
  rw [rem];decide_cbv
theorem strict (z : ℕ) :
    OriginalFixedWalletCensus.Keep (coord z) ∧
    shortcutStep^[8+(a z+6)] (value buyer (coord z))=
      shortcutStep^[8+(a z+6)] (9*value buyer (coord z)-1) :=by
  let s:=a z-6
  have tall : 96≤a z :=by unfold a;omega
  have plus : s+6=a z :=by dsimp [s];omega
  have base : 37+243*coord z=2^(s+6) :=by rw [plus];exact shape z
  have qp : 0<coord z :=by
    have h:=(Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) tall)
    have e:=shape z;omega
  refine ⟨hold base qp,?_⟩
  have pow : 37+243*coord z=2^(s+6)*1 :=by simpa using base
  have hit : passes 8 (3^(s+3)*1)=true :=by rw [Nat.mul_one,show s+3=a z-3 by dsimp [s];omega];exact receipt z
  have m:=OriginalH1PostExit.merged pow hit
  rwa [show s+12=a z+6 by omega] at m
#print axioms hold
#print axioms strict
end CollatzConjecture.OriginalH1SpineStrict
