import Collatz.Community.Ledger.FundedParentPadding
import Collatz.Community.Ledger.FundedParentPrefix
namespace CollatzConjecture.FundedParentGeometry
open Function FundedParentPrefix
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000

def height (t : ℕ) := 486+54*t
def outer (t : ℕ) := D (2^height t)
private theorem period (A M B E : ℕ) (base : A%M=E) (step : E*B%M=E) (t : ℕ) :
    A*B^t%M=E := by
  induction t with
  | zero=>simpa using base
  | succ t ih=>
    rw [pow_succ,←Nat.mul_assoc,Nat.mul_mod,ih,Nat.mul_mod_mod]
    exact step

set_option exponentiation.threshold 1000 in
private theorem scale_form (t : ℕ) :
    23698162860765431943225*2^300*2^height t=(23698162860765431943225*2^786)*(2^54)^t := by
  unfold height
  rw [pow_add,pow_mul]
  generalize (2^54)^t=u
  ring

theorem address (t : ℕ) : ∃ z,outer t=2555803+5308416*z := by
  let w:=23698162860765431943225*2^300*2^height t
  let M:=5308416
  have h : w%M=2555904 := (congrArg (fun a : ℕ=>a%M) (scale_form t)).trans
    (period _ M _ _ (by decide +kernel) (by decide +kernel) t)
  let z:=w/M
  have hz : w=2555904+5308416*z := (Nat.mod_add_div w M).symm.trans
    (congrArg (fun v : ℕ=>v+5308416*z) h)
  have sub (u : ℕ) : 2555904+u-101=2555803+u := by clear * - u;omega
  exact ⟨z,(congrArg (fun u : ℕ=>u-101) hz).trans (sub _)⟩

theorem inside (t j : ℕ) (lim : j ≤ max 768 (outer t).log2) :
    2<shortcutStep^[j] (outer t) ∧ outer t+288<128*shortcutStep^[j] (outer t) ∧
      shortcutStep^[j] (outer t)≠shortcutStep^[j] (9*outer t-1) := by
  let h:=height t
  let v:=2^h
  have pv : 0<v := Nat.two_pow_pos _
  by_cases early : j≤300
  · exact first v j pv early
  let d:=outer t
  have form : d=23698162860765431943225*2^300*v-101 := rfl
  have pos : 0<d := by rw [form];omega
  have bound : d.log2<h+375 := by
    apply (Nat.log2_lt (by omega : d≠0)).mpr
    rw [pow_add,form];change 23698162860765431943225*2^300*v-101<v*2^375;omega
  have len : 768≤h+375 := by unfold h height;omega
  change j ≤ max 768 d.log2 at lim
  let k:=j-300
  have eq : j=k+300 := by unfold k;omega
  have fit : k≤h+75 := by unfold k;omega
  obtain ⟨lo,up⟩:=exits v pv
  let u:=3^287*23698162860765431943225
  let y:=3^195*(213283465746888887489025*v)-10
  have big : 2^75*(d+288)<2^h*u-1 := by rw [form];change _<v*u-1;unfold u;omega
  have gap : 3^75*(y+1)≤2^h*u-1 := by change _≤v*u-1;unfold y u;omega
  have p:=FundedParentPadding.padded 75 d h u y k (by decide) fit big gap
  change shortcutStep^[300] d=3^287*(23698162860765431943225*v)-1 at lo
  change shortcutStep^[300] (9*d-1)=y at up
  have rearrange (a b c : ℕ) : a*(b*c)-1=c*(a*b)-1 :=
    congrArg (fun n : ℕ=>n-1) ((Nat.mul_assoc a b c).symm.trans (Nat.mul_comm (a*b) c))
  have el : shortcutStep^[300] d=2^h*u-1 := lo.trans (rearrange _ _ _)
  change 2<shortcutStep^[j] d ∧ d+288<128*shortcutStep^[j] d ∧ shortcutStep^[j] d≠shortcutStep^[j] (9*d-1)
  rw [eq];simp only [iterate_add_apply,el,up]
  have finish (b x y : ℕ) (a : b+288<x ∧ y<x) : 2<x ∧ b+288<128*x ∧ x≠y := by
    clear * - a
    omega
  exact finish _ _ _ p
#print axioms address
#print axioms inside
end CollatzConjecture.FundedParentGeometry
