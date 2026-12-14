import Collatz.Community.Ledger.FundedParentGeometry
namespace CollatzConjecture.TernaryEvenDonorWall
open Function FundedParentPrefix
open FundedParentGeometry (height)
set_option maxHeartbeats 2300000
set_option maxRecDepth 22000
set_option exponentiation.threshold 1200
def B (t : ℕ) := D (2^height t*61)
def K := 23698162860765431943225*61
def idx (u : ℕ) := 3664792+129140163*u
private theorem cycle (A M C E : ℕ) (base : A%M=E) (step : E*C%M=E) (t : ℕ) :
    A*C^t%M=E := by
  induction t with
  | zero=>simpa using base
  | succ t ih=>rw [pow_succ,←Nat.mul_assoc,Nat.mul_mod,ih,Nat.mul_mod_mod];exact step
private theorem reduce (a n m r : ℕ) (h : (a%m*Nat.powMod 2 n m)%m=r) :
    (a*2^n)%m=r := by simpa only [Nat.powMod_def,←Nat.mul_mod] using h
private theorem prod (t : ℕ) : 23698162860765431943225*2^300*(2^height t*61)=K*2^(300+height t) := by
  unfold K;rw [pow_add];ring
private theorem diff (z m r : ℕ) (pos : 101≤ r) (sm : r< m) (h : z%m=r) :
    (z-101)%m=r-101 := by
  have e:=Nat.mod_add_div z m
  have eq : z-101=(r-101)+m*(z/m) := by omega
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
theorem address (t : ℕ) : B t%5308416=1965979 := by
  unfold B D;rw [prod,show 300+height t=786+54*t by unfold height;omega,pow_add,pow_mul,←Nat.mul_assoc]
  exact diff _ _ 1966080 (by decide) (by decide) (cycle _ _ _ _ (by decide +kernel) (by decide +kernel) t)
theorem seed (u : ℕ) : B (idx u)%31381059609=28408892779 := by
  have e : 300+height (idx u)=197899554+6973568802*u := by unfold height idx;omega
  unfold B D;rw [prod,e,pow_add,pow_mul,←Nat.mul_assoc]
  have initial : (K*2^197899554)%31381059609=28408892880 := reduce _ _ _ _ (by decide +kernel)
  have step : (28408892880*2^6973568802)%31381059609=28408892880 := reduce _ _ _ _ (by decide +kernel)
  exact diff _ _ 28408892880 (by decide) (by decide) (cycle _ _ _ _ initial step u)
theorem inside (t j : ℕ) (lim : j ≤ max 768 (B t).log2) :
    2< shortcutStep^[j] (B t) ∧ B t+288<128*shortcutStep^[j] (B t) ∧
      shortcutStep^[j] (B t)≠shortcutStep^[j] (9*B t-1) := by
  let h:=height t
  let v:=2^h
  have pv : 0< v := Nat.two_pow_pos _
  by_cases early : j≤300
  · exact first (v*61) j (by omega) early
  let d:=B t
  have form : d=23698162860765431943225*2^300*(v*61)-101 := rfl
  have pos : 0< d := by rw [form];omega
  have bound : d.log2< h+381 := by
    apply (Nat.log2_lt (by omega : d≠0)).mpr
    rw [pow_add,form];change 23698162860765431943225*2^300*(v*61)-101< v*2^381;omega
  have len : 768≤ h+381 := by unfold h height;omega
  change j ≤ max 768 d.log2 at lim
  let k:=j-300
  have eq : j=k+300 := by unfold k;omega
  have fit : k≤ h+81 := by unfold k;omega
  obtain ⟨lo,up⟩:=exits (v*61) (by omega)
  let u:=3^287*(23698162860765431943225*61)
  let y:=3^195*(213283465746888887489025*(v*61))-10
  have big : 2^81*(d+288)<2^h*u-1 := by rw [form];change _< v*u-1;unfold u;omega
  have gap : 3^81*(y+1)≤2^h*u-1 := by change _≤ v*u-1;unfold y u;omega
  have p:=FundedParentPadding.padded 81 d h u y k (by decide) fit big gap
  change shortcutStep^[300] d=3^287*(23698162860765431943225*(v*61))-1 at lo
  change shortcutStep^[300] (9*d-1)=y at up
  have rearrange (a b c x : ℕ) : a*(b*(c*x))-1=c*(a*(b*x))-1 :=
    congrArg (fun n : ℕ=>n-1) (by ring)
  have el : shortcutStep^[300] d=2^h*u-1 := lo.trans (rearrange _ _ _ _)
  change 2< shortcutStep^[j] d ∧ d+288<128*shortcutStep^[j] d ∧ shortcutStep^[j] d≠shortcutStep^[j] (9*d-1)
  rw [eq];simp only [iterate_add_apply,el,up]
  have finish (b x y : ℕ) (a : b+288< x ∧ y< x) : 2< x ∧ b+288<128*x ∧ x≠y := by
    clear * - a
    omega
  exact finish _ _ _ p

#print axioms inside
#print axioms address
#print axioms seed
end CollatzConjecture.TernaryEvenDonorWall
