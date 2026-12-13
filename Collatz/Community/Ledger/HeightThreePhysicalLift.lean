import Collatz.Community.Ledger.PureOriginalClassLift
import Collatz.Community.Ledger.PureCurrentIndices
namespace CollatzConjecture.HeightThreePhysicalLift
open Function PureOriginalClassLift MixedLateSquare

/-- For every height-three parent the initial six upper steps supply the
missing affine unit. The excess 64*T^6−81*(9b) equals 44. -/
theorem upper_slope (j k : ℕ) (six : 6≤k) :
    let b:=244+576*j
    shortcutSlope k (9*b-1)*(9*b)≤2^k*shortcutStep^[k] (9*b-1) := by
  let b:=244+576*j
  let x:=9*b-1
  let y:=shortcutStep^[6] x
  have slope : shortcutSlope 6 x=81 := by
    rw [show x=2195+2^6*(81*j) by dsimp [x,b];omega,shortcutSlope_add_pow];decide
  have step : y=2780+6561*j := (HeightThreeDyadicCover.arms j).2
  have margin : shortcutSlope 6 x*(9*b)≤2^6*y := by rw [slope,step];unfold b;omega
  obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le six
  change shortcutSlope k x*(9*b)≤2^k*shortcutStep^[k] x
  rw [hr,shortcutSlope_add,pow_add]
  have transfer : shortcutStep^[6+r] x=shortcutStep^[r] y := by
    rw [Nat.add_comm,iterate_add_apply]
  rw [transfer]
  let s:=shortcutSlope r y
  calc
    _ = s*(shortcutSlope 6 x*(9*b)) := by unfold s y;ring
    _ ≤ s*(2^6*y) := Nat.mul_le_mul_left s margin
    _ = 2^6*(s*y) := by ring
    _ ≤ 2^6*(2^r*shortcutStep^[r] y) := Nat.mul_le_mul_left _ (shortcutSlope_mul_le_shortcutIterate r y)
    _ = _ := by ring

/-- A physical or full upper receipt at any clock after six lifts at the same clock. -/
theorem lift_upper (j k h F G q : ℕ) (six : 6≤k) (clock : k≤h)
    (cash : F*shortcutStep^[k] (9*(244+576*j)-1)<G*(244+576*j)) :
    let b:=244+576*j
    F*shortcutStep^[k] (9*(b+2^h*q)-1)<G*(b+2^h*q) := by
  let b:=244+576*j
  let x:=9*b-1
  let s:=shortcutSlope k x
  let y:=shortcutStep^[k] x
  have lean : s*(9*b)≤2^k*y := upper_slope j k six
  have ratio : (F*s*9)*b<(G*2^k)*b := calc
    _ = F*(s*(9*b)) := by ring
    _ ≤ F*(2^k*y) := Nat.mul_le_mul_left _ lean
    _ = 2^k*(F*y) := by ring
    _ < 2^k*(G*b) := Nat.mul_lt_mul_of_pos_left cash (Nat.two_pow_pos k)
    _ = _ := by ring
  have bound:=(Nat.lt_of_mul_lt_mul_right ratio).le
  let u:=2^(h-k)*q
  have rep : 2^h*q=2^k*u := by unfold u;rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le clock]
  change F*shortcutStep^[k] (9*(b+2^h*q)-1)<G*(b+2^h*q)
  rw [rep,show 9*(b+2^k*u)-1=x+2^k*(9*u) by
    have eq : 9*(b+2^k*u)=9*b+9*(2^k*u) := by ring
    unfold x;rw [eq,show 2^k*(9*u)=9*(2^k*u) by ring];unfold b;omega,
    shortcutIterate_add_pow,Nat.mul_add,Nat.mul_add]
  change F*y+F*(s*(9*u))<G*b+G*(2^k*u)
  rw [show F*(s*(9*u))=(F*s*9)*u by ring,show G*(2^k*u)=(G*2^k)*u by ring]
  exact Nat.add_lt_add_of_lt_of_le cash (Nat.mul_le_mul_right _ bound)

theorem early {t : ℕ} (cert : PureExitCertificates.Certified t) (q : ℕ) :
    ∃ p,9*p≤exponent t ∧
      196609*shortcutStep^[p+exponent t] (9*originalClass t q-1)<81000*originalClass t q := by
  obtain ⟨p,_,_,hp,_,_,_,phys,_⟩:=cert
  refine ⟨p,hp,?_⟩
  have a : 6≤exponent t := by unfold exponent MixedLateSquare.grade MixedBundleTrajectory.a;omega
  have sh:=PureCurrentIndices.shape t
  have paid : 196609*shortcutStep^[p+exponent t] (9*(244+576*PureCurrentIndices.centre t)-1)<
      81000*(244+576*PureCurrentIndices.centre t) := by rw [←sh];exact phys
  have all:=lift_upper (PureCurrentIndices.centre t) (p+exponent t) (5*exponent t)
    196609 81000 (576*q) (by omega) (by omega) paid
  unfold originalClass;rw [sh];exact all

#print axioms lift_upper
#print axioms early
end CollatzConjecture.HeightThreePhysicalLift

namespace CollatzConjecture.PureOriginalGuard
open MixedLateSquare PureOriginalClassLift

/-- Finite root guard on the 192 all-cofactor W 1 families. -/
def covered (b : ℕ) : Bool := (List.range 192).any fun t =>
  decide (source t≤b ∧ 576*2^(5*exponent t) ∣ b-source t)

theorem covered_iff (b : ℕ) : covered b=true ↔ ∃ t q, t<192 ∧ b=originalClass t q := by
  unfold covered
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t,mem,yes⟩
    obtain ⟨lo,q,eq⟩:=of_decide_eq_true yes
    refine ⟨t,q,List.mem_range.mp mem,?_⟩
    unfold originalClass
    rw [show 2^(5*exponent t)*(576*q)=(576*2^(5*exponent t))*q by ring,←eq]
    omega
  · rintro ⟨t,q,lt,rfl⟩
    refine ⟨t,List.mem_range.mpr lt,decide_eq_true ?_⟩
    unfold originalClass
    constructor
    · omega
    · refine ⟨q,?_⟩
      rw [Nat.add_sub_cancel_left];ring

theorem row (b : ℕ) (hit : covered b=true) : b%576=244 := by
  obtain ⟨t,q,_,rfl⟩:=(covered_iff b).1 hit
  unfold originalClass
  rw [PureCurrentIndices.shape t,show 2^(5*exponent t)*(576*q)=576*(2^(5*exponent t)*q) by ring];omega

#print axioms covered_iff
#print axioms row
end CollatzConjecture.PureOriginalGuard
