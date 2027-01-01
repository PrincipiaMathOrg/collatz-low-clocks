import Collatz.Community.Ledger.PureCurrentCylinder
namespace CollatzConjecture.PureOriginalClassLift
open Function PureExitCertificates MixedLateSquare
set_option maxHeartbeats 1200000
def fee : ℕ := rate*196609

theorem gap {t z : ℕ} (cash : fee*z<81000*source t) :
    fee*z≤81000*(source t-1) := by
  let b:=source t
  let a:=exponent t
  have large : 22≤a := by unfold a exponent MixedLateSquare.grade MixedBundleTrajectory.a;omega
  have start : b=2^a-12 := by unfold b source MixedBundleTrajectory.B;rw [Nat.mul_one];rfl
  let u:=2^(a-22)
  have pow : (2:ℕ)^a=4194304*u := by
    unfold u;rw [show (4194304:ℕ)=2^22 by decide,←pow_add,Nat.add_sub_of_le large]
  have pu : 0<u := Nat.two_pow_pos _
  have shape : b+12=4194304*u := by rw [start,pow];omega
  let q:=(fee/4194304)*z
  have paid : fee*z=4194304*q := by
    unfold q;rw [←mul_assoc,show 4194304*(fee/4194304)=fee by decide +kernel]
  change fee*z<81000*b at cash
  change fee*z≤81000*(b-1)
  rw [paid] at cash ⊢
  have room : q<81000*u := by omega
  omega

theorem affine {k h b x d F G : ℕ} (clock : k≤h) (big : 1<b) (scale : 0<G)
    (start : d*(b-1)≤x) (cash : F*shortcutStep^[k] x≤G*(b-1)) (q : ℕ) :
    F*shortcutStep^[k] (x+d*(2^h*q))<G*(b+2^h*q) := by
  let s:=shortcutSlope k x
  let z:=shortcutStep^[k] x
  have lim : (F*s*d)*(b-1)≤(G*2^k)*(b-1) := calc
    _ = F*(s*(d*(b-1))) := by ring
    _ ≤ F*(s*x) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ start)
    _ ≤ F*(2^k*z) := Nat.mul_le_mul_left _ (shortcutSlope_mul_le_shortcutIterate k x)
    _ = 2^k*(F*z) := by ring
    _ ≤ 2^k*(G*(b-1)) := Nat.mul_le_mul_left _ cash
    _ = _ := by ring
  have bound:=Nat.le_of_mul_le_mul_right lim (by omega)
  let u:=2^(h-k)*q
  have changeScale : 2^h*q=2^k*u := by unfold u;rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le clock]
  rw [changeScale,show d*(2^k*u)=2^k*(d*u) by ring,shortcutIterate_add_pow,Nat.mul_add,Nat.mul_add]
  change F*z+F*(s*(d*u))<G*b+G*(2^k*u)
  have base : F*z<G*b := cash.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) scale)
  rw [show F*(s*(d*u))=(F*s*d)*u by ring,show G*(2^k*u)=(G*2^k)*u by ring]
  exact Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right _ bound)

def originalClass (t q : ℕ) := source t+2^(5*exponent t)*(576*q)

theorem clocks {t : ℕ} (cert : Certified t) (q : ℕ) :
    ∃ i j, i≤5*exponent t ∧ j≤2*exponent t ∧
    fee*shortcutStep^[i] (originalClass t q)<81000*originalClass t q ∧
    fee*shortcutStep^[j] (9*originalClass t q-1)<81000*originalClass t q := by
  obtain ⟨_,i,j,_,hi,hj,_,_,_,l,_,r⟩:=cert
  let a:=exponent t
  let b:=source t
  have big : 1<b := by
    unfold b source MixedBundleTrajectory.B;rw [Nat.mul_one]
    have e : 4≤MixedBundleTrajectory.a (MixedLateSquare.grade t) := by unfold MixedBundleTrajectory.a;omega
    have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) e;omega
  have ci : i+a≤5*a := by change i≤4*a at hi;omega
  have cj : j+a≤2*a := by change j≤a at hj;omega
  have x:=affine (F:=fee) (G:=81000) (d:=1) (b:=b) (x:=b) ci big (by decide) (by omega) (gap l) (576*q)
  have y:=affine (F:=fee) (G:=81000) (d:=9) (b:=b) (x:=9*b-1)
    (show j+a≤5*a by omega) big (by decide) (by omega) (gap r) (576*q)
  refine ⟨i+a,j+a,ci,cj,?_,?_⟩
  · change fee*shortcutStep^[i+a] (b+2^(5*a)*(576*q))<81000*(b+2^(5*a)*(576*q))
    rw [one_mul] at x;exact x
  · change fee*shortcutStep^[j+a] (9*(b+2^(5*a)*(576*q))-1)<_
    rwa [show 9*(b+2^(5*a)*(576*q))-1=9*b-1+9*(2^(5*a)*(576*q)) by omega]

#print axioms clocks
end CollatzConjecture.PureOriginalClassLift
