import Collatz.Community.Ledger.PureExitCertificates
import Collatz.Ledger.OddMergerObstruction
namespace CollatzConjecture.PureCurrentCylinder
open Function PureExitCertificates MixedLateSquare
set_option maxHeartbeats 1200000

/-- If an actual positive arm fits at the base, the same parity word fits along the whole class. -/
theorem lift_arm {k h b x d F : ℕ} (clock : k≤h) (base : 1<b) (start : d*(b-1)≤x)
    (cash : F*shortcutStep^[k] x<b) (q : ℕ) :
    F*shortcutStep^[k] (x+d*(2^h*q))<b+2^h*q := by
  let s:=shortcutSlope k x
  let z:=shortcutStep^[k] x
  have bound : F*s*d≤2^k := by
    have original : s*x≤2^k*z := shortcutSlope_mul_le_shortcutIterate k x
    have paid : F*z≤b-1 := by change F*z<b at cash;omega
    have mul : (F*s*d)*(b-1)≤(2^k)*(b-1) := calc
      _ = F*(s*(d*(b-1))) := by ring
      _ ≤ F*(s*x) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left s start)
      _ ≤ F*(2^k*z) := Nat.mul_le_mul_left F original
      _ = (2^k)*(F*z) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ paid
    exact Nat.le_of_mul_le_mul_right mul (by omega)
  let u:=2^(h-k)*q
  have changeScale : 2^h*q=2^k*u := by unfold u;rw [←mul_assoc,←pow_add,Nat.add_sub_of_le clock]
  rw [changeScale,show d*(2^k*u)=2^k*(d*u) by ring,shortcutIterate_add_pow,Nat.mul_add]
  change F*z+F*(s*(d*u))<b+2^k*u
  rw [show F*(s*(d*u))=(F*s*d)*u by ring]
  exact Nat.add_lt_add_of_lt_of_le cash (Nat.mul_le_mul_right _ bound)

def receipt (t i j : ℕ) : Prop :=
  2^500*shortcutStep^[i] (source t)<source t ∧
    2^500*shortcutStep^[j] (9*source t-1)<source t

def test (t i j c d : ℕ) : Bool :=
  let x:=entry i c (3^(11*grade t+5)-1)
  let y:=entry j d (3^(7*grade t+6)-17)
  x.1 && y.1 && decide (2^500*x.2<source t ∧ 2^500*y.2<source t)

theorem certify (t i j c d : ℕ) (ok : test t i j c d=true) :
    receipt t (8*i+exponent t) (8*j+exponent t) := by
  unfold test at ok
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨l,u⟩:=MixedLateMargins.exit (grade t)
  change shortcutStep^[exponent t] (source t)=_ at l
  change shortcutStep^[exponent t] (9*source t-1)=_ at u
  unfold receipt
  simp only [iterate_add_apply,l,u,entry_eq _ _ _ ok.1.1,entry_eq _ _ _ ok.1.2]
  exact ok.2

theorem prices {t i j : ℕ} (saved : receipt t i j) (q : ℕ) :
    let b:=source t+2^(max i j)*q
    2^500*shortcutStep^[i] b<b ∧ 2^500*shortcutStep^[j] (9*b-1)<b := by
  let h:=max i j
  let b:=source t
  have big : 1<b := by
    unfold b source MixedBundleTrajectory.B
    rw [Nat.mul_one]
    change 1<2^(exponent t)-12
    have a : 4≤exponent t := by unfold exponent MixedLateSquare.grade MixedBundleTrajectory.a;omega
    have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) a
    omega
  have a:=lift_arm (F:=2^500) (d:=1) (b:=b) (x:=b) (Nat.le_max_left i j) big (by omega) saved.1 q
  have z:=lift_arm (F:=2^500) (d:=9) (b:=b) (x:=9*b-1) (Nat.le_max_right i j) big (by omega) saved.2 q
  change 2^500*shortcutStep^[i] (b+2^h*q)<_ ∧ 2^500*shortcutStep^[j] (9*(b+2^h*q)-1)<_
  exact ⟨by simpa only [one_mul] using a,by rwa [show 9*(b+2^h*q)-1=9*b-1+9*(2^h*q) by omega]⟩

#print axioms prices
end CollatzConjecture.PureCurrentCylinder
