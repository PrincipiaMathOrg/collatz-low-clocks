import Collatz.Community.Ledger.OriginalPostExitSparseHorizon

/-! # An exponential restriction on surplus laps at the positive center

Once the prefix price is paid, every additional prescribed pair of ordinary
steps reduces the allowable cofactor of a genuine original parent by four.
-/

namespace CollatzConjecture.OriginalPostExitSparseMargin

open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open OriginalPairSparseInheritance (B Z coordinates)
open OriginalGapTwoMeetingDescent (physical)
open OriginalPostExitOriginalChild (child)
open OriginalPostExitSparseHorizon (sparse_parameter residual_parameter)

/-- A sufficient price inequality for any number of laps and any tower height. -/
theorem prefix_price {g u w j z : ℕ} (mass : physical u+3=2^(g+3)*w)
    (near : 3^(g+1)*w=35+2^26*(4^j*z))
    (rate : 3^((g+3)+j)≤2^(g+3)*4^j) : 10*child j z<Z u := by
  have component : 2^26*(4^j*z)≤3^(g+1)*w := by omega
  have lifted : 4^j*(32*(child j z-10))≤4^j*(physical u+3) := calc
    _ = 3^(j+2)*(2^26*(4^j*z)) := by rw [child,Nat.add_sub_cancel_left,pow_add];ring
    _ ≤ 3^(j+2)*(3^(g+1)*w) := Nat.mul_le_mul_left _ component
    _ = 3^((g+3)+j)*w := by
      rw [←Nat.mul_assoc,←pow_add,show j+2+(g+1)=g+3+j by omega]
    _ ≤ (2^(g+3)*4^j)*w := Nat.mul_le_mul_right _ rate
    _ = _ := by rw [mass];ring
  have bound:=Nat.le_of_mul_le_mul_left lifted (by positivity)
  rw [(coordinates u).2.2.2]
  unfold physical at bound
  omega

theorem cofactor_positive {g w L v : ℕ} (near : 3^(g+1)*w=35+2^26*(4^L*v)) : 0<v := by
  by_contra! bad
  rw [show v=0 by omega,Nat.mul_zero,Nat.mul_zero,Nat.add_zero,pow_succ] at near
  have eqn : 3*(3^g*w)=35 := calc _ = 3^g*3*w := by ring
                                   _ = 35 := near
  omega

/-- Every strict child comes within a factor 9/8 of the sufficient rate.
One more lap always reaches that rate. -/
theorem price_rate {g u w L v : ℕ} (mass : physical u+3=2^(g+3)*w)
    (near : 3^(g+1)*w=35+2^26*(4^L*v)) (price : 10*child L v<Z u) :
    8*3^((g+3)+L)<9*2^(g+3)*4^L ∧ 3^((g+3)+(L+1))≤2^(g+3)*4^(L+1) := by
  have rz : 729*Z u+953=256*(physical u+3) := by
    rw [(coordinates u).2.2.2];unfold physical;omega
  have cash : 8*(2^26+35)*(3^L*v)<physical u+3 := by
    change 10*(10+18874368*(3^L*v))<Z u at price
    omega
  have one : 0<4^L*v := Nat.mul_pos (by positivity) (cofactor_positive near)
  have cap : 3^(g+1)*w≤(2^26+35)*(4^L*v) := by rw [near];omega
  have grade : 3^((g+3)+L)=9*3^(g+1)*3^L := by
    rw [pow_add (3:ℕ) (g+3) L,show g+3=(g+1)+2 by omega,pow_add (3:ℕ) (g+1) 2];ring
  have scaled : (8*3^((g+3)+L))*(physical u+3)<(9*2^(g+3)*4^L)*(physical u+3) := calc
    _ = (9*2^(g+3))*(8*3^L*(3^(g+1)*w)) := by rw [mass,grade];ring
    _ ≤ (9*2^(g+3))*(8*3^L*((2^26+35)*(4^L*v))) := by gcongr
    _ = (9*2^(g+3)*4^L)*(8*(2^26+35)*(3^L*v)) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left cash (by positivity)
  have strict:=Nat.lt_of_mul_lt_mul_right scaled
  refine ⟨strict,?_⟩
  have step : 8*(3^((g+3)+(L+1)))≤8*(2^(g+3)*4^(L+1)) := calc
    _ = (8*3^((g+3)+L))*3 := by rw [←Nat.add_assoc,pow_succ];ring
    _ ≤ (9*2^(g+3)*4^L)*3 := Nat.mul_le_mul_right 3 strict.le
    _ = 27*(2^(g+3)*4^L) := by ring
    _ ≤ 32*(2^(g+3)*4^L) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by rw [pow_succ (4:ℕ)];ring
  exact Nat.le_of_mul_le_mul_left step (by decide)

/-- An affordable prefix followed by q additional prescribed laps forces
the original cofactor to be at most a fixed constant times 3^(h-2)/4^q. -/
theorem surplus {g u w j q v : ℕ} (mass : physical u+3=2^(g+3)*w)
    (near : 3^(g+1)*w=35+2^26*(4^(j+q)*v))
    (rate : 3^((g+3)+j)≤2^(g+3)*4^j) (old : S (B u) ∨ Residual4 (B u)) :
    4^q*v≤2^29*3^(g+1) := by
  have cut : 3^(g+1)*w=35+2^26*(4^j*(4^q*v)) := near.trans (by rw [pow_add];ring)
  have cheap := prefix_price mass cut rate
  have upper : 256*u<2^g*(2^26*4^j) := by
    rcases old with s | r
    · exact sparse_parameter mass cut cheap s
    · have bound := residual_parameter mass cut cheap r
      omega
  rw [show 2^g*(2^26*4^j)=256*(2^g*(2^18*4^j)) by ring] at upper
  have small := Nat.lt_of_mul_lt_mul_left upper
  have cap : 2^(g+3)*w ≤ 2^(g+3)*(2^55*4^j) := calc
    _ = physical u+3 := mass.symm
    _ ≤ 2^40*(u+1) := by unfold physical;omega
    _ ≤ 2^40*(2^g*(2^18*4^j)) := Nat.mul_le_mul_left _ small
    _ = _ := by rw [pow_add];ring
  have wbound := Nat.le_of_mul_le_mul_left cap (by positivity)
  have coeff : (2^26*4^j)*(4^q*v)≤(2^26*4^j)*(2^29*3^(g+1)) := calc
    _ ≤ 3^(g+1)*w := by rw [cut,Nat.mul_assoc (2^26) (4^j)];omega
    _ ≤ 3^(g+1)*(2^55*4^j) := Nat.mul_le_mul_left _ wbound
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left coeff (by positivity)

/-- The first integer at least three halves of the tower height. -/
def shortLaps (h : ℕ) := 2*h-h/2

theorem short_rate (h : ℕ) : 3^(h+shortLaps h)≤2^h*4^(shortLaps h) := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    rcases h with _|h
    · decide +kernel
    rcases h with _|h
    · decide +kernel
    have prev:=ih h (by omega)
    have step : shortLaps (h+2)=shortLaps h+3 := by unfold shortLaps;omega
    change 3^((h+2)+shortLaps (h+2))≤2^(h+2)*4^(shortLaps (h+2))
    rw [step,show h+2+(shortLaps h+3)=(h+shortLaps h)+5 by omega,
      pow_add (3:ℕ) _ 5,pow_add (2:ℕ) _ 2,pow_add (4:ℕ) _ 3]
    calc _ ≤ (2^h*4^(shortLaps h))*(2^2*4^3) := Nat.mul_le_mul prev (by decide)
         _ = _ := by ring

/-- On the prescribed two-lap-per-height return, either historical
membership implies exponential smallness of the physical cofactor. -/
theorem twice_height {g u w v : ℕ} (mass : physical u+3=2^(g+3)*w)
    (near : 3^(g+1)*w=35+2^26*(4^(2*(g+3))*v)) (old : S (B u) ∨ Residual4 (B u)) :
    2^(g+3)*v≤2^30*3^(g+1) := by
  let h:=g+3
  have decomp : 2*h=shortLaps h+h/2 := by unfold shortLaps;omega
  have long : 3^(g+1)*w=35+2^26*(4^(shortLaps h+h/2)*v) := by rw [←decomp];exact near
  have bound:=surplus mass long (short_rate h) old
  have scale : 2^h≤2*(4^(h/2)) := calc
    _ ≤ 2^(2*(h/2)+1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := by rw [pow_succ,pow_mul];ring
  calc 2^(g+3)*v ≤ (2*4^(h/2))*v := Nat.mul_le_mul_right _ scale
       _ = 2*(4^(h/2)*v) := by ring
       _ ≤ 2*(2^29*3^(g+1)) := Nat.mul_le_mul_left _ bound
       _ = _ := by ring

/-- The integer form of the multiplicative inequality with exponent 1/10.
The three places are infinity, 2 and 3 and the integer vector is (1,m),
where m is the perturbation of the fixed center 35. -/
theorem product_inequality {g u w v : ℕ} (mass : physical u+3=2^(g+3)*w)
    (near : 3^(g+1)*w=35+2^26*(4^(2*(g+3))*v)) (old : S (B u) ∨ Residual4 (B u))
    (large : 72≤g+3) : (2^26*4^(2*(g+3))*v)*v^10≤(3^(g+1))^10 := by
  let h:=g+3
  let m:=2^26*4^(2*h)*v
  have b:=twice_height mass near old
  have ternary : 3^(g+1)≤(2^h)^2 := calc
    _ ≤ 4^(g+1) := Nat.pow_le_pow_left (by decide) _
    _ ≤ 4^h := Nat.pow_le_pow_right (by decide) (by dsimp only [h];omega)
    _ = (2^h)^2 := by
      rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul,Nat.mul_comm 2 h]
  have sb : 2^h*v≤2^h*(2^30*2^h) := calc
    _ ≤ 2^30*3^(g+1) := b
    _ ≤ 2^30*(2^h)^2 := Nat.mul_le_mul_left _ ternary
    _ = _ := by ring
  have vb := Nat.le_of_mul_le_mul_left sb (by positivity)
  have mb : m≤2^(56+5*h) := calc
    _ ≤ (2^26*4^(2*h))*(2^30*2^h) := Nat.mul_le_mul_left _ vb
    _ = _ := by
      rw [show 56+5*h=(26+2*(2*h))+(30+h) by omega,pow_add (2:ℕ) (26+2*(2*h)) (30+h),
        pow_add (2:ℕ) 26 _,pow_add (2:ℕ) 30 _,pow_mul (2:ℕ) 2 (2*h)];rfl
  have coeff : m*2^300≤(2^h)^10 := calc
    _ ≤ 2^(56+5*h)*2^300 := Nat.mul_le_mul_right _ mb
    _ = 2^(56+5*h+300) := (pow_add _ (56+5*h) 300).symm
    _ ≤ 2^(h*10) := Nat.pow_le_pow_right (by decide) (by dsimp only [h];omega)
    _ = _ := pow_mul _ _ _
  have product : (2^h)^10*(m*v^10)≤(2^h)^10*(3^(g+1))^10 := calc
    _ = m*(2^h*v)^10 := by ring
    _ ≤ m*(2^30*3^(g+1))^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 10)
    _ = (m*2^300)*(3^(g+1))^10 := by
      rw [mul_pow,←pow_mul (2:ℕ)]
      exact (Nat.mul_assoc m (2^300) ((3^(g+1))^10)).symm
    _ ≤ _ := Nat.mul_le_mul_right _ coeff
  exact Nat.le_of_mul_le_mul_left product (by positivity)

#print axioms prefix_price
#print axioms price_rate
#print axioms surplus
#print axioms twice_height
#print axioms product_inequality
end CollatzConjecture.OriginalPostExitSparseMargin
