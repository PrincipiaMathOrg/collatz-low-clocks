import Collatz.Community.Ledger.TriplingPhysicalBitHorizonWords
import Collatz.Community.Ledger.OriginalFourthSharedTowerReduction

/-! # Recognizing a single physical incoming word on an affine progression

The incoming integer can be chosen separately at every index. Its intercept
and stride are forced by the word equation. Its affordability on the entire
progression is equivalent to affordability of these two coefficients.
-/
namespace CollatzConjecture.OriginalUniformIncomingWord

open TriplingPhysicalBitHorizonWords (Route odds offset route_iff)
set_option Elab.async false

def Uniform (w : List Bool) (F B S X D : ℕ) : Prop :=
  ∀ t, ∃ y>0, F*y≤B+S*t ∧ Route w y (X+D*t)

private theorem slope_le {s b p : ℕ} (all : ∀ t, s*t≤p+b*t) : s≤b := by
  by_contra! bad
  have lower:=Nat.mul_le_mul_right (p+1) (show b+1 ≤ s by omega)
  have upper:=all (p+1)
  rw [Nat.add_mul,Nat.one_mul] at lower
  omega

/-- This equivalence assumes no formula for the choice of the paid source. -/
theorem uniform_iff (w : List Bool) (F B S X D : ℕ) :
    Uniform w F B S X D ↔ ∃ y d, 0<y ∧ F*y≤B ∧ Route w y X ∧
      3^(odds w)*d=2^w.length*D ∧ F*d≤S := by
  let q:=3^(odds w)
  let e:=2^w.length
  have qp : 0<q := by dsimp only [q];positivity
  constructor
  · intro all
    obtain ⟨y,yp,price,base⟩:=all 0
    simp only [Nat.mul_zero,Nat.add_zero] at price base
    have start : e*X=q*y+offset w := (route_iff ..).mp base
    have diff {t z : ℕ} (path : Route w z (X+D*t)) : q*z=q*y+(e*D)*t := by
      have finish : e*(X+D*t)=q*z+offset w := (route_iff ..).mp path
      rw [Nat.mul_add,start,←Nat.mul_assoc] at finish
      omega
    obtain ⟨z,_,_,next⟩:=all 1
    have one:=diff next
    rw [Nat.mul_one] at one
    let d:=z-y
    have delta : q*d=e*D := by
      dsimp only [d]
      rw [Nat.mul_sub,one,Nat.add_sub_cancel_left]
    refine ⟨y,d,yp,price,base,delta,slope_le (p:=B) ?_⟩
    intro t
    obtain ⟨v,_,paid,path⟩:=all t
    have form : v=y+d*t := Nat.eq_of_mul_eq_mul_left qp (by
      rw [Nat.mul_add,←Nat.mul_assoc,delta];exact diff path)
    rw [form,Nat.mul_add,←Nat.mul_assoc] at paid
    omega
  · rintro ⟨y,d,yp,basePrice,base,delta,rate⟩ t
    refine ⟨y+d*t,yp.trans_le (Nat.le_add_right ..),?_,(route_iff ..).mpr ?_⟩
    · rw [Nat.mul_add,←Nat.mul_assoc]
      exact Nat.add_le_add basePrice (Nat.mul_le_mul_right t rate)
    · have begin:=(route_iff ..).mp base
      rw [Nat.mul_add,begin,show 2^w.length*(D*t)=(2^w.length*D)*t by ring,
        ←delta,Nat.mul_add (3^(odds w)) y (d*t)]
      ring

/-- Every uniform word consumes at most the ternary digits in the
target stride. The fee imposes the indicated slope inequality. -/
theorem bounds {w : List Bool} {F B S X a k : ℕ}
    (all : Uniform w F B S X (2^k*3^a)) :
    odds w≤a ∧ F*(2^w.length*(2^k*3^a))≤3^(odds w)*S ∧ ∃ y>0,Route w y X := by
  obtain ⟨y,d,yp,_,base,delta,rate⟩:=(uniform_iff ..).mp all
  have budget : 3^(odds w)∣2^(w.length+k)*3^a := by
    rw [pow_add,Nat.mul_assoc]
    exact ⟨d,delta.symm⟩
  have small:=((by decide : Nat.Coprime 3 2).pow (odds w) (w.length+k)).dvd_of_dvd_mul_left budget
  refine ⟨(Nat.pow_dvd_pow_iff_le_right (by decide : 1<3)).mp small,?_,y,yp,base⟩
  rw [←delta,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ rate

#print axioms uniform_iff
#print axioms bounds
end CollatzConjecture.OriginalUniformIncomingWord
