import Collatz.Ledger.PowerDoorDrop

/-!
# A uniform half-index test on the signed cycles

Strip a+h ordinary steps simultaneously on F(v), F(2v), where
v=2^h w and F(v)=2^a v-r. The resulting inputs are t-p and
2t-p. Only the signed phase p changes. One equality of affine
endpoints then works along a whole binary progression, without
any restriction on trits or on the number of initial periods.
-/
namespace CollatzConjecture.PowerHalfIndex
open PowerDoorDrop (Drop connect)
open PowerSignedEntry (lift odds atTime laps Cycle)
open PowerCofactorJoins (A B C)
open PowerLeftRay (iterate)
open ThreeHeightSixGateCertificates (Form endpoint value)
open Row314CriticalTransfer (Inv)
open Row314SmallerTransfers (Meets)
open private label endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxHeartbeats 8500000
set_option maxRecDepth 64000

variable {P : ℕ → Prop} {u v w p t j r k a h : ℕ}

def Gate (p j r : ℕ) :=
  p < r ∧ endpoint ⟨r-p,2^j⟩ j=endpoint ⟨2*r-p,2^(j+1)⟩ (j+1)

def Hit (p t : ℕ) := ∃ j r, Gate p j r ∧ r ≤ t ∧ t ≡ r [MOD 2^j]

theorem Hit.sound (g : Hit p t) (i : Inv P) : P (t-p) ↔ P (2*t-p) := by
  obtain ⟨j,r,⟨small,c⟩,l,e⟩:=g
  obtain ⟨n,b⟩:=(Nat.modEq_iff_dvd' l).mp e.symm
  have f:=label i j (value ⟨r-p,2^j⟩ n)
  have z:=label i (j+1) (value ⟨2*r-p,2^(j+1)⟩ n)
  rw [endpoint_value _ _ _ (dvd_refl _),c] at f
  rw [endpoint_value _ _ _ (dvd_refl _)] at z
  have m:=f.trans z.symm
  simp only [value,pow_succ',Nat.mul_assoc] at m
  rwa [show t-p=r-p+2^j*n by omega,show 2*t-p=2*r-p+2*(2^j*n) by omega]

def arm (a r u : ℕ) := 2^a*u-r

theorem normalize (ok : r < 2^a) (b : 0 < w) (i : Inv P) (h : ℕ) :
    P (arm a r (2^h*w)) ↔ P (3^(odds (a+h) r)*w-atTime (a+h) r) := by
  have e : arm a r (2^h*w)+r=2^(a+h)*w := by
    unfold arm
    rw [pow_add,mul_assoc]
    exact Nat.sub_add_cancel (ok.le.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have z:=lift e
  rw [←z,Nat.add_sub_cancel]
  exact iterate i _ _

theorem half (ok : r < 2^a) (b : 0 < w)
    (g : Hit (atTime (a+h) r) (3^(odds (a+h) r)*w)) :
    Meets (arm a r (2*(2^h*w))) (arm a r (2^h*w)) := by
  apply connect
  intro P i
  rw [show 2*(2^h*w)=2^h*(2*w) by ring,
    normalize ok (by omega : 0 < 2*w) i,normalize ok b i,
    show 3^(odds (a+h) r)*(2*w)=2*(3^(odds (a+h) r)*w) by ring]
  exact (g.sound i).symm

theorem drop (ok : r < 2^a) (b : 0 < w)
    (g : Hit (atTime (a+h) r) (3^(odds (a+h) r)*w)) :
    Drop (arm a r) (2*(2^h*w)) := ⟨0,2^h*w,by positivity,by simp,half ok b g⟩

theorem gate_one (b : 0 < w) (z : 3^h*w%4=3) :
    Hit (atTime (40+h) 1) (3^(odds (40+h) 1)*w) := by
  obtain ⟨u,v⟩:=laps (show Cycle 1 1 1 from .inl ⟨rfl,rfl,rfl⟩) (40+h)
  rw [one_mul] at u v
  rw [u,v]
  have e : 3^(40+h)*w ≡ 3 [MOD 2^2] := by
    rw [pow_add,mul_assoc]
    have c : 3^40 ≡ 1 [MOD 2^2] := by decide
    apply (c.mul_right (3^h*w)).trans
    rw [one_mul]
    exact z
  exact ⟨2,3,by unfold Gate;decide +kernel,by
    have l:=Nat.le_mul_of_pos_right (3^(40+h)) b
    have t : 3^1 ≤ 3^(40+h) := Nat.pow_le_pow_right (by decide) (by omega)
    omega,e⟩

theorem dropA (b : 0 < w) (z : 3^h*w%4=3) : Drop A (2*(2^h*w)) :=
  drop (by decide : 1 < 2^40) b (gate_one b z)

theorem dropB (b : 0 < w) (z : Hit (atTime (63+h) 5) (3^(odds (63+h) 5)*w)) :
    Drop B (2*(2^h*w)) := drop (by decide : 5 < 2^63) b z

theorem dropC (b : 0 < w) (z : Hit (atTime (67+h) 17) (3^(odds (67+h) 17)*w)) :
    Drop C (2*(2^h*w)) := drop (by decide : 17 < 2^67) b z

#print axioms Hit.sound
#print axioms half
#print axioms dropA
#print axioms dropB
#print axioms dropC
end CollatzConjecture.PowerHalfIndex
