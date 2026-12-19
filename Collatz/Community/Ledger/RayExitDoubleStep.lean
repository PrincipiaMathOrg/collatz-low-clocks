import Collatz.Ledger.MixedResiduesMore
import Mathlib.Tactic

/-! Constructive two-bit contractions for two labels at one unchanged budget.
For the negative h=2 chart use the labels t and 27t+2 after its forced prefix.
See n-af54c146fe. -/
namespace CollatzConjecture.RayExitDoubleStep
open Function
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem slope (k r : ℕ) : shortcutSlope k r % 2 = 1 := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [shortcutSlope,Nat.mul_mod,ih]
    split <;> decide

theorem two (x : ℕ) (ok : x%4≠3) : 4*shortcutStep^[2] x ≤ 3*x+2 := by
  change 4*shortcutStep (shortcutStep x) ≤ _
  simp only [shortcutStep,Nat.even_iff]
  split_ifs <;> omega

private theorem avoid (a u b w : ℕ) (hu : u%2=1) (hw : w%2=1) :
    ∃ d : ℕ, d<4 ∧ (a+u*d)%4≠3 ∧ (b+w*d)%4≠3 := by
  by_cases h0 : (a+u*0)%4≠3 ∧ (b+w*0)%4≠3
  · exact ⟨0,by decide,h0⟩
  by_cases h1 : (a+u*1)%4≠3 ∧ (b+w*1)%4≠3
  · exact ⟨1,by decide,h1⟩
  refine ⟨2,by decide,?_⟩
  simp only [Nat.mul_zero,Nat.mul_one] at h0 h1
  omega

private theorem stable {a u d : ℕ} (ok : (a+u*d)%4≠3) (v : ℕ) :
    (a+u*(d+4*v))%4≠3 := by
  rw [show a+u*(d+4*v)=a+u*d+4*(u*v) by ring]
  omega

def Small (m x : ℕ) : Prop :=
  4^m*shortcutStep^[2*m] x ≤ 3^m*x+2*4^m

private theorem extend {m x : ℕ} (prior : Small m x)
    (ok : (shortcutStep^[2*m] x)%4≠3) : Small (m+1) x := by
  have h:=Nat.mul_le_mul_left (4^m) (two _ ok)
  unfold Small at prior ⊢
  rw [show 2*(m+1)=2+2*m by omega,iterate_add_apply,pow_succ,pow_succ]
  nlinarith only [h,prior]

private theorem address (m r a u v : ℕ) :
    shortcutStep^[2*m] (a+u*(r+4^m*v)) =
    shortcutStep^[2*m] (a+u*r)+shortcutSlope (2*m) (a+u*r)*u*v := by
  rw [show a+u*(r+4^m*v)=a+u*r+2^(2*m)*(u*v) by rw [pow_mul];ring,
    shortcutIterate_add_pow,Nat.mul_assoc]

theorem refine_pair (a u b w : ℕ) (hu : u%2=1) (hw : w%2=1) (m : ℕ) :
    ∃ r : ℕ, r<4^m ∧ ∀ v : ℕ, Small m (a+u*(r+4^m*v)) ∧ Small m (b+w*(r+4^m*v)) := by
  induction m with
  | zero => exact ⟨0,by decide,fun v => by simp [Small]⟩
  | succ m ih =>
    obtain ⟨r,hr,h⟩:=ih
    obtain ⟨d,hd,ha,hb⟩:=avoid (shortcutStep^[2*m] (a+u*r)) (shortcutSlope (2*m) (a+u*r)*u)
      (shortcutStep^[2*m] (b+w*r)) (shortcutSlope (2*m) (b+w*r)*w)
      (by rw [Nat.mul_mod,slope,hu]) (by rw [Nat.mul_mod,slope,hw])
    refine ⟨r+4^m*d,?_,?_⟩
    · have hx:=Nat.mul_le_mul_left (4^m) (show d≤3 by omega)
      rw [pow_succ]
      omega
    intro v
    rw [show r+4^m*d+4^(m+1)*v=r+4^m*(d+4*v) by ring]
    exact ⟨extend (h _).1 (by rw [address];exact stable ha v),
      extend (h _).2 (by rw [address];exact stable hb v)⟩

#print axioms slope
#print axioms two
#print axioms refine_pair
end CollatzConjecture.RayExitDoubleStep
