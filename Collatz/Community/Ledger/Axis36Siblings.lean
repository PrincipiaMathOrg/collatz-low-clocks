import Collatz.Ledger.MixedResiduesMore

/-! Uniform equal-clock and retimed sibling contacts for two original Height 1
carry books. These are the label identities. The tariff and catalogue tests
which supply the input labels are a separate arithmetic verification. -/
namespace CollatzConjecture.Axis36Siblings
open Function
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

def Q (P : ℕ → Prop) (x : ℕ) : Prop := P x ↔ P (9*x-1)
variable {P : ℕ → Prop}

private theorem lift (a m b n h k : ℕ) (diva : 2^h ∣ m) (divb : 2^k ∣ n)
    (eq : shortcutStep^[h] a = shortcutStep^[k] b)
    (rate : shortcutSlope h a * (m / 2^h) = shortcutSlope k b * (n / 2^k))
    (inv : ∀ z, P z ↔ P (shortcutStep z)) (u : ℕ) :
    P (a+m*u) ↔ P (b+n*u) := by
  have follow (t x : ℕ) : P x ↔ P (shortcutStep^[t] x) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [iterate_succ_apply']; exact ih.trans (inv _)
  have E : shortcutStep^[h] (a+m*u) = shortcutStep^[k] (b+n*u) := by
    rw [show m*u = 2^h*(m/2^h*u) by rw [← Nat.mul_assoc,Nat.mul_div_cancel' diva],
        show n*u = 2^k*(n/2^k*u) by rw [← Nat.mul_assoc,Nat.mul_div_cancel' divb],
        shortcutIterate_add_pow,shortcutIterate_add_pow,eq]
    simp only [← Nat.mul_assoc,rate]
  exact (follow h _).trans (E ▸ (follow k _).symm)

theorem even05 (inv : ∀ z, P z ↔ P (shortcutStep z)) (u : ℕ)
    : Q P (1438387690258+2348273369088*u) := by
  unfold Q at *
  rw [show 9*(1438387690258+2348273369088*u)-1=12945489212321+21134460321792*u by omega]
  have z0 := lift 1438387690258 2348273369088 12945489212321 21134460321792 30 30 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  exact z0

theorem odd05 (inv : ∀ z, P z ↔ P (shortcutStep z)) (u : ℕ)
    (q10 : Q P (137769840082+123834728448*u))
    : Q P (2612524374802+2348273369088*u) := by
  unfold Q at *
  rw [show 9*(2612524374802+2348273369088*u)-1=23512719373217+21134460321792*u by omega]
  rw [show 9*(137769840082+123834728448*u)-1=1239928560737+1114512556032*u by omega] at q10
  have z0 := lift 2612524374802 2348273369088 137769840082 123834728448 30 21 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  have z1 := lift 1239928560737 1114512556032 23512719373217 21134460321792 21 30 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  exact z0.trans (q10.trans (z1))

theorem gate05 (inv : ∀ z, P z ↔ P (shortcutStep z)) (w : ℕ)
    (fund : w%2=1 → Q P (75852475858+61917364224*w)) :
    Q P (1438387690258+1174136684544*w) := by
  by_cases h : w%2=1
  · have c := fund h
    rw [show 75852475858+61917364224*w=137769840082+123834728448*(w/2) by omega] at c
    rw [show 1438387690258+1174136684544*w=2612524374802+2348273369088*(w/2) by omega]
    exact odd05 inv _ c
  · rw [show 1438387690258+1174136684544*w=1438387690258+2348273369088*(w/2) by omega]
    exact even05 inv _

theorem gate08zero (inv : ∀ z, P z ↔ P (shortcutStep z)) (u : ℕ)
    (q3 : Q P (8848812754+20639121408*u))
    (q6 : Q P (55933236370+130459631616*u))
    (q5 : Q P (6991654546+16307453952*u))
    : Q P (223732944658+521838526464*u) := by
  unfold Q at *
  rw [show 9*(223732944658+521838526464*u)-1=2013596501921+4696546738176*u by omega]
  rw [show 9*(8848812754+20639121408*u)-1=79639314785+185752092672*u by omega] at q3
  rw [show 9*(55933236370+130459631616*u)-1=503399127329+1174136684544*u by omega] at q6
  rw [show 9*(6991654546+16307453952*u)-1=62924890913+146767085568*u by omega] at q5
  have z0 := lift 223732944658 521838526464 79639314785 185752092672 31 20 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  have z1 := lift 8848812754 20639121408 55933236370 130459631616 20 29 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  have z2 := lift 503399127329 1174136684544 62924890913 146767085568 29 26 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  have z3 := lift 6991654546 16307453952 2013596501921 4696546738176 26 31 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  exact z0.trans (q3.symm.trans (z1.trans (q6.trans (z2.trans (q5.symm.trans (z3))))))

theorem gate08one (inv : ∀ z, P z ↔ P (shortcutStep z)) (u : ℕ)
    (q3 : Q P (14008593106+41278242816*u))
    (q6 : Q P (88548144274+260919263232*u))
    (q5 : Q P (11068518034+32614907904*u))
    : Q P (354192576274+1043677052928*u) := by
  unfold Q at *
  rw [show 9*(354192576274+1043677052928*u)-1=3187733186465+9393093476352*u by omega]
  rw [show 9*(14008593106+41278242816*u)-1=126077337953+371504185344*u by omega] at q3
  rw [show 9*(88548144274+260919263232*u)-1=796933298465+2348273369088*u by omega] at q6
  rw [show 9*(11068518034+32614907904*u)-1=99616662305+293534171136*u by omega] at q5
  have z0 := lift 354192576274 1043677052928 126077337953 371504185344 32 21 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  have z1 := lift 14008593106 41278242816 88548144274 260919263232 21 30 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  have z2 := lift 796933298465 2348273369088 99616662305 293534171136 30 27 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  have z3 := lift 11068518034 32614907904 3187733186465 9393093476352 27 32 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  exact z0.trans (q3.symm.trans (z1.trans (q6.trans (z2.trans (q5.symm.trans (z3))))))

#print axioms gate05
#print axioms gate08zero
#print axioms gate08one
end CollatzConjecture.Axis36Siblings
