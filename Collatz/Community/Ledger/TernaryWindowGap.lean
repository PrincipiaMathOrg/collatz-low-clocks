import Collatz.Community.Ledger.TernarySyncCore
import Collatz.Community.Ledger.TernarySyncDeparturesCore

/-! Integer comparison for n-0a5fc048a6. No equality of residuals assumed. -/
namespace CollatzConjecture.TernaryWindowGap
open TernarySyncCore
set_option maxHeartbeats 3200000

private theorem scale_gap (gap : LaurentGap) {b h q d : ℕ}
    (hh : 0 < h) (pos : 0 < b+q) (lt : 3^(b+h) < 2^d) :
    3^h ≤ (2^d-3^(b+h))*2^(q+h) := by
  by_cases big : 2 ≤ b+h
  · have H := gap _ _ big lt
    have e : 2^b*3^h ≤ 2^b*((2^d-3^(b+h))*2^h) := by
      calc
        _ ≤ 3^b*3^h := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) b)
        _ = 3^(b+h) := (pow_add _ _ _).symm
        _ ≤ _ := H
        _ = _ := by rw [pow_add 2 b h]; ring
    exact (Nat.le_of_mul_le_mul_left e (by positivity : 0 < 2^b)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : h ≤ q+h)))
  · have a : 1 ≤ 2^d-3^(b+h) := by omega
    have c := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ q+h by omega)
    rw [show h=1 by omega] at a c ⊢
    exact le_trans (by norm_num : 3^1 ≤ 1*2^2) (Nat.mul_le_mul a c)

theorem separation (gap : LaurentGap) {a b d f q : ℕ}
    (side : a=0 ∨ d=0) (pos : 0 < b+q)
    (lt : 2^a*3^(b+f) < 2^d*3^q) :
    3^f ≤ (2^d*3^q-2^a*3^(b+f))*2^f := by
  rcases le_or_gt f q with le|gt
  · have dv : 3^f ∣ 2^d*3^q-2^a*3^(b+f) :=
      Nat.dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow 3 le) _)
        (dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega : f ≤ b+f)) _)
    exact (Nat.le_of_dvd (by omega) dv).trans (Nat.le_mul_of_pos_right _ (by positivity))
  · obtain ⟨h,eh⟩ := Nat.exists_eq_add_of_le gt.le
    have hh : 0 < h := by omega
    subst f
    have re : 3^(b+(q+h)) = 3^q*3^(b+h) := by rw [← pow_add]; congr 1; omega
    rw [re,mul_comm (2^d) (3^q),← mul_assoc, mul_comm (2^a) (3^q), mul_assoc] at lt
    have c := Nat.lt_of_mul_lt_mul_left lt
    have az : a=0 := by
      rcases side with s|s
      · exact s
      · rw [s,pow_zero] at c
        have : 0 < 2^a*3^(b+h) := by positivity
        omega
    rw [az,pow_zero,one_mul] at c
    rw [az,pow_zero,one_mul,re,mul_comm (2^d) (3^q),← Nat.mul_sub,
      mul_assoc,pow_add 3 q h]
    exact Nat.mul_le_mul_left _ (scale_gap gap hh pos c)

theorem compare_scaled (gap : LaurentGap) {a b d f q W R Z : ℕ}
    (side : a=0 ∨ d=0) (pos : 0 < b+q)
    (small : R*2^f < W*3^f)
    (eq : 2^a*3^(b+f)*W + R = 2^d*3^q*W + Z) :
    2^d*3^q ≤ 2^a*3^(b+f) := by
  by_contra! h
  have E : (2^d*3^q-2^a*3^(b+f))*W ≤ R := by rw [Nat.sub_mul]; omega
  apply (not_le_of_gt small)
  calc
    _ ≤ W*((2^d*3^q-2^a*3^(b+f))*2^f) := Nat.mul_le_mul_left _ (separation gap side pos h)
    _ = (2^d*3^q-2^a*3^(b+f))*W*2^f := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ E

theorem exponents {a d p q : ℕ} (side : a=0 ∨ d=0)
    (eq : 2^a*3^p = 2^d*3^q) : a=d ∧ p=q := by
  have zero {u v w : ℕ} (e : 2^u*3^v=3^w) : u=0 := by
    by_contra hn
    have dv : 2 ∣ 3^w := by rw [← e]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 hn) _
    have absurd : 2 ∣ 1 := ((show Nat.Coprime 2 3 by decide).pow_right w).dvd_of_dvd_mul_left
      (show 2 ∣ 3^w * 1 by simpa using dv)
    exact (by decide : ¬ 2 ∣ 1) absurd
  have z : a=0 ∧ d=0 := by
    rcases side with h|h
    · rw [h,pow_zero,one_mul] at eq
      exact ⟨h,zero eq.symm⟩
    · rw [h,pow_zero,one_mul] at eq
      exact ⟨zero eq,h⟩
  rw [z.1,z.2,pow_zero,one_mul,one_mul] at eq
  exact ⟨z.1.trans z.2.symm,TernarySyncDeparturesCore.pow_three_inj eq⟩

#print axioms compare_scaled
#print axioms exponents
end CollatzConjecture.TernaryWindowGap
