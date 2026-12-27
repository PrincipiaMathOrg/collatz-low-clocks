import Collatz.Community.Ledger.BankRayDensity

namespace CollatzConjecture.BankShellAlgebra
open BankOriginalPurchases BankRayCoordinate BankRayDensity
set_option maxHeartbeats 3000000

theorem unit_mul {u : ℕ} (h : ¬ 3 ∣ u) (k : ℕ) : ¬ 3 ∣ 2^k*u :=
  fun d => h (((show Nat.Coprime 3 2 by decide).pow_right k).dvd_of_dvd_mul_left d)

private theorem not_next {d a : ℕ} (h : ¬ 3 ∣ a) : ¬ 3^(d+1) ∣ 3^d*a := by
  rintro ⟨b,hb⟩
  rw [pow_succ,mul_assoc] at hb
  exact h ⟨b,Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^d) hb⟩

private theorem agrees {x y m c : ℕ} (h : x ≡ y [MOD m]) (dv : c ∣ m) (dx : c ∣ x) :
    c ∣ y :=
  Nat.dvd_of_mod_eq_zero (Eq.trans (h.symm.of_dvd dv) (Nat.mod_eq_zero_of_dvd dx))

theorem depth_eq {p q a b e : ℕ} (ha : ¬ 3 ∣ a) (hb : ¬ 3 ∣ b) (he : 0 < e)
    (h : 3^p*a ≡ 3^q*b [MOD 3^(q+e)]) : p=q := by
  rcases lt_trichotomy p q with l | eq | g
  · exact False.elim (not_next ha (agrees h.symm (pow_dvd_pow 3 (show p+1 ≤ q+e by omega))
      (dvd_mul_of_dvd_left (pow_dvd_pow 3 l) _)))
  · exact eq
  · exact False.elim (not_next hb (agrees h (pow_dvd_pow 3 (show q+1 ≤ q+e by omega))
      (dvd_mul_of_dvd_left (pow_dvd_pow 3 g) _)))

theorem cancel3 (p e a b : ℕ) :
    3^p*a ≡ 3^p*b [MOD 3^(p+e)] ↔ a ≡ b [MOD 3^e] := by
  unfold Nat.ModEq
  rw [pow_add,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
  exact ⟨Nat.eq_of_mul_eq_mul_left (by positivity),congrArg (3^p * ·)⟩

theorem cancel2 (k e a b : ℕ) :
    2^k*a ≡ 2^k*b [MOD 3^e] ↔ a ≡ b [MOD 3^e] := by
  constructor
  · intro h
    obtain ⟨r,_,H⟩ := BankLinearCRT.linear (by positivity : 0 < 3^e)
      ((show Nat.Coprime 2 3 by decide).pow k e) 0 (2^k*b)
    simp only [zero_add] at H
    exact Eq.trans ((H a).mp h) ((H b).mp (Nat.ModEq.refl _)).symm
  · exact fun h => h.mul_left _

theorem normalize {p q k j u s e : ℕ} (hu : ¬ 3 ∣ u) (hs : ¬ 3 ∣ s) (he : 0 < e) :
    (3^p*(2^k*u) ≡ 3^q*(2*s) [MOD 3^(q+e)]) ↔
      p=q ∧ 2^(k+j)*u ≡ 2^(j+1)*s [MOD 3^e] := by
  have H : (2^k*u ≡ 2*s [MOD 3^e]) ↔ 2^(k+j)*u ≡ 2^(j+1)*s [MOD 3^e] := by
    rw [← cancel2 j e (2^k*u) (2*s),pow_add,pow_succ,
      mul_comm (2^k) (2^j),mul_assoc (2^j) (2^k) u,mul_assoc (2^j) 2 s]
  constructor
  · intro h
    have eq := depth_eq (unit_mul hu k) (show ¬ 3 ∣ 2*s from unit_mul hs 1) he h
    subst p
    exact ⟨rfl,H.mp ((cancel3 _ _ _ _).mp h)⟩
  · rintro ⟨rfl,h⟩
    exact (cancel3 _ _ _ _).mpr (H.mpr h)

theorem lift (i : Fin 5) (d : ℕ) (u : ℕ) :
    ∃ z, Y (families i) z ≡ 3^d*u [MOD 3^(d+35)] := by
  let f := families i
  have co : Nat.Coprime (num f 0) (3^(d+35)) := (show Nat.Coprime 2 3 by decide).pow _ _
  obtain ⟨z,lt,H⟩ := BankLinearCRT.linear (by positivity : 0 < 3^(d+35)) co (X f) (3^d*u)
  exact ⟨z,(H z).mpr (Nat.mod_eq_of_lt lt)⟩

#print axioms normalize
end CollatzConjecture.BankShellAlgebra
