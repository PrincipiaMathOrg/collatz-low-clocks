import Mathlib.Data.Nat.Factorization.Basic

namespace CollatzConjecture.HeightOneBuyerCoefficient

/-- The two integer coordinates of the level-six coefficient. The positive
case records exactly the factors used by the arithmetic decoder. -/
inductive Coordinates : ℕ → ℕ → ℕ → ℕ → Prop
  | before {b r : ℕ} (lt : b < r) : Coordinates b r 0 0
  | vacuum (r : ℕ) : Coordinates r r 182 0
  | positive (r d u f : ℕ) (hd : 0 < d) (hu : 0 < u)
      (cop : Nat.Coprime 6 u) (hf : 0 < f) :
      Coordinates (r + d*u) r f (f*d^3)

def accepts (D A C : ℕ) : Prop := 0 < A ∧ A * D^3 ∣ C

theorem membership {b r A C : ℕ} (reading : Coordinates b r A C) (a e : ℕ) :
    accepts (2^a * 3^e) A C ↔ ∃ j, b = r + (2^a * 3^e) * j := by
  cases reading with
  | before lt =>
    constructor
    · rintro ⟨pos, _⟩
      exact False.elim ((Nat.lt_irrefl _) pos)
    · rintro ⟨j, eq⟩
      exact False.elim ((Nat.not_le_of_gt lt) (eq ▸ Nat.le_add_right _ _))
  | vacuum r =>
    exact ⟨fun _ => ⟨0, by simp⟩, fun _ => ⟨by decide, dvd_zero _⟩⟩
  | positive r d u f hd hu cop hf =>
    have h₂ : Nat.Coprime 2 u := Nat.Coprime.coprime_dvd_left (by decide : 2 ∣ 6) cop
    have h₃ : Nat.Coprime 3 u := Nat.Coprime.coprime_dvd_left (by decide : 3 ∣ 6) cop
    have hD := (h₂.pow_left a).mul_left (h₃.pow_left e)
    constructor
    · intro ok
      have cube := Nat.dvd_of_mul_dvd_mul_left hf ok.2
      have part := (Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp cube
      obtain ⟨j, hj⟩ := Nat.dvd_mul_right_of_dvd part u
      exact ⟨j, congrArg (r + ·) hj⟩
    · rintro ⟨j, hj⟩
      have whole : 2^a * 3^e ∣ d*u := ⟨j, Nat.add_left_cancel hj⟩
      have part := hD.dvd_of_dvd_mul_right whole
      exact ⟨hf, Nat.mul_dvd_mul_left _ ((Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mpr part)⟩

theorem singleton {b r A C : ℕ} (reading : Coordinates b r A C) :
    A = 182 ∧ C = 0 ↔ b = r := by
  cases reading with
  | before lt => simp [Nat.ne_of_lt lt]
  | vacuum r => simp
  | positive r d u f hd hu cop hf =>
    have pos₁ := Nat.mul_pos hd hu
    have pos₂ := Nat.mul_pos hf (Nat.pow_pos hd : 0 < d^3)
    constructor
    · intro hit
      exact False.elim (Nat.ne_of_gt pos₂ hit.2)
    · intro eq
      exact False.elim (Nat.ne_of_gt (Nat.lt_add_of_pos_right pos₁) eq)

end CollatzConjecture.HeightOneBuyerCoefficient
