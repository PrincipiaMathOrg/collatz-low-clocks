import Mathlib
import Collatz.Community.Ledger.Mersenne9013LetterSemantics

/-!
# Shallow words on the 9013 cylinder: admission is one integer test, constant in `t`

For a word whose end vertex has `k + 2 ≤ 14`, `Admits w v0 X` (an integer lower endpoint
`c ≡ 1 mod 9`) holds at a point `X ≡ 3378688 mod 3^14` iff
`3^(k+2) ∣ 2^u·3378688 - p - 3^k`.  Hence on the exponent family `X t` a shallow word is
admitted at every parameter or at none (`admits_shallow_const`).
-/

namespace CollatzConjecture.Mersenne9013Letters

open Mersenne9013Transfer

theorem eval_of_dvd (v : Vtx) (X d : ℤ)
    (hd : 2 ^ v.u * X - v.p - 3 ^ v.k = 3 ^ (v.k + 2) * d) :
    v.eval X = ((1 + 9 * d : ℤ) : ℚ) := by
  unfold Vtx.eval
  rw [div_eq_iff (by positivity)]
  have h : (((2 : ℤ) ^ v.u * X - (v.p : ℤ) - 3 ^ v.k : ℤ) : ℚ) =
      (((3 : ℤ) ^ (v.k + 2) * d : ℤ) : ℚ) := by rw [hd]
  push_cast at h ⊢
  rw [pow_add] at h
  linear_combination h

/-- **Shallow admission test.** For `k + 2 ≤ 14` and `X` in the cylinder, a word is admitted
at `X` iff the single integer test of `gate_necessary` holds. -/
theorem admits_iff_shallow (w : List Letter) (v0 : Vtx) {X : ℤ}
    (hx : X ≡ 3378688 [ZMOD 3 ^ 14]) (hk : (run w v0).k + 2 ≤ 14) :
    Admits w v0 (X : ℚ) ↔
      (3 : ℤ) ^ ((run w v0).k + 2) ∣
        2 ^ (run w v0).u * 3378688 - (run w v0).p - 3 ^ (run w v0).k := by
  constructor
  · rintro ⟨c, hc, hadm⟩
    have := gate_cyl hx hc hadm
    rwa [min_eq_right hk] at this
  · intro hg
    have h2 : (3 : ℤ) ^ ((run w v0).k + 2) ∣
        2 ^ (run w v0).u * X - 2 ^ (run w v0).u * 3378688 := by
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right ((pow_dvd_pow 3 hk).trans (Int.ModEq.dvd hx.symm)) _
    have e : (2 : ℤ) ^ (run w v0).u * X - (run w v0).p - 3 ^ (run w v0).k =
        (2 ^ (run w v0).u * X - 2 ^ (run w v0).u * 3378688) +
          (2 ^ (run w v0).u * 3378688 - (run w v0).p - 3 ^ (run w v0).k) := by ring
    have hall : (3 : ℤ) ^ ((run w v0).k + 2) ∣
        2 ^ (run w v0).u * X - (run w v0).p - 3 ^ (run w v0).k := by
      rw [e]; exact dvd_add h2 hg
    obtain ⟨d, hd⟩ := hall
    refine ⟨1 + 9 * d, ?_, ?_⟩
    · rw [← run_eval]
      exact eval_of_dvd _ X d hd
    · unfold Int.ModEq
      omega

theorem X_cyl_int (t : ℕ) : (X t : ℤ) ≡ 3378688 [ZMOD 3 ^ 14] := by
  have := X_cyl t
  unfold Int.ModEq
  rw [show (3378688 : ℤ) % 3 ^ 14 = 3378688 by norm_num]
  exact_mod_cast this

/-- On the exponent family a shallow word is admitted at every `X t` or at none. -/
theorem admits_shallow_const (w : List Letter) (v0 : Vtx) (hk : (run w v0).k + 2 ≤ 14)
    (t t' : ℕ) : Admits w v0 (X t : ℚ) ↔ Admits w v0 (X t' : ℚ) := by
  have a := admits_iff_shallow w v0 (X_cyl_int t) hk
  have b := admits_iff_shallow w v0 (X_cyl_int t') hk
  rw [Int.cast_natCast] at a b
  rw [a, b]

end CollatzConjecture.Mersenne9013Letters
