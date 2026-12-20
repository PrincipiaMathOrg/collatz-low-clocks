import Mathlib

/- Receiver funnel affine identities (lean-cf29cb26e6f5, n-de9867c2db).
T is the shortcut Collatz map: odd n maps to (3n+1)/2, even n to n/2.
For u=5+72k, r=1+18k, ho=8+108k, hi=3+48k the funnel identities
and residue exclusions below hold for all k. Abstract affine/mod
arithmetic only; no clock/density/C0 claim. -/

namespace ReceiverFunnel

/-- Shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if Odd n then (3 * n + 1) / 2 else n / 2

theorem T_odd {n : ℕ} (h : Odd n) : T n = (3 * n + 1) / 2 := by
  simp [T, h]

theorem T_even {n : ℕ} (h : ¬ Odd n) : T n = n / 2 := by
  simp [T, h]

theorem T_u (k : ℕ) : T (5 + 72 * k) = 8 + 108 * k := by
  rw [T_odd ⟨2 + 36 * k, by ring⟩]; omega

theorem T2_u (k : ℕ) : T (T (5 + 72 * k)) = 4 + 54 * k := by
  rw [T_u, T_even (by rintro ⟨m, hm⟩; omega)]; omega

theorem T3_u (k : ℕ) : T (T (T (5 + 72 * k))) = 2 + 27 * k := by
  rw [T2_u, T_even (by rintro ⟨m, hm⟩; omega)]; omega

theorem T_ho (k : ℕ) : T (8 + 108 * k) = 4 + 54 * k := by
  rw [T_even (by rintro ⟨m, hm⟩; omega)]; omega

theorem T2_ho (k : ℕ) : T (T (8 + 108 * k)) = 2 + 27 * k := by
  rw [T_ho, T_even (by rintro ⟨m, hm⟩; omega)]; omega

theorem T_r (k : ℕ) : T (1 + 18 * k) = 2 + 27 * k := by
  rw [T_odd ⟨9 * k, by ring⟩]; omega

theorem T_hi (k : ℕ) : T (3 + 48 * k) = 5 + 72 * k := by
  rw [T_odd ⟨1 + 24 * k, by ring⟩]; omega

theorem funnel (k : ℕ) :
    T (T (T (5 + 72 * k))) = 2 + 27 * k ∧
    T (T (8 + 108 * k)) = 2 + 27 * k ∧
    T (1 + 18 * k) = 2 + 27 * k ∧
    T (3 + 48 * k) = 5 + 72 * k ∧
    T (5 + 72 * k) = 8 + 108 * k ∧
    T (T (5 + 72 * k)) = 4 + 54 * k ∧
    T (8 + 108 * k) = 4 + 54 * k :=
  ⟨T3_u k, T2_ho k, T_r k, T_hi k, T_u k, T2_u k, T_ho k⟩

theorem not_ten_mod144_ho (k : ℕ) : (8 + 108 * k) % 144 ≠ 10 := by omega

theorem not_ten_mod144_mid (k : ℕ) : (4 + 54 * k) % 144 ≠ 10 := by omega

theorem not_ten_mod144_u (k : ℕ) : (5 + 72 * k) % 144 ≠ 10 := by omega

theorem hi_mod_three (k : ℕ) : (3 + 48 * k) % 3 = 0 := by omega

theorem u_odd (k : ℕ) : Odd (5 + 72 * k) := ⟨2 + 36 * k, by ring⟩

end ReceiverFunnel
