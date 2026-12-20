import Mathlib

namespace CollatzConjecture.MarginsFromPackageP

/- Abstract-conditional I/J Z margins from package P
(note n-be5737693b): b = 2^i * 3^n, Z = 192a - 13b,
Z >= L_n, g_n | Z, i >= i_min(n).  P invariance and Y
reachability are NOT claimed.  mu0.51 is paper+finite,
not Lean-established here. -/

/-- n >= 4 (and n = 1) case: L_n = 192 gives both
margins directly. -/
theorem margins_L192 {Z : ℤ} (hZ : 192 ≤ Z) :
    96 ≤ Z ∧ 192 ≤ Z := ⟨by omega, hZ⟩

/-- n = 0 J margin: Z >= 64, 64 | Z, i >= 11,
Z = 192a - 13 * 2^i, a = 5 mod 8 implies Z >= 192.
Z = 64 and Z = 128 are excluded mod 8 after dividing
by 64, using 512 | 2^i. -/
theorem margin_n0_J {a Z : ℤ} {i : ℕ}
    (hi : 11 ≤ i) (hZ : Z = 192 * a - 13 * 2 ^ i)
    (hL : 64 ≤ Z) (hg : (64 : ℤ) ∣ Z)
    (ha : a % 8 = 5) : 192 ≤ Z := by
  obtain ⟨t, ht⟩ : (512 : ℤ) ∣ 2 ^ i := by
    have h : (2 : ℤ) ^ 9 ∣ 2 ^ i :=
      pow_dvd_pow 2 (by omega)
    norm_num at h ⊢
    exact h
  obtain ⟨k, hk⟩ := hg
  omega

/-- n = 2 margins: Z = 0 or Z >= 192, i >= 6,
Z = 192a - 13 * (9 * 2^i).  Z = 0 forces a = 0 mod 3
(I-invalid) and a = 39 * 2^(i-6), never 5 mod 8
(J-invalid). -/
theorem margins_n2 {a Z : ℤ} {i : ℕ}
    (hi : 6 ≤ i) (hZ : Z = 192 * a - 13 * (9 * 2 ^ i))
    (hL : Z = 0 ∨ 192 ≤ Z) :
    (a % 3 = 2 → 96 ≤ Z) ∧ (a % 8 = 5 → 192 ≤ Z) := by
  constructor
  · intro ha
    rcases hL with rfl | h
    · omega
    · omega
  · intro ha
    rcases hL with rfl | h
    · by_cases hi6 : i = 6
      · subst hi6; norm_num at hZ; omega
      · obtain ⟨t, ht⟩ : (128 : ℤ) ∣ 2 ^ i := by
          have h : (2 : ℤ) ^ 7 ∣ 2 ^ i :=
            pow_dvd_pow 2 (by omega)
          norm_num at h ⊢
          exact h
        omega
    · exact h

/-- n = 3 margins: Z >= 96, 96 | Z, i >= 5,
Z = 192a - 13 * (27 * 2^i).  I margin is L_3 = 96.
J margin: Z = 96 forces i = 5, a = 59 = 3 mod 8;
i >= 6 makes Z = 96 impossible by parity after
dividing by 96. -/
theorem margins_n3 {a Z : ℤ} {i : ℕ}
    (hi : 5 ≤ i) (hZ : Z = 192 * a - 13 * (27 * 2 ^ i))
    (hL : 96 ≤ Z) (hg : (96 : ℤ) ∣ Z) :
    96 ≤ Z ∧ (a % 8 = 5 → 192 ≤ Z) := by
  refine ⟨hL, fun ha => ?_⟩
  obtain ⟨k, hk⟩ := hg
  by_cases hi5 : i = 5
  · subst hi5; norm_num at hZ; omega
  · obtain ⟨t, ht⟩ : (64 : ℤ) ∣ 2 ^ i := by
      have h : (2 : ℤ) ^ 6 ∣ 2 ^ i :=
        pow_dvd_pow 2 (by omega)
      norm_num at h ⊢
      exact h
    omega

/-- Package tables L, g, i_min for n = 0..7 as used
above: L = (64,192,0,96,192,192,192,192),
g = (64,192,192,96,48,12,6,3),
i_min = (11,9,6,5,4,2,1,0).  Recorded as the exact
tuples the per-n lemmas instantiate. -/
theorem package_tables :
    ([64, 192, 0, 96, 192, 192, 192, 192] : List ℤ).length = 8 ∧
    ([64, 192, 192, 96, 48, 12, 6, 3] : List ℤ).length = 8 ∧
    ([11, 9, 6, 5, 4, 2, 1, 0] : List ℕ).length = 8 := by
  refine ⟨rfl, rfl, rfl⟩

end CollatzConjecture.MarginsFromPackageP
