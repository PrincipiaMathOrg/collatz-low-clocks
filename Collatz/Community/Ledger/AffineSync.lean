import Mathlib
import Collatz.Community.Ledger.DyadicLiftTowerCore

/-! # The affine synchronizing lemma (n-b0966b6adc)

Two affine progressions `u(z) = x + A z`, `v(z) = y + B z` whose slopes are `G 3^a`, `G 3^b` with a
common odd `G` can be synchronized: there are `j` and `r < 2^j` with
`T^j (x + A (r + 2^j z)) = T^j (y + B (r + 2^j z))` for every `z` (`T = shortcutStep`).

Each step fixes one more binary digit of `z`; since both slopes are odd, that digit flips both
parities, so the pair of letters is `HH`/`OO` (equal parities) or `HO`/`OH` (different).  The
proof follows the note: with `D = (x+1) - 3^d (y+1)` for slopes `3^d B`, `B`,
* `d > 0`: `HO` lowers `d`; `OO` sends `D ↦ 3D/2`, lowering its 2-adic valuation; at `D = 0`,
  `HH` gives `D = (1 - 3^d)/2 ≠ 0`;
* `d = 0`: `HH` halves `x - y`; for odd `x - y`, `OH` goes to `d = 1` with
  `F = x - 3y - 1 = (3(x-y) - 1)/2`, where `HH` sends `F ↦ (F-1)/2` and `HO` returns to equal
  slopes with difference `F/2 < x - y`. -/

namespace CollatzConjecture.AffineSync


open CollatzConjecture DyadicLiftTowerCore

/-- `x + A z` and `y + B z` synchronize on a residue class `r mod 2^j` after `j` steps. -/
def Good (x A y B : ℕ) : Prop :=
  ∃ r j : ℕ, r < 2 ^ j ∧ ∀ z : ℕ,
    shortcutStep^[j] (x + A * (r + 2 ^ j * z)) = shortcutStep^[j] (y + B * (r + 2 ^ j * z))

theorem good_refl (x A : ℕ) : Good x A x A := ⟨0, 0, by norm_num, fun _ => rfl⟩

theorem good_symm {x A y B : ℕ} (h : Good x A y B) : Good y B x A := by
  obtain ⟨r, j, hr, h⟩ := h
  exact ⟨r, j, hr, fun z => (h z).symm⟩

theorem step_add_two_mul (n P : ℕ) :
    shortcutStep (n + 2 * P) = shortcutStep n + 3 ^ (n % 2) * P := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [step_even (by omega), step_even h, h, pow_zero, one_mul]; omega
  · rw [step_odd (by omega), step_odd h, h, pow_one]; omega

/-- One fixed digit `c` of `z`, then one step. -/
theorem good_step {x A y B : ℕ} (c : ℕ) (hc : c ≤ 1)
    (h : Good (shortcutStep (x + A * c)) (A * 3 ^ ((x + A * c) % 2))
      (shortcutStep (y + B * c)) (B * 3 ^ ((y + B * c) % 2))) : Good x A y B := by
  obtain ⟨r, j, hr, h⟩ := h
  refine ⟨c + 2 * r, j + 1, by rw [pow_succ]; omega, fun z => ?_⟩
  have ex : x + A * (c + 2 * r + 2 ^ (j + 1) * z) = (x + A * c) + 2 * (A * (r + 2 ^ j * z)) := by
    ring
  have ey : y + B * (c + 2 * r + 2 ^ (j + 1) * z) = (y + B * c) + 2 * (B * (r + 2 ^ j * z)) := by
    ring
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ex, ey, step_add_two_mul,
    step_add_two_mul]
  have e1 : 3 ^ ((x + A * c) % 2) * (A * (r + 2 ^ j * z)) =
      A * 3 ^ ((x + A * c) % 2) * (r + 2 ^ j * z) := by ring
  have e2 : 3 ^ ((y + B * c) % 2) * (B * (r + 2 ^ j * z)) =
      B * 3 ^ ((y + B * c) % 2) * (r + 2 ^ j * z) := by ring
  rw [e1, e2]
  exact h z

theorem good_step' {x A y B : ℕ} (c : ℕ) (hc : c ≤ 1) (p q : ℕ)
    (hp : (x + A * c) % 2 = p) (hq : (y + B * c) % 2 = q)
    (h : Good (shortcutStep (x + A * c)) (A * 3 ^ p) (shortcutStep (y + B * c)) (B * 3 ^ q)) :
    Good x A y B :=
  good_step c hc (by rw [hp, hq]; exact h)

theorem mod_two_add_mul {A : ℕ} (hA : A % 2 = 1) (x c : ℕ) : (x + A * c) % 2 = (x + c) % 2 := by
  rw [Nat.add_mod, Nat.mul_mod, hA, one_mul, Nat.mod_mod, ← Nat.add_mod]

theorem two_mul_step_even {n : ℕ} (h : n % 2 = 0) : 2 * shortcutStep n = n := by
  rw [step_even h]; omega

theorem two_mul_step_odd {n : ℕ} (h : n % 2 = 1) : 2 * shortcutStep n = 3 * n + 1 := by
  rw [step_odd h]; omega

theorem three_pow_mul_odd (d B : ℕ) (hB : B % 2 = 1) : (3 ^ d * B) % 2 = 1 := by
  rw [Nat.mul_mod, Nat.pow_mod]; simp [hB]

/-- The `d = 1` loop: slopes `3A`, `A`, measured by `F = x - (3y + 1)`. -/
theorem d_one (A : ℕ) (hA : A % 2 = 1) (D0 : ℕ)
    (heq : ∀ x' y', y' ≤ x' → x' - y' < D0 → Good x' (3 * A) y' (3 * A)) :
    ∀ F x y, 3 * y + 1 ≤ x → x - (3 * y + 1) = F → F < 2 * D0 → Good x (3 * A) y A := by
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
  intro x y hxy hF hF0
  have h3A : (3 * A) % 2 = 1 := by omega
  by_cases hpar : x % 2 = y % 2
  · have hn : (x + 3 * A * (x % 2)) % 2 = 0 := by rw [mod_two_add_mul h3A]; omega
    have hm : (y + A * (x % 2)) % 2 = 0 := by rw [mod_two_add_mul hA]; omega
    apply good_step' (x % 2) (by omega) 0 0 hn hm
    simp only [pow_zero, mul_one]
    have e1 := two_mul_step_even hn
    have e2 := two_mul_step_even hm
    generalize shortcutStep (x + 3 * A * (x % 2)) = x' at e1 ⊢
    generalize shortcutStep (y + A * (x % 2)) = y' at e2 ⊢
    rw [show 3 * A * (x % 2) = 3 * (A * (x % 2)) by ring] at e1
    generalize A * (x % 2) = P at e1 e2
    exact ih (x' - (3 * y' + 1)) (by omega) x' y' (by omega) rfl (by omega)
  · have hn : (x + 3 * A * (x % 2)) % 2 = 0 := by rw [mod_two_add_mul h3A]; omega
    have hm : (y + A * (x % 2)) % 2 = 1 := by rw [mod_two_add_mul hA]; omega
    apply good_step' (x % 2) (by omega) 0 1 hn hm
    simp only [pow_zero, pow_one, mul_one]
    rw [mul_comm A 3]
    have e1 := two_mul_step_even hn
    have e2 := two_mul_step_odd hm
    generalize shortcutStep (x + 3 * A * (x % 2)) = x' at e1 ⊢
    generalize shortcutStep (y + A * (x % 2)) = y' at e2 ⊢
    rw [show 3 * A * (x % 2) = 3 * (A * (x % 2)) by ring] at e1
    generalize A * (x % 2) = P at e1 e2
    exact heq x' y' (by omega) (by omega)

/-- **Equal slopes.** Strong induction on `x - y`. -/
theorem eq_slope : ∀ N A, A % 2 = 1 → ∀ x y, y ≤ x → x - y = N → Good x A y A := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro A hA x y hyx hN
  by_cases h0 : x = y
  · subst h0; exact good_refl x A
  by_cases hpar : x % 2 = y % 2
  · have hn : (x + A * (x % 2)) % 2 = 0 := by rw [mod_two_add_mul hA]; omega
    have hm : (y + A * (x % 2)) % 2 = 0 := by rw [mod_two_add_mul hA]; omega
    apply good_step' (x % 2) (by omega) 0 0 hn hm
    simp only [pow_zero, mul_one]
    have e1 := two_mul_step_even hn
    have e2 := two_mul_step_even hm
    generalize shortcutStep (x + A * (x % 2)) = x' at e1 ⊢
    generalize shortcutStep (y + A * (x % 2)) = y' at e2 ⊢
    generalize A * (x % 2) = P at e1 e2
    exact ih (x' - y') (by omega) A hA x' y' (by omega) rfl
  · have hn : (x + A * (y % 2)) % 2 = 1 := by rw [mod_two_add_mul hA]; omega
    have hm : (y + A * (y % 2)) % 2 = 0 := by rw [mod_two_add_mul hA]; omega
    apply good_step' (y % 2) (by omega) 1 0 hn hm
    simp only [pow_zero, pow_one, mul_one]
    rw [mul_comm A 3]
    have e1 := two_mul_step_odd hn
    have e2 := two_mul_step_even hm
    generalize shortcutStep (x + A * (y % 2)) = x' at e1 ⊢
    generalize shortcutStep (y + A * (y % 2)) = y' at e2 ⊢
    generalize A * (y % 2) = P at e1 e2
    exact d_one A hA N (fun x'' y'' h1 h2 => ih (x'' - y'') h2 (3 * A) (by omega) x'' y'' h1 rfl)
      _ x' y' (by omega) rfl (by omega)

theorem eq_slope' (A : ℕ) (hA : A % 2 = 1) (x y : ℕ) : Good x A y A := by
  rcases le_total y x with h | h
  · exact eq_slope _ A hA x y h rfl
  · exact good_symm (eq_slope _ A hA y x h rfl)

theorem lt_two_pow_self' : ∀ n : ℕ, n < 2 ^ n
  | 0 => by norm_num
  | n + 1 => by have := lt_two_pow_self' n; rw [pow_succ]; omega

theorem not_dvd_big (D : ℤ) (hD : D ≠ 0) : ¬ (2 : ℤ) ^ (D.natAbs + 1) ∣ D := by
  intro h
  have h1 : 2 ^ (D.natAbs + 1) ∣ D.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa [Int.natAbs_pow] using this
  have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr hD) h1
  have h3 := lt_two_pow_self' (D.natAbs + 1)
  omega

/-- **Slopes `3^d B` and `B`.** Induction on `d`, inner induction on the 2-adic size of `D`. -/
theorem gen : ∀ d B, B % 2 = 1 → ∀ x y, Good x (3 ^ d * B) y B := by
  intro d
  induction d with
  | zero => intro B hB x y; rw [pow_zero, one_mul]; exact eq_slope' B hB x y
  | succ d ih =>
    have ho : ∀ B, B % 2 = 1 → ∀ x y, x % 2 ≠ y % 2 → Good x (3 ^ (d + 1) * B) y B := by
      intro B hB x y hpar
      have hA := three_pow_mul_odd (d + 1) B hB
      have hn : (x + 3 ^ (d + 1) * B * (x % 2)) % 2 = 0 := by rw [mod_two_add_mul hA]; omega
      have hm : (y + B * (x % 2)) % 2 = 1 := by rw [mod_two_add_mul hB]; omega
      apply good_step' (x % 2) (by omega) 0 1 hn hm
      rw [show 3 ^ (d + 1) * B * 3 ^ 0 = 3 ^ d * (B * 3 ^ 1) by ring]
      exact ih (B * 3 ^ 1) (by rw [pow_one]; omega) _ _
    have nz : ∀ k B, B % 2 = 1 → ∀ x y : ℕ,
        ((x : ℤ) + 1 - 3 ^ (d + 1) * ((y : ℤ) + 1)) ≠ 0 →
        ¬ (2 : ℤ) ^ k ∣ ((x : ℤ) + 1 - 3 ^ (d + 1) * ((y : ℤ) + 1)) →
        Good x (3 ^ (d + 1) * B) y B := by
      intro k
      induction k with
      | zero => intro B hB x y _ hk; exact (hk (by simp)).elim
      | succ k ihk =>
        intro B hB x y hD hk
        set D := ((x : ℤ) + 1 - 3 ^ (d + 1) * ((y : ℤ) + 1)) with hDdef
        by_cases hpar : x % 2 = y % 2
        · have hA := three_pow_mul_odd (d + 1) B hB
          have hn : (x + 3 ^ (d + 1) * B * (1 - x % 2)) % 2 = 1 := by
            rw [mod_two_add_mul hA]; omega
          have hm : (y + B * (1 - x % 2)) % 2 = 1 := by rw [mod_two_add_mul hB]; omega
          apply good_step' (1 - x % 2) (by omega) 1 1 hn hm
          simp only [pow_one]
          rw [show 3 ^ (d + 1) * B * 3 = 3 ^ (d + 1) * (B * 3) by ring]
          have e1 := two_mul_step_odd hn
          have e2 := two_mul_step_odd hm
          generalize 1 - x % 2 = c at e1 e2 ⊢
          generalize shortcutStep (x + 3 ^ (d + 1) * B * c) = x' at e1 ⊢
          generalize shortcutStep (y + B * c) = y' at e2 ⊢
          have e1' : (2 : ℤ) * x' = 3 * ((x : ℤ) + 3 ^ (d + 1) * B * c) + 1 := by exact_mod_cast e1
          have e2' : (2 : ℤ) * y' = 3 * ((y : ℤ) + B * c) + 1 := by exact_mod_cast e2
          have key : 2 * ((x' : ℤ) + 1 - 3 ^ (d + 1) * ((y' : ℤ) + 1)) = 3 * D := by
            rw [hDdef]; linear_combination e1' - 3 ^ (d + 1) * e2'
          apply ihk (B * 3) (by omega) x' y'
          · intro h0; apply hD; rw [h0] at key; linarith
          · intro hdvd; apply hk
            have h2 : (2 : ℤ) ^ (k + 1) ∣ 3 * D := by
              rw [← key, pow_succ, mul_comm ((2 : ℤ) ^ k) 2]; exact mul_dvd_mul_left 2 hdvd
            exact (IsCoprime.pow_left (by norm_num : IsCoprime (2 : ℤ) 3)).dvd_of_dvd_mul_left h2
        · exact ho B hB x y hpar
    intro B hB x y
    by_cases hpar : x % 2 = y % 2
    · by_cases hD : ((x : ℤ) + 1 - 3 ^ (d + 1) * ((y : ℤ) + 1)) = 0
      · have hA := three_pow_mul_odd (d + 1) B hB
        have hn : (x + 3 ^ (d + 1) * B * (x % 2)) % 2 = 0 := by rw [mod_two_add_mul hA]; omega
        have hm : (y + B * (x % 2)) % 2 = 0 := by rw [mod_two_add_mul hB]; omega
        apply good_step' (x % 2) (by omega) 0 0 hn hm
        simp only [pow_zero, mul_one]
        have e1 := two_mul_step_even hn
        have e2 := two_mul_step_even hm
        generalize x % 2 = c at e1 e2 ⊢
        generalize shortcutStep (x + 3 ^ (d + 1) * B * c) = x' at e1 ⊢
        generalize shortcutStep (y + B * c) = y' at e2 ⊢
        have e1' : (2 : ℤ) * x' = (x : ℤ) + 3 ^ (d + 1) * B * c := by exact_mod_cast e1
        have e2' : (2 : ℤ) * y' = (y : ℤ) + B * c := by exact_mod_cast e2
        have key : 2 * ((x' : ℤ) + 1 - 3 ^ (d + 1) * ((y' : ℤ) + 1)) = 1 - 3 ^ (d + 1) := by
          linear_combination e1' - 3 ^ (d + 1) * e2' + hD
        have hne : ((x' : ℤ) + 1 - 3 ^ (d + 1) * ((y' : ℤ) + 1)) ≠ 0 := by
          intro h0
          rw [h0] at key
          have h3 : (1 : ℤ) ≤ 3 ^ d := by exact_mod_cast Nat.one_le_pow d 3 (by norm_num)
          rw [pow_succ] at key
          nlinarith
        exact nz _ B hB x' y' hne (not_dvd_big _ hne)
      · exact nz _ B hB x y hD (not_dvd_big _ hD)
    · exact ho B hB x y hpar

/-- **Affine synchronizing lemma.** For odd `G`, the progressions `x + G 3^a z` and `y + G 3^b z`
synchronize: `∃ r < 2^j, ∀ z, T^j (x + G 3^a (r + 2^j z)) = T^j (y + G 3^b (r + 2^j z))`. -/
theorem sync (G a b x y : ℕ) (hG : G % 2 = 1) : Good x (G * 3 ^ a) y (G * 3 ^ b) := by
  rcases le_total b a with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show G * 3 ^ (b + d) = 3 ^ d * (G * 3 ^ b) by ring]
    exact gen d _ (by rw [Nat.mul_mod, Nat.pow_mod]; simp [hG]) x y
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show G * 3 ^ (a + d) = 3 ^ d * (G * 3 ^ a) by ring]
    exact good_symm (gen d _ (by rw [Nat.mul_mod, Nat.pow_mod]; simp [hG]) y x)

end CollatzConjecture.AffineSync
