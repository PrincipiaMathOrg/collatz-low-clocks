import Collatz.Community.Ledger.Row224TwoAnchorDescent

/-! # Unbounded-Clock Separation of Row 224's Forbidden Cantor Shell

We formalize concrete `Row224TwoAnchorDescent.Covered` families lying strictly
inside the forbidden Row 224 shell `K = 24, H = 20` of `n-1a5bf4e843` §5
(`b % 576 = 244`, `v₂(b + 12) = 24`) with arbitrary prescribed Cantor
continuation prefixes at `shortcutStep^[24] b`.

Two infinite families are certified:
1. Smallest `011`-prefix shell family (`a₁ = 284390588404`, `A = 149`, `B = 149`,
   valid for all `g ≥ 1417` and all `w ≥ 1`).
2. Periodic `(011)⁴` 14-bit Cantor-prefix shell family (`a₂ = 64541949940`,
   `A = 196`, `B = 323`, valid for all `g ≥ 2747` and all `w ≥ 1`, with
   exact 14-bit Cantor continuation `01101101101101` at `T^24(b)`).

For every `b = a + 2^g * (9 * w)` in either family, `b` lies in the forbidden
shell `v₂(b + 12) = 24`, preserves the 14-bit parity continuation at `T^24(b)`,
and satisfies `Row224TwoAnchorDescent.Covered b`, `Row224TwoAnchorDescent.Cut b`,
and `Row224TwoAnchorDescent.level_paid` at `Row224InsertedLevels.weight`.
-/

namespace CollatzConjecture.ShellUnboundedAnchorCover

open Function Row224TwoAnchorDescent
open ThreeLowPairRank (Q)

/-- Computable kernel-friendly shortcut step (identical to `shortcutStep`). -/
def fstep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem shortcutStep_eq_fstep : shortcutStep = fstep := by
  funext n
  unfold shortcutStep fstep
  simp [Nat.even_iff]

theorem shortcutStep_iterate_eq_fstep (k n : ℕ) :
    shortcutStep^[k] n = fstep^[k] n := by
  rw [shortcutStep_eq_fstep]

/-- `IsCantorWord bit len` holds when `bit 0 = 0` and every `0` in `j < len`
is followed by `1` at `j + 1` (if `< len`) and `1` at `j + 2` (if `< len`). -/
def IsCantorWord (bit : ℕ → ℕ) (len : ℕ) : Prop :=
  (0 < len → bit 0 = 0) ∧
    ∀ j, j < len → bit j = 0 →
      (j + 1 < len → bit (j + 1) = 1) ∧
      (j + 2 < len → bit (j + 2) = 1)

theorem fstep_mod_two_pow {k x y : ℕ} (h : x % 2 ^ (k + 1) = y % 2 ^ (k + 1)) :
    fstep x % 2 ^ k = fstep y % 2 ^ k := by
  have hk2 : 2 ∣ 2 ^ (k + 1) := ⟨2 ^ k, by ring⟩
  have h2 : x % 2 = y % 2 := by
    calc
      x % 2 = (x % 2 ^ (k + 1)) % 2 := (Nat.mod_mod_of_dvd x hk2).symm
      _ = (y % 2 ^ (k + 1)) % 2 := by rw [h]
      _ = y % 2 := Nat.mod_mod_of_dvd y hk2
  have hmulmod : ∀ a c : ℕ, (2 ^ k * a + c) % 2 ^ k = c % 2 ^ k := by
    intro a c
    rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
  have hdiv2 : ∀ a c : ℕ, (2 * a + c) / 2 = a + c / 2 := by
    intro a c; omega
  have hx_eq : 2 ^ (k + 1) * (x / 2 ^ (k + 1)) + x % 2 ^ (k + 1) = x :=
    Nat.div_add_mod x (2 ^ (k + 1))
  have hy_eq : 2 ^ (k + 1) * (y / 2 ^ (k + 1)) + y % 2 ^ (k + 1) = y :=
    Nat.div_add_mod y (2 ^ (k + 1))
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  unfold fstep
  by_cases hx : x % 2 = 0
  · have hy : y % 2 = 0 := h2 ▸ hx
    rw [ite_eq_left hx, ite_eq_left hy]
    have hx2 : x / 2 = 2 ^ k * (x / 2 ^ (k + 1)) + (x % 2 ^ (k + 1)) / 2 := by
      have hx' : 2 * (2 ^ k * (x / 2 ^ (k + 1))) + x % 2 ^ (k + 1) = x := by
        calc
          2 * (2 ^ k * (x / 2 ^ (k + 1))) + x % 2 ^ (k + 1)
              = 2 ^ (k + 1) * (x / 2 ^ (k + 1)) + x % 2 ^ (k + 1) := by rw [hpow]; ring
          _ = x := hx_eq
      nth_rw 1 [← hx']
      rw [hdiv2]
    have hy2 : y / 2 = 2 ^ k * (y / 2 ^ (k + 1)) + (y % 2 ^ (k + 1)) / 2 := by
      have hy' : 2 * (2 ^ k * (y / 2 ^ (k + 1))) + y % 2 ^ (k + 1) = y := by
        calc
          2 * (2 ^ k * (y / 2 ^ (k + 1))) + y % 2 ^ (k + 1)
              = 2 ^ (k + 1) * (y / 2 ^ (k + 1)) + y % 2 ^ (k + 1) := by rw [hpow]; ring
          _ = y := hy_eq
      nth_rw 1 [← hy']
      rw [hdiv2]
    rw [hx2, hy2, hmulmod, hmulmod, h]
  · have hy : y % 2 ≠ 0 := by rwa [← h2]
    rw [ite_eq_right hx, ite_eq_right hy]
    have hx3 : (3 * x + 1) / 2 =
        2 ^ k * (3 * (x / 2 ^ (k + 1))) + (3 * (x % 2 ^ (k + 1)) + 1) / 2 := by
      have hx' : 2 * (2 ^ k * (3 * (x / 2 ^ (k + 1)))) + (3 * (x % 2 ^ (k + 1)) + 1) =
          3 * x + 1 := by
        calc
          2 * (2 ^ k * (3 * (x / 2 ^ (k + 1)))) + (3 * (x % 2 ^ (k + 1)) + 1)
              = 3 * (2 ^ (k + 1) * (x / 2 ^ (k + 1)) + x % 2 ^ (k + 1)) + 1 := by
                  rw [hpow]; ring
          _ = 3 * x + 1 := by rw [hx_eq]
      nth_rw 1 [← hx']
      rw [hdiv2]
    have hy3 : (3 * y + 1) / 2 =
        2 ^ k * (3 * (y / 2 ^ (k + 1))) + (3 * (y % 2 ^ (k + 1)) + 1) / 2 := by
      have hy' : 2 * (2 ^ k * (3 * (y / 2 ^ (k + 1)))) + (3 * (y % 2 ^ (k + 1)) + 1) =
          3 * y + 1 := by
        calc
          2 * (2 ^ k * (3 * (y / 2 ^ (k + 1)))) + (3 * (y % 2 ^ (k + 1)) + 1)
              = 3 * (2 ^ (k + 1) * (y / 2 ^ (k + 1)) + y % 2 ^ (k + 1)) + 1 := by
                  rw [hpow]; ring
          _ = 3 * y + 1 := by rw [hy_eq]
      nth_rw 1 [← hy']
      rw [hdiv2]
    rw [hx3, hy3, hmulmod, hmulmod, h]

theorem shortcutStep_iterate_mod_two_pow {K x y : ℕ}
    (h : x % 2 ^ K = y % 2 ^ K) :
    ∀ t < K, shortcutStep^[t] x % 2 ^ (K - t) = shortcutStep^[t] y % 2 ^ (K - t) := by
  intro t ht
  rw [shortcutStep_iterate_eq_fstep, shortcutStep_iterate_eq_fstep]
  induction t with
  | zero => simpa using h
  | succ t ih =>
      have ht' : t < K := Nat.lt_of_succ_lt ht
      have hprev := ih ht'
      have hkt : K - t = (K - (t + 1)) + 1 := by omega
      rw [hkt] at hprev
      simpa only [Function.iterate_succ_apply'] using fstep_mod_two_pow hprev

theorem shortcutStep_iterate_mod_two_add {a K g w : ℕ} (hg : K ≤ g) (t : ℕ) (ht : t < K) :
    shortcutStep^[t] (a + 2 ^ g * w) % 2 = shortcutStep^[t] a % 2 := by
  have hdvd : 2 ^ K ∣ 2 ^ g * w :=
    dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hg) w
  have hmod : (a + 2 ^ g * w) % 2 ^ K = a % 2 ^ K := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, Nat.add_mul_mod_self_left]
  have hkt := shortcutStep_iterate_mod_two_pow hmod t ht
  have hk2 : 2 ∣ 2 ^ (K - t) := by
    simpa only [pow_one] using Nat.pow_dvd_pow 2 (show 1 ≤ K - t by omega)
  calc
    shortcutStep^[t] (a + 2 ^ g * w) % 2
        = (shortcutStep^[t] (a + 2 ^ g * w) % 2 ^ (K - t)) % 2 :=
            (Nat.mod_mod_of_dvd _ hk2).symm
    _ = (shortcutStep^[t] a % 2 ^ (K - t)) % 2 := by rw [hkt]
    _ = shortcutStep^[t] a % 2 := Nat.mod_mod_of_dvd _ hk2

theorem pow_three_div_two_lt_pow_two_step {C g : ℕ}
    (h : C * 3 ^ (g / 2) < 2 ^ g) :
    C * 3 ^ ((g + 2) / 2) < 2 ^ (g + 2) := by
  have hdiv : (g + 2) / 2 = g / 2 + 1 := by omega
  rw [hdiv, pow_succ, pow_add]
  have hstep : C * (3 ^ (g / 2) * 3) = 3 * (C * 3 ^ (g / 2)) := by ring
  rw [hstep]
  have h2pow : (2 ^ 2 : ℕ) = 4 := by decide
  rw [h2pow]
  omega

theorem pow_three_div_two_lt_pow_two_ge {C G : ℕ}
    (h0 : C * 3 ^ (G / 2) < 2 ^ G)
    (h1 : C * 3 ^ ((G + 1) / 2) < 2 ^ (G + 1)) :
    ∀ g, G ≤ g → C * 3 ^ (g / 2) < 2 ^ g := by
  intro g hg
  obtain ⟨k, rfl⟩ : ∃ k, g = G + k := ⟨g - G, by omega⟩
  clear hg
  induction k using Nat.twoStepInduction with
  | zero => simpa using h0
  | one => simpa using h1
  | more k ih _ =>
      have : G + (k + 2) = (G + k) + 2 := by omega
      rw [this]
      exact pow_three_div_two_lt_pow_two_step ih

theorem shell_congruences {a g w : ℕ}
    (ha576 : a % 576 = 244)
    (ha24 : (a + 12) % 2 ^ 24 = 0)
    (ha25 : ((a + 12) / 2 ^ 24) % 2 = 1)
    (hg : 25 ≤ g) :
    (a + 2 ^ g * (9 * w)) % 576 = 244 ∧
      (a + 2 ^ g * (9 * w) + 12) % 2 ^ 24 = 0 ∧
      ((a + 2 ^ g * (9 * w) + 12) / 2 ^ 24) % 2 = 1 := by
  have h576_dvd : 576 ∣ 2 ^ g * (9 * w) := by
    have h64 : 64 ∣ 2 ^ g := by
      change 2 ^ 6 ∣ 2 ^ g
      exact Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨q, hq⟩ := h64
    refine ⟨q * w, ?_⟩
    rw [hq]
    ring
  have hb576 : (a + 2 ^ g * (9 * w)) % 576 = 244 := by
    obtain ⟨q, hq⟩ := h576_dvd
    rw [hq, Nat.add_mul_mod_self_left, ha576]
  have h25_dvd : 2 ^ 25 ∣ 2 ^ g * (9 * w) :=
    dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hg) (9 * w)
  have h24_dvd : 2 ^ 24 ∣ 2 ^ g * (9 * w) :=
    dvd_trans (Nat.pow_dvd_pow 2 (by decide : 24 ≤ 25)) h25_dvd
  have hb24 : (a + 2 ^ g * (9 * w) + 12) % 2 ^ 24 = 0 := by
    obtain ⟨q, hq⟩ := h24_dvd
    rw [show a + 2 ^ g * (9 * w) + 12 = (a + 12) + 2 ^ 24 * q by rw [hq]; ring]
    rw [Nat.add_mul_mod_self_left, ha24]
  have hb25 : ((a + 2 ^ g * (9 * w) + 12) / 2 ^ 24) % 2 = 1 := by
    obtain ⟨q, hq⟩ := h25_dvd
    have hq2 : 2 ^ g * (9 * w) = 2 ^ 24 * (2 * q) := by
      calc
        2 ^ g * (9 * w) = 2 ^ 25 * q := hq
        _ = 2 ^ 24 * (2 * q) := by rw [pow_succ]; ring
    rw [show a + 2 ^ g * (9 * w) + 12 = (a + 12) + 2 ^ 24 * (2 * q) by rw [hq2]; ring]
    rw [Nat.add_mul_div_left _ _ (by decide)]
    rw [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod, ha25]
  exact ⟨hb576, hb24, hb25⟩

/-! ### Family 1: Smallest `011`-prefix shell anchor `a₁ = 284390588404` -/

def anchor1 : ℕ := 284390588404

theorem anchor1_shell :
    anchor1 % 576 = 244 ∧
      (anchor1 + 12) % 2 ^ 24 = 0 ∧
      ((anchor1 + 12) / 2 ^ 24) % 2 = 1 := by
  decide

theorem anchor1_low_clock : shortcutStep^[149] anchor1 = 1 := by
  rw [shortcutStep_iterate_eq_fstep]
  have h0 : fstep^[40] anchor1 = 17751366069218 := by decide
  have h1 : fstep^[40] 17751366069218 = 168880032053 := by decide
  have h2 : fstep^[40] 168880032053 = 2203928 := by decide
  have h3 : fstep^[29] 2203928 = 1 := by decide
  rw [show (149 : ℕ) = 29 + (40 + (40 + 40)) by decide]
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]
  rw [h0, h1, h2, h3]

theorem anchor1_high_clock : shortcutStep^[149] (9 * anchor1 - 1) = 1 := by
  rw [shortcutStep_iterate_eq_fstep]
  have h0 : fstep^[40] (9 * anchor1 - 1) = 219152667514 := by decide
  have h1 : fstep^[40] 219152667514 = 168880032053 := by decide
  have h2 : fstep^[40] 168880032053 = 2203928 := by decide
  have h3 : fstep^[29] 2203928 = 1 := by decide
  rw [show (149 : ℕ) = 29 + (40 + (40 + 40)) by decide]
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]
  rw [h0, h1, h2, h3]

theorem anchor1_price_bound :
    ∀ g, 1417 ≤ g → (32500 + 2 ^ 50 * 9 * 3 ^ (max 149 149 + 3)) * 3 ^ (g / 2) < 2 ^ g := by
  apply pow_three_div_two_lt_pow_two_ge
  · rw [show max 149 149 + 3 = 152 by decide, show (1417 : ℕ) / 2 = 200 * 3 + 108 by decide,
      show (1417 : ℕ) = 200 * 7 + 17 by decide]
    rw [pow_add, pow_mul, pow_add, pow_mul]
    decide
  · rw [show max 149 149 + 3 = 152 by decide, show ((1417 + 1) : ℕ) / 2 = 200 * 3 + 109 by decide,
      show (1417 + 1 : ℕ) = 200 * 7 + 18 by decide]
    rw [pow_add, pow_mul, pow_add, pow_mul]
    decide

theorem anchor1_prefix_bits :
    shortcutStep^[24] anchor1 % 2 = 0 ∧
      shortcutStep^[25] anchor1 % 2 = 1 ∧
      shortcutStep^[26] anchor1 % 2 = 1 := by
  rw [shortcutStep_iterate_eq_fstep, shortcutStep_iterate_eq_fstep,
    shortcutStep_iterate_eq_fstep]
  decide

theorem anchor1_family_covered {g w : ℕ} (hg : 1417 ≤ g) (hw : 0 < w) :
    let b := anchor1 + 2 ^ g * (9 * w)
    b % 576 = 244 ∧
      (b + 12) % 2 ^ 24 = 0 ∧
      ((b + 12) / 2 ^ 24) % 2 = 1 ∧
      (∀ j < 14, shortcutStep^[24 + j] b % 2 = shortcutStep^[24 + j] anchor1 % 2) ∧
      Covered b ∧ Cut b := by
  dsimp only
  have hsh := shell_congruences (a := anchor1) (g := g) (w := w)
    anchor1_shell.1 anchor1_shell.2.1 anchor1_shell.2.2 (by omega)
  have hpref : ∀ j < 14,
      shortcutStep^[24 + j] (anchor1 + 2 ^ g * (9 * w)) % 2 =
        shortcutStep^[24 + j] anchor1 % 2 := by
    intro j hj
    exact shortcutStep_iterate_mod_two_add (a := anchor1) (K := 38) (g := g) (w := 9 * w)
      (by omega) (24 + j) (by omega)
  have hcov : Covered (anchor1 + 2 ^ g * (9 * w)) :=
    covered_of_clocks (a := anchor1) (A := 149) (B := 149) (g := g) (w := 9 * w)
      (by unfold anchor1; decide) (by omega) anchor1_low_clock anchor1_high_clock
      (by omega) (anchor1_price_bound g hg)
  exact ⟨hsh.1, hsh.2.1, hsh.2.2, hpref, hcov, Or.inr (Or.inl hcov)⟩

theorem anchor1_family_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {g w : ℕ} (hg : 1417 ≤ g) (hw : 0 < w)
    (below : TriplingAgreementBelowWith Row224InsertedLevels.weight P
      (anchor1 + 2 ^ g * (9 * w))) :
    Q P (anchor1 + 2 ^ g * (9 * w)) := by
  have h := anchor1_family_covered hg hw
  exact level_paid inv h.1 h.2.2.2.2.2 below

/-! ### Family 2: `(011)⁴` 14-bit periodic Cantor shell anchor `a₂ = 64541949940` -/

def anchor2 : ℕ := 64541949940

theorem anchor2_shell :
    anchor2 % 576 = 244 ∧
      (anchor2 + 12) % 2 ^ 24 = 0 ∧
      ((anchor2 + 12) / 2 ^ 24) % 2 = 1 := by
  decide

theorem anchor2_low_clock : shortcutStep^[196] anchor2 = 1 := by
  rw [shortcutStep_iterate_eq_fstep]
  have h0 : fstep^[40] anchor2 = 4028641688885 := by decide
  have h1 : fstep^[40] 4028641688885 = 1034829806375 := by decide
  have h2 : fstep^[40] 1034829806375 = 2392333520192 := by decide
  have h3 : fstep^[40] 2392333520192 = 128480 := by decide
  have h4 : fstep^[36] 128480 = 1 := by decide
  rw [show (196 : ℕ) = 36 + (40 + (40 + (40 + 40))) by decide]
  rw [Function.iterate_add_apply, Function.iterate_add_apply,
    Function.iterate_add_apply, Function.iterate_add_apply]
  rw [h0, h1, h2, h3, h4]

theorem anchor2_high_clock : shortcutStep^[323] (9 * anchor2 - 1) = 1 := by
  rw [shortcutStep_iterate_eq_fstep]
  have h0 : fstep^[40] (9 * anchor2 - 1) = 447626854253 := by decide
  have h1 : fstep^[40] 447626854253 = 52574801 := by decide
  have h2 : fstep^[40] 52574801 = 1500535 := by decide
  have h3 : fstep^[40] 1500535 = 128486 := by decide
  have h4 : fstep^[40] 128486 = 297067 := by decide
  have h5 : fstep^[40] 297067 = 8480 := by decide
  have h6 : fstep^[40] 8480 = 251 := by decide
  have h7 : fstep^[40] 251 = 8 := by decide
  have h8 : fstep^[3] 8 = 1 := by decide
  rw [show (323 : ℕ) = 3 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + 40))))))) by decide]
  simp only [Function.iterate_add_apply]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]

theorem anchor2_price_bound :
    ∀ g, 2747 ≤ g → (32500 + 2 ^ 50 * 9 * 3 ^ (max 196 323 + 3)) * 3 ^ (g / 2) < 2 ^ g := by
  apply pow_three_div_two_lt_pow_two_ge
  · rw [show max 196 323 + 3 = 200 * 1 + 126 by decide,
      show (2747 : ℕ) / 2 = 200 * 6 + 173 by decide,
      show (2747 : ℕ) = 200 * 13 + 147 by decide]
    rw [pow_add, pow_mul, pow_add, pow_mul, pow_add, pow_mul, pow_one]
    decide
  · rw [show max 196 323 + 3 = 200 * 1 + 126 by decide,
      show ((2747 + 1) : ℕ) / 2 = 200 * 6 + 174 by decide,
      show (2747 + 1 : ℕ) = 200 * 13 + 148 by decide]
    rw [pow_add, pow_mul, pow_add, pow_mul, pow_add, pow_mul, pow_one]
    decide

private theorem anchor2_cantor_14_aux :
    (∀ j < 14, (j = 0 → fstep^[24] anchor2 % 2 = 0) ∧
      (fstep^[24 + j] anchor2 % 2 = 0 →
        (j + 1 < 14 → fstep^[24 + (j + 1)] anchor2 % 2 = 1) ∧
        (j + 2 < 14 → fstep^[24 + (j + 2)] anchor2 % 2 = 1))) := by
  have h0 : fstep^[24 + 0] anchor2 % 2 = 0 := by decide
  have h1 : fstep^[24 + 1] anchor2 % 2 = 1 := by decide
  have h2 : fstep^[24 + 2] anchor2 % 2 = 1 := by decide
  have h3 : fstep^[24 + 3] anchor2 % 2 = 0 := by decide
  have h4 : fstep^[24 + 4] anchor2 % 2 = 1 := by decide
  have h5 : fstep^[24 + 5] anchor2 % 2 = 1 := by decide
  have h6 : fstep^[24 + 6] anchor2 % 2 = 0 := by decide
  have h7 : fstep^[24 + 7] anchor2 % 2 = 1 := by decide
  have h8 : fstep^[24 + 8] anchor2 % 2 = 1 := by decide
  have h9 : fstep^[24 + 9] anchor2 % 2 = 0 := by decide
  have h10 : fstep^[24 + 10] anchor2 % 2 = 1 := by decide
  have h11 : fstep^[24 + 11] anchor2 % 2 = 1 := by decide
  have h12 : fstep^[24 + 12] anchor2 % 2 = 0 := by decide
  have h13 : fstep^[24 + 13] anchor2 % 2 = 1 := by decide
  intro j hj
  interval_cases j <;> simp_all

theorem anchor2_cantor :
    IsCantorWord (fun j => shortcutStep^[24 + j] anchor2 % 2) 14 := by
  simp only [shortcutStep_iterate_eq_fstep]
  refine ⟨fun _ => (anchor2_cantor_14_aux 0 (by decide)).1 rfl, ?_⟩
  intro j hj hz
  exact (anchor2_cantor_14_aux j hj).2 hz

theorem anchor2_family_covered {g w : ℕ} (hg : 2747 ≤ g) (hw : 0 < w) :
    let b := anchor2 + 2 ^ g * (9 * w)
    b % 576 = 244 ∧
      (b + 12) % 2 ^ 24 = 0 ∧
      ((b + 12) / 2 ^ 24) % 2 = 1 ∧
      IsCantorWord (fun j => shortcutStep^[24 + j] b % 2) 14 ∧
      Covered b ∧ Cut b := by
  dsimp only
  have hsh := shell_congruences (a := anchor2) (g := g) (w := w)
    anchor2_shell.1 anchor2_shell.2.1 anchor2_shell.2.2 (by omega)
  have hpref : ∀ j < 14,
      shortcutStep^[24 + j] (anchor2 + 2 ^ g * (9 * w)) % 2 =
        shortcutStep^[24 + j] anchor2 % 2 := by
    intro j hj
    exact shortcutStep_iterate_mod_two_add (a := anchor2) (K := 38) (g := g) (w := 9 * w)
      (by omega) (24 + j) (by omega)
  have hcantor : IsCantorWord
      (fun j => shortcutStep^[24 + j] (anchor2 + 2 ^ g * (9 * w)) % 2) 14 := by
    obtain ⟨hc0, hcstep⟩ := anchor2_cantor
    refine ⟨fun hlen => ?_, fun j hj hz => ?_⟩
    · dsimp only
      rw [hpref 0 (by decide)]; exact hc0 hlen
    · dsimp only at hz ⊢
      rw [hpref j hj] at hz
      obtain ⟨h1, h2⟩ := hcstep j hj hz
      exact ⟨fun hj1 => by rw [hpref (j + 1) hj1]; exact h1 hj1,
        fun hj2 => by rw [hpref (j + 2) hj2]; exact h2 hj2⟩
  have hcov : Covered (anchor2 + 2 ^ g * (9 * w)) :=
    covered_of_clocks (a := anchor2) (A := 196) (B := 323) (g := g) (w := 9 * w)
      (by unfold anchor2; decide) (by omega) anchor2_low_clock anchor2_high_clock
      (by omega) (anchor2_price_bound g hg)
  exact ⟨hsh.1, hsh.2.1, hsh.2.2, hcantor, hcov, Or.inr (Or.inl hcov)⟩

theorem anchor2_family_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {g w : ℕ} (hg : 2747 ≤ g) (hw : 0 < w)
    (below : TriplingAgreementBelowWith Row224InsertedLevels.weight P
      (anchor2 + 2 ^ g * (9 * w))) :
    Q P (anchor2 + 2 ^ g * (9 * w)) := by
  have h := anchor2_family_covered hg hw
  exact level_paid inv h.1 h.2.2.2.2.2 below

#print axioms anchor1_family_covered
#print axioms anchor1_family_paid
#print axioms anchor2_family_covered
#print axioms anchor2_family_paid

end CollatzConjecture.ShellUnboundedAnchorCover
