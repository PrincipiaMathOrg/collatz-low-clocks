import Collatz.Community.Ledger.HeightTwoWideFrontier
import Collatz.Community.Ledger.HeightTwoWideReduction
import Collatz.Community.Ledger.MixedForwardWall

/-!
# Exact Original-Tariff Signed-Donor Bridges for `B = 2^a * u - 12` (`a = 806 + 54*s`)

Part `think-b5d4e8083e3e`: Bridge the minus-seventeen terminal pair (`I_{-1} = -4`, `I_{-17} = 3`)
for `B = 2^a - 12` (`a = 806 + 54*s`, `W(B) = 81000 * B`) at the literal original rank
`EvenCoverActualParent.W`, with zero finite-width terminal or Mersenne tests.

## Main Results

1. **Single-Donor Direct Full-AP Bridge (`bridge0_pay`, `bridge0_pure_family`):**
   Every parent in the full row-224 arithmetic progression
   `bridge0_B k = 19056123892 + 22039921152 * k` (i.e., `512 ∣ B + 12` and `(B + 12) % 3^16 = 29473222`)
   is closed directly by the single ordinary row-303 donor
   `bridge0_C k = 16710787099 + 19327352832 * k = (2^22 * (B + 12) - 54925885) / 3^14`:
   `W (bridge0_C k) = 81000 * bridge0_C k < 81000 * bridge0_B k = W (bridge0_B k)`,
   `shortcutStep^[27] (bridge0_C k) = shortcutStep^[5] (bridge0_B k)`, and
   `shortcutStep^[31] (9 * bridge0_C k - 1) = shortcutStep^[9] (9 * bridge0_B k - 1)`.
   No `short_join`, no Mersenne test, and no minus-seventeen terminal test are needed.
   In particular this closes every `B = 2^a * u - 12` with `a = 806 + 54 * (425741 + 531441 * t)`
   and every positive `u ≡ 1 (mod 3^16)` (including pure `u = 1`).

2. **Two-Donor Positive-Cycle Bridge of Density `1 / 59049` (`bridge1_pay`, `bridge1_pure_family`):**
   For every even `a ≥ 16` and positive `u ≡ 1 (mod 4)` with `(2^a * u) % 3^14 = 4074133`,
   `B = 2^a * u - 12` is closed by two ordinary affordable donors meeting on the positive `{+1, +2}`
   cycle (`3^5 * 2^(a-16) * u + 1`):
   - `C1 = (2^(a+19) * u - 6734060) / 3^12` (row 224, `C1 % 1152 = 1108`, `W C1 = 81000 * C1 < W B`),
   - `C2 = (2^(a+10) * u - 41293) / 3^10` (row 303, `C2 % 1152 = 379`, `W C2 = 81000 * C2 < W B`),
   with `shortcutStep^[28] (9*C1 - 1) = shortcutStep^[9] (9*B - 1)`,
   `shortcutStep^[35] C1 = shortcutStep^[26] C2`, and `short_join` closing `3^(a-5)*u - 1 ~ 3^(a-4)*u - 1`.
   In particular this closes every `a = 806 + 54 * (2093 + 59049 * t)` and every `u ≡ 1 (mod 4 * 3^14)`.

3. **Two Additional Zero-Short-Join Full-AP Two-Donor Bridges (`bridge3_pay`, `bridge4_pay`):**
   Closing `bridge3_B k = 6741179380 + 22039921152 * k` (`s ≡ 66587 mod 3^12`) and
   `bridge4_B k = 6015585268 + 22039921152 * k` (`s ≡ 320279 mod 3^12`) via two ordinary row-303
   donors meeting on the positive `{+1, +2}` cycle.

4. **Strengthened Criterion on `HeightTwoWideFrontier` and Cofinal Strictness (`criterion`,
   `collatz_iff_remaining`, `open_steps_iff_remaining`, `strict_bridge0`, `strict_bridge1`):**
   Augments `HeightTwoWideFrontier.root` with a computable recognizer `covered : ℕ → Bool` and
   proves that both the 1-donor family and the density-`1/59049` 2-donor family cofinally empty
   genuinely nonempty members of `HeightTwoWideFrontier.frontier`.
-/

namespace CollatzConjecture.MixedSignedDonorBridge

open Function Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

/-! ## Fast Affine Trajectory Engine & Modular Exponentiation -/

private def fastStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private theorem shortcutStep_eq_fastStep (n : ℕ) : shortcutStep n = fastStep n := by
  unfold shortcutStep fastStep
  by_cases h : n % 2 = 0
  · have he : Even n := Nat.even_iff.mpr h
    simp only [he, h, ↓reduceIte]
  · have ho : ¬ Even n := by rw [Nat.even_iff]; exact h
    simp only [ho, h, ↓reduceIte]

private def fastRun : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => fastRun k (fastStep x)

private def fastSlope : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, x => (if x % 2 = 0 then 1 else 3) * fastSlope k (fastStep x)

private theorem fast_affine (k x m : ℕ) :
    shortcutStep^[k] (x + 2 ^ k * m) = fastRun k x + fastSlope k x * m := by
  induction k generalizing x m with
  | zero => simp [fastRun, fastSlope]
  | succ k ih =>
    rw [Function.iterate_succ_apply, fastRun, fastSlope]
    have hstep : shortcutStep (x + 2 ^ (k + 1) * m) =
        fastStep x + 2 ^ k * ((if x % 2 = 0 then 1 else 3) * m) := by
      rw [shortcutStep_eq_fastStep]
      unfold fastStep
      rw [show 2 ^ (k + 1) * m = 2 * (2 ^ k * m) by ring]
      by_cases h : x % 2 = 0
      · simp only [h, ↓reduceIte]
        rw [show 2 ^ k * (1 * m) = 2 ^ k * m by ring]
        generalize 2 ^ k * m = z
        have hm : (x + 2 * z) % 2 = 0 := by omega
        simp only [hm, ↓reduceIte]
        omega
      · simp only [h, ↓reduceIte]
        rw [show 2 ^ k * (3 * m) = 3 * (2 ^ k * m) by ring]
        generalize 2 ^ k * m = z
        have hm : (x + 2 * z) % 2 ≠ 0 := by omega
        simp only [hm, ↓reduceIte]
        omega
    rw [hstep, ih]
    ring

private theorem label_iter {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)

private theorem label_meet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {i j x y : ℕ} (h : shortcutStep^[i] x = shortcutStep^[j] y) : P x ↔ P y := by
  have hx := label_iter inv i x
  rw [h] at hx
  exact hx.trans (label_iter inv j y).symm

/-- Modular binary exponentiation `powMod b e m = b ^ e % m` (for `1 < m`). -/
private def powMod (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m =>
    let half := powMod b ((e + 1) / 2) m
    let sq := (half * half) % m
    if (e + 1) % 2 = 0 then sq else (sq * (b % m)) % m
termination_by e _ => e

private theorem powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    cases e with
    | zero => simp [powMod]
    | succ e =>
      rw [powMod]
      have hlt : (e + 1) / 2 < e + 1 := Nat.div_lt_self (Nat.succ_pos e) (by decide)
      rw [ih _ hlt]
      by_cases he : (e + 1) % 2 = 0
      · simp only [he, ↓reduceIte]
        have hdecomp : e + 1 = (e + 1) / 2 + (e + 1) / 2 := by omega
        conv_rhs => rw [hdecomp, pow_add, Nat.mul_mod]
      · simp only [he, ↓reduceIte]
        have hdecomp : e + 1 = ((e + 1) / 2 + (e + 1) / 2) + 1 := by omega
        conv_rhs => rw [hdecomp, pow_succ, pow_add, Nat.mul_mod, Nat.mul_mod (b ^ ((e + 1) / 2))]

private theorem run_neg_one (k : ℕ) : ∀ m : ℕ, 0 < m →
    shortcutStep^[k] (2 ^ k * m - 1) = 3 ^ k * m - 1 := by
  induction k with
  | zero => intro m _; simp
  | succ k ih =>
    intro m hm
    rw [Function.iterate_succ_apply]
    have hpow : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by ring
    have hp : 0 < 2 ^ k * m := Nat.mul_pos (Nat.two_pow_pos k) hm
    have hstep : shortcutStep (2 ^ (k + 1) * m - 1) = 2 ^ k * (3 * m) - 1 := by
      rw [shortcutStep_eq_fastStep]
      unfold fastStep
      rw [hpow, show 2 ^ k * (3 * m) = 3 * (2 ^ k * m) by ring]
      generalize 2 ^ k * m = z at hp ⊢
      have ho : (2 * z - 1) % 2 ≠ 0 := by omega
      simp only [ho, ↓reduceIte]
      omega
    rw [hstep, ih (3 * m) (by omega)]
    have h3 : 3 ^ (k + 1) * m = 3 ^ k * (3 * m) := by ring
    rw [h3]

private theorem short_join {x : ℕ} (hx : x % 4 = 3) :
    shortcutStep^[2] (x - 1) = shortcutStep^[2] (3 * x - 1) := by
  have e1 : x - 1 = 2 + 2 ^ 2 * (x / 4) := by omega
  have e2 : 3 * x - 1 = 0 + 2 ^ 2 * (3 * (x / 4) + 2) := by omega
  rw [e1, e2, fast_affine, fast_affine]
  rw [show fastRun 2 2 = 2 by decide, show fastSlope 2 2 = 3 by decide,
      show fastRun 2 0 = 0 by decide, show fastSlope 2 0 = 1 by decide]
  omega

private theorem pow3_odd_mod4 (k : ℕ) (hk : k % 2 = 1) : 3 ^ k % 4 = 3 := by
  have : ∀ n : ℕ, 3 ^ (2 * n + 1) % 4 = 3 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
      decide
  rw [show k = 2 * (k / 2) + 1 by omega]
  exact this (k / 2)

/-! ## Original-Rank `W` Price Helpers -/

private theorem price_row224_576 {c : ℕ} (h : c % 576 = 244) : W c = 81000 * c :=
  HeightTwoLiteralPrice.donor (Or.inr h)

private theorem price_row303_1152 {c : ℕ} (h144 : c % 144 = 91) (h128 : c % 128 ≠ 43) :
    W c = 81000 * c :=
  HeightTwoLiteralPrice.donor (Or.inl ⟨h144, h128⟩)

private theorem price_row224_1108 {c : ℕ} (h : c % 1152 = 1108) : W c = 81000 * c := by
  have h288 : c % 288 = 244 := by omega
  have form : c = 244 + 288 * (c / 288) := by omega
  have hno32 : ¬ 32 ∣ 56 + 72 * (c / 288) := by
    rintro ⟨m, hm⟩
    omega
  have hno19 : ¬ 2 ^ 19 ∣ 56 + 72 * (c / 288) := fun bad =>
    hno32 ((by decide +kernel : (32 : ℕ) ∣ 2 ^ 19).trans bad)
  have hno39 : ¬ 2 ^ 39 ∣ 56 + 72 * (c / 288) := fun bad =>
    hno32 ((by decide +kernel : (32 : ℕ) ∣ 2 ^ 39).trans bad)
  have hk12 : (c / 288) % 12 ≠ 9 := by omega
  have old : ThreeExtendedSkipRank.W c = 81 * c := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rintro (off | ⟨_, bad, _⟩ | ⟨bad, _⟩ | ⟨bad, _⟩)
      · exact off (Or.inl h288)
      · exact hno19 bad
      · omega
      · omega),
      ite_eq_right (by rintro ⟨bad, _, _⟩; omega)]
    conv_lhs => rw [form, residueRank_224, ite_eq_right hk12]
    rw [← form]
  change ThreeLow224RankWindow.W 1 c = 81000 * c
  unfold ThreeLow224RankWindow.W
  rw [ite_eq_right (by rintro ⟨_, bad⟩; exact hno39 bad)]
  split <;> rw [old] <;> ring

/-! ## Bridge 0: Single-Donor Direct Full-AP Bridge (`s ≡ 425741 mod 3^12`) -/

def bridge0_B (k : ℕ) : ℕ := 19056123892 + 22039921152 * k
def bridge0_C (k : ℕ) : ℕ := 16710787099 + 19327352832 * k

private theorem bridge0_lo_check :
    fastRun 5 19056123892 = 1786511615 ∧ fastSlope 5 19056123892 = 3 ∧
    fastRun 27 16710787099 = 1786511615 ∧ fastSlope 27 16710787099 = 14348907 := by
  decide +kernel

private theorem bridge0_hi_check :
    fastRun 9 (9 * 19056123892 - 1) = 27132645151 ∧ fastSlope 9 (9 * 19056123892 - 1) = 81 ∧
    fastRun 31 (9 * 16710787099 - 1) = 27132645151 ∧ fastSlope 31 (9 * 16710787099 - 1) = 387420489 := by
  decide +kernel

theorem bridge0_lo (k : ℕ) :
    shortcutStep^[27] (bridge0_C k) = shortcutStep^[5] (bridge0_B k) := by
  obtain ⟨rB, sB, rC, sC⟩ := bridge0_lo_check
  have hB : bridge0_B k = 19056123892 + 2 ^ 5 * (688747536 * k) := by
    unfold bridge0_B; ring
  have hC : bridge0_C k = 16710787099 + 2 ^ 27 * (144 * k) := by
    unfold bridge0_C; ring
  rw [hB, hC, fast_affine, fast_affine, rB, sB, rC, sC]
  ring

theorem bridge0_hi (k : ℕ) :
    shortcutStep^[31] (9 * bridge0_C k - 1) = shortcutStep^[9] (9 * bridge0_B k - 1) := by
  obtain ⟨rB, sB, rC, sC⟩ := bridge0_hi_check
  have hB : 9 * bridge0_B k - 1 = (9 * 19056123892 - 1) + 2 ^ 9 * (387420489 * k) := by
    unfold bridge0_B; omega
  have hC : 9 * bridge0_C k - 1 = (9 * 16710787099 - 1) + 2 ^ 31 * (81 * k) := by
    unfold bridge0_C; omega
  rw [hB, hC, fast_affine, fast_affine, rB, sB, rC, sC]
  ring

/-- **Single-donor full-AP original-tariff closure.**
Every member of `bridge0_B k = 19056123892 + 22039921152 * k` is closed by the single ordinary
row-303 donor `bridge0_C k < bridge0_B k` at the literal original rank `W`. -/
theorem bridge0_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (below : TriplingAgreementBelowWith W P (bridge0_B k)) : Q P (bridge0_B k) := by
  have hBmod : bridge0_B k % 576 = 244 := by unfold bridge0_B; omega
  have hCmod144 : bridge0_C k % 144 = 91 := by unfold bridge0_C; omega
  have hCmod128 : bridge0_C k % 128 ≠ 43 := by unfold bridge0_C; omega
  have hlt : bridge0_C k < bridge0_B k := by unfold bridge0_B bridge0_C; omega
  have hW : W (bridge0_C k) < W (bridge0_B k) := by
    rw [price_row303_1152 hCmod144 hCmod128, price_row224_576 hBmod]
    exact Nat.mul_lt_mul_of_pos_left hlt (by decide)
  have hq : Q P (bridge0_C k) :=
    below (bridge0_C k) (by unfold bridge0_C; omega) (by omega) hW
  exact (label_meet inv (bridge0_lo k).symm).trans (hq.trans (label_meet inv (bridge0_hi k)))

theorem bridge0_pure_family {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t u : ℕ) (pu : 0 < u) (hu : u % 43046721 = 1)
    (below : TriplingAgreementBelowWith W P (2 ^ (806 + 54 * (425741 + 531441 * t)) * u - 12)) :
    Q P (2 ^ (806 + 54 * (425741 + 531441 * t)) * u - 12) := by
  let a := 806 + 54 * (425741 + 531441 * t)
  have ha : 9 ≤ a := by dsimp [a]; omega
  have h512 : 512 ∣ 2 ^ a * u := dvd_mul_of_dvd_left (pow_dvd_pow 2 ha) u
  have hbase : (2 : ℕ) ^ 22990820 % 43046721 = 29473222 := by
    rw [← powMod_eq]; decide +kernel
  have hper : (2 : ℕ) ^ 28697814 % 43046721 = 1 := by
    rw [← powMod_eq]; decide +kernel
  have hpow : (2 : ℕ) ^ a % 43046721 = 29473222 := by
    have heq : a = 22990820 + 28697814 * t := by dsimp [a]; ring
    rw [heq, pow_add, pow_mul, Nat.mul_mod, hbase, Nat.pow_mod, hper, one_pow]
    decide
  have hmod3 : (2 ^ a * u) % 43046721 = 29473222 := by
    rw [Nat.mul_mod, hpow, hu]
  have hmod2 : (2 ^ a * u) % 512 = 0 := Nat.mod_eq_zero_of_dvd h512
  have hbig : 19056123904 ≤ 2 ^ a * u := by
    have h1 : (2 : ℕ) ^ 35 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by dsimp [a]; omega)
    have h2 : 2 ^ a ≤ 2 ^ a * u := Nat.le_mul_of_pos_right _ pu
    omega
  have hcomb : (2 ^ a * u) % 22039921152 = 19056123904 := by
    have hcop : Nat.Coprime 512 43046721 := by decide
    have hme := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨show 2 ^ a * u ≡ 19056123904 [MOD 512] by change (2 ^ a * u) % 512 = 0; exact hmod2,
       show 2 ^ a * u ≡ 19056123904 [MOD 43046721] by
         change (2 ^ a * u) % 43046721 = 29473222; exact hmod3⟩
    simpa [Nat.ModEq] using hme
  have hform : 2 ^ a * u - 12 = bridge0_B ((2 ^ a * u - 19056123904) / 22039921152) := by
    unfold bridge0_B; omega
  rw [hform] at below ⊢
  exact bridge0_pay inv _ below

/-! ## Bridge 1: Two-Donor Positive-Cycle Bridge (`s ≡ 2093 mod 59049 = 3^10`) -/

def bridge1_B (q : ℕ) : ℕ := 72260386804 + 313456656384 * q
def bridge1_C1 (q : ℕ) : ℕ := 71287788628 + 309237645312 * q
def bridge1_C2 (q : ℕ) : ℕ := 1253105659 + 5435817984 * q

private theorem bridge1_hi_check :
    fastRun 9 (9 * 72260386804 - 1) = 102886371055 ∧ fastSlope 9 (9 * 72260386804 - 1) = 81 ∧
    fastRun 28 (9 * 71287788628 - 1) = 102886371055 ∧ fastSlope 28 (9 * 71287788628 - 1) = 43046721 := by
  decide +kernel

private theorem bridge1_mid_check :
    fastRun 35 71287788628 = 267933259 ∧ fastSlope 35 71287788628 = 129140163 ∧
    fastRun 26 1253105659 = 267933259 ∧ fastSlope 26 1253105659 = 14348907 := by
  decide +kernel

private theorem bridge1_lo_check :
    fastRun 5 72260386804 = 6774411263 ∧ fastSlope 5 72260386804 = 3 ∧
    fastRun 16 (9 * 1253105659 - 1) = 3387205631 ∧ fastSlope 16 (9 * 1253105659 - 1) = 19683 := by
  decide +kernel

theorem bridge1_hi (q : ℕ) :
    shortcutStep^[28] (9 * bridge1_C1 q - 1) = shortcutStep^[9] (9 * bridge1_B q - 1) := by
  obtain ⟨rB, sB, rC, sC⟩ := bridge1_hi_check
  have hB : 9 * bridge1_B q - 1 = (9 * 72260386804 - 1) + 2 ^ 9 * (5509980288 * q) := by
    unfold bridge1_B; omega
  have hC : 9 * bridge1_C1 q - 1 = (9 * 71287788628 - 1) + 2 ^ 28 * (10368 * q) := by
    unfold bridge1_C1; omega
  rw [hB, hC, fast_affine, fast_affine, rB, sB, rC, sC]
  ring

theorem bridge1_mid (q : ℕ) :
    shortcutStep^[35] (bridge1_C1 q) = shortcutStep^[26] (bridge1_C2 q) := by
  obtain ⟨r1, s1, r2, s2⟩ := bridge1_mid_check
  have h1 : bridge1_C1 q = 71287788628 + 2 ^ 35 * (9 * q) := by
    unfold bridge1_C1; ring
  have h2 : bridge1_C2 q = 1253105659 + 2 ^ 26 * (81 * q) := by
    unfold bridge1_C2; ring
  rw [h1, h2, fast_affine, fast_affine, r1, s1, r2, s2]
  ring

private theorem bridge1_loB (q : ℕ) :
    shortcutStep^[5] (bridge1_B q) = 3 * ((bridge1_B q + 12) / 32) - 1 := by
  obtain ⟨rB, sB, _, _⟩ := bridge1_lo_check
  have hB : bridge1_B q = 72260386804 + 2 ^ 5 * (9795520512 * q) := by
    unfold bridge1_B; ring
  rw [hB, fast_affine, rB, sB]
  change 6774411263 + 3 * (9795520512 * q) =
    3 * ((72260386804 + 32 * (9795520512 * q) + 12) / 32) - 1
  omega

private theorem bridge1_hiC2 (q : ℕ) :
    shortcutStep^[16] (9 * bridge1_C2 q - 1) = 3 * ((bridge1_B q + 12) / 64) - 1 := by
  obtain ⟨_, _, r2, s2⟩ := bridge1_lo_check
  have h2 : 9 * bridge1_C2 q - 1 = (9 * 1253105659 - 1) + 2 ^ 16 * (746496 * q) := by
    unfold bridge1_C2; omega
  rw [h2, fast_affine, r2, s2]
  unfold bridge1_B; omega

/-- **Two-donor positive-cycle original-tariff closure (`s ≡ 2093 mod 3^10`).**
For every even `a ≥ 16` and positive `u ≡ 1 (mod 4)` with `(2^a * u) % 3^14 = 4074133`,
`B = 2^a * u - 12` is closed at the literal original rank `W` using two affordable donors
meeting on the positive `{+1, +2}` cycle plus `short_join` at `3^(a-5)*u - 1 ~ 3^(a-4)*u - 1`. -/
theorem bridge1_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (a u : ℕ) (ha : 16 ≤ a) (ha_even : a % 2 = 0) (pu : 0 < u) (hu4 : u % 4 = 1)
    (hmod3 : (2 ^ a * u) % 4782969 = 4074133)
    (below : TriplingAgreementBelowWith W P (2 ^ a * u - 12)) :
    Q P (2 ^ a * u - 12) := by
  have h2_16 : 65536 ∣ 2 ^ a * u := dvd_mul_of_dvd_left (pow_dvd_pow 2 ha) u
  have hmod2 : (2 ^ a * u) % 65536 = 0 := Nat.mod_eq_zero_of_dvd h2_16
  have hcomb : (2 ^ a * u) % 313456656384 = 72260386816 := by
    have hcop : Nat.Coprime 65536 4782969 := by decide
    have hme := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨show 2 ^ a * u ≡ 72260386816 [MOD 65536] by change (2 ^ a * u) % 65536 = 0; exact hmod2,
       show 2 ^ a * u ≡ 72260386816 [MOD 4782969] by
         change (2 ^ a * u) % 4782969 = 4074133; exact hmod3⟩
    simpa [Nat.ModEq] using hme
  have hbig : 72260386816 ≤ 2 ^ a * u := by
    have hrem := Nat.mod_le (2 ^ a * u) 313456656384
    omega
  let q := (2 ^ a * u - 72260386816) / 313456656384
  have hB_eq : 2 ^ a * u - 12 = bridge1_B q := by
    unfold bridge1_B; dsimp [q]; omega
  have hX_eq : bridge1_B q + 12 = 2 ^ a * u := by
    rw [← hB_eq]; omega
  rw [hB_eq] at below ⊢
  have hBmod : bridge1_B q % 576 = 244 := by unfold bridge1_B; omega
  have hC1mod : bridge1_C1 q % 1152 = 1108 := by unfold bridge1_C1; omega
  have hC2mod144 : bridge1_C2 q % 144 = 91 := by unfold bridge1_C2; omega
  have hC2mod128 : bridge1_C2 q % 128 ≠ 43 := by unfold bridge1_C2; omega
  have hlt1 : bridge1_C1 q < bridge1_B q := by unfold bridge1_B bridge1_C1; omega
  have hlt2 : bridge1_C2 q < bridge1_B q := by unfold bridge1_B bridge1_C2; omega
  have hW1 : W (bridge1_C1 q) < W (bridge1_B q) := by
    rw [price_row224_1108 hC1mod, price_row224_576 hBmod]
    exact Nat.mul_lt_mul_of_pos_left hlt1 (by decide)
  have hW2 : W (bridge1_C2 q) < W (bridge1_B q) := by
    rw [price_row303_1152 hC2mod144 hC2mod128, price_row224_576 hBmod]
    exact Nat.mul_lt_mul_of_pos_left hlt2 (by decide)
  have hq1 : Q P (bridge1_C1 q) :=
    below (bridge1_C1 q) (by unfold bridge1_C1; omega) (by omega) hW1
  have hq2 : Q P (bridge1_C2 q) :=
    below (bridge1_C2 q) (by unfold bridge1_C2; omega) (by omega) hW2
  -- Connect lower arm of B to upper arm of C2 via cycle -1 and short_join:
  have hdiv32 : (bridge1_B q + 12) / 32 = 2 ^ (a - 5) * u := by
    rw [hX_eq, show (2 : ℕ) ^ a * u = 32 * (2 ^ (a - 5) * u) by
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]]
    exact Nat.mul_div_cancel_left _ (by decide)
  have hdiv64 : (bridge1_B q + 12) / 64 = 2 ^ (a - 6) * u := by
    rw [hX_eq, show (2 : ℕ) ^ a * u = 64 * (2 ^ (a - 6) * u) by
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]]
    exact Nat.mul_div_cancel_left _ (by decide)
  have hB_end : shortcutStep^[a] (bridge1_B q) = 3 * (3 ^ (a - 5) * u) - 1 := by
    conv_lhs => rw [show a = (a - 5) + 5 by omega]
    rw [Function.iterate_add_apply, bridge1_loB q, hdiv32,
      show 3 * (2 ^ (a - 5) * u) = 2 ^ (a - 5) * (3 * u) by ring,
      run_neg_one (a - 5) (3 * u) (by omega)]
    congr 1; ring
  have hC2_end : shortcutStep^[a + 10] (9 * bridge1_C2 q - 1) = 3 ^ (a - 5) * u - 1 := by
    conv_lhs => rw [show a + 10 = (a - 6) + 16 by omega]
    rw [Function.iterate_add_apply, bridge1_hiC2 q, hdiv64,
      show 3 * (2 ^ (a - 6) * u) = 2 ^ (a - 6) * (3 * u) by ring,
      run_neg_one (a - 6) (3 * u) (by omega)]
    congr 1
    rw [show a - 5 = (a - 6) + 1 by omega, pow_succ]
    ring
  have hmod4 : (3 ^ (a - 5) * u) % 4 = 3 := by
    rw [Nat.mul_mod, pow3_odd_mod4 (a - 5) (by omega), hu4]
  have hjoin : P (bridge1_B q) ↔ P (9 * bridge1_C2 q - 1) := by
    have pB := label_iter inv a (bridge1_B q)
    rw [hB_end] at pB
    have pC := label_iter inv (a + 10) (9 * bridge1_C2 q - 1)
    rw [hC2_end] at pC
    exact pB.trans ((label_meet inv (short_join hmod4)).symm.trans pC.symm)
  exact hjoin.trans (hq2.symm.trans
    ((label_meet inv (bridge1_mid q).symm).trans (hq1.trans (label_meet inv (bridge1_hi q)))))

theorem bridge1_pure_family {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t u : ℕ) (pu : 0 < u) (hu : u % 19131876 = 1)
    (below : TriplingAgreementBelowWith W P (2 ^ (806 + 54 * (2093 + 59049 * t)) * u - 12)) :
    Q P (2 ^ (806 + 54 * (2093 + 59049 * t)) * u - 12) := by
  let a := 806 + 54 * (2093 + 59049 * t)
  have hbase : (2 : ℕ) ^ 113828 % 4782969 = 4074133 := by
    rw [← powMod_eq]; decide +kernel
  have hper : (2 : ℕ) ^ 3188646 % 4782969 = 1 := by
    rw [← powMod_eq]; decide +kernel
  have hpow : (2 : ℕ) ^ a % 4782969 = 4074133 := by
    have heq : a = 113828 + 3188646 * t := by dsimp [a]; ring
    rw [heq, pow_add, pow_mul, Nat.mul_mod, hbase, Nat.pow_mod, hper, one_pow]
    decide
  have hu3 : u % 4782969 = 1 := by omega
  have hmod3 : (2 ^ a * u) % 4782969 = 4074133 := by
    rw [Nat.mul_mod, hpow, hu3]
  exact bridge1_pay inv a u (by dsimp [a]; omega) (by dsimp [a]; omega) pu (by omega) hmod3 below

/-! ## Bridges 3 & 4: Two Additional Zero-Short-Join Full-AP Two-Donor Bridges -/

def bridge3_B (k : ℕ) : ℕ := 6741179380 + 22039921152 * k
def bridge3_C1 (k : ℕ) : ℕ := 2955753595 + 9663676416 * k
def bridge3_C2 (k : ℕ) : ℕ := 5611313467 + 18345885696 * k

private theorem bridge3_hi_check :
    fastRun 9 (9 * 6741179380 - 1) = 9598280797 ∧ fastSlope 9 (9 * 6741179380 - 1) = 81 ∧
    fastRun 30 (9 * 2955753595 - 1) = 9598280797 ∧ fastSlope 30 (9 * 2955753595 - 1) = 387420489 := by
  decide +kernel

private theorem bridge3_mid_check :
    fastRun 23 2955753595 = 1685294849 ∧ fastSlope 23 2955753595 = 4782969 ∧
    fastRun 16 5611313467 = 1685294849 ∧ fastSlope 16 5611313467 = 19683 := by
  decide +kernel

private theorem bridge3_lo_check :
    fastRun 5 6741179380 = 631985567 ∧ fastSlope 5 6741179380 = 3 ∧
    fastRun 19 (9 * 5611313467 - 1) = 631985567 ∧ fastSlope 19 (9 * 5611313467 - 1) = 6561 := by
  decide +kernel

theorem bridge3_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (below : TriplingAgreementBelowWith W P (bridge3_B k)) : Q P (bridge3_B k) := by
  have hBmod : bridge3_B k % 576 = 244 := by unfold bridge3_B; omega
  have h1m144 : bridge3_C1 k % 144 = 91 := by unfold bridge3_C1; omega
  have h1m128 : bridge3_C1 k % 128 ≠ 43 := by unfold bridge3_C1; omega
  have h2m144 : bridge3_C2 k % 144 = 91 := by unfold bridge3_C2; omega
  have h2m128 : bridge3_C2 k % 128 ≠ 43 := by unfold bridge3_C2; omega
  have hW1 : W (bridge3_C1 k) < W (bridge3_B k) := by
    rw [price_row303_1152 h1m144 h1m128, price_row224_576 hBmod]
    exact Nat.mul_lt_mul_of_pos_left (by unfold bridge3_B bridge3_C1; omega) (by decide)
  have hW2 : W (bridge3_C2 k) < W (bridge3_B k) := by
    rw [price_row303_1152 h2m144 h2m128, price_row224_576 hBmod]
    exact Nat.mul_lt_mul_of_pos_left (by unfold bridge3_B bridge3_C2; omega) (by decide)
  have hq1 : Q P (bridge3_C1 k) :=
    below (bridge3_C1 k) (by unfold bridge3_C1; omega) (by omega) hW1
  have hq2 : Q P (bridge3_C2 k) :=
    below (bridge3_C2 k) (by unfold bridge3_C2; omega) (by omega) hW2
  have hlo : shortcutStep^[5] (bridge3_B k) = shortcutStep^[19] (9 * bridge3_C2 k - 1) := by
    obtain ⟨rB, sB, rC, sC⟩ := bridge3_lo_check
    rw [show bridge3_B k = 6741179380 + 2 ^ 5 * (688747536 * k) by unfold bridge3_B; ring,
        show 9 * bridge3_C2 k - 1 = (9 * 5611313467 - 1) + 2 ^ 19 * (314928 * k) by unfold bridge3_C2; omega,
        fast_affine, fast_affine, rB, sB, rC, sC]; ring
  have hmid : shortcutStep^[16] (bridge3_C2 k) = shortcutStep^[23] (bridge3_C1 k) := by
    obtain ⟨r1, s1, r2, s2⟩ := bridge3_mid_check
    rw [show bridge3_C1 k = 2955753595 + 2 ^ 23 * (1152 * k) by unfold bridge3_C1; ring,
        show bridge3_C2 k = 5611313467 + 2 ^ 16 * (279936 * k) by unfold bridge3_C2; ring,
        fast_affine, fast_affine, r1, s1, r2, s2]; ring
  have hhi : shortcutStep^[30] (9 * bridge3_C1 k - 1) = shortcutStep^[9] (9 * bridge3_B k - 1) := by
    obtain ⟨rB, sB, rC, sC⟩ := bridge3_hi_check
    rw [show 9 * bridge3_B k - 1 = (9 * 6741179380 - 1) + 2 ^ 9 * (387420489 * k) by unfold bridge3_B; omega,
        show 9 * bridge3_C1 k - 1 = (9 * 2955753595 - 1) + 2 ^ 30 * (81 * k) by unfold bridge3_C1; omega,
        fast_affine, fast_affine, rB, sB, rC, sC]; ring
  exact (label_meet inv hlo).trans (hq2.symm.trans ((label_meet inv hmid).trans
    (hq1.trans (label_meet inv hhi))))

def bridge4_B (k : ℕ) : ℕ := 6015585268 + 22039921152 * k
def bridge4_C1 (k : ℕ) : ℕ := 5275215739 + 19327352832 * k
def bridge4_C2 (k : ℕ) : ℕ := 5007333691 + 18345885696 * k

private theorem bridge4_hi_check :
    fastRun 9 (9 * 6015585268 - 1) = 8565159493 ∧ fastSlope 9 (9 * 6015585268 - 1) = 81 ∧
    fastRun 31 (9 * 5275215739 - 1) = 8565159493 ∧ fastSlope 31 (9 * 5275215739 - 1) = 387420489 := by
  decide +kernel

private theorem bridge4_mid_check :
    fastRun 24 5275215739 = 1503896321 ∧ fastSlope 24 5275215739 = 4782969 ∧
    fastRun 16 5007333691 = 1503896321 ∧ fastSlope 16 5007333691 = 19683 := by
  decide +kernel

private theorem bridge4_lo_check :
    fastRun 5 6015585268 = 563961119 ∧ fastSlope 5 6015585268 = 3 ∧
    fastRun 19 (9 * 5007333691 - 1) = 563961119 ∧ fastSlope 19 (9 * 5007333691 - 1) = 6561 := by
  decide +kernel

theorem bridge4_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (below : TriplingAgreementBelowWith W P (bridge4_B k)) : Q P (bridge4_B k) := by
  have hBmod : bridge4_B k % 576 = 244 := by unfold bridge4_B; omega
  have h1m144 : bridge4_C1 k % 144 = 91 := by unfold bridge4_C1; omega
  have h1m128 : bridge4_C1 k % 128 ≠ 43 := by unfold bridge4_C1; omega
  have h2m144 : bridge4_C2 k % 144 = 91 := by unfold bridge4_C2; omega
  have h2m128 : bridge4_C2 k % 128 ≠ 43 := by unfold bridge4_C2; omega
  have hW1 : W (bridge4_C1 k) < W (bridge4_B k) := by
    rw [price_row303_1152 h1m144 h1m128, price_row224_576 hBmod]
    exact Nat.mul_lt_mul_of_pos_left (by unfold bridge4_B bridge4_C1; omega) (by decide)
  have hW2 : W (bridge4_C2 k) < W (bridge4_B k) := by
    rw [price_row303_1152 h2m144 h2m128, price_row224_576 hBmod]
    exact Nat.mul_lt_mul_of_pos_left (by unfold bridge4_B bridge4_C2; omega) (by decide)
  have hq1 : Q P (bridge4_C1 k) :=
    below (bridge4_C1 k) (by unfold bridge4_C1; omega) (by omega) hW1
  have hq2 : Q P (bridge4_C2 k) :=
    below (bridge4_C2 k) (by unfold bridge4_C2; omega) (by omega) hW2
  have hlo : shortcutStep^[5] (bridge4_B k) = shortcutStep^[19] (9 * bridge4_C2 k - 1) := by
    obtain ⟨rB, sB, rC, sC⟩ := bridge4_lo_check
    rw [show bridge4_B k = 6015585268 + 2 ^ 5 * (688747536 * k) by unfold bridge4_B; ring,
        show 9 * bridge4_C2 k - 1 = (9 * 5007333691 - 1) + 2 ^ 19 * (314928 * k) by unfold bridge4_C2; omega,
        fast_affine, fast_affine, rB, sB, rC, sC]; ring
  have hmid : shortcutStep^[16] (bridge4_C2 k) = shortcutStep^[24] (bridge4_C1 k) := by
    obtain ⟨r1, s1, r2, s2⟩ := bridge4_mid_check
    rw [show bridge4_C1 k = 5275215739 + 2 ^ 24 * (1152 * k) by unfold bridge4_C1; ring,
        show bridge4_C2 k = 5007333691 + 2 ^ 16 * (279936 * k) by unfold bridge4_C2; ring,
        fast_affine, fast_affine, r1, s1, r2, s2]; ring
  have hhi : shortcutStep^[31] (9 * bridge4_C1 k - 1) = shortcutStep^[9] (9 * bridge4_B k - 1) := by
    obtain ⟨rB, sB, rC, sC⟩ := bridge4_hi_check
    rw [show 9 * bridge4_B k - 1 = (9 * 6015585268 - 1) + 2 ^ 9 * (387420489 * k) by unfold bridge4_B; omega,
        show 9 * bridge4_C1 k - 1 = (9 * 5275215739 - 1) + 2 ^ 31 * (81 * k) by unfold bridge4_C1; omega,
        fast_affine, fast_affine, rB, sB, rC, sC]; ring
  exact (label_meet inv hlo).trans (hq2.symm.trans ((label_meet inv hmid).trans
    (hq1.trans (label_meet inv hhi))))

/-! ## Computable Recognizer & Strengthened `HeightTwoWideFrontier` Criterion -/

/-- Exact 2-adic valuation for positive `n` (returns `0` for `n = 0`). -/
def v2 (n : ℕ) : ℕ :=
  if h : n = 0 ∨ n % 2 = 1 then 0 else 1 + v2 (n / 2)
termination_by n
decreasing_by omega

private theorem v2_spec (n : ℕ) (hn : 0 < n) :
    2 ^ v2 n * (n / 2 ^ v2 n) = n ∧ (n / 2 ^ v2 n) % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [v2]
    by_cases h : n = 0 ∨ n % 2 = 1
    · simp only [h, ↓reduceDIte]
      have ho : n % 2 = 1 := by omega
      simp [ho]
    · simp only [h, ↓reduceDIte]
      have hne : n / 2 < n := Nat.div_lt_self hn (by decide)
      have hpos : 0 < n / 2 := by omega
      obtain ⟨heq, hodd⟩ := ih (n / 2) hne hpos
      have hdiv : n / 2 ^ (1 + v2 (n / 2)) = (n / 2) / 2 ^ v2 (n / 2) := by
        rw [Nat.add_comm, pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
      rw [hdiv]
      refine ⟨?_, hodd⟩
      rw [pow_add, pow_one, Nat.mul_assoc, heq]
      omega

private theorem v2_two_pow (e : ℕ) : v2 (2 ^ e) = e := by
  induction e with
  | zero => rw [pow_zero, v2]; simp
  | succ e ih =>
    rw [v2]
    have hp : 0 < 2 ^ e := Nat.two_pow_pos e
    have hnot : ¬ (2 ^ (e + 1) = 0 ∨ 2 ^ (e + 1) % 2 = 1) := by
      have : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
      omega
    simp only [hnot, ↓reduceDIte]
    have hdiv : 2 ^ (e + 1) / 2 = 2 ^ e := by
      rw [show 2 ^ (e + 1) = 2 * 2 ^ e by ring]; exact Nat.mul_div_cancel_left _ (by decide)
    rw [hdiv, ih]; omega

def covered (b : ℕ) : Bool :=
  let a := v2 (b + 12)
  let u := (b + 12) / 2 ^ a
  decide (
    (19056123892 ≤ b ∧ b % 22039921152 = 19056123892) ∨
    (6741179380 ≤ b ∧ b % 22039921152 = 6741179380) ∨
    (6015585268 ≤ b ∧ b % 22039921152 = 6015585268) ∨
    (16 ≤ a ∧ a % 2 = 0 ∧ u % 4 = 1 ∧ (b + 12) % 4782969 = 4074133)
  )

theorem pay_covered {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (hit : covered b = true) (below : TriplingAgreementBelowWith W P b) : Q P b := by
  unfold covered at hit
  rcases of_decide_eq_true hit with ⟨hge, hrem⟩ | ⟨hge, hrem⟩ | ⟨hge, hrem⟩ | ⟨ha, heven, hu4, hmod3⟩
  · have hb : b = bridge0_B ((b - 19056123892) / 22039921152) := by unfold bridge0_B; omega
    rw [hb] at below ⊢
    exact bridge0_pay inv _ below
  · have hb : b = bridge3_B ((b - 6741179380) / 22039921152) := by unfold bridge3_B; omega
    rw [hb] at below ⊢
    exact bridge3_pay inv _ below
  · have hb : b = bridge4_B ((b - 6015585268) / 22039921152) := by unfold bridge4_B; omega
    rw [hb] at below ⊢
    exact bridge4_pay inv _ below
  · let a := v2 (b + 12)
    let u := (b + 12) / 2 ^ a
    obtain ⟨heq, _⟩ := v2_spec (b + 12) (by omega)
    have pu : 0 < u := by
      by_contra h0
      have hu0 : u = 0 := Nat.eq_zero_of_not_pos h0
      change 2 ^ a * u = b + 12 at heq
      rw [hu0, Nat.mul_zero] at heq; omega
    have hb : b = 2 ^ a * u - 12 := by change 2 ^ a * u = b + 12 at heq; omega
    have hm3 : (2 ^ a * u) % 4782969 = 4074133 := by
      change 2 ^ a * u = b + 12 at heq; rw [heq]; exact hmod3
    rw [hb] at below ⊢
    exact bridge1_pay inv a u ha heven pu hu4 hm3 below

def extra (b : ℕ) : Bool := covered b || HeightTwoWideFrontier.extra b
def root (b : ℕ) : Bool := extra b || HeightTwoLargeFrontier.root b
def frontier := BoundedRepresentativePurchase.guarded root HeightTwoChainWall.callbacks
  ReverseTypedFrontier.size

/-- Strengthened original-rank criterion retaining all prior payments in `HeightTwoWideFrontier`
and removing all four new signed-donor bridge families. -/
theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔
    (∀ b, Bottom b → TriplingAgreementBelowWith W P b → ∀ d ∈ frontier b, Q P d) := by
  refine HeightTwoLargeFrontier.extend
    (IndependentParentFrontier.trans MixedCurrentParentUnion.receipts
      (MixedSecondGuardedCriterion.refines _)) inv extra ?_
  intro b _ below h
  rcases Bool.or_eq_true_iff.mp h with hc | ho
  · exact pay_covered inv hc below
  · rcases Bool.or_eq_true_iff.mp ho with h1 | h2
    · exact HeightTwoWideBook.pay inv below h1
    · exact HeightTwoChainBook.pay inv below h2

abbrev Remaining : Prop :=
  ∀ b, Bottom b → TriplingAgreementBelowWith W ReachesOne b →
    ∀ d ∈ frontier b, Q ReachesOne d

private theorem reaches_inv (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) :=
  (reachesOne_iff_shortcut n).trans
    ((shortcutReachesOne_step_iff n).symm.trans (reachesOne_iff_shortcut _).symm)

theorem collatz_iff_remaining : (∀ n : ℕ, 0 < n → ReachesOne n) ↔ Remaining :=
  ⟨fun all => (criterion reaches_inv).mp
    (fun n pos _ => ⟨fun _ => all (9 * n - 1) (by omega), fun _ => all n pos⟩),
   fun h => EvenCoverCert.collatz_iff_low0.mpr fun k =>
    (criterion reaches_inv).mpr h (10 + 288 * k) (by omega) (by omega)⟩

theorem open_steps_iff_remaining : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining :=
  ⟨fun h => collatz_iff_remaining.mp (collatz_of_open_steps h.1 h.2),
   fun h => open_steps_of_collatz (collatz_iff_remaining.mpr h)⟩

theorem subset (b : ℕ) : frontier b ⊆ HeightTwoWideFrontier.frontier b := by
  cases h : covered b <;>
    simp [frontier, HeightTwoWideFrontier.frontier, BoundedRepresentativePurchase.guarded,
      root, extra, HeightTwoWideFrontier.root, h]

/-! ## Cofinal Strictness Against `HeightTwoWideFrontier.frontier` -/

private theorem old_root_false_of_phase50 (t : ℕ) (ht : 20 ≤ t)
    (h50 : CommonRankMixedCentre.a t % 54 = 50) :
    HeightTwoWideFrontier.root (CommonRankMixedCentre.B t) = false := by
  let b := CommonRankMixedCentre.B t
  let e := CommonRankMixedCentre.a t
  have hb_def : b = 2 ^ e - 12 := rfl
  have he_ge : 806 ≤ e := by dsimp [e, CommonRankMixedCentre.a]; omega
  have hpow_ge : 16 ≤ 2 ^ e :=
    show 2 ^ 4 ≤ 2 ^ e from Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
  have hb_add : b + 12 = 2 ^ e := by rw [hb_def]; omega
  have hlog : (b + 12).log2 = e := by rw [hb_add, Nat.log2_two_pow]
  have h2_81 : (2 : ℕ) ^ e % 81 = 76 := by
    have h1 : (2 : ℕ) ^ 50 % 81 = 76 := by decide +kernel
    have h2 : (2 : ℕ) ^ 54 % 81 = 1 := by decide +kernel
    rw [show e = 50 + 54 * (e / 54) by omega, pow_add, pow_mul, Nat.mul_mod, h1,
      Nat.pow_mod, h2, one_pow]
    decide
  have h2_64 : (2 : ℕ) ^ e % 64 = 0 :=
    Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 6 ≤ e))
  have hb_576 : b % 576 = 244 := by rw [hb_def]; omega
  have hb_81 : b % 81 = 64 := by rw [hb_def]; omega
  have hExact : ExactEvenGateCriterion.accepts b = false := MixedForwardWall.rejected t ht
  have hAnchor : CommonPredecessorWallet.hit b = false := by
    apply decide_eq_false
    intro dvd
    have h81 := (by decide +kernel : (81 : ℕ) ∣ 3 ^ 171).trans dvd
    have h0 := Nat.mod_eq_zero_of_dvd h81
    omega
  have hSix : TernaryDonorGuard.covered b = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨w, mem, ok⟩ := List.any_eq_true.mp yes
    have mismatch : TernaryDonorWords.strips.all
        (fun z => decide (81 ∣ z.span ∧ z.base % 81 ≠ 64)) = true := by
      decide +kernel
    obtain ⟨dv, ne⟩ := of_decide_eq_true (List.all_eq_true.mp mismatch w mem)
    apply ne
    have eq : b % w.span = w.base := of_decide_eq_true ok
    rw [← eq, Nat.mod_mod_of_dvd _ dv]
    exact hb_81
  have hPaid : OriginalPaidCallers.bought b = false := by
    unfold OriginalPaidCallers.bought
    rw [hlog]
    apply decide_eq_false
    rintro ⟨_, h1 | h2⟩ <;> omega
  have hEleven : MixedAllElevenPurchase.covered b = false := by
    unfold MixedAllElevenPurchase.covered
    rw [hlog]
    apply decide_eq_false
    omega
  have hSingle : OriginalSinglePurchase.covers b = false := by
    unfold OriginalSinglePurchase.covers
    rw [hlog]
    apply decide_eq_false
    omega
  have hZero : OriginalZeroFrontier.covers b = false := by
    unfold OriginalZeroFrontier.covers
    rw [hlog]
    apply decide_eq_false
    omega
  have hTwo : OriginalTwoRowDonation.covered b = false := by
    unfold OriginalTwoRowDonation.covered
    apply decide_eq_false
    omega
  have hLarge : HeightTwoLargePurchase.covered b = false := by
    unfold HeightTwoLargePurchase.covered
    have : b % 1152 ≠ 946 := by omega
    simp [this]
  have hChain : HeightTwoChainBook.covered b = false := by
    unfold HeightTwoChainBook.covered
    have : b % 1152 ≠ 946 := by omega
    simp [this]
  have hWide : HeightTwoWideBook.covered b = false := by
    unfold HeightTwoWideBook.covered
    have : b % 1152 ≠ 946 := by omega
    simp [this]
  change HeightTwoWideFrontier.root b = false
  simp [HeightTwoWideFrontier.root, HeightTwoWideFrontier.extra, HeightTwoLargeFrontier.root,
    HeightTwoLargeFrontier.previous, OriginalZeroFrontier.root, MixedCurrentParentUnion.root,
    TernaryDonorGuard.root, MixedPredecessorGuard.root,
    hWide, hChain, hLarge, hTwo, hZero, hSingle, hEleven, hPaid, hSix, hAnchor, hExact]

private theorem witness_in_old_frontier (t : ℕ) (ht : 20 ≤ t)
    (h50 : CommonRankMixedCentre.a t % 54 = 50) :
    AllDyadicPhysicalGates.gate (CommonRankMixedCentre.a t - 10) ∈
      HeightTwoWideFrontier.frontier (CommonRankMixedCentre.B t) := by
  let b := CommonRankMixedCentre.B t
  let e := CommonRankMixedCentre.a t
  let w := AllDyadicPhysicalGates.gate (e - 10)
  have hb_def : b = 2 ^ e - 12 := rfl
  have he_ge : 806 ≤ e := by dsimp [e, CommonRankMixedCentre.a]; omega
  have hsmall : 769 ≤ e - 10 := by omega
  have hpow_ge : 16 ≤ 2 ^ e :=
    show 2 ^ 4 ≤ 2 ^ e from Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
  have hb_add : b + 12 = 2 ^ e := by rw [hb_def]; omega
  have hsplit : 2 ^ e = 1024 * 2 ^ (e - 10) := by
    rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, ← pow_add, Nat.add_sub_of_le (by omega)]
  have hpp : 2 ^ 20 ≤ 2 ^ (e - 10) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
  have hw_def : w = 243 * 2 ^ (e - 10) - 1430 := rfl
  have hwide : b ≤ 8 * w := by omega
  have hbot : Bottom b := (MixedForwardWall.bounds t).1
  have hlim : IndependentParentEndpoints.horizon b ≤ e := (MixedForwardWall.bounds t).2.1
  obtain ⟨j, hj, hmin⟩ := IndependentParentEndpoints.attains b (IndependentParentEndpoints.horizon b)
  have hfloor : b ≤ 12 * shortcutStep^[j] b := by
    apply ExactGateReflection.bound (d := 12) (by decide)
    rw [hb_add]
    exact pow_dvd_pow 2 (hj.trans hlim)
  rw [hmin] at hfloor
  have hsize : IndependentParentEndpoints.least b (IndependentParentEndpoints.horizon b) ≤
      ReverseTypedFrontier.size b := le_max_left ..
  have hshort : w < 196609 * ReverseTypedFrontier.size b := by omega
  have hb_576 : b % 576 = 244 := by
    have h2_81 : (2 : ℕ) ^ e % 81 = 76 := by
      have h1 : (2 : ℕ) ^ 50 % 81 = 76 := by decide +kernel
      have h2 : (2 : ℕ) ^ 54 % 81 = 1 := by decide +kernel
      rw [show e = 50 + 54 * (e / 54) by omega, pow_add, pow_mul, Nat.mul_mod, h1,
        Nat.pow_mod, h2, one_pow]
      decide
    have h2_64 : (2 : ℕ) ^ e % 64 = 0 :=
      Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 6 ≤ e))
    rw [hb_def]; omega
  have hWb : W b = 81000 * b := price_row224_576 hb_576
  have henough : W b ≤ ExactEvenGatePrice.rate * w := by
    rw [hWb]
    have hrate := Nat.mul_le_mul_right w (by decide +kernel : 81000 * 8 ≤ ExactEvenGatePrice.rate)
    omega
  have htop := (ReverseTypedFrontier.short b).trans (IndependentParentFrontier.cap_le_top hbot)
  have hraw := EveryHeightThreeCut.old (b := b) (p := e - 10) hsmall henough (by
    change w < 196609 * ScaledOuterTrajectories.top b; omega)
  have hphase : w % 3456 = 2026 := AllDyadicPhysicalGates.phase _ hsmall
  have hrec := IndependentTypedFrontier.keep b w hraw (by omega)
  have hnamed : w ∈ MixedCurrentParentUnion.callbacks b :=
    MixedCurrentStrict.remaining hrec (by omega)
  have hnoBuy : ¬ MixedSecondGuardedCriterion.Buy W b w := by
    rintro ⟨heq, _, _⟩
    let k := MixedSecondGuardedCriterion.index w
    change 243 * 2 ^ (e - 10) - 1430 = 243 * 2 ^ (MixedSecondTrajectory.m k) - 1430 at heq
    have hl := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 16 ≤ e - 10)
    have hr := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (show 16 ≤ MixedSecondTrajectory.m k by unfold MixedSecondTrajectory.m; omega)
    have hsame : (2 : ℕ) ^ (e - 10) = 2 ^ (MixedSecondTrajectory.m k) := by omega
    have hclocks := Nat.pow_right_injective (by decide : (2 : ℕ) ≤ 2) hsame
    unfold MixedSecondTrajectory.m at hclocks
    omega
  have hguard := old_root_false_of_phase50 t ht h50
  simp only [HeightTwoWideFrontier.frontier, BoundedRepresentativePurchase.guarded,
    hguard, Bool.false_eq_true, ite_false]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hnamed, hnoBuy⟩, hshort⟩

/-- **Cofinal strictness of the single-donor bridge (Bridge 0):**
For every `u : ℕ`, `B = 2^(806 + 54*(4145828 + 5845851*u)) - 12` has a nonempty
`HeightTwoWideFrontier.frontier` and an empty new `frontier`. -/
theorem strict_bridge0 (u : ℕ) :
    let b := CommonRankMixedCentre.B (3392041 + 4782969 * u)
    (HeightTwoWideFrontier.frontier b).Nonempty ∧ frontier b = ∅ := by
  let t := 3392041 + 4782969 * u
  let b := CommonRankMixedCentre.B t
  have ha : CommonRankMixedCentre.a t = 806 + 54 * (425741 + 531441 * (7 + 11 * u)) := by
    dsimp [t, CommonRankMixedCentre.a]; ring
  have h50 : CommonRankMixedCentre.a t % 54 = 50 := by rw [ha]; omega
  constructor
  · exact ⟨_, witness_in_old_frontier t (by dsimp [t]; omega) h50⟩
  · have hcov : covered b = true := by
      let e := CommonRankMixedCentre.a t
      have he_eq : e = 806 + 54 * (425741 + 531441 * (7 + 11 * u)) := ha
      have h512 : 512 ∣ 2 ^ e := by
        rw [show (512 : ℕ) = 2 ^ 9 by norm_num]
        exact pow_dvd_pow 2 (by rw [he_eq]; omega)
      have hbase : (2 : ℕ) ^ 22990820 % 43046721 = 29473222 := by
        rw [← powMod_eq]; decide +kernel
      have hper : (2 : ℕ) ^ 28697814 % 43046721 = 1 := by
        rw [← powMod_eq]; decide +kernel
      have hpow : (2 : ℕ) ^ e % 43046721 = 29473222 := by
        have heq : e = 22990820 + 28697814 * (7 + 11 * u) := by rw [he_eq]; ring
        rw [heq, pow_add, pow_mul, Nat.mul_mod, hbase, Nat.pow_mod, hper, one_pow]
        decide
      have hcomb : (2 : ℕ) ^ e % 22039921152 = 19056123904 := by
        have hcop : Nat.Coprime 512 43046721 := by decide
        have hme := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨show 2 ^ e ≡ 19056123904 [MOD 512] by
             change 2 ^ e % 512 = 0; exact Nat.mod_eq_zero_of_dvd h512,
           show 2 ^ e ≡ 19056123904 [MOD 43046721] by
             change 2 ^ e % 43046721 = 29473222; exact hpow⟩
        simpa [Nat.ModEq] using hme
      have hbig : 2 ^ 35 ≤ 2 ^ e :=
        Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by rw [he_eq]; omega)
      unfold covered
      apply decide_eq_true
      left
      change 19056123892 ≤ 2 ^ e - 12 ∧ (2 ^ e - 12) % 22039921152 = 19056123892
      omega
    change frontier b = ∅
    simp [frontier, BoundedRepresentativePurchase.guarded, root, extra, hcov]

/-- **Cofinal strictness of the density-`1/59049` two-donor bridge (Bridge 1):**
For every `u : ℕ`, `B = 2^(806 + 54*(120191 + 649539*u)) - 12` has a nonempty
`HeightTwoWideFrontier.frontier` and an empty new `frontier`. -/
theorem strict_bridge1 (u : ℕ) :
    let b := CommonRankMixedCentre.B (98338 + 531441 * u)
    (HeightTwoWideFrontier.frontier b).Nonempty ∧ frontier b = ∅ := by
  let t := 98338 + 531441 * u
  let b := CommonRankMixedCentre.B t
  have ha : CommonRankMixedCentre.a t = 806 + 54 * (2093 + 59049 * (2 + 11 * u)) := by
    dsimp [t, CommonRankMixedCentre.a]; ring
  have h50 : CommonRankMixedCentre.a t % 54 = 50 := by rw [ha]; omega
  constructor
  · exact ⟨_, witness_in_old_frontier t (by dsimp [t]; omega) h50⟩
  · have hcov : covered b = true := by
      let e := CommonRankMixedCentre.a t
      have hb_def : b = 2 ^ e - 12 := rfl
      have he_eq : e = 806 + 54 * (2093 + 59049 * (2 + 11 * u)) := ha
      have hbig : 16 ≤ 2 ^ e :=
        show 2 ^ 4 ≤ 2 ^ e from Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by rw [he_eq]; omega)
      have hb_add : b + 12 = 2 ^ e := by rw [hb_def]; omega
      have hbase : (2 : ℕ) ^ 113828 % 4782969 = 4074133 := by
        rw [← powMod_eq]; decide +kernel
      have hper : (2 : ℕ) ^ 3188646 % 4782969 = 1 := by
        rw [← powMod_eq]; decide +kernel
      have hpow : (2 : ℕ) ^ e % 4782969 = 4074133 := by
        have heq : e = 113828 + 3188646 * (2 + 11 * u) := by rw [he_eq]; ring
        rw [heq, pow_add, pow_mul, Nat.mul_mod, hbase, Nat.pow_mod, hper, one_pow]
        decide
      unfold covered
      simp only [hb_add, v2_two_pow, Nat.div_self (Nat.two_pow_pos e)]
      apply decide_eq_true
      right; right; right
      refine ⟨by rw [he_eq]; omega, by rw [he_eq]; omega, by decide, hpow⟩
    change frontier b = ∅
    simp [frontier, BoundedRepresentativePurchase.guarded, root, extra, hcov]

#print axioms bridge0_pay
#print axioms bridge0_pure_family
#print axioms bridge1_pay
#print axioms bridge1_pure_family
#print axioms bridge3_pay
#print axioms bridge4_pay
#print axioms criterion
#print axioms collatz_iff_remaining
#print axioms open_steps_iff_remaining
#print axioms strict_bridge0
#print axioms strict_bridge1

end CollatzConjecture.MixedSignedDonorBridge
