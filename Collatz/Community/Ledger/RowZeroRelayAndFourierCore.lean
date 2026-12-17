import Mathlib
import Collatz.Community.Ledger.OriginalRowZeroInheritedCallback

/-!
# Off-ray row-0 relay class 881 mod 3^7, single-condition descent, and Fourier/free-block core

Supports part `think-4d937540dac3` ("Prove a share of row-0 S with Step through relay classes"):
1. **Off-ray relay class 881 (`a ≡ 881 mod 3^7`, `i = 12, o = 8`, n-21e6d16362):**
   For `B881 s = 126874 + 314928 * s` and `c881 s = 118810 + 294912 * s`:
   - `relay881_meeting`: `shortcutStep^[12] (4 * c881 s - 1) = 6 * B881 s - 1`.
   - `relay881_upper_sync`: `shortcutStep^[j] (9 * B881 s - 1) = shortcutStep^[j + 11] (9 * c881 s - 1)`
     (the exact relay-arm reduction showing `(c(B), 9B-1)` reduces identically to `(c, 9c-1)`).
   - `relay881_prefix_live`: `4 * c881 s - 1 ≤ shortcutStep^[k] (4 * c881 s - 1)` for all `k ≤ 12`.
   - `relay881_inherited_live`: row-0 liveness at `B881 s` implies row-0 liveness at `c881 s` and
     `TriplingMersenneSupport.S (c881 s)`.
   - `relay881_callback`: row-0 liveness at `B881 s` plus `Affordable (B881 s) (B881 s)` and
     `Affordable (B881 s) (c881 s)` gives `Q P (B881 s)` (`Step` at `B881 s`).
2. **Single-inequality descent certificate (strengthening n-9cdc01b188 Theorem 2):**
   - `shortcutIterate_lt_pow_three`: `x < 2^t → shortcutStep^[t] x < 3^(shortcutOddCount t x)`.
   - `descent_of_slope`: `X ≤ B → 2^t ≤ B → 2 * K * 3^(shortcutOddCount t X) ≤ 2^t → K * shortcutStep^[t] X ≤ B`.
3. **Exact algebraic core of prefix-conditioned ternary equidistribution (E):**
   - `fourier_freq_reduction`: writing `b * 2^Λ = 3^M * s0 + r` with `0 < |r| < 3^M`,
     `3^M * (s0 + j) ≡ 3^M * j - r [ZMOD 2^Λ]` and `3^M * j - r ≠ 0`.
   - `free_block_ballot`: both `1110` and `1101` preserve `2^k ≤ 3^(o_k)` at every step `1..4`.
   - `free_block_conditional_share`: for any monotone continuation count `C` with
     `C (o + 4) ≤ 8 * C (o + 3)`, the two free blocks carry at least `2/23` of all 16 length-4 blocks.
   - `black_run_exact`: `a ≤ 4 → |r1| * 128 < 2^e → |r0| * 128 < 16 * 2^e → (2^e : ℤ) ∣ 3^a * r1 - r0 → 3^a * r1 = r0`.
-/

namespace CollatzConjecture.RowZeroRelayAndFourierCore

open Function
open TriplingOneFamilySparseRequests (drops)
open TriplingMersenneSupport (S)
open OriginalTwoDonorInterval (Affordable)
open OriginalParentReturnWords (Meet)
open OriginalSinglePairReduction (upper Q Invariant)
open OneFamilyChainEndToEnd (V)
open OriginalRowZeroInheritedCallback
  (inherited affordable_step rowSource source_upper row_zero row_callback direct_upper affordable_of_forward)

local notation "T" => shortcutStep

/-- Parent on the smallest off-ray relay class `a ≡ 881 (mod 3^7)`. -/
def B881 (s : ℕ) : ℕ := 126874 + 314928 * s

/-- Relay gate `c < B` on class `881 (mod 3^7)`. -/
def c881 (s : ℕ) : ℕ := 118810 + 294912 * s

theorem relay881_basics (s : ℕ) :
    154 ≤ B881 s ∧ 154 ≤ c881 s ∧ B881 s % 144 = 10 ∧ c881 s % 144 = 10 ∧
      c881 s < B881 s ∧ 0 < c881 s ∧ c881 s % 9 = 1 := by
  unfold B881 c881
  omega

private theorem step_even {n : ℕ} (h : n % 2 = 0) : T n = n / 2 := by
  unfold shortcutStep
  split_ifs with hn
  · rfl
  · exfalso; exact hn (Nat.even_iff.mpr h)

private theorem step_odd {n : ℕ} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  split_ifs with hn
  · rw [Nat.even_iff] at hn; omega
  · rfl

private theorem c881_step0 (s : ℕ) :
    T^[0] (rowSource (c881 s)) = 475239 + 1179648 * s := by
  unfold rowSource c881; simp; omega

private theorem c881_step1 (s : ℕ) :
    T^[1] (rowSource (c881 s)) = 712859 + 1769472 * s := by
  rw [iterate_succ_apply', c881_step0, step_odd (by omega)]; omega

private theorem c881_step2 (s : ℕ) :
    T^[2] (rowSource (c881 s)) = 1069289 + 2654208 * s := by
  rw [iterate_succ_apply', c881_step1, step_odd (by omega)]; omega

private theorem c881_step3 (s : ℕ) :
    T^[3] (rowSource (c881 s)) = 1603934 + 3981312 * s := by
  rw [iterate_succ_apply', c881_step2, step_odd (by omega)]; omega

private theorem c881_step4 (s : ℕ) :
    T^[4] (rowSource (c881 s)) = 801967 + 1990656 * s := by
  rw [iterate_succ_apply', c881_step3, step_even (by omega)]; omega

private theorem c881_step5 (s : ℕ) :
    T^[5] (rowSource (c881 s)) = 1202951 + 2985984 * s := by
  rw [iterate_succ_apply', c881_step4, step_odd (by omega)]; omega

private theorem c881_step6 (s : ℕ) :
    T^[6] (rowSource (c881 s)) = 1804427 + 4478976 * s := by
  rw [iterate_succ_apply', c881_step5, step_odd (by omega)]; omega

private theorem c881_step7 (s : ℕ) :
    T^[7] (rowSource (c881 s)) = 2706641 + 6718464 * s := by
  rw [iterate_succ_apply', c881_step6, step_odd (by omega)]; omega

private theorem c881_step8 (s : ℕ) :
    T^[8] (rowSource (c881 s)) = 4059962 + 10077696 * s := by
  rw [iterate_succ_apply', c881_step7, step_odd (by omega)]; omega

private theorem c881_step9 (s : ℕ) :
    T^[9] (rowSource (c881 s)) = 2029981 + 5038848 * s := by
  rw [iterate_succ_apply', c881_step8, step_even (by omega)]; omega

private theorem c881_step10 (s : ℕ) :
    T^[10] (rowSource (c881 s)) = 3044972 + 7558272 * s := by
  rw [iterate_succ_apply', c881_step9, step_odd (by omega)]; omega

private theorem c881_step11 (s : ℕ) :
    T^[11] (rowSource (c881 s)) = 1522486 + 3779136 * s := by
  rw [iterate_succ_apply', c881_step10, step_even (by omega)]; omega

private theorem c881_step12 (s : ℕ) :
    T^[12] (rowSource (c881 s)) = 761243 + 1889568 * s := by
  rw [iterate_succ_apply', c881_step11, step_even (by omega)]; omega

theorem relay881_meeting (s : ℕ) :
    T^[12] (rowSource (c881 s)) = T^[1] (rowSource (B881 s)) := by
  rw [c881_step12]
  have h1 : T^[1] (rowSource (B881 s)) = T (rowSource (B881 s)) := rfl
  rw [h1]
  unfold rowSource B881
  rw [step_odd (by omega)]
  omega

/-- Exact upper-arm synchronization: `T^j(9B - 1) = T^(j+11)(9c - 1)`. -/
theorem relay881_upper_sync (s j : ℕ) :
    T^[j] (upper (B881 s)) = T^[j + 11] (upper (c881 s)) := by
  have h0 : T^[11] (upper (c881 s)) = upper (B881 s) :=
    direct_upper (by omega : 1 ≤ 12) (relay881_meeting s)
  rw [← h0, ← iterate_add_apply]

theorem relay881_prefix_live (s : ℕ) :
    ∀ i ≤ 12, rowSource (c881 s) ≤ T^[i] (rowSource (c881 s)) := by
  intro i hi
  have hstart : rowSource (c881 s) = 475239 + 1179648 * s := by unfold rowSource c881; omega
  conv_lhs => rw [hstart]
  interval_cases i
  · rw [c881_step0]
  · rw [c881_step1]; omega
  · rw [c881_step2]; omega
  · rw [c881_step3]; omega
  · rw [c881_step4]; omega
  · rw [c881_step5]; omega
  · rw [c881_step6]; omega
  · rw [c881_step7]; omega
  · rw [c881_step8]; omega
  · rw [c881_step9]; omega
  · rw [c881_step10]; omega
  · rw [c881_step11]; omega
  · rw [c881_step12]; omega

private theorem relay881_horizon (s : ℕ) :
    1 + (rowSource (c881 s)).size ≤ 12 + (rowSource (B881 s)).size := by
  have hlt : rowSource (c881 s) ≤ rowSource (B881 s) := by
    unfold rowSource B881 c881; omega
  have hsz : (rowSource (c881 s)).size ≤ (rowSource (B881 s)).size :=
    Nat.size_le_size hlt
  omega

theorem relay881_inherited (s : ℕ)
    (liveB : drops (rowSource (B881 s)) (rowSource (B881 s)).size (rowSource (B881 s)) = false) :
    drops (rowSource (c881 s)) (rowSource (c881 s)).size (rowSource (c881 s)) = false ∧
      S (B881 s) ∧ S (c881 s) ∧ Meet (upper (c881 s)) (upper (B881 s)) := by
  have hb := relay881_basics s
  exact row_zero hb.2.1 hb.2.2.2.2.1 hb.2.2.1 hb.2.2.2.1 liveB
    (relay881_meeting s) (relay881_prefix_live s) (relay881_horizon s)

/-- **Off-ray relay callback on class 881**: row-0 liveness at `B881 s` plus affordability of both
lower arms (`B881 s` and `c881 s`) discharges `Q P (B881 s)` at the original sparse rank `V`. -/
theorem relay881_callback (s : ℕ)
    (liveB : drops (rowSource (B881 s)) (rowSource (B881 s)).size (rowSource (B881 s)) = false)
    (parentCash : Affordable (B881 s) (B881 s))
    (childCash : Affordable (B881 s) (c881 s))
    {P : ℕ → Prop} (inv : Invariant P)
    (below : TriplingAgreementBelowWith V P (B881 s)) :
    Q P (B881 s) := by
  have hb := relay881_basics s
  exact row_callback hb.2.1 hb.2.2.2.2.1 hb.2.2.1 hb.2.2.2.1 liveB
    (relay881_meeting s) (relay881_prefix_live s) (relay881_horizon s)
    childCash parentCash inv below

/-! ### Part 2: Single-inequality descent certificate (strengthening n-9cdc01b188 Theorem 2) -/

private theorem step_pos_of_pos {x : ℕ} (hx : 0 < x) : 0 < T x := by
  unfold shortcutStep
  split_ifs with hev
  · rw [Nat.even_iff] at hev; omega
  · omega

private theorem iterate_pos_of_pos {x : ℕ} (hx : 0 < x) : ∀ t, 0 < T^[t] x
  | 0 => hx
  | t + 1 => by rw [iterate_succ_apply']; exact step_pos_of_pos (iterate_pos_of_pos hx t)

/-- Odd-step count in the first `t` shortcut steps from `x`. -/
def oddSteps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, x => (if x % 2 = 1 then 1 else 0) + oddSteps t (T x)

private theorem oddSteps_succ_right (t x : ℕ) :
    oddSteps (t + 1) x = oddSteps t x + (if T^[t] x % 2 = 1 then 1 else 0) := by
  induction t generalizing x with
  | zero => simp [oddSteps]; split_ifs <;> simp_all
  | succ t ih =>
    change (if x % 2 = 1 then 1 else 0) + oddSteps (t + 1) (T x) =
      ((if x % 2 = 1 then 1 else 0) + oddSteps t (T x)) + (if T^[t + 1] x % 2 = 1 then 1 else 0)
    rw [ih (T x), iterate_succ_apply]
    omega

private theorem shortcut_add_pow_and_odd :
    ∀ t x q : ℕ,
      T^[t] (x + 2 ^ t * q) = T^[t] x + 3 ^ oddSteps t x * q ∧
      oddSteps t (x + 2 ^ t * q) = oddSteps t x
  | 0, x, q => by simp [oddSteps]
  | t + 1, x, q => by
    have hpow : 2 ^ (t + 1) * q = 2 * (2 ^ t * q) := by ring
    have hpar : (x + 2 ^ (t + 1) * q) % 2 = x % 2 := by rw [hpow]; omega
    by_cases hx : x % 2 = 0
    · have h1 : T (x + 2 ^ (t + 1) * q) = T x + 2 ^ t * q := by
        rw [step_even (by omega), step_even hx, hpow]; omega
      obtain ⟨ih1, ih2⟩ := shortcut_add_pow_and_odd t (T x) q
      refine ⟨?_, ?_⟩
      · rw [iterate_succ_apply, iterate_succ_apply, h1, ih1]
        simp [oddSteps, hx]
      · simp only [oddSteps, hpar, hx]
        rw [h1, ih2]
    · have hx1 : x % 2 = 1 := by omega
      have h1 : T (x + 2 ^ (t + 1) * q) = T x + 2 ^ t * (3 * q) := by
        rw [step_odd (by omega), step_odd hx1]
        have h3 : 3 * (x + 2 ^ (t + 1) * q) + 1 = (3 * x + 1) + 2 * (2 ^ t * (3 * q)) := by ring
        rw [h3, Nat.add_mul_div_left _ _ (by decide)]
      obtain ⟨ih1, ih2⟩ := shortcut_add_pow_and_odd t (T x) (3 * q)
      refine ⟨?_, ?_⟩
      · rw [iterate_succ_apply, iterate_succ_apply, h1, ih1]
        simp only [oddSteps, hx1, ite_true]
        rw [pow_add, pow_one]; ring
      · simp only [oddSteps, hpar, hx1]
        rw [h1, ih2]

theorem shortcutIterate_lt_pow_three :
    ∀ t x : ℕ, x < 2 ^ t → T^[t] x < 3 ^ oddSteps t x
  | 0, x, hx => by
    have : x = 0 := by omega
    subst this; simp [oddSteps]
  | t + 1, x, hx => by
    have hsplit : x = x % 2 ^ t + 2 ^ t * (x / 2 ^ t) := (Nat.mod_add_div x (2 ^ t)).symm
    have hq : x / 2 ^ t ≤ 1 := by
      have hlt2 : x / 2 ^ t < 2 := Nat.div_lt_of_lt_mul (by rw [pow_succ'] at hx; omega)
      omega
    have hmod_lt : x % 2 ^ t < 2 ^ t := Nat.mod_lt x (by positivity)
    have ih := shortcutIterate_lt_pow_three t (x % 2 ^ t) hmod_lt
    obtain ⟨hiter, hodd_eq⟩ := shortcut_add_pow_and_odd t (x % 2 ^ t) (x / 2 ^ t)
    rw [← hsplit] at hiter hodd_eq
    have hbound : T^[t] x < 2 * 3 ^ oddSteps t x := by
      rw [hiter, hodd_eq]
      have hpos : 0 < 3 ^ oddSteps t (x % 2 ^ t) := by positivity
      nlinarith
    rw [iterate_succ_apply', oddSteps_succ_right]
    by_cases hpar : T^[t] x % 2 = 0
    · rw [step_even hpar]
      have hne : ¬ (T^[t] x % 2 = 1) := by omega
      simp [hne]; omega
    · have hp1 : T^[t] x % 2 = 1 := by omega
      rw [step_odd hp1]
      simp only [hp1, ite_true, pow_succ]
      omega

/-- Single-inequality descent certificate: `2 * K * 3^(oddSteps t X) ≤ 2^t` alone implies
`K * T^[t] X ≤ B` for every `X ≤ B` with `2^t ≤ B`. -/
theorem descent_of_slope {K B X t : ℕ} (hXB : X ≤ B) (hB : 2 ^ t ≤ B)
    (hslope : 2 * K * 3 ^ oddSteps t X ≤ 2 ^ t) :
    K * T^[t] X ≤ B := by
  have hsplit : X = X % 2 ^ t + 2 ^ t * (X / 2 ^ t) := (Nat.mod_add_div X (2 ^ t)).symm
  obtain ⟨hiter, hodd_eq⟩ := shortcut_add_pow_and_odd t (X % 2 ^ t) (X / 2 ^ t)
  rw [← hsplit] at hiter hodd_eq
  have hlt := shortcutIterate_lt_pow_three t (X % 2 ^ t) (Nat.mod_lt X (by positivity))
  rw [← hodd_eq] at hlt hiter
  have h1 : 2 * (K * T^[t] (X % 2 ^ t)) ≤ 2 ^ t := by nlinarith
  have h2 : 2 * (K * (3 ^ oddSteps t X * (X / 2 ^ t))) ≤ 2 ^ t * (X / 2 ^ t) := by
    calc 2 * (K * (3 ^ oddSteps t X * (X / 2 ^ t)))
        = (2 * K * 3 ^ oddSteps t X) * (X / 2 ^ t) := by ring
      _ ≤ 2 ^ t * (X / 2 ^ t) := Nat.mul_le_mul_right _ hslope
  have hq : 2 ^ t * (X / 2 ^ t) ≤ B := by omega
  rw [hiter, Nat.mul_add]
  omega

/-- Single-inequality slope certificate directly gives `Affordable B X` at `K = 196609`. -/
theorem affordable_of_slope {B X t : ℕ} (hXpos : 0 < X) (hXB : X ≤ B) (hB : 2 ^ t ≤ B)
    (hslope : 2 * 196609 * 3 ^ oddSteps t X ≤ 2 ^ t) :
    Affordable B X :=
  affordable_of_forward rfl (iterate_pos_of_pos hXpos t) (descent_of_slope hXB hB hslope)

/-- Complete class-881 Step from two single-inequality lower-arm slope certificates. -/
theorem relay881_callback_of_slopes (s tB tC : ℕ)
    (liveB : drops (rowSource (B881 s)) (rowSource (B881 s)).size (rowSource (B881 s)) = false)
    (hB1 : 2 ^ tB ≤ B881 s) (hB2 : 2 ^ tC ≤ B881 s)
    (hslopeB : 2 * 196609 * 3 ^ oddSteps tB (B881 s) ≤ 2 ^ tB)
    (hslopeC : 2 * 196609 * 3 ^ oddSteps tC (c881 s) ≤ 2 ^ tC)
    {P : ℕ → Prop} (inv : Invariant P)
    (below : TriplingAgreementBelowWith V P (B881 s)) :
    Q P (B881 s) := by
  have hb := relay881_basics s
  have cashB : Affordable (B881 s) (B881 s) :=
    affordable_of_slope (by omega) le_rfl hB1 hslopeB
  have cashC : Affordable (B881 s) (c881 s) :=
    affordable_of_slope hb.2.2.2.2.2.1 hb.2.2.2.2.1.le hB2 hslopeC
  exact relay881_callback s liveB cashB cashC inv below

/-! ### Part 3: Exact algebraic core of prefix-conditioned ternary equidistribution (E) -/

/-- Exact 2-adic frequency congruence for `e(b * n / 3^M)` on `[2^(Λ-1), 2^Λ)`:
if `b * 2^Λ = 3^M * s0 + r` with `0 < |r| < 3^M`, then `3^M * (s0 + j) ≡ 3^M * j - r [ZMOD 2^Λ]`
and `u = 3^M * j - r ≠ 0`. -/
theorem fourier_freq_reduction (Λ M b s0 : ℕ) (r j : ℤ)
    (hdiv : (b : ℤ) * (2 : ℤ) ^ Λ = (3 : ℤ) ^ M * s0 + r)
    (hr0 : r ≠ 0) (hrlt : |r| < (3 : ℤ) ^ M) :
    (3 : ℤ) ^ M * ((s0 : ℤ) + j) ≡ (3 : ℤ) ^ M * j - r [ZMOD (2 : ℤ) ^ Λ] ∧
      (3 : ℤ) ^ M * j - r ≠ 0 := by
  constructor
  · rw [Int.modEq_iff_dvd]
    refine ⟨-(b : ℤ), ?_⟩
    linarith
  · intro hzero
    have heq : r = (3 : ℤ) ^ M * j := by linarith
    rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (3 : ℤ) ^ M)] at hrlt
    have hj : |j| < 1 := by nlinarith [show (0 : ℤ) < (3 : ℤ) ^ M by positivity]
    have hj0 : j = 0 := by have := abs_lt.mp hj; omega
    rw [hj0, mul_zero] at heq
    exact hr0 heq

/-- Both free length-4 blocks `1110` and `1101` preserve the ballot inequality `2^k ≤ 3^o`
at every intermediate position `1, 2, 3, 4`. -/
theorem free_block_ballot {j o : ℕ} (h : 2 ^ j ≤ 3 ^ o) :
    (2 ^ (j + 1) ≤ 3 ^ (o + 1) ∧ 2 ^ (j + 2) ≤ 3 ^ (o + 2) ∧
      2 ^ (j + 3) ≤ 3 ^ (o + 3) ∧ 2 ^ (j + 4) ≤ 3 ^ (o + 3)) ∧
    (2 ^ (j + 1) ≤ 3 ^ (o + 1) ∧ 2 ^ (j + 2) ≤ 3 ^ (o + 2) ∧
      2 ^ (j + 3) ≤ 3 ^ (o + 2) ∧ 2 ^ (j + 4) ≤ 3 ^ (o + 3)) := by
  have h1 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have h2 : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
  have h3 : 2 ^ (j + 3) = 8 * 2 ^ j := by ring
  have h4 : 2 ^ (j + 4) = 16 * 2 ^ j := by ring
  have g1 : 3 ^ (o + 1) = 3 * 3 ^ o := by ring
  have g2 : 3 ^ (o + 2) = 9 * 3 ^ o := by ring
  have g3 : 3 ^ (o + 3) = 27 * 3 ^ o := by ring
  omega

/-- Conditional free-block share `≥ 2/23` (sharpening `1/64` in n-da854fcc76). -/
theorem free_block_conditional_share (C : ℕ → ℕ) (o : ℕ)
    (hmono : ∀ a b, a ≤ b → C a ≤ C b)
    (hstep : C (o + 4) ≤ 8 * C (o + 3)) :
    2 * (C o + 4 * C (o + 1) + 6 * C (o + 2) + 4 * C (o + 3) + C (o + 4)) ≤
      23 * (2 * C (o + 3)) := by
  have h0 := hmono o (o + 3) (by omega)
  have h1 := hmono (o + 1) (o + 3) (by omega)
  have h2 := hmono (o + 2) (o + 3) (by omega)
  omega

/-- Exact consecutive black-block equation (`3^a * r1 = r0` in `ℤ`) under threshold `1/128`. -/
theorem black_run_exact {a e : ℕ} {r0 r1 : ℤ}
    (ha : a ≤ 4)
    (h1 : |r1| * 128 < (2 : ℤ) ^ e)
    (h0 : |r0| * 128 < 16 * (2 : ℤ) ^ e)
    (hdvd : (2 : ℤ) ^ e ∣ (3 : ℤ) ^ a * r1 - r0) :
    (3 : ℤ) ^ a * r1 = r0 := by
  have h3a : (3 : ℤ) ^ a ≤ 81 := by
    have : (3 : ℤ) ^ a ≤ (3 : ℤ) ^ 4 := pow_le_pow_right₀ (by norm_num) ha
    norm_num at this; exact this
  have h3pos : (0 : ℤ) ≤ (3 : ℤ) ^ a := by positivity
  have habs : |(3 : ℤ) ^ a * r1 - r0| < (2 : ℤ) ^ e := by
    have htri : |(3 : ℤ) ^ a * r1 - r0| ≤ (3 : ℤ) ^ a * |r1| + |r0| := by
      calc |(3 : ℤ) ^ a * r1 - r0| ≤ |(3 : ℤ) ^ a * r1| + |r0| := abs_sub _ _
        _ = (3 : ℤ) ^ a * |r1| + |r0| := by rw [abs_mul, abs_of_nonneg h3pos]
    have h81 : (3 : ℤ) ^ a * |r1| ≤ 81 * |r1| :=
      mul_le_mul_of_nonneg_right h3a (abs_nonneg r1)
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ e := by positivity
    linarith
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k = 0 := by
    by_contra hne
    have hkabs : 1 ≤ |k| := Int.one_le_abs hne
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ e := by positivity
    have : (2 : ℤ) ^ e ≤ |(3 : ℤ) ^ a * r1 - r0| := by
      rw [hk, abs_mul, abs_of_pos h2pos]
      nlinarith
    linarith
  rw [hk0, mul_zero] at hk
  linarith

end CollatzConjecture.RowZeroRelayAndFourierCore

#print axioms CollatzConjecture.RowZeroRelayAndFourierCore.relay881_callback
#print axioms CollatzConjecture.RowZeroRelayAndFourierCore.relay881_callback_of_slopes
#print axioms CollatzConjecture.RowZeroRelayAndFourierCore.relay881_upper_sync
#print axioms CollatzConjecture.RowZeroRelayAndFourierCore.descent_of_slope
#print axioms CollatzConjecture.RowZeroRelayAndFourierCore.fourier_freq_reduction
#print axioms CollatzConjecture.RowZeroRelayAndFourierCore.free_block_conditional_share
#print axioms CollatzConjecture.RowZeroRelayAndFourierCore.black_run_exact
