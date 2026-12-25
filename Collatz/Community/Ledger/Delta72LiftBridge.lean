import Collatz.Community.Ledger.Delta72Interface
import Collatz.Community.Ledger.Delta72LiftCore
import Collatz.Community.Ledger.ShortcutBasics

namespace CollatzConjecture.Delta72LiftBridge

open Function
open Delta72Interface (B Y)

/-!
# The native Delta72 receiver on every lock class

Chart (`Delta72Interface`): `Y v = 2416530168341 + 3 ^ 26 v`, `B v = 31006714834 + 32614907904 v`,
and `2 ^ 27 Y v = 3 ^ 21 B v + 9847035946` (`two_pow_mul_Y`). For a center `z` and a date `H`, the
*cone class* is `2 ^ H ∣ Y v + z`; it is one class mod `2 ^ H` (`exists_unique_cone`). On it the
odd count of `Y v` over the first `H` steps is the odd count `J = negOddCount H z` of the
conjugate map `u ↦ u / 2, (3 u − 1) / 2` from `z` (`cone_oddCount`).

For every base `v0` of the cone class (no prescribed representative is needed), the unique lift
`v = v0 + 6 ^ H m`, `m < 2 ^ t`, with `t` even steps after date `H` reaches the receiver
`T^(H + t) (Y v) < B v` as soon as `3 ^ J (3 ^ 21 + 1) ≤ 2 ^ (H + t + 27)`, and every member of
the class with a receiver at `H + s` has this condition at `t = s + 1`. For the six centers on the
`17`-cycle, `7 H ≤ 11 J + 34` and `11 J ≤ 7 H + 7` (both attained), so the least receiver clock is
`H + δ H + O(1)` with `δ = (7/11) log₂ 3 − 1 ≈ 0.00861`; for `112` (the `7`-cycle) it is
`H + δ' H + O(1)` with `δ' = (2/3) log₂ 3 − 1 ≈ 0.0566`. The price is
`log₂ B v ≤ H log₂ 6 + t + 36.5`.

## Main statements
* `native_receiver_at`: a given base `v0` (e.g. the prescribed representative), exact condition.
* `lockCond_of_receiver`: the exact condition is necessary up to one step on the cone class.
* `native_receiver`, `native_receiver_112`: any member `c` of the cone class, uniform clock;
  `native_receiver_real`, `native_receiver_112_real`: the same for `t ≥ δ H + 8`, `t ≥ δ' H + 7`.
* `receiver_clock_lower_real`, `receiver_clock_lower_112_real`: no clock `n ≥ H` on the cone
  class has `n − H ≤ δ H + 1` (resp. `δ' H + 1`).
* `clock_upper_attained`, `clock_lower_attained`: both uniform clocks are attained within two
  steps on infinitely many dates (`z = 68`, `H ≡ 10`, and `z = 496`, `H ≡ 8` mod `11`).
* `center_bounds`, `center112_bounds`: the two-sided bounds on `J`, with witnesses.
* `gate_lift`: a property of `v` mod `6 ^ G` persists along every lift with `G ≤ H`.

## Status
* The receiver is the one-arm descent of `Delta72Interface.receiver_B`: `9 B v − 1` meets some
  `r ≤ B v`. As n-76f97d6257 (1) explains, this is not a disjunct of `Row314CommonRank.Paid`.
  `Paid` at the lifted buyer follows from `Delta72Interface.paid_B_of_crossed` once a crossed
  witness is supplied; no such witness is constructed here.
* `τ (O v) = O v` is not proved here; `gate_lift` transfers it along the lift when it is decided
  by a finite congruence gate, as n-76f97d6257 (2) states for the known centers.
* The lifted buyer is not the prescribed representative `v_H(z)`, so the Row314 callbacks at the
  prescribed buyers stay open (n-76f97d6257 (3)).
* The additive constants `8`, `7`, `+ 1` and `36.5` are explicit but not optimized.

The lift bridge and its clocks `1.009 H`, `1.057 H` are from n-3441d99a1b (@tcejvan19); the cone
class `Y ≡ −68 mod 2 ^ H` is from n-f56f758921; the interface verdict is n-76f97d6257
(@jackrichardson). Uses `Delta72Interface` and `Delta72LiftCore`.
-/

/-! ## 1. Even runs, the affine window and the general post-lock lift -/

/-- `t` consecutive even steps from `y` happen exactly when `2 ^ t ∣ y`. -/
theorem even_run_iff_dvd (t : ℕ) :
    ∀ y : ℕ, (∀ i < t, Even (shortcutStep^[i] y)) ↔ 2 ^ t ∣ y := by
  induction t with
  | zero => intro y; simp
  | succ t ih =>
    intro y
    constructor
    · intro h
      have h0 : y % 2 = 0 := Nat.even_iff.mp (by simpa using h 0 (Nat.succ_pos t))
      have hs : 2 * shortcutStep y = y := two_mul_shortcutStep_of_mod_two_eq_zero h0
      have hk : 2 ^ t ∣ shortcutStep y := by
        apply (ih _).mp
        intro i hi
        have := h (i + 1) (by omega)
        rwa [iterate_succ_apply] at this
      obtain ⟨q, hq⟩ := hk
      exact ⟨q, by rw [← hs, hq, pow_succ]; ring⟩
    · rintro ⟨q, rfl⟩
      have e : 2 ^ (t + 1) * q = 2 * (2 ^ t * q) := by ring
      intro i hi
      rcases i with _ | j
      · exact ⟨2 ^ t * q, by rw [iterate_zero_apply, e]; ring⟩
      · rw [iterate_succ_apply, e, shortcutStep_two_mul]
        exact ((ih _).mpr (dvd_mul_right _ _)) j (by omega)

/-- The lower end of the affine window: an odd step multiplies by at least `3/2`, an even one by
exactly `1/2`, so `3 ^ J y ≤ 2 ^ k T^k y` with `J` the odd count. Equality holds for `y = 0`. -/
theorem three_pow_oddCount_mul_le (k : ℕ) :
    ∀ y : ℕ, 3 ^ shortcutOddCount k y * y ≤ 2 ^ k * shortcutStep^[k] y := by
  induction k with
  | zero => intro y; show 3 ^ 0 * y ≤ 2 ^ 0 * y; simp
  | succ k ih =>
    intro y
    have h := ih (shortcutStep y)
    rw [shortcutOddCount_succ_mod, iterate_succ_apply, pow_add 3, pow_succ 2 k]
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy
    · have h2 := two_mul_shortcutStep_of_mod_two_eq_zero hy
      rw [hy, pow_zero, mul_one]
      calc 3 ^ shortcutOddCount k (shortcutStep y) * y
          = 2 * (3 ^ shortcutOddCount k (shortcutStep y) * shortcutStep y) := by
            rw [mul_left_comm 2, h2]
        _ ≤ 2 * (2 ^ k * shortcutStep^[k] (shortcutStep y)) := Nat.mul_le_mul_left _ h
        _ = 2 ^ k * 2 * shortcutStep^[k] (shortcutStep y) := by ring
    · have h2 := two_mul_shortcutStep_of_mod_two_eq_one hy
      rw [hy, pow_one]
      calc 3 ^ shortcutOddCount k (shortcutStep y) * 3 * y
          ≤ 3 ^ shortcutOddCount k (shortcutStep y) * (2 * shortcutStep y) := by
            rw [mul_assoc, h2]; exact Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (3 ^ shortcutOddCount k (shortcutStep y) * shortcutStep y) := by ring
        _ ≤ 2 * (2 ^ k * shortcutStep^[k] (shortcutStep y)) := Nat.mul_le_mul_left _ h
        _ = 2 ^ k * 2 * shortcutStep^[k] (shortcutStep y) := by ring

/-- The upper end of the affine window: `2 ^ k (T^k y + 1) ≤ 3 ^ J (y + 2 ^ k)`. Equality holds
for `k = 0` and along every halving run `y = 2 ^ k n`. -/
theorem two_pow_mul_iterate_add_one_le (k : ℕ) :
    ∀ y : ℕ, 2 ^ k * (shortcutStep^[k] y + 1) ≤ 3 ^ shortcutOddCount k y * (y + 2 ^ k) := by
  induction k with
  | zero => intro y; show 2 ^ 0 * (y + 1) ≤ 3 ^ 0 * (y + 2 ^ 0); simp
  | succ k ih =>
    intro y
    have h := ih (shortcutStep y)
    rw [shortcutOddCount_succ_mod, iterate_succ_apply, pow_add 3, pow_succ 2 k]
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy
    · have h2 := two_mul_shortcutStep_of_mod_two_eq_zero hy
      rw [hy, pow_zero, mul_one]
      calc 2 ^ k * 2 * (shortcutStep^[k] (shortcutStep y) + 1)
          = 2 * (2 ^ k * (shortcutStep^[k] (shortcutStep y) + 1)) := by ring
        _ ≤ 2 * (3 ^ shortcutOddCount k (shortcutStep y) * (shortcutStep y + 2 ^ k)) :=
            Nat.mul_le_mul_left _ h
        _ = 3 ^ shortcutOddCount k (shortcutStep y) * (2 * shortcutStep y + 2 ^ k * 2) := by
            ring
        _ = 3 ^ shortcutOddCount k (shortcutStep y) * (y + 2 ^ k * 2) := by rw [h2]
    · have h2 := two_mul_shortcutStep_of_mod_two_eq_one hy
      rw [hy, pow_one]
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      calc 2 ^ k * 2 * (shortcutStep^[k] (shortcutStep y) + 1)
          = 2 * (2 ^ k * (shortcutStep^[k] (shortcutStep y) + 1)) := by ring
        _ ≤ 2 * (3 ^ shortcutOddCount k (shortcutStep y) * (shortcutStep y + 2 ^ k)) :=
            Nat.mul_le_mul_left _ h
        _ = 3 ^ shortcutOddCount k (shortcutStep y) * (2 * shortcutStep y + 2 ^ k * 2) := by
            ring
        _ = 3 ^ shortcutOddCount k (shortcutStep y) * (3 * y + 1 + 2 ^ k * 2) := by rw [h2]
        _ ≤ 3 ^ shortcutOddCount k (shortcutStep y) * (3 * (y + 2 ^ k * 2)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 3 ^ shortcutOddCount k (shortcutStep y) * 3 * (y + 2 ^ k * 2) := by ring

/-- **The post-lock lift, for every start.** Fix a start `x`, a lock length `H`, an odd stride
cofactor `L` and a run length `t`. Exactly one `m < 2 ^ t` makes the `t` steps after date `H` from
`x + 2 ^ H L m` all even (`even_run_iff_dvd`). -/
theorem exists_unique_lift (x H t : ℕ) {L : ℕ} (hL : Odd L) :
    ∃! m, m < 2 ^ t ∧ 2 ^ t ∣ shortcutStep^[H] (x + 2 ^ H * L * m) := by
  have e : ∀ m, shortcutStep^[H] (x + 2 ^ H * L * m) =
      shortcutStep^[H] x + 3 ^ shortcutOddCount H x * L * m := by
    intro m
    rw [show x + 2 ^ H * L * m = x + 2 ^ H * (L * m) by ring, shortcutIterate_add_two_pow_mul]
    ring
  simp only [e]
  set N := shortcutStep^[H] x
  set K := 3 ^ shortcutOddCount H x * L
  have hK : Nat.Coprime K (2 ^ t) := by
    apply Nat.Coprime.pow_right
    have hodd : Odd K := (Odd.pow (by decide)).mul hL
    exact Nat.coprime_two_right.mpr hodd
  have : NeZero (2 ^ t) := ⟨pow_ne_zero _ two_ne_zero⟩
  have hunit : (K : ZMod (2 ^ t)) * (K : ZMod (2 ^ t))⁻¹ = 1 := ZMod.coe_mul_inv_eq_one K hK
  have hdvd : ∀ m : ℕ, 2 ^ t ∣ N + K * m ↔ ((N : ZMod (2 ^ t)) + K * m = 0) := by
    intro m
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rfl
  refine ⟨((-(N : ZMod (2 ^ t))) * (K : ZMod (2 ^ t))⁻¹).val, ⟨ZMod.val_lt _, ?_⟩, ?_⟩
  · rw [hdvd, ZMod.natCast_zmod_val]
    linear_combination (-(N : ZMod (2 ^ t))) * hunit
  · rintro m ⟨hm, hmd⟩
    rw [hdvd] at hmd
    have hmz : (m : ZMod (2 ^ t)) = (-(N : ZMod (2 ^ t))) * (K : ZMod (2 ^ t))⁻¹ := by
      linear_combination (K : ZMod (2 ^ t))⁻¹ * hmd - (m : ZMod (2 ^ t)) * hunit
    rw [← hmz, ZMod.val_natCast, Nat.mod_eq_of_lt hm]

/-- What the lift gives: the `t` steps after date `H` are even, the date-`(H + t)` value is the
date-`H` value of `x` shifted by `3 ^ J L m` and divided by `2 ^ t`, and the odd count over the
whole clock `H + t` is that of `x` over `H`. -/
theorem post_lock {x H t L m : ℕ} (h : 2 ^ t ∣ shortcutStep^[H] (x + 2 ^ H * L * m)) :
    (∀ i < t, Even (shortcutStep^[H + i] (x + 2 ^ H * L * m))) ∧
      2 ^ t * shortcutStep^[H + t] (x + 2 ^ H * L * m) =
        shortcutStep^[H] x + 3 ^ shortcutOddCount H x * L * m ∧
      shortcutOddCount (H + t) (x + 2 ^ H * L * m) = shortcutOddCount H x := by
  have e : shortcutStep^[H] (x + 2 ^ H * L * m) =
      shortcutStep^[H] x + 3 ^ shortcutOddCount H x * L * m := by
    rw [show x + 2 ^ H * L * m = x + 2 ^ H * (L * m) by ring, shortcutIterate_add_two_pow_mul]
    ring
  obtain ⟨q, hq⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [Nat.add_comm H i, iterate_add_apply]
    exact ((even_run_iff_dvd t _).mpr ⟨q, hq⟩) i hi
  · rw [Nat.add_comm H t, iterate_add_apply, hq, shortcutIterate_two_pow_mul, ← hq, e]
  · rw [shortcutOddCount_iterate_add, hq, shortcutOddCount_two_pow_mul, Nat.add_zero,
      show x + 2 ^ H * L * m = x + 2 ^ H * (L * m) by ring, shortcutOddCount_add_pow]

/-! ## 2. The Delta72 chart: the lift inside a class mod `6 ^ H`, and the key identity -/

theorem Y_eq (v : ℕ) : Y v = 2416530168341 + 3 ^ 26 * v := rfl

theorem B_eq (v : ℕ) : B v = 31006714834 + 32614907904 * v := rfl

/-- Moving `v` inside its class mod `6 ^ H` moves `Y v` by `2 ^ H` times an odd number. -/
theorem Y_add_six_pow (v0 H m : ℕ) :
    Y (v0 + 6 ^ H * m) = Y v0 + 2 ^ H * 3 ^ (26 + H) * m := by
  rw [Y_eq, Y_eq, show (6 : ℕ) ^ H = 2 ^ H * 3 ^ H by rw [← mul_pow]; norm_num]
  ring

/-- **The key identity of the chart**: `2 ^ 27 Y v = 3 ^ 21 B v + 9847035946` for every `v`.
So `Y v / B v` decreases to `3 ^ 21 / 2 ^ 27 ≈ 77.935704611`, and `Y 0 / B 0 ≈ 77.935704614`. -/
theorem two_pow_mul_Y (v : ℕ) : 2 ^ 27 * Y v = 3 ^ 21 * B v + 9847035946 := by
  rw [Y_eq, B_eq]; ring

theorem B_le_B {v w : ℕ} (h : v ≤ w) : B v ≤ B w := by
  rw [B_eq, B_eq]; omega

/-- The odd count of `Y` over the lock is constant on each class mod `2 ^ H`. -/
theorem oddCount_Y_of_modEq {v v0 H : ℕ} (hv : v ≡ v0 [MOD 2 ^ H]) :
    shortcutOddCount H (Y v) = shortcutOddCount H (Y v0) := by
  rw [← shortcutOddCount_mod_pow H (Y v), ← shortcutOddCount_mod_pow H (Y v0)]
  congr 1
  rw [Y_eq, Y_eq]
  exact Nat.ModEq.add_left _ (Nat.ModEq.mul_left _ hv)

/-- **The Delta72 lift.** For every `v0`, lock length `H` and run length `t`, exactly one
`m < 2 ^ t` puts `v = v0 + 6 ^ H m` (the class of `v0` mod `6 ^ H`) where the `t` steps after
date `H` from `Y v` are all even. No prescribed representative is needed. -/
theorem exists_unique_lift_Y (v0 H t : ℕ) :
    ∃! m, m < 2 ^ t ∧ 2 ^ t ∣ shortcutStep^[H] (Y (v0 + 6 ^ H * m)) := by
  simp only [Y_add_six_pow]
  exact exists_unique_lift (Y v0) H t (Odd.pow (by decide))

/-- What the Delta72 lift gives: `t` even steps after the lock, the date-`(H + t)` value, and the
odd count over the whole clock. -/
theorem post_lock_Y {v0 H t m : ℕ} (h : 2 ^ t ∣ shortcutStep^[H] (Y (v0 + 6 ^ H * m))) :
    (∀ i < t, Even (shortcutStep^[H + i] (Y (v0 + 6 ^ H * m)))) ∧
      2 ^ t * shortcutStep^[H + t] (Y (v0 + 6 ^ H * m)) =
        shortcutStep^[H] (Y v0) + 3 ^ (shortcutOddCount H (Y v0) + 26 + H) * m ∧
      shortcutOddCount (H + t) (Y (v0 + 6 ^ H * m)) = shortcutOddCount H (Y v0) := by
  rw [Y_add_six_pow] at h ⊢
  obtain ⟨h1, h2, h3⟩ := post_lock h
  refine ⟨h1, ?_, h3⟩
  rw [h2]; ring

/-! ## 3. The two-sided receiver law -/

/-- **Receiver, sufficient condition (any `v`).** If the `t` steps after date `H` from `Y v` are
even, `2 ^ (H + 27) + 9847035946 ≤ B v`, and `3 ^ J (3 ^ 21 + 1) ≤ 2 ^ (H + t + 27)` for the odd
count `J` of `Y v` over the lock, then `T^(H + t) (Y v) < B v`. -/
theorem receiver_of_dvd {v H t : ℕ} (hBv : 2 ^ (H + 27) + 9847035946 ≤ B v)
    (hJ : 3 ^ shortcutOddCount H (Y v) * (3 ^ 21 + 1) ≤ 2 ^ (H + t + 27))
    (hd : 2 ^ t ∣ shortcutStep^[H] (Y v)) : shortcutStep^[H + t] (Y v) < B v := by
  obtain ⟨q, hq⟩ := hd
  have hval : shortcutStep^[H + t] (Y v) = q := by
    rw [Nat.add_comm H t, iterate_add_apply, hq, shortcutIterate_two_pow_mul]
  have hup := two_pow_mul_iterate_add_one_le H (Y v)
  rw [hq] at hup
  have key := two_pow_mul_Y v
  rw [hval]
  rw [pow_add 2 (H + t) 27, pow_add 2 H t] at hJ
  rw [pow_add 2 H 27] at hBv
  have hP : 0 < 2 ^ H := by positivity
  generalize shortcutOddCount H (Y v) = J at hJ hup
  generalize Y v = y at hup key
  generalize B v = b at hBv key ⊢
  generalize 2 ^ H = P at hJ hup hBv hP
  generalize 2 ^ t = Q at hJ hup
  generalize 3 ^ J = R at hJ hup
  norm_num at hJ hBv key
  by_contra hcon
  have hbq : b ≤ q := Nat.le_of_not_lt hcon
  have f1 := Nat.mul_le_mul_right b hJ
  have f2 := Nat.mul_le_mul_left R hBv
  have f3 := Nat.mul_le_mul_left 134217728 hup
  have f4 := congrArg (fun x => R * x) key
  have f5 := Nat.mul_le_mul_left (P * Q * 134217728) hbq
  nlinarith

/-- **Receiver, necessary condition (any `v`, any clock `n`).** If `T^n (Y v) ≤ B v` then
`3 ^ (J + 21) < 2 ^ (n + 27)` for the odd count `J` of `Y v` over the first `n` steps. -/
theorem lt_of_receiver {v n : ℕ} (h : shortcutStep^[n] (Y v) ≤ B v) :
    3 ^ (shortcutOddCount n (Y v) + 21) < 2 ^ (n + 27) := by
  have hlow := three_pow_oddCount_mul_le n (Y v)
  have key := two_pow_mul_Y v
  have hY : 0 < Y v := by rw [Y_eq]; omega
  have hP : 0 < 2 ^ n := by positivity
  rw [pow_add 3, pow_add 2]
  generalize shortcutOddCount n (Y v) = J at hlow ⊢
  generalize shortcutStep^[n] (Y v) = z at hlow h
  generalize Y v = y at hlow key hY
  generalize B v = b at h key
  generalize 2 ^ n = P at hlow hP ⊢
  generalize 3 ^ J = R at hlow ⊢
  norm_num at key ⊢
  have f1 := Nat.mul_le_mul_left 10460353203 hlow
  have f2 := Nat.mul_le_mul_left (10460353203 * P) h
  have f3 := congrArg (fun x => P * x) key
  have hlt : R * 10460353203 * y < P * 134217728 * y := by nlinarith
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- The necessary condition on a whole class mod `2 ^ H`, for every clock `n ≥ H`. -/
theorem lt_of_receiver_class {v0 v H n : ℕ} (hv : v ≡ v0 [MOD 2 ^ H]) (hn : H ≤ n)
    (h : shortcutStep^[n] (Y v) ≤ B v) :
    3 ^ (shortcutOddCount H (Y v0) + 21) < 2 ^ (n + 27) := by
  have h1 := lt_of_receiver h
  have h2 : shortcutOddCount H (Y v0) ≤ shortcutOddCount n (Y v) := by
    rw [← oddCount_Y_of_modEq hv]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [shortcutOddCount_iterate_add]; omega
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) h1

/-- **The lift clock is optimal within one step.** If some `v` in the class of `v0` mod `2 ^ H`
has `T^(H + s) (Y v) ≤ B v`, the lift's condition holds with `t = s + 1`. -/
theorem lift_optimal {v0 v H s : ℕ} (hv : v ≡ v0 [MOD 2 ^ H])
    (h : shortcutStep^[H + s] (Y v) ≤ B v) :
    3 ^ shortcutOddCount H (Y v0) * (3 ^ 21 + 1) ≤ 2 ^ (H + (s + 1) + 27) := by
  have h1 := lt_of_receiver_class hv (Nat.le_add_right H s) h
  have h2 : (3 : ℕ) ^ 21 + 1 ≤ 2 * 3 ^ 21 := by norm_num
  calc 3 ^ shortcutOddCount H (Y v0) * (3 ^ 21 + 1)
      ≤ 3 ^ shortcutOddCount H (Y v0) * (2 * 3 ^ 21) := Nat.mul_le_mul_left _ h2
    _ = 2 * 3 ^ (shortcutOddCount H (Y v0) + 21) := by ring
    _ ≤ 2 * 2 ^ (H + s + 27) := Nat.mul_le_mul_left 2 h1.le
    _ = 2 ^ (H + (s + 1) + 27) := by ring

/-- The receiver at the lift: every lift `m` of a base `v0` with
`2 ^ (H + 27) + 9847035946 ≤ B v0` and `3 ^ J (3 ^ 21 + 1) ≤ 2 ^ (H + t + 27)` has
`T^(H + t) (Y v) < B v`, `v = v0 + 6 ^ H m`. -/
theorem receiver_of_lift {v0 H t m : ℕ} (hB0 : 2 ^ (H + 27) + 9847035946 ≤ B v0)
    (hJ : 3 ^ shortcutOddCount H (Y v0) * (3 ^ 21 + 1) ≤ 2 ^ (H + t + 27))
    (hm : 2 ^ t ∣ shortcutStep^[H] (Y (v0 + 6 ^ H * m))) :
    shortcutStep^[H + t] (Y (v0 + 6 ^ H * m)) < B (v0 + 6 ^ H * m) := by
  refine receiver_of_dvd (le_trans hB0 (B_le_B (Nat.le_add_right _ _))) ?_ hm
  rwa [oddCount_Y_of_modEq (Delta72LiftCore.lift_modEq_two v0 H m)]

/-- **The native receiver statement** (for every base `v0`, not only the prescribed
representatives). The unique lift `m < 2 ^ t` stays in the class of `v0` mod `6 ^ H`, makes the `t`
steps after the lock even, puts `T^(H + t) (Y v)` below `B v`, and so gives the one-arm descent
of `Delta72Interface.receiver_B`. The receiver is not a disjunct of `Paid`; `Paid` at `hB v`
follows from `Delta72Interface.paid_B_of_crossed` once a crossed witness is supplied. -/
theorem lift_receiver (v0 H t : ℕ) (hB0 : 2 ^ (H + 27) + 9847035946 ≤ B v0)
    (hJ : 3 ^ shortcutOddCount H (Y v0) * (3 ^ 21 + 1) ≤ 2 ^ (H + t + 27)) :
    ∃ m, m < 2 ^ t ∧ v0 + 6 ^ H * m ≡ v0 [MOD 6 ^ H] ∧
      (∀ m', m' < 2 ^ t → 2 ^ t ∣ shortcutStep^[H] (Y (v0 + 6 ^ H * m')) → m' = m) ∧
      (∀ i < t, Even (shortcutStep^[H + i] (Y (v0 + 6 ^ H * m)))) ∧
      shortcutStep^[H + t] (Y (v0 + 6 ^ H * m)) < B (v0 + 6 ^ H * m) ∧
      ∃ r, r ≤ B (v0 + 6 ^ H * m) ∧
        Row314SmallerTransfers.Meets (9 * B (v0 + 6 ^ H * m) - 1) r := by
  obtain ⟨m, ⟨hm, hd⟩, huniq⟩ := exists_unique_lift_Y v0 H t
  have hrec := receiver_of_lift hB0 hJ hd
  exact ⟨m, hm, Delta72LiftCore.lift_modEq v0 H m, fun m' h1 h2 => huniq m' ⟨h1, h2⟩,
    (post_lock_Y hd).1, hrec, Delta72Interface.receiver_B hrec.le⟩

/-! ## 4. The cone: the lock odd count is a conjugate odd count of the center -/

/-- The conjugate map `u ↦ −T(−u)`: `u / 2` for even `u`, `(3u − 1) / 2` for odd `u`. -/
def negStep (u : ℕ) : ℕ := if u % 2 = 0 then u / 2 else (3 * u - 1) / 2

/-- The odd count of `u` over `k` steps of `negStep`. -/
def negOddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, u => u % 2 + negOddCount k (negStep u)

theorem negOddCount_succ (k u : ℕ) :
    negOddCount (k + 1) u = u % 2 + negOddCount k (negStep u) := rfl

theorem negOddCount_add (a b : ℕ) :
    ∀ u, negOddCount (a + b) u = negOddCount a u + negOddCount b (negStep^[a] u) := by
  induction a with
  | zero => intro u; simp [negOddCount]
  | succ a ih =>
    intro u
    rw [Nat.add_right_comm, negOddCount_succ, ih, negOddCount_succ, iterate_succ_apply]
    ring

/-- **The cone law.** If `2 ^ k ∣ x + z`, then over `k` steps the odd count of `x` under
`shortcutStep` equals the odd count of `z` under `negStep`. -/
theorem oddCount_eq_negOddCount (k : ℕ) :
    ∀ x z, 2 ^ k ∣ x + z → shortcutOddCount k x = negOddCount k z := by
  induction k with
  | zero => intro x z _; rfl
  | succ k ih =>
    intro x z h
    obtain ⟨q, hq⟩ := h
    have hq' : x + z = 2 * (2 ^ k * q) := by rw [hq, pow_succ]; ring
    generalize hQ : 2 ^ k * q = Q at hq'
    rw [shortcutOddCount_succ_mod, negOddCount_succ]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have hz : z % 2 = 0 := by omega
      have e1 := shortcutStep_of_mod_two_eq_zero hx
      have e2 : negStep z = z / 2 := by simp [negStep, hz]
      have hd : 2 ^ k ∣ shortcutStep x + negStep z := ⟨q, by rw [e1, e2, hQ]; omega⟩
      rw [ih _ _ hd, hx, hz]
      omega
    · have hz : z % 2 = 1 := by omega
      have e1 := shortcutStep_of_mod_two_eq_one hx
      have e2 : negStep z = (3 * z - 1) / 2 := by simp [negStep, hz]
      have hd : 2 ^ k ∣ shortcutStep x + negStep z :=
        ⟨3 * q, by rw [e1, e2, show 2 ^ k * (3 * q) = 3 * (2 ^ k * q) by ring, hQ]; omega⟩
      rw [ih _ _ hd, hx, hz]
      omega

/-- The cone law for the chart: on the cone class `2 ^ H ∣ Y v + z` of a center `z`, the lock odd
count of `Y v` is `negOddCount H z`. -/
theorem cone_oddCount {v z H : ℕ} (h : 2 ^ H ∣ Y v + z) :
    shortcutOddCount H (Y v) = negOddCount H z :=
  oddCount_eq_negOddCount H _ _ h

/-- Every cone class exists and is one class mod `2 ^ H`: for every `z` and `H` there is a
unique `c < 2 ^ H` with `2 ^ H ∣ Y c + z`. -/
theorem exists_unique_cone (z H : ℕ) : ∃! c, c < 2 ^ H ∧ 2 ^ H ∣ Y c + z := by
  have e : ∀ c, Y c + z = shortcutStep^[0] (2416530168341 + z + 2 ^ 0 * 3 ^ 26 * c) := by
    intro c
    rw [Y_eq, iterate_zero_apply, pow_zero, one_mul]
    ring
  simp only [e]
  exact exists_unique_lift _ 0 H (Odd.pow (by decide))

theorem negStep_iterate_seventeen : negStep^[11] 17 = 17 := by decide

theorem negOddCount_seventeen : negOddCount 11 17 = 7 := by decide

theorem negStep_iterate_seven : negStep^[3] 7 = 7 := by decide

theorem negOddCount_seven : negOddCount 3 7 = 2 := by decide

/-- On the 11-cycle of `17` (7 odd steps), `0 ≤ 11 J − 7 r ≤ 21`. Both ends are attained. -/
theorem seventeen_window (r : ℕ) :
    7 * r ≤ 11 * negOddCount r 17 ∧ 11 * negOddCount r 17 ≤ 7 * r + 21 := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases Nat.lt_or_ge r 11 with hr | hr
    · interval_cases r <;> decide
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
      rw [negOddCount_add, negStep_iterate_seventeen, negOddCount_seventeen]
      have := ih s (by omega)
      omega

/-- On the 3-cycle of `7` (2 odd steps), `−1 ≤ 3 J − 2 r ≤ 1`. Both ends are attained. -/
theorem seven_window (r : ℕ) :
    2 * r ≤ 3 * negOddCount r 7 + 1 ∧ 3 * negOddCount r 7 ≤ 2 * r + 1 := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases Nat.lt_or_ge r 3 with hr | hr
    · interval_cases r <;> decide
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
      rw [negOddCount_add, negStep_iterate_seven, negOddCount_seven]
      have := ih s (by omega)
      omega

/-- **Entry law, cycle of 17.** If `negStep^[p] u = 17` and `p ≤ H`, then
`11 J_H − 7 H` lies in `[11 J_p − 7 p, 11 J_p − 7 p + 21]`, `J_n = negOddCount n u`. -/
theorem seventeen_entry {u p H : ℕ} (hp : negStep^[p] u = 17) (hpH : p ≤ H) :
    11 * negOddCount p u + 7 * H ≤ 11 * negOddCount H u + 7 * p ∧
      11 * negOddCount H u + 7 * p ≤ 11 * negOddCount p u + 7 * H + 21 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hpH
  rw [negOddCount_add, hp]
  have := seventeen_window s
  omega

/-- **Entry law, cycle of 7.** If `negStep^[p] u = 7` and `p ≤ H`, then
`3 J_H − 2 H` lies in `[3 J_p − 2 p − 1, 3 J_p − 2 p + 1]`. -/
theorem seven_entry {u p H : ℕ} (hp : negStep^[p] u = 7) (hpH : p ≤ H) :
    3 * negOddCount p u + 2 * H ≤ 3 * negOddCount H u + 2 * p + 1 ∧
      3 * negOddCount H u + 2 * p ≤ 3 * negOddCount p u + 2 * H + 1 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hpH
  rw [negOddCount_add, hp]
  have := seven_window s
  omega

/-- The six Delta72 centers whose conjugate orbits enter the cycle of `17`. -/
def cycleCenters : Finset ℕ := {68, 182, 196, 272, 368, 496}

theorem cycleCenters_subset : cycleCenters ⊆ Delta72LiftCore.zSet := by decide

theorem bounds_of_entry {z p Jp : ℕ} (hp : negStep^[p] z = 17) (hJ : negOddCount p z = Jp)
    (hlo : 7 * p ≤ 11 * Jp + 34) (hhi : 11 * Jp + 21 ≤ 7 * p + 7)
    (hsmall : ∀ H < p, 7 * H ≤ 11 * negOddCount H z + 34 ∧ 11 * negOddCount H z ≤ 7 * H + 7)
    (H : ℕ) : 7 * H ≤ 11 * negOddCount H z + 34 ∧ 11 * negOddCount H z ≤ 7 * H + 7 := by
  rcases Nat.lt_or_ge H p with hH | hH
  · exact hsmall H hH
  · have := seventeen_entry hp hH
    omega

/-- **Cone bounds, six centers.** For `z ∈ {68, 182, 196, 272, 368, 496}` and every `H`,
`7 H − 34 ≤ 11 · negOddCount H z ≤ 7 H + 7`. Both bounds are attained
(`center_bounds_attained`). -/
theorem center_bounds {z : ℕ} (hz : z ∈ cycleCenters) (H : ℕ) :
    7 * H ≤ 11 * negOddCount H z + 34 ∧ 11 * negOddCount H z ≤ 7 * H + 7 := by
  simp only [cycleCenters, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bounds_of_entry (p := 2) (Jp := 0) (by decide) (by decide) (by norm_num)
      (by norm_num) (by decide) H
  · exact bounds_of_entry (p := 5) (Jp := 1) (by decide) (by decide) (by norm_num)
      (by norm_num) (by decide) H
  · exact bounds_of_entry (p := 13) (Jp := 6) (by decide) (by decide) (by norm_num)
      (by norm_num) (by decide) H
  · exact bounds_of_entry (p := 4) (Jp := 0) (by decide) (by decide) (by norm_num)
      (by norm_num) (by decide) H
  · exact bounds_of_entry (p := 6) (Jp := 1) (by decide) (by decide) (by norm_num)
      (by norm_num) (by decide) H
  · exact bounds_of_entry (p := 8) (Jp := 2) (by decide) (by decide) (by norm_num)
      (by norm_num) (by decide) H

/-- Both cone bounds are attained: `11 J − 7 H = −34` at `(z, H) = (496, 8)` and `= 7` at
`(68, 10)`. -/
theorem center_bounds_attained :
    7 * 8 = 11 * negOddCount 8 496 + 34 ∧ 11 * negOddCount 10 68 = 7 * 10 + 7 := by
  decide

/-- **Cone bounds, center 112.** For `H ≥ 4`, `2 H − 9 ≤ 3 · negOddCount H 112 ≤ 2 H − 7`, and
`3 · negOddCount H 112 ≤ 2 H` for every `H`. Both bounds are attained
(`center112_bounds_attained`). -/
theorem center112_bounds (H : ℕ) :
    2 * H ≤ 3 * negOddCount H 112 + 9 ∧ 3 * negOddCount H 112 ≤ 2 * H ∧
      (4 ≤ H → 3 * negOddCount H 112 + 7 ≤ 2 * H) := by
  rcases Nat.lt_or_ge H 4 with hH | hH
  · interval_cases H <;> decide
  · have h4 : negStep^[4] 112 = 7 := by decide
    have hJ : negOddCount 4 112 = 0 := by decide
    have := seven_entry h4 hH
    omega

theorem center112_bounds_attained :
    2 * 6 = 3 * negOddCount 6 112 + 9 ∧ 3 * negOddCount 5 112 + 7 = 2 * 5 := by
  decide

/-! ## 5. The price -/

/-- Every class mod `6 ^ H` has a base in `[2 ^ H, 2 ^ H + 6 ^ H)`. -/
theorem exists_base (c H : ℕ) : ∃ v0, v0 ≡ c [MOD 6 ^ H] ∧ 2 ^ H ≤ v0 ∧ v0 < 2 ^ H + 6 ^ H := by
  have h26 : 2 ^ H ≤ 6 ^ H := Nat.pow_le_pow_left (by norm_num) H
  have hpos : 0 < 6 ^ H := by positivity
  have hlt : c % 6 ^ H < 6 ^ H := Nat.mod_lt _ hpos
  rcases Nat.lt_or_ge (c % 6 ^ H) (2 ^ H) with h | h
  · refine ⟨c % 6 ^ H + 6 ^ H, ?_, le_trans h26 (Nat.le_add_left _ _),
      Nat.add_lt_add_right h _⟩
    show (c % 6 ^ H + 6 ^ H) % 6 ^ H = c % 6 ^ H
    rw [Nat.add_mod_right, Nat.mod_mod]
  · exact ⟨c % 6 ^ H, Nat.mod_mod _ _, h, lt_of_lt_of_le hlt (Nat.le_add_left _ _)⟩

theorem B_ge {v H : ℕ} (hv : 2 ^ H ≤ v) : 2 ^ (H + 27) + 9847035946 ≤ B v := by
  rw [B_eq, pow_add]
  generalize 2 ^ H = P at hv ⊢
  norm_num
  omega

/-- The base windows `[2 ^ H, 2 ^ H + 6 ^ H)` of `exists_base` and `[3 ^ H, 3 ^ H + 6 ^ H)` of the
prescribed representatives both lie in `[2 ^ H, 2 · 6 ^ H)`, the window of `native_receiver_at`. -/
theorem window_of_le {a v0 H : ℕ} (ha2 : 2 ≤ a) (ha6 : a ≤ 6) (hlo : a ^ H ≤ v0)
    (hhi : v0 < a ^ H + 6 ^ H) : 2 ^ H ≤ v0 ∧ v0 < 2 * 6 ^ H := by
  have h1 : 2 ^ H ≤ a ^ H := Nat.pow_le_pow_left ha2 H
  have h2 : a ^ H ≤ 6 ^ H := Nat.pow_le_pow_left ha6 H
  omega

/-- **Price.** For a base `v0 < 2 · 6 ^ H` and a lift `m < 2 ^ t`,
`B (v0 + 6 ^ H m) < 96236530642 · 6 ^ H · 2 ^ t` (`96236530642 = B 0 + 2 · 2 ^ 27 · 243`). -/
theorem B_lift_lt {v0 H t m : ℕ} (hv0 : v0 < 2 * 6 ^ H) (hm : m < 2 ^ t) :
    B (v0 + 6 ^ H * m) < 96236530642 * (6 ^ H * 2 ^ t) := by
  rw [B_eq]
  have h2 : 6 ^ H * (m + 1) ≤ 6 ^ H * 2 ^ t := Nat.mul_le_mul_left _ hm
  have h3 : 1 ≤ 6 ^ H := Nat.one_le_pow _ _ (by norm_num)
  rw [mul_add, mul_one] at h2
  generalize 6 ^ H * m = A at h2 ⊢
  generalize 6 ^ H * 2 ^ t = X at h2 ⊢
  generalize 6 ^ H = S at h2 h3 hv0
  omega

theorem lift_lt_bound {v0 H t m : ℕ} (hv0 : v0 < 2 ^ H + 6 ^ H) (hm : m < 2 ^ t) :
    v0 + 6 ^ H * m < 2 ^ H + 6 ^ H * 2 ^ t := by
  have h2 : 6 ^ H * (m + 1) ≤ 6 ^ H * 2 ^ t := Nat.mul_le_mul_left _ hm
  rw [mul_add, mul_one] at h2
  omega

/-- **Price, log form.** `log₂ B (v0 + 6 ^ H m) ≤ H log₂ 6 + t + log₂ 96236530642`, and
`log₂ 96236530642 < 36.5` (`price_const_lt`). -/
theorem B_lift_log {v0 H t m : ℕ} (hv0 : v0 < 2 * 6 ^ H) (hm : m < 2 ^ t) :
    Real.log (B (v0 + 6 ^ H * m)) / Real.log 2 ≤
      H * (Real.log 6 / Real.log 2) + t + Real.log 96236530642 / Real.log 2 := by
  have h := B_lift_lt hv0 hm
  apply Delta72LiftCore.price_log_bound
  · have : 0 < B (v0 + 6 ^ H * m) := by rw [B_eq]; omega
    exact_mod_cast this
  · norm_num
  · have h' : (B (v0 + 6 ^ H * m) : ℝ) ≤ ((96236530642 * (6 ^ H * 2 ^ t) : ℕ) : ℝ) := by
      exact_mod_cast h.le
    push_cast at h'
    linarith

set_option maxRecDepth 4000 in
theorem price_const_lt : Real.log 96236530642 / Real.log 2 < 36.5 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hl2]
  have h1 : (96236530642 : ℝ) ^ 2 < 2 ^ 73 := by norm_num
  have h2 := Real.log_lt_log (by norm_num) h1
  rw [Real.log_pow, Real.log_pow] at h2
  push_cast at h2
  linarith

/-! ## 6. The native receiver on every cone class -/

/-- The lift's condition from the cone bound `11 J ≤ 7 H + 7` of a cycle center. -/
theorem lockCond_of_center {z H t : ℕ} (hz : z ∈ cycleCenters)
    (ht : 3 ^ (7 * H + 7) * (3 ^ 21 + 1) ^ 11 ≤ 2 ^ (11 * (H + t + 27))) :
    3 ^ negOddCount H z * (3 ^ 21 + 1) ≤ 2 ^ (H + t + 27) := by
  have hb := (center_bounds hz H).2
  have h11 : (3 ^ negOddCount H z * (3 ^ 21 + 1)) ^ 11 ≤ (2 ^ (H + t + 27)) ^ 11 := by
    calc (3 ^ negOddCount H z * (3 ^ 21 + 1)) ^ 11
        = 3 ^ (11 * negOddCount H z) * (3 ^ 21 + 1) ^ 11 := by ring
      _ ≤ 3 ^ (7 * H + 7) * (3 ^ 21 + 1) ^ 11 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hb)
      _ ≤ 2 ^ (11 * (H + t + 27)) := ht
      _ = (2 ^ (H + t + 27)) ^ 11 := by rw [← pow_mul, Nat.mul_comm]
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h11

/-- The lift's condition from the cone bound `3 J ≤ 2 H` of the center `112`. -/
theorem lockCond_of_112 {H t : ℕ}
    (ht : 3 ^ (2 * H) * (3 ^ 21 + 1) ^ 3 ≤ 2 ^ (3 * (H + t + 27))) :
    3 ^ negOddCount H 112 * (3 ^ 21 + 1) ≤ 2 ^ (H + t + 27) := by
  have hb := (center112_bounds H).2.1
  have h3 : (3 ^ negOddCount H 112 * (3 ^ 21 + 1)) ^ 3 ≤ (2 ^ (H + t + 27)) ^ 3 := by
    calc (3 ^ negOddCount H 112 * (3 ^ 21 + 1)) ^ 3
        = 3 ^ (3 * negOddCount H 112) * (3 ^ 21 + 1) ^ 3 := by ring
      _ ≤ 3 ^ (2 * H) * (3 ^ 21 + 1) ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hb)
      _ ≤ 2 ^ (3 * (H + t + 27)) := ht
      _ = (2 ^ (H + t + 27)) ^ 3 := by rw [← pow_mul, Nat.mul_comm]
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h3

/-- The cone condition is a condition on the class mod `2 ^ H`. -/
theorem cone_of_modEq {z v w H : ℕ} (hvw : v ≡ w [MOD 2 ^ H]) (hcone : 2 ^ H ∣ Y w + z) :
    2 ^ H ∣ Y v + z := by
  have hY : Y v + z ≡ Y w + z [MOD 2 ^ H] := by
    rw [Y_eq, Y_eq]
    exact Nat.ModEq.add_right z (Nat.ModEq.add_left _ (Nat.ModEq.mul_left _ hvw))
  exact Nat.modEq_zero_iff_dvd.mp (hY.trans (Nat.modEq_zero_iff_dvd.mpr hcone))

/-- **The native receiver at a given base, exact lock condition.** Let `v0` lie in the cone class
`2 ^ H ∣ Y v0 + z` of any `z`, with `2 ^ H ≤ v0 < 2 · 6 ^ H` (for example the prescribed
representative in `[3 ^ H, 3 ^ H + 6 ^ H)`, see `window_of_le`), and let
`3 ^ J (3 ^ 21 + 1) ≤ 2 ^ (H + t + 27)` with `J = negOddCount H z`. Then the unique `m < 2 ^ t`
whose lift `v = v0 + 6 ^ H m` has `t` even steps after date `H` gives `T^(H + t) (Y v) < B v`,
the receiver meeting, and price `B v < 96236530642 · 6 ^ H · 2 ^ t`. By `lockCond_of_receiver`
the lock condition is necessary up to one step, for every member of the cone class. -/
theorem native_receiver_at {z v0 H t : ℕ} (hcone : 2 ^ H ∣ Y v0 + z) (hlo : 2 ^ H ≤ v0)
    (hhi : v0 < 2 * 6 ^ H) (hJ : 3 ^ negOddCount H z * (3 ^ 21 + 1) ≤ 2 ^ (H + t + 27)) :
    ∃ m, m < 2 ^ t ∧
      (∀ m', m' < 2 ^ t → 2 ^ t ∣ shortcutStep^[H] (Y (v0 + 6 ^ H * m')) → m' = m) ∧
      (∀ i < t, Even (shortcutStep^[H + i] (Y (v0 + 6 ^ H * m)))) ∧
      shortcutStep^[H + t] (Y (v0 + 6 ^ H * m)) < B (v0 + 6 ^ H * m) ∧
      (∃ r, r ≤ B (v0 + 6 ^ H * m) ∧
        Row314SmallerTransfers.Meets (9 * B (v0 + 6 ^ H * m) - 1) r) ∧
      B (v0 + 6 ^ H * m) < 96236530642 * (6 ^ H * 2 ^ t) := by
  rw [← cone_oddCount hcone] at hJ
  obtain ⟨m, hm, -, huniq, heven, hrec, hmeet⟩ := lift_receiver v0 H t (B_ge hlo) hJ
  exact ⟨m, hm, huniq, heven, hrec, hmeet, B_lift_lt hhi hm⟩

/-- **The lock condition is necessary up to one step.** If a member `v` of the cone class
`2 ^ H ∣ Y v + z` has `T^(H + s) (Y v) ≤ B v`, then `3 ^ J (3 ^ 21 + 1) ≤ 2 ^ (H + (s + 1) + 27)`
with `J = negOddCount H z`: the clock of `native_receiver_at` is optimal within one step on the
whole cone class. -/
theorem lockCond_of_receiver {z v H s : ℕ} (hcone : 2 ^ H ∣ Y v + z)
    (h : shortcutStep^[H + s] (Y v) ≤ B v) :
    3 ^ negOddCount H z * (3 ^ 21 + 1) ≤ 2 ^ (H + (s + 1) + 27) := by
  have h1 := lift_optimal (Nat.ModEq.refl v) h
  rwa [cone_oddCount hcone] at h1

/-- The native receiver on the cone class `2 ^ H ∣ Y c + z` of any `z`, exact lock condition,
for any member `c` of the class (a base is chosen by `exists_base`). -/
theorem native_receiver_of_lockCond {z c H t : ℕ} (hcone : 2 ^ H ∣ Y c + z)
    (hJ : 3 ^ negOddCount H z * (3 ^ 21 + 1) ≤ 2 ^ (H + t + 27)) :
    ∃ v, v ≡ c [MOD 6 ^ H] ∧ v < 2 ^ H + 6 ^ H * 2 ^ t ∧
      (∀ i < t, Even (shortcutStep^[H + i] (Y v))) ∧
      shortcutStep^[H + t] (Y v) < B v ∧
      (∃ r, r ≤ B v ∧ Row314SmallerTransfers.Meets (9 * B v - 1) r) ∧
      B v < 96236530642 * (6 ^ H * 2 ^ t) := by
  obtain ⟨v0, hv0c, hlo, hhi⟩ := exists_base c H
  have h2 : v0 ≡ c [MOD 2 ^ H] :=
    Nat.ModEq.of_dvd (pow_dvd_pow_of_dvd (by norm_num : (2 : ℕ) ∣ 6) H) hv0c
  have hw := window_of_le (le_refl 2) (by norm_num) hlo hhi
  obtain ⟨m, hm, -, heven, hrec, hmeet, hprice⟩ :=
    native_receiver_at (cone_of_modEq h2 hcone) hw.1 hw.2 hJ
  exact ⟨v0 + 6 ^ H * m, (Delta72LiftCore.lift_modEq v0 H m).trans hv0c, lift_lt_bound hhi hm,
    heven, hrec, hmeet, hprice⟩

/-- **Finite gates persist under the lift.** A property of `v` that only depends on `v` mod
`6 ^ G` holds at every lift `v0 + 6 ^ H m` with `G ≤ H` once it holds at `v0`. This is the
mechanism of n-76f97d6257 (2) for `τ (O v) = O v`, whose gates read `v` mod `64` and mod `3 ^ 30`
(take `G = 30`); a gate that is not a finite congruence needs its own check. -/
theorem gate_lift {P : ℕ → Prop} {G H : ℕ} (hP : ∀ a b, a ≡ b [MOD 6 ^ G] → P a → P b)
    (hGH : G ≤ H) (v0 m : ℕ) (h : P v0) : P (v0 + 6 ^ H * m) :=
  hP v0 _ (Nat.ModEq.of_dvd (pow_dvd_pow 6 hGH) (Delta72LiftCore.lift_modEq v0 H m).symm) h

/-- **The native Delta72 receiver, cycle centers.** Let `z ∈ {68, 182, 196, 272, 368, 496}`,
let `c` be any member of the cone class `2 ^ H ∣ Y c + z`, and let
`3 ^ (7 H + 7) (3 ^ 21 + 1) ^ 11 ≤ 2 ^ (11 (H + t + 27))`, which holds once `t ≥ δ H + 8` with
`δ = (7/11) log₂ 3 − 1 ≈ 0.00861` (`clock_of_real`). Then some `v ≡ c [MOD 6 ^ H]` with
`v < 2 ^ H + 6 ^ H 2 ^ t` has `t` even steps after date `H`, `T^(H + t) (Y v) < B v`, the receiver
meeting of `Delta72Interface.receiver_B`, and price `B v < 96236530642 · 6 ^ H · 2 ^ t`. No
prescribed representative is used. `receiver_clock_lower` shows the clock is sharp. -/
theorem native_receiver {z c H t : ℕ} (hz : z ∈ cycleCenters) (hcone : 2 ^ H ∣ Y c + z)
    (ht : 3 ^ (7 * H + 7) * (3 ^ 21 + 1) ^ 11 ≤ 2 ^ (11 * (H + t + 27))) :
    ∃ v, v ≡ c [MOD 6 ^ H] ∧ v < 2 ^ H + 6 ^ H * 2 ^ t ∧
      (∀ i < t, Even (shortcutStep^[H + i] (Y v))) ∧
      shortcutStep^[H + t] (Y v) < B v ∧
      (∃ r, r ≤ B v ∧ Row314SmallerTransfers.Meets (9 * B v - 1) r) ∧
      B v < 96236530642 * (6 ^ H * 2 ^ t) :=
  native_receiver_of_lockCond hcone (lockCond_of_center hz ht)

/-- **The native Delta72 receiver, center `112`.** As `native_receiver`, with the condition
`3 ^ (2 H) (3 ^ 21 + 1) ^ 3 ≤ 2 ^ (3 (H + t + 27))`, which holds once `t ≥ δ' H + 7` with
`δ' = (2/3) log₂ 3 − 1 ≈ 0.0566` (`clock112_of_real`). -/
theorem native_receiver_112 {c H t : ℕ} (hcone : 2 ^ H ∣ Y c + 112)
    (ht : 3 ^ (2 * H) * (3 ^ 21 + 1) ^ 3 ≤ 2 ^ (3 * (H + t + 27))) :
    ∃ v, v ≡ c [MOD 6 ^ H] ∧ v < 2 ^ H + 6 ^ H * 2 ^ t ∧
      (∀ i < t, Even (shortcutStep^[H + i] (Y v))) ∧
      shortcutStep^[H + t] (Y v) < B v ∧
      (∃ r, r ≤ B v ∧ Row314SmallerTransfers.Meets (9 * B v - 1) r) ∧
      B v < 96236530642 * (6 ^ H * 2 ^ t) :=
  native_receiver_of_lockCond hcone (lockCond_of_112 ht)

/-- **No faster receiver on a cone class, cycle centers.** If `2 ^ H ∣ Y v + z` for a cycle center
`z`, then every clock `n ≥ H` with `T^n (Y v) ≤ B v` has `3 ^ (7 H + 197) < 2 ^ (11 n + 297)`,
so `n − H > δ H + 1` (`clock_lower_real`). -/
theorem receiver_clock_lower {z v H n : ℕ} (hz : z ∈ cycleCenters) (hcone : 2 ^ H ∣ Y v + z)
    (hn : H ≤ n) (h : shortcutStep^[n] (Y v) ≤ B v) :
    3 ^ (7 * H + 197) < 2 ^ (11 * n + 297) := by
  have h1 := lt_of_receiver_class (Nat.ModEq.refl v) hn h
  rw [cone_oddCount hcone] at h1
  have hb := (center_bounds hz H).1
  have h11 := Nat.pow_lt_pow_left h1 (by norm_num : (11 : ℕ) ≠ 0)
  calc 3 ^ (7 * H + 197) ≤ 3 ^ (11 * (negOddCount H z + 21)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = (3 ^ (negOddCount H z + 21)) ^ 11 := by rw [← pow_mul, Nat.mul_comm]
    _ < (2 ^ (n + 27)) ^ 11 := h11
    _ = 2 ^ (11 * n + 297) := by rw [← pow_mul]; congr 1; ring

/-- **No faster receiver on a cone class, center `112`:** `3 ^ (2 H + 54) < 2 ^ (3 n + 81)`, so
`n − H > δ' H + 1` (`clock112_lower_real`). -/
theorem receiver_clock_lower_112 {v H n : ℕ} (hcone : 2 ^ H ∣ Y v + 112) (hn : H ≤ n)
    (h : shortcutStep^[n] (Y v) ≤ B v) : 3 ^ (2 * H + 54) < 2 ^ (3 * n + 81) := by
  have h1 := lt_of_receiver_class (Nat.ModEq.refl v) hn h
  rw [cone_oddCount hcone] at h1
  have hb := (center112_bounds H).1
  have h3 := Nat.pow_lt_pow_left h1 (by norm_num : (3 : ℕ) ≠ 0)
  calc 3 ^ (2 * H + 54) ≤ 3 ^ (3 * (negOddCount H 112 + 21)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = (3 ^ (negOddCount H 112 + 21)) ^ 3 := by rw [← pow_mul, Nat.mul_comm]
    _ < (2 ^ (n + 27)) ^ 3 := h3
    _ = 2 ^ (3 * n + 81) := by rw [← pow_mul]; congr 1; ring

/-! ## 7. The clocks in real form -/

theorem pow_le_pow_of_log {a b m n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : (m : ℝ) * Real.log a ≤ n * Real.log b) : a ^ m ≤ b ^ n := by
  have h0a : (0 : ℝ) < ((a ^ m : ℕ) : ℝ) := by exact_mod_cast pow_pos ha m
  have h0b : (0 : ℝ) < ((b ^ n : ℕ) : ℝ) := by exact_mod_cast pow_pos hb n
  have h1 : Real.log ((a ^ m : ℕ) : ℝ) ≤ Real.log ((b ^ n : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]; exact h
  exact_mod_cast (Real.log_le_log_iff h0a h0b).mp h1

theorem log_le_of_pow_le {a b m n : ℕ} (ha : 0 < a) (h : a ^ m ≤ b ^ n) :
    (m : ℝ) * Real.log a ≤ n * Real.log b := by
  have h0a : (0 : ℝ) < ((a ^ m : ℕ) : ℝ) := by exact_mod_cast pow_pos ha m
  have h1 : ((a ^ m : ℕ) : ℝ) ≤ ((b ^ n : ℕ) : ℝ) := by exact_mod_cast h
  have h2 := Real.log_le_log h0a h1
  rwa [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at h2

theorem log_lt_of_pow_lt {a b m n : ℕ} (ha : 0 < a) (h : a ^ m < b ^ n) :
    (m : ℝ) * Real.log a < n * Real.log b := by
  have h0a : (0 : ℝ) < ((a ^ m : ℕ) : ℝ) := by exact_mod_cast pow_pos ha m
  have h1 : ((a ^ m : ℕ) : ℝ) < ((b ^ n : ℕ) : ℝ) := by exact_mod_cast h
  have h2 := Real.log_lt_log h0a h1
  rwa [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at h2

/-- **Sufficient clock, real form, cycle centers:** `t ≥ δ H + 8` with
`δ = (7/11) log₂ 3 − 1` gives the condition of `native_receiver`. -/
theorem clock_of_real {H t : ℕ} (ht : (7 / 11 * (Real.log 3 / Real.log 2) - 1) * H + 8 ≤ t) :
    3 ^ (7 * H + 7) * (3 ^ 21 + 1) ^ 11 ≤ 2 ^ (11 * (H + t + 27)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 ≠ 0 := hl2.ne'
  have hδ := log_le_of_pow_le (a := 2) (b := 3) (m := 11) (n := 7) (by norm_num) (by norm_num)
  push_cast at hδ
  have hq : 0 ≤ (7 / 11 * (Real.log 3 / Real.log 2) - 1) * H := by
    apply mul_nonneg _ (Nat.cast_nonneg H)
    rw [sub_nonneg, mul_div_assoc', le_div_iff₀ hl2]
    linarith
  have h8 : 8 ≤ t := by
    have : (8 : ℝ) ≤ t := by linarith
    exact_mod_cast this
  obtain ⟨s, hs⟩ : ∃ s, 11 * H + 11 * t = s + 88 := ⟨11 * H + 11 * t - 88, by omega⟩
  have hsR : (s : ℝ) = 11 * H + 11 * t - 88 := by
    have := congrArg (Nat.cast (R := ℝ)) hs
    push_cast at this
    linarith
  have e : 11 * Real.log 2 * ((7 / 11 * (Real.log 3 / Real.log 2) - 1) * H + 8) =
      7 * H * Real.log 3 - 11 * H * Real.log 2 + 88 * Real.log 2 := by
    field_simp; ring
  have ht' := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 11 * Real.log 2)
  rw [e] at ht'
  have h3 : 3 ^ (7 * H) ≤ 2 ^ s := by
    apply pow_le_pow_of_log (by norm_num) (by norm_num)
    push_cast
    rw [hsR]
    linarith
  have hc : 3 ^ 7 * (3 ^ 21 + 1) ^ 11 ≤ 2 ^ 385 := by decide +kernel
  calc 3 ^ (7 * H + 7) * (3 ^ 21 + 1) ^ 11 = 3 ^ (7 * H) * (3 ^ 7 * (3 ^ 21 + 1) ^ 11) := by
        ring
    _ ≤ 2 ^ s * 2 ^ 385 := Nat.mul_le_mul h3 hc
    _ = 2 ^ (11 * (H + t + 27)) := by rw [← pow_add]; congr 1; omega

/-- **Sufficient clock, real form, center `112`:** `t ≥ δ' H + 7` with `δ' = (2/3) log₂ 3 − 1`
gives the condition of `native_receiver_112`. -/
theorem clock112_of_real {H t : ℕ} (ht : (2 / 3 * (Real.log 3 / Real.log 2) - 1) * H + 7 ≤ t) :
    3 ^ (2 * H) * (3 ^ 21 + 1) ^ 3 ≤ 2 ^ (3 * (H + t + 27)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 ≠ 0 := hl2.ne'
  have hδ := log_le_of_pow_le (a := 2) (b := 3) (m := 3) (n := 2) (by norm_num) (by norm_num)
  push_cast at hδ
  have hq : 0 ≤ (2 / 3 * (Real.log 3 / Real.log 2) - 1) * H := by
    apply mul_nonneg _ (Nat.cast_nonneg H)
    rw [sub_nonneg, mul_div_assoc', le_div_iff₀ hl2]
    linarith
  have h7 : 7 ≤ t := by
    have : (7 : ℝ) ≤ t := by linarith
    exact_mod_cast this
  obtain ⟨s, hs⟩ : ∃ s, 3 * H + 3 * t = s + 21 := ⟨3 * H + 3 * t - 21, by omega⟩
  have hsR : (s : ℝ) = 3 * H + 3 * t - 21 := by
    have := congrArg (Nat.cast (R := ℝ)) hs
    push_cast at this
    linarith
  have e : 3 * Real.log 2 * ((2 / 3 * (Real.log 3 / Real.log 2) - 1) * H + 7) =
      2 * H * Real.log 3 - 3 * H * Real.log 2 + 21 * Real.log 2 := by
    field_simp; ring
  have ht' := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 3 * Real.log 2)
  rw [e] at ht'
  have h3 : 3 ^ (2 * H) ≤ 2 ^ s := by
    apply pow_le_pow_of_log (by norm_num) (by norm_num)
    push_cast
    rw [hsR]
    linarith
  have hc : (3 ^ 21 + 1) ^ 3 ≤ 2 ^ 102 := by decide +kernel
  calc 3 ^ (2 * H) * (3 ^ 21 + 1) ^ 3 ≤ 2 ^ s * 2 ^ 102 := Nat.mul_le_mul h3 hc
    _ = 2 ^ (3 * (H + t + 27)) := by rw [← pow_add]; congr 1; omega

/-- **Necessary clock, real form, cycle centers:** the bound of `receiver_clock_lower` gives
`n − H > δ H + 1`. -/
theorem clock_lower_real {H n : ℕ} (h : 3 ^ (7 * H + 197) < 2 ^ (11 * n + 297)) :
    (7 / 11 * (Real.log 3 / Real.log 2) - 1) * H + 1 < (n : ℝ) - H := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 ≠ 0 := hl2.ne'
  have h1 := log_lt_of_pow_lt (by norm_num) h
  have h2 := log_le_of_pow_le (a := 2) (b := 3) (m := 19) (n := 12) (by norm_num) (by norm_num)
  push_cast at h1 h2
  have key : 11 * Real.log 2 * ((7 / 11 * (Real.log 3 / Real.log 2) - 1) * H + 1) <
      11 * Real.log 2 * ((n : ℝ) - H) := by
    have e : 11 * Real.log 2 * ((7 / 11 * (Real.log 3 / Real.log 2) - 1) * H + 1) =
        7 * H * Real.log 3 - 11 * H * Real.log 2 + 11 * Real.log 2 := by
      field_simp
    rw [e]
    linarith
  exact lt_of_mul_lt_mul_left key (by positivity)

/-- **Necessary clock, real form, center `112`:** `n − H > δ' H + 1`. -/
theorem clock112_lower_real {H n : ℕ} (h : 3 ^ (2 * H + 54) < 2 ^ (3 * n + 81)) :
    (2 / 3 * (Real.log 3 / Real.log 2) - 1) * H + 1 < (n : ℝ) - H := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 ≠ 0 := hl2.ne'
  have h1 := log_lt_of_pow_lt (by norm_num) h
  have h2 := log_le_of_pow_le (a := 2) (b := 3) (m := 19) (n := 12) (by norm_num) (by norm_num)
  push_cast at h1 h2
  have key : 3 * Real.log 2 * ((2 / 3 * (Real.log 3 / Real.log 2) - 1) * H + 1) <
      3 * Real.log 2 * ((n : ℝ) - H) := by
    have e : 3 * Real.log 2 * ((2 / 3 * (Real.log 3 / Real.log 2) - 1) * H + 1) =
        2 * H * Real.log 3 - 3 * H * Real.log 2 + 3 * Real.log 2 := by
      field_simp
    rw [e]
    linarith
  exact lt_of_mul_lt_mul_left key (by positivity)

/-- **Price, log form, for any receiver of §6:** `log₂ b ≤ H log₂ 6 + t + 36.5`. -/
theorem price_log {b H t : ℕ} (hb : 0 < b) (h : b < 96236530642 * (6 ^ H * 2 ^ t)) :
    Real.log b / Real.log 2 ≤ H * (Real.log 6 / Real.log 2) + t + 36.5 := by
  have h' : (b : ℝ) ≤ ((96236530642 * (6 ^ H * 2 ^ t) : ℕ) : ℝ) := by exact_mod_cast h.le
  push_cast at h'
  have h1 := Delta72LiftCore.price_log_bound (B := (b : ℝ)) (C := 96236530642) (H := H) (t := t)
    (by exact_mod_cast hb) (by norm_num) (by linarith)
  have h2 := price_const_lt
  linarith

/-- **The native Delta72 receiver in real form, cycle centers.** For
`z ∈ {68, 182, 196, 272, 368, 496}`, any `c` with `2 ^ H ∣ Y c + z` and any `t ≥ δ H + 8`
(`δ = (7/11) log₂ 3 − 1`), some `v ≡ c [MOD 6 ^ H]` has `t` even steps after date `H`,
`T^(H + t) (Y v) < B v`, the receiver meeting, and `log₂ B v ≤ H log₂ 6 + t + 36.5`. -/
theorem native_receiver_real {z c H t : ℕ} (hz : z ∈ cycleCenters) (hcone : 2 ^ H ∣ Y c + z)
    (ht : (7 / 11 * (Real.log 3 / Real.log 2) - 1) * H + 8 ≤ t) :
    ∃ v, v ≡ c [MOD 6 ^ H] ∧ (∀ i < t, Even (shortcutStep^[H + i] (Y v))) ∧
      shortcutStep^[H + t] (Y v) < B v ∧
      (∃ r, r ≤ B v ∧ Row314SmallerTransfers.Meets (9 * B v - 1) r) ∧
      Real.log (B v) / Real.log 2 ≤ H * (Real.log 6 / Real.log 2) + t + 36.5 := by
  obtain ⟨v, hv, -, heven, hrec, hmeet, hprice⟩ := native_receiver hz hcone (clock_of_real ht)
  have hb : 0 < B v := by rw [B_eq]; omega
  exact ⟨v, hv, heven, hrec, hmeet, price_log hb hprice⟩

/-- **The native Delta72 receiver in real form, center `112`:** as `native_receiver_real`, for
`t ≥ δ' H + 7`, `δ' = (2/3) log₂ 3 − 1`. -/
theorem native_receiver_112_real {c H t : ℕ} (hcone : 2 ^ H ∣ Y c + 112)
    (ht : (2 / 3 * (Real.log 3 / Real.log 2) - 1) * H + 7 ≤ t) :
    ∃ v, v ≡ c [MOD 6 ^ H] ∧ (∀ i < t, Even (shortcutStep^[H + i] (Y v))) ∧
      shortcutStep^[H + t] (Y v) < B v ∧
      (∃ r, r ≤ B v ∧ Row314SmallerTransfers.Meets (9 * B v - 1) r) ∧
      Real.log (B v) / Real.log 2 ≤ H * (Real.log 6 / Real.log 2) + t + 36.5 := by
  obtain ⟨v, hv, -, heven, hrec, hmeet, hprice⟩ := native_receiver_112 hcone (clock112_of_real ht)
  have hb : 0 < B v := by rw [B_eq]; omega
  exact ⟨v, hv, heven, hrec, hmeet, price_log hb hprice⟩

/-- **Sharp lower clock in real form, cycle centers:** on the cone class, every receiver clock
`n ≥ H` has `n − H > δ H + 1`. With `native_receiver_real`, the least `t` for which the class
has a receiver at `H + t` satisfies `δ H + 1 < t ≤ ⌈δ H + 8⌉`. -/
theorem receiver_clock_lower_real {z v H n : ℕ} (hz : z ∈ cycleCenters)
    (hcone : 2 ^ H ∣ Y v + z) (hn : H ≤ n) (h : shortcutStep^[n] (Y v) ≤ B v) :
    (7 / 11 * (Real.log 3 / Real.log 2) - 1) * H + 1 < (n : ℝ) - H :=
  clock_lower_real (receiver_clock_lower hz hcone hn h)

/-- **Sharp lower clock in real form, center `112`:** `n − H > δ' H + 1`. -/
theorem receiver_clock_lower_112_real {v H n : ℕ} (hcone : 2 ^ H ∣ Y v + 112) (hn : H ≤ n)
    (h : shortcutStep^[n] (Y v) ≤ B v) :
    (2 / 3 * (Real.log 3 / Real.log 2) - 1) * H + 1 < (n : ℝ) - H :=
  clock112_lower_real (receiver_clock_lower_112 hcone hn h)

/-! ## 8. The uniform clocks are attained within two steps -/

theorem negStep_iterate_seventeen_mul (k : ℕ) : negStep^[11 * k] 17 = 17 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, iterate_add_apply, negStep_iterate_seventeen, ih]

theorem negOddCount_seventeen_mul (k : ℕ) : negOddCount (11 * k) 17 = 7 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, negOddCount_add, ih, negStep_iterate_seventeen_mul, negOddCount_seventeen]
    ring

/-- The upper end `11 J = 7 H + 7` of `center_bounds` holds for `z = 68` at every `H ≡ 10`
mod `11`. -/
theorem negOddCount_68 (k : ℕ) : negOddCount (10 + 11 * k) 68 = 7 * k + 7 := by
  have e : 10 + 11 * k = 2 + (11 * k + 8) := by omega
  rw [e, negOddCount_add, negOddCount_add, (by decide : negStep^[2] 68 = 17),
    negStep_iterate_seventeen_mul, negOddCount_seventeen_mul,
    (by decide : negOddCount 2 68 = 0), (by decide : negOddCount 8 17 = 7)]
  ring

/-- The lower end `11 J = 7 H − 34` of `center_bounds` holds for `z = 496` at every `H ≡ 8`
mod `11`. -/
theorem negOddCount_496 (k : ℕ) : negOddCount (8 + 11 * k) 496 = 7 * k + 2 := by
  rw [negOddCount_add, (by decide : negStep^[8] 496 = 17), negOddCount_seventeen_mul,
    (by decide : negOddCount 8 496 = 2)]
  ring

/-- **The uniform sufficient clock is sharp within two steps.** For `z = 68` and every date
`H = 10 + 11 k`, no member of the cone class has a receiver at `H + s` with `s ≤ δ H + 6`,
while `native_receiver_real` gives one at every `t ≥ δ H + 8`. -/
theorem clock_upper_attained {k v s : ℕ} (hcone : 2 ^ (10 + 11 * k) ∣ Y v + 68)
    (h : shortcutStep^[10 + 11 * k + s] (Y v) ≤ B v) :
    (7 / 11 * (Real.log 3 / Real.log 2) - 1) * ((10 + 11 * k : ℕ) : ℝ) + 6 < s := by
  have h1 := lockCond_of_receiver hcone h
  rw [negOddCount_68] at h1
  have h2 : 3 ^ (7 * k + 28) < 2 ^ (11 * k + s + 38) := by
    have e1 : 3 ^ (7 * k + 28) = 3 ^ (7 * k + 7) * 3 ^ 21 := by
      rw [show 7 * k + 28 = 7 * k + 7 + 21 by omega, pow_add]
    have e2 : 2 ^ (10 + 11 * k + (s + 1) + 27) = 2 ^ (11 * k + s + 38) := by
      rw [show 10 + 11 * k + (s + 1) + 27 = 11 * k + s + 38 by omega]
    have h0 : 3 ^ (7 * k + 7) * 3 ^ 21 < 3 ^ (7 * k + 7) * (3 ^ 21 + 1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity)
    calc 3 ^ (7 * k + 28) = 3 ^ (7 * k + 7) * 3 ^ 21 := e1
      _ < 3 ^ (7 * k + 7) * (3 ^ 21 + 1) := h0
      _ ≤ 2 ^ (10 + 11 * k + (s + 1) + 27) := h1
      _ = 2 ^ (11 * k + s + 38) := e2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 ≠ 0 := hl2.ne'
  have h3 := log_lt_of_pow_lt (by norm_num) h2
  have hδ := log_le_of_pow_le (a := 2) (b := 3) (m := 11) (n := 7) (by norm_num) (by norm_num)
  push_cast at h3 hδ ⊢
  have key : 11 * Real.log 2 * ((7 / 11 * (Real.log 3 / Real.log 2) - 1) * (10 + 11 * k) + 6) <
      11 * Real.log 2 * s := by
    have e : 11 * Real.log 2 * ((7 / 11 * (Real.log 3 / Real.log 2) - 1) * (10 + 11 * k) + 6) =
        7 * (10 + 11 * k) * Real.log 3 - 11 * (10 + 11 * k) * Real.log 2 + 66 * Real.log 2 := by
      field_simp; ring
    rw [e]
    linarith
  exact lt_of_mul_lt_mul_left key (by positivity)

/-- **The necessary clock is sharp within two steps.** For `z = 496` and every date
`H = 8 + 11 k`, every member `c` of the cone class has a lift with a receiver at `H + t` for
every `t ≥ δ H + 3`, while `receiver_clock_lower_real` excludes every `t ≤ δ H + 1`. -/
theorem clock_lower_attained {k c t : ℕ} (hcone : 2 ^ (8 + 11 * k) ∣ Y c + 496)
    (ht : (7 / 11 * (Real.log 3 / Real.log 2) - 1) * ((8 + 11 * k : ℕ) : ℝ) + 3 ≤ t) :
    ∃ v, v ≡ c [MOD 6 ^ (8 + 11 * k)] ∧ v < 2 ^ (8 + 11 * k) + 6 ^ (8 + 11 * k) * 2 ^ t ∧
      (∀ i < t, Even (shortcutStep^[8 + 11 * k + i] (Y v))) ∧
      shortcutStep^[8 + 11 * k + t] (Y v) < B v ∧
      (∃ r, r ≤ B v ∧ Row314SmallerTransfers.Meets (9 * B v - 1) r) ∧
      B v < 96236530642 * (6 ^ (8 + 11 * k) * 2 ^ t) := by
  apply native_receiver_of_lockCond hcone
  rw [negOddCount_496]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 ≠ 0 := hl2.ne'
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h43 := log_le_of_pow_le (a := 2) (b := 3) (m := 4) (n := 3) (by norm_num) (by norm_num)
  push_cast at h43 ht
  have ht' := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 11 * Real.log 2)
  have e : 11 * Real.log 2 * ((7 / 11 * (Real.log 3 / Real.log 2) - 1) * (8 + 11 * k) + 3) =
      7 * (8 + 11 * k) * Real.log 3 - 11 * (8 + 11 * k) * Real.log 2 + 33 * Real.log 2 := by
    field_simp; ring
  rw [e] at ht'
  have h3 : 3 ^ (7 * k + 2) ≤ 2 ^ (11 * k + t + 1) := by
    apply pow_le_pow_of_log (by norm_num) (by norm_num)
    push_cast
    nlinarith
  have hc : (3 : ℕ) ^ 21 + 1 ≤ 2 ^ 34 := by norm_num
  calc 3 ^ (7 * k + 2) * (3 ^ 21 + 1) ≤ 2 ^ (11 * k + t + 1) * 2 ^ 34 := Nat.mul_le_mul h3 hc
    _ = 2 ^ (8 + 11 * k + t + 27) := by
      rw [← pow_add, show 11 * k + t + 1 + 34 = 8 + 11 * k + t + 27 by omega]

end CollatzConjecture.Delta72LiftBridge
