import Mathlib
import Collatz.Community.Ledger.TriplingMersenneClockCore

/-!
# Positive ordinary grade transport and the 4411 / 7444 adjacent-grade ladders
(n-c407df3af1, items 1 and 2: the ordinary-clock part)

For every shortcut-invariant `P` (`hp : ∀ n, P n ↔ P (shortcutStep n)`):

* `grade`: `P (1 + 2^h * 3^e * n) ↔ P (1 + 2^(h+2e) * n)` for all `h e n`
  (one `OH` pair: `T^[2] (1 + 2^(h+2) 3^e n) = 1 + 2^h 3^(e+1) n`).
* `ladder4411`: for `G ≥ 32`, `H = 35 + G%2`, `E = (G+7-H)/2`, `C_G = 4411 + 2^H 3^E n`,
  `(P C_G ↔ P (9 C_G - 1)) ↔ (P (1 + 2^G n) ↔ P (1 + 2^(G+1) n))`.
  Lower arm: `T^[33] 4411 = 1` with 13 odd steps. Upper arm: `T^[35] 39698 = 2`,
  `T^[36] 39698 = 1`, 13 odd steps; at `H = 35` the value `2 + 3^(E+15) n` is reached
  from `1 + 2·3^(E+14) n` by one legal odd step.
* `ladder7444`: for `G ≥ 26`, `J = 31 + G%2`, `F = (G+9-J)/2`, `D_G = 7444 + 2^J 3^F n`,
  the same adjacent-grade equivalence (`T^[29] 7444 = 1`, `T^[31] 66995 = 2`,
  `T^[32] 66995 = 1`, 10 odd steps each).
* `ladder_link`: `16 D_G = 27 C_G + 7` for `G ≥ 32`.
* `C4411_row`: `C_G ≡ 91 mod 144` (row 303) for `G ≥ 32`; `D7444_row`: `D_G ≡ 244 mod 288`
  (row 224) for `G ≥ 26`.

Every statement holds for all `n` (no positivity needed). Exact heights, the index
classes and items 3-5 of the note are not part of this file.
-/

namespace CollatzConjecture.TriplingGradeLadders

open Function

private theorem even_step {x : ℕ} (h : x % 2 = 0) : shortcutStep x = x / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

private theorem odd_step {x : ℕ} (h : x % 2 = 1) : shortcutStep x = (3 * x + 1) / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

/-- One shortcut step on naturals. -/
def nxt (c : ℕ) : ℕ := if c % 2 = 0 then c / 2 else (3 * c + 1) / 2

/-- `pos c k = T^[k] c`. -/
def pos : ℕ → ℕ → ℕ
  | c, 0 => c
  | c, k + 1 => pos (nxt c) k

/-- Number of odd steps among the first `k` steps from `c`. -/
def odds : ℕ → ℕ → ℕ
  | _, 0 => 0
  | c, k + 1 => odds (nxt c) k + c % 2

theorem step_aff (c y : ℕ) : shortcutStep (c + 2 * y) = nxt c + 3 ^ (c % 2) * y := by
  unfold nxt
  rcases Nat.mod_two_eq_zero_or_one c with h | h
  · rw [even_step (by omega), if_pos h, h, pow_zero, one_mul]; omega
  · rw [odd_step (by omega), if_neg (by omega), h, pow_one]; omega

/-- Affine transport of a prefix of length `k ≤ H`. -/
theorem affine (k : ℕ) : ∀ c H m, k ≤ H →
    shortcutStep^[k] (c + 2 ^ H * m) = pos c k + 2 ^ (H - k) * 3 ^ (odds c k) * m := by
  induction k with
  | zero => intro c H m _; simp [pos, odds]
  | succ k ih =>
    intro c H m hk
    obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
    rw [iterate_succ_apply, show 2 ^ (H' + 1) * m = 2 * (2 ^ H' * m) by ring, step_aff,
      show 3 ^ (c % 2) * (2 ^ H' * m) = 2 ^ H' * (3 ^ (c % 2) * m) by ring,
      ih _ _ _ (by omega)]
    simp only [pos, odds]
    rw [show H' + 1 - (k + 1) = H' - k by omega]
    ring

theorem iter_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k generalizing x with
  | zero => exact Iff.rfl
  | succ k ih => rw [iterate_succ_apply]; exact (hp x).trans (ih _)

theorem two_step (h e n : ℕ) :
    shortcutStep^[2] (1 + 2 ^ (h + 2) * (3 ^ e * n)) = 1 + 2 ^ h * (3 ^ (e + 1) * n) := by
  rw [affine 2 1 (h + 2) _ (by omega), show pos 1 2 = 1 by decide,
    show odds 1 2 = 1 by decide, show h + 2 - 2 = h by omega]
  ring

/-- Positive ordinary grade transport. -/
theorem grade {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h e n : ℕ) :
    P (1 + 2 ^ h * (3 ^ e * n)) ↔ P (1 + 2 ^ (h + 2 * e) * n) := by
  induction e generalizing h with
  | zero => simp
  | succ e ih =>
    have h1 := iter_iff hp 2 (1 + 2 ^ (h + 2) * (3 ^ e * n))
    rw [two_step] at h1
    rw [← h1, ih (h + 2), show h + 2 + 2 * e = h + 2 * (e + 1) by ring]

theorem grade' {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h e n : ℕ) :
    P (1 + 2 ^ h * 3 ^ e * n) ↔ P (1 + 2 ^ (h + 2 * e) * n) := by
  rw [mul_assoc]; exact grade hp h e n

private theorem nine_sub (c c' x : ℕ) (h : 9 * c = c' + 1) : 9 * (c + x) - 1 = c' + 9 * x := by
  omega

/-! ## The 4411 ladder -/

theorem lo4411 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (H E n : ℕ) (hH : 33 ≤ H) :
    P (4411 + 2 ^ H * (3 ^ E * n)) ↔ P (1 + 2 ^ (H - 33 + 2 * (E + 13)) * n) := by
  rw [iter_iff hp 33, affine 33 4411 H _ hH, show pos 4411 33 = 1 by decide,
    show odds 4411 33 = 13 by decide,
    show 2 ^ (H - 33) * 3 ^ 13 * (3 ^ E * n) = 2 ^ (H - 33) * (3 ^ (E + 13) * n) by ring]
  exact grade hp _ _ _

theorem up4411e {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (E n : ℕ) :
    P (9 * (4411 + 2 ^ 35 * (3 ^ E * n)) - 1) ↔ P (1 + 2 ^ (1 + 2 * (E + 14)) * n) := by
  rw [nine_sub 4411 39698 _ (by norm_num),
    show 9 * (2 ^ 35 * (3 ^ E * n)) = 2 ^ 35 * (3 ^ (E + 2) * n) by ring,
    iter_iff hp 35, affine 35 39698 35 _ le_rfl, show pos 39698 35 = 2 by decide,
    show odds 39698 35 = 13 by decide]
  have eq : shortcutStep (1 + 2 * (3 ^ (E + 14) * n)) =
      2 + 2 ^ (35 - 35) * 3 ^ 13 * (3 ^ (E + 2) * n) := by
    rw [step_aff]; simp only [nxt]; norm_num <;> ring
  rw [← eq, ← hp, ← grade hp 1 (E + 14) n, pow_one]

theorem up4411o {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (E n : ℕ) :
    P (9 * (4411 + 2 ^ 36 * (3 ^ E * n)) - 1) ↔ P (1 + 2 ^ (0 + 2 * (E + 15)) * n) := by
  rw [nine_sub 4411 39698 _ (by norm_num),
    show 9 * (2 ^ 36 * (3 ^ E * n)) = 2 ^ 36 * (3 ^ (E + 2) * n) by ring,
    iter_iff hp 36, affine 36 39698 36 _ le_rfl, show pos 39698 36 = 1 by decide,
    show odds 39698 36 = 13 by decide,
    show 2 ^ (36 - 36) * 3 ^ 13 * (3 ^ (E + 2) * n) = 2 ^ 0 * (3 ^ (E + 15) * n) by ring]
  exact grade hp _ _ _

/-- `C_G = 4411 + 2^H 3^E n`, `H = 35 + G%2`, `E = (G+7-H)/2`. -/
def C4411 (G n : ℕ) : ℕ := 4411 + 2 ^ (35 + G % 2) * (3 ^ ((G + 7 - (35 + G % 2)) / 2) * n)

/-- The calibrated 4411 ladder: the gate `Q(C_G)` is the adjacent-grade comparison. -/
theorem ladder4411 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (G n : ℕ)
    (hG : 32 ≤ G) :
    (P (C4411 G n) ↔ P (9 * C4411 G n - 1)) ↔ (P (1 + 2 ^ G * n) ↔ P (1 + 2 ^ (G + 1) * n)) := by
  unfold C4411
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' G
  · rw [show 35 + 2 * k % 2 = 35 by omega, show (2 * k + 7 - 35) / 2 = k - 14 by omega]
    have L := lo4411 hp 35 (k - 14) n (by norm_num)
    have U := up4411e hp (k - 14) n
    rw [show 35 - 33 + 2 * (k - 14 + 13) = 2 * k by omega] at L
    rw [show 1 + 2 * (k - 14 + 14) = 2 * k + 1 by omega] at U
    exact iff_congr L U
  · rw [show 35 + (2 * k + 1) % 2 = 36 by omega, show (2 * k + 1 + 7 - 36) / 2 = k - 14 by omega]
    have L := lo4411 hp 36 (k - 14) n (by norm_num)
    have U := up4411o hp (k - 14) n
    rw [show 36 - 33 + 2 * (k - 14 + 13) = 2 * k + 1 by omega] at L
    rw [show 0 + 2 * (k - 14 + 15) = 2 * k + 1 + 1 by omega] at U
    exact iff_congr L U

/-! ## The 7444 ladder -/

theorem lo7444 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (J F n : ℕ) (hJ : 29 ≤ J) :
    P (7444 + 2 ^ J * (3 ^ F * n)) ↔ P (1 + 2 ^ (J - 29 + 2 * (F + 10)) * n) := by
  rw [iter_iff hp 29, affine 29 7444 J _ hJ, show pos 7444 29 = 1 by decide,
    show odds 7444 29 = 10 by decide,
    show 2 ^ (J - 29) * 3 ^ 10 * (3 ^ F * n) = 2 ^ (J - 29) * (3 ^ (F + 10) * n) by ring]
  exact grade hp _ _ _

theorem up7444e {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (F n : ℕ) :
    P (9 * (7444 + 2 ^ 31 * (3 ^ F * n)) - 1) ↔ P (1 + 2 ^ (1 + 2 * (F + 11)) * n) := by
  rw [nine_sub 7444 66995 _ (by norm_num),
    show 9 * (2 ^ 31 * (3 ^ F * n)) = 2 ^ 31 * (3 ^ (F + 2) * n) by ring,
    iter_iff hp 31, affine 31 66995 31 _ le_rfl, show pos 66995 31 = 2 by decide,
    show odds 66995 31 = 10 by decide]
  have eq : shortcutStep (1 + 2 * (3 ^ (F + 11) * n)) =
      2 + 2 ^ (31 - 31) * 3 ^ 10 * (3 ^ (F + 2) * n) := by
    rw [step_aff]; simp only [nxt]; norm_num <;> ring
  rw [← eq, ← hp, ← grade hp 1 (F + 11) n, pow_one]

theorem up7444o {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (F n : ℕ) :
    P (9 * (7444 + 2 ^ 32 * (3 ^ F * n)) - 1) ↔ P (1 + 2 ^ (0 + 2 * (F + 12)) * n) := by
  rw [nine_sub 7444 66995 _ (by norm_num),
    show 9 * (2 ^ 32 * (3 ^ F * n)) = 2 ^ 32 * (3 ^ (F + 2) * n) by ring,
    iter_iff hp 32, affine 32 66995 32 _ le_rfl, show pos 66995 32 = 1 by decide,
    show odds 66995 32 = 10 by decide,
    show 2 ^ (32 - 32) * 3 ^ 10 * (3 ^ (F + 2) * n) = 2 ^ 0 * (3 ^ (F + 12) * n) by ring]
  exact grade hp _ _ _

/-- `D_G = 7444 + 2^J 3^F n`, `J = 31 + G%2`, `F = (G+9-J)/2`. -/
def D7444 (G n : ℕ) : ℕ := 7444 + 2 ^ (31 + G % 2) * (3 ^ ((G + 9 - (31 + G % 2)) / 2) * n)

/-- The direct 7444 ladder. -/
theorem ladder7444 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (G n : ℕ)
    (hG : 26 ≤ G) :
    (P (D7444 G n) ↔ P (9 * D7444 G n - 1)) ↔ (P (1 + 2 ^ G * n) ↔ P (1 + 2 ^ (G + 1) * n)) := by
  unfold D7444
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' G
  · rw [show 31 + 2 * k % 2 = 31 by omega, show (2 * k + 9 - 31) / 2 = k - 11 by omega]
    have L := lo7444 hp 31 (k - 11) n (by norm_num)
    have U := up7444e hp (k - 11) n
    rw [show 31 - 29 + 2 * (k - 11 + 10) = 2 * k by omega] at L
    rw [show 1 + 2 * (k - 11 + 11) = 2 * k + 1 by omega] at U
    exact iff_congr L U
  · rw [show 31 + (2 * k + 1) % 2 = 32 by omega, show (2 * k + 1 + 9 - 32) / 2 = k - 11 by omega]
    have L := lo7444 hp 32 (k - 11) n (by norm_num)
    have U := up7444o hp (k - 11) n
    rw [show 32 - 29 + 2 * (k - 11 + 10) = 2 * k + 1 by omega] at L
    rw [show 0 + 2 * (k - 11 + 12) = 2 * k + 1 + 1 by omega] at U
    exact iff_congr L U

/-- For `G ≥ 32`, `D_G = (27 C_G + 7)/16`. -/
theorem ladder_link (G n : ℕ) (hG : 32 ≤ G) : 16 * D7444 G n = 27 * C4411 G n + 7 := by
  unfold D7444 C4411
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' G
  · rw [show 31 + 2 * k % 2 = 31 by omega, show (2 * k + 9 - 31) / 2 = (k - 14) + 3 by omega,
      show 35 + 2 * k % 2 = 35 by omega, show (2 * k + 7 - 35) / 2 = k - 14 by omega]
    ring
  · rw [show 31 + (2 * k + 1) % 2 = 32 by omega,
      show (2 * k + 1 + 9 - 32) / 2 = (k - 14) + 3 by omega,
      show 35 + (2 * k + 1) % 2 = 36 by omega, show (2 * k + 1 + 7 - 36) / 2 = k - 14 by omega]
    ring

/-- `C_G` lies in row 303 (`91 mod 144`) for `G ≥ 32`. -/
theorem C4411_row (G n : ℕ) (hG : 32 ≤ G) : C4411 G n % 144 = 91 := by
  unfold C4411
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' G
  · rw [show 35 + 2 * k % 2 = 35 by omega, show (2 * k + 7 - 35) / 2 = (k - 16) + 2 by omega,
      show 2 ^ 35 * (3 ^ (k - 16 + 2) * n) = 144 * (2 ^ 31 * (3 ^ (k - 16) * n)) by ring]
    generalize 2 ^ 31 * (3 ^ (k - 16) * n) = x
    omega
  · rw [show 35 + (2 * k + 1) % 2 = 36 by omega,
      show (2 * k + 1 + 7 - 36) / 2 = (k - 16) + 2 by omega,
      show 2 ^ 36 * (3 ^ (k - 16 + 2) * n) = 144 * (2 ^ 32 * (3 ^ (k - 16) * n)) by ring]
    generalize 2 ^ 32 * (3 ^ (k - 16) * n) = x
    omega

/-- `D_G` lies in row 224 (`244 mod 288`) for `G ≥ 26`. -/
theorem D7444_row (G n : ℕ) (hG : 26 ≤ G) : D7444 G n % 288 = 244 := by
  unfold D7444
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' G
  · rw [show 31 + 2 * k % 2 = 31 by omega, show (2 * k + 9 - 31) / 2 = (k - 13) + 2 by omega,
      show 2 ^ 31 * (3 ^ (k - 13 + 2) * n) = 288 * (2 ^ 26 * (3 ^ (k - 13) * n)) by ring]
    generalize 2 ^ 26 * (3 ^ (k - 13) * n) = x
    omega
  · rw [show 31 + (2 * k + 1) % 2 = 32 by omega,
      show (2 * k + 1 + 9 - 32) / 2 = (k - 13) + 2 by omega,
      show 2 ^ 32 * (3 ^ (k - 13 + 2) * n) = 288 * (2 ^ 27 * (3 ^ (k - 13) * n)) by ring]
    generalize 2 ^ 27 * (3 ^ (k - 13) * n) = x
    omega

#print axioms grade'
#print axioms ladder4411
#print axioms ladder7444
#print axioms ladder_link
#print axioms C4411_row
#print axioms D7444_row

end CollatzConjecture.TriplingGradeLadders
