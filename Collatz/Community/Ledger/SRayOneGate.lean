import Mathlib
import Collatz.Ledger.ShortcutDualFlux

/-! # S ray: the one-gate reduction `Q(c) ⇒ Q(B)` on `t ≡ 796 (mod 2187)`

Fix `t` with `t % 2187 = 796`. Put `N = 37 + 162 t`, `B = (2^N - 2)/27` and
`c = (2^(N+11) - 17110)/59049`. This file proves the following facts for the shortcut map
`T = shortcutStep`.

* (i) `27 B + 2 = 2^N`, `59049 c + 17110 = 2^(N+11)`, `B % 144 = 10`, `c % 144 = 10` and `c < B`.
* (ii) `T^[13] (9 c - 1) = 2^(N-2) - 1 = T^[2] (9 B - 1)`.
* (iii) `1769481 * T^[86] c < B` and `1769481 * T^[97] B < B`, and both endpoints are positive.
* `one_gate`: let `P` be shortcut-invariant, and labelled below the wallet, meaning `P x ↔ P 1`
  whenever `0 < x` and `1769481 x < B`. Then `(P c ↔ P (9c-1)) → (P B ↔ P (9B-1))`.

Method. `U` is a local copy of the shortcut map. It is proved equal to `shortcutStep` through the
public `shortcutStep_eq_iff_dual_parents`, so no foreign definition is unfolded. Every iterate is
read off the affine law `U^[k] (2^k q + r) = slope k r * q + U^[k] r`, for the residue `r` of the
point mod `2^k`. That residue is the same for every `t` in the class, because `2^N` is divisible
by `2^108`. The 3-adic side uses the single fact that `2` has order `354294 = 162 * 2187` mod `3^12`,
so `2^N ≡ 2^128989 ≡ 236954 (mod 531441)` on the whole class. By CRT the class is exactly
`2^(N-2) = 2^106 * (174908 + 531441 w)`, and every remaining step is an identity or a comparison of
affine functions of `w` with explicit coefficients (`ring`, `norm_num`). The constants are the exact values `slope 13 4329 = 3^8`,
`slope 86 r_c = 3^41` and `slope 97 r_B = 3^48`, checked by the kernel.
-/

namespace CollatzConjecture.SRayOneGate

open CollatzConjecture

/-- A local copy of the shortcut map. -/
def U (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem shortcutStep_eq_U (n : ℕ) : shortcutStep n = U n := by
  unfold U
  split_ifs with h
  · exact shortcutStep_eq_iff_dual_parents.mpr (Or.inl (by omega))
  · exact shortcutStep_eq_iff_dual_parents.mpr (Or.inr ⟨by omega, by omega⟩)

theorem shortcutStep_eq_U_fun : shortcutStep = U := funext shortcutStep_eq_U

/-- The multiplier `3^(number of odd steps)` of the first `k` steps from `r`. -/
def slope : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, r => (if r % 2 = 0 then 1 else 3) * slope k (U r)

theorem U_affine (k q r : ℕ) :
    U (2 ^ (k + 1) * q + r) = (if r % 2 = 0 then 1 else 3) * (2 ^ k * q) + U r := by
  have h : 2 ^ (k + 1) * q = 2 * (2 ^ k * q) := by rw [pow_succ]; ring
  rw [h]
  generalize 2 ^ k * q = m
  unfold U
  split_ifs <;> omega

/-- The affine law: on the residue class of `r` mod `2^k` the first `k` steps are affine. -/
theorem U_iterate_affine (k : ℕ) :
    ∀ q r : ℕ, U^[k] (2 ^ k * q + r) = slope k r * q + U^[k] r := by
  induction k with
  | zero => intro q r; simp [slope]
  | succ k ih =>
    intro q r
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, U_affine,
      show (if r % 2 = 0 then 1 else 3) * (2 ^ k * q) =
        2 ^ k * ((if r % 2 = 0 then 1 else 3) * q) by ring, ih]
    simp only [slope]
    ring

/-! ## The four residue words, checked by the kernel -/

theorem word_c9 : slope 13 4329 = 6561 ∧ U^[13] 4329 = 3469 := by decide +kernel

theorem word_B9 : slope 2 1 = 3 ∧ U^[2] 1 = 1 := by decide +kernel

theorem word_c : slope 86 73347355077051492222881818 = 36472996377170786403 ∧
    U^[86] 73347355077051492222881818 = 34576121377182785167 := by decide +kernel

theorem word_B : slope 97 111506302797853512168691485658 = 79766443076872509863361 ∧
    U^[97] 111506302797853512168691485658 = 56131941424465840274218 := by decide +kernel

/-! ## The class in closed form

On the class, `2^(N-2) = 2^106 * (174908 + 531441 w)` for some `w` (see `class_w`). Then
`B = 2102255229010670441784750120257473498 + 6387498691658813263272859953002446848 w` and `c = 1968641385008620514300488452806266906 + 5981525981032121428067131771261550592 w`, and every fact below is an identity or a comparison
of affine functions of `w` with explicit integer coefficients (`ring`, `norm_num`). -/

theorem core_B144 (w : ℕ) : (2102255229010670441784750120257473498 + 6387498691658813263272859953002446848 * w) % 144 = 10 := by
  rw [show 2102255229010670441784750120257473498 + 6387498691658813263272859953002446848 * w = 2102255229010670441784750120257473498 + 144 * (44357629803186203217172638562516992 * w) by ring,
    Nat.add_mul_mod_self_left]

theorem core_c144 (w : ℕ) : (1968641385008620514300488452806266906 + 5981525981032121428067131771261550592 * w) % 144 = 10 := by
  rw [show 1968641385008620514300488452806266906 + 5981525981032121428067131771261550592 * w = 1968641385008620514300488452806266906 + 144 * (41538374868278621028243970633760768 * w) by ring,
    Nat.add_mul_mod_self_left]

theorem core_cB (w : ℕ) : 1968641385008620514300488452806266906 + 5981525981032121428067131771261550592 * w < 2102255229010670441784750120257473498 + 6387498691658813263272859953002446848 * w :=
  add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul (by norm_num) le_rfl)

theorem core_i1 (w : ℕ) :
    U^[13] (9 * (1968641385008620514300488452806266906 + 5981525981032121428067131771261550592 * w) - 1) = 2 ^ 106 * (174908 + 531441 * w) - 1 := by
  have e : 9 * (1968641385008620514300488452806266906 + 5981525981032121428067131771261550592 * w) - 1 =
      2 ^ 13 * (2162814021615916092371142099030322 + 6571500711583141217358909416669184 * w) + 4329 := by
    apply Nat.sub_eq_of_eq_add; ring
  rw [e, U_iterate_affine, word_c9.1, word_c9.2]
  apply Nat.eq_sub_of_add_eq; ring

theorem core_i2 (w : ℕ) :
    U^[2] (9 * (2102255229010670441784750120257473498 + 6387498691658813263272859953002446848 * w) - 1) = 2 ^ 106 * (174908 + 531441 * w) - 1 := by
  have e : 9 * (2102255229010670441784750120257473498 + 6387498691658813263272859953002446848 * w) - 1 =
      2 ^ 2 * (4730074265274008494015687770579315370 + 14371872056232329842363934894255505408 * w) + 1 := by
    apply Nat.sub_eq_of_eq_add; ring
  rw [e, U_iterate_affine, word_B9.1, word_B9.2]
  apply Nat.eq_sub_of_add_eq; ring

theorem core_i3 (w : ℕ) :
    0 < U^[86] (1968641385008620514300488452806266906 + 5981525981032121428067131771261550592 * w) ∧
      1769481 * U^[86] (1968641385008620514300488452806266906 + 5981525981032121428067131771261550592 * w) < 2102255229010670441784750120257473498 + 6387498691658813263272859953002446848 * w := by
  have e : 1968641385008620514300488452806266906 + 5981525981032121428067131771261550592 * w =
      2 ^ 86 * (25444093542 + 77309411328 * w) + 73347355077051492222881818 := by ring
  rw [e, U_iterate_affine, word_c.1, word_c.2]
  refine ⟨by positivity, ?_⟩
  rw [show 1769481 * (36472996377170786403 * (25444093542 + 77309411328 * w) + 34576121377182785167) =
      1642117883363729198587208215668916233 + 4989415978987259639504107995874197504 * w by ring]
  exact add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul (by norm_num) le_rfl)

theorem core_i4 (w : ℕ) :
    0 < U^[97] (2102255229010670441784750120257473498 + 6387498691658813263272859953002446848 * w) ∧
      1769481 * U^[97] (2102255229010670441784750120257473498 + 6387498691658813263272859953002446848 * w) < 2102255229010670441784750120257473498 + 6387498691658813263272859953002446848 * w := by
  have e : 2102255229010670441784750120257473498 + 6387498691658813263272859953002446848 * w =
      2 ^ 97 * (13267095 + 40310784 * w) + 111506302797853512168691485658 := by ring
  rw [e, U_iterate_affine, word_B.1, word_B.2]
  refine ⟨by positivity, ?_⟩
  rw [show 1769481 * (79766443076872509863361 * (13267095 + 40310784 * w) + 56131941424465840274218) =
      1872586948984702225026478932401823753 + 5689673890018633425402480105619052544 * w by ring]
  rw [← e]
  exact add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul (by norm_num) le_rfl)

/-! ## The class `t ≡ 796 (mod 2187)` -/

theorem two_pow_mod (t : ℕ) (ht : t % 2187 = 796) : 2 ^ (37 + 162 * t) % 531441 = 236954 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = 796 + 2187 * s := ⟨t / 2187, by omega⟩
  have e : 37 + 162 * (796 + 2187 * s) = 128989 + 354294 * s := by ring
  have h1 : 2 ^ 354294 % 531441 = 1 := by decide +kernel
  have h2 : 2 ^ 128989 % 531441 = 236954 := by decide +kernel
  rw [e, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 354294) s 531441, h1, h2, one_pow]
  norm_num

/-- The data of the class: `2^N = 4 Y` with `2^106 ∣ Y` and the residue mod `3^12`. -/
theorem class_data (t : ℕ) (ht : t % 2187 = 796) :
    ∃ K, 0 < K ∧ 2 ^ (37 + 162 * t - 2) = 2 ^ 106 * K ∧
      2 ^ (37 + 162 * t) = 4 * 2 ^ (37 + 162 * t - 2) ∧
      2 ^ (37 + 162 * t + 11) = 2048 * 2 ^ (37 + 162 * t) := by
  refine ⟨2 ^ (37 + 162 * t - 108), by positivity, ?_, ?_, ?_⟩
  · rw [← pow_add]; congr 1; omega
  · rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  · rw [show (2048 : ℕ) = 2 ^ 11 by norm_num, ← pow_add]; congr 1; omega

/-- The class in closed form: `2^(N-2) = 2^106 * (174908 + 531441 w)`. -/
theorem class_w (t : ℕ) (ht : t % 2187 = 796) :
    ∃ w, 2 ^ (37 + 162 * t - 2) = 2 ^ 106 * (174908 + 531441 * w) := by
  obtain ⟨K, -, hY, hX, -⟩ := class_data t ht
  have hm := two_pow_mod t ht
  rw [hX, hY] at hm
  clear hX
  have h278 : (278155 * K) % 531441 = 236954 := by
    rw [← mul_assoc, Nat.mul_mod, show 4 * 2 ^ 106 % 531441 = 278155 by norm_num] at hm
    rw [Nat.mul_mod, show 278155 % 531441 = 278155 by norm_num]
    exact hm
  have hK3 : K % 531441 = 174908 := by
    calc K % 531441 = (63019 * (278155 * K)) % 531441 := by
          rw [show 63019 * (278155 * K) = K + 531441 * (32984 * K) by ring,
            Nat.add_mul_mod_self_left]
      _ = (63019 % 531441 * ((278155 * K) % 531441)) % 531441 := Nat.mul_mod _ _ _
      _ = 174908 := by rw [h278]
  refine ⟨K / 531441, ?_⟩
  rw [hY]
  congr 1
  clear hm h278 hY
  have := Nat.mod_add_div K 531441
  omega

theorem B_closed (w : ℕ) :
    (4 * (2 ^ 106 * (174908 + 531441 * w)) - 2) / 27 = 2102255229010670441784750120257473498 + 6387498691658813263272859953002446848 * w := by
  apply Nat.div_eq_of_eq_mul_left (by norm_num)
  apply Nat.sub_eq_of_eq_add
  ring

theorem c_closed (w : ℕ) :
    (2048 * (4 * (2 ^ 106 * (174908 + 531441 * w))) - 17110) / 59049 = 1968641385008620514300488452806266906 + 5981525981032121428067131771261550592 * w := by
  apply Nat.div_eq_of_eq_mul_left (by norm_num)
  apply Nat.sub_eq_of_eq_add
  ring

/-- (i), (ii) and (iii) at every `t ≡ 796 (mod 2187)`, for `T = shortcutStep`, with
`N = 37 + 162 t`, `B = (2^N - 2)/27` and `c = (2^(N+11) - 17110)/59049` written out. -/
theorem sray_facts (t : ℕ) (ht : t % 2187 = 796) :
    27 * ((2 ^ (37 + 162 * t) - 2) / 27) + 2 = 2 ^ (37 + 162 * t) ∧
    59049 * ((2 ^ (37 + 162 * t + 11) - 17110) / 59049) + 17110 = 2 ^ (37 + 162 * t + 11) ∧
    (2 ^ (37 + 162 * t) - 2) / 27 % 144 = 10 ∧
    (2 ^ (37 + 162 * t + 11) - 17110) / 59049 % 144 = 10 ∧
    (2 ^ (37 + 162 * t + 11) - 17110) / 59049 < (2 ^ (37 + 162 * t) - 2) / 27 ∧
    shortcutStep^[13] (9 * ((2 ^ (37 + 162 * t + 11) - 17110) / 59049) - 1) =
      2 ^ (37 + 162 * t - 2) - 1 ∧
    shortcutStep^[2] (9 * ((2 ^ (37 + 162 * t) - 2) / 27) - 1) = 2 ^ (37 + 162 * t - 2) - 1 ∧
    0 < shortcutStep^[86] ((2 ^ (37 + 162 * t + 11) - 17110) / 59049) ∧
    1769481 * shortcutStep^[86] ((2 ^ (37 + 162 * t + 11) - 17110) / 59049) <
      (2 ^ (37 + 162 * t) - 2) / 27 ∧
    0 < shortcutStep^[97] ((2 ^ (37 + 162 * t) - 2) / 27) ∧
    1769481 * shortcutStep^[97] ((2 ^ (37 + 162 * t) - 2) / 27) <
      (2 ^ (37 + 162 * t) - 2) / 27 := by
  obtain ⟨K, -, -, hX, hX11⟩ := class_data t ht
  obtain ⟨w, hw⟩ := class_w t ht
  rw [hX11, hX, hw, B_closed, c_closed, shortcutStep_eq_U_fun]
  exact ⟨by ring, by ring, core_B144 w, core_c144 w, core_cB w, core_i1 w,
    core_i2 w, (core_i3 w).1, (core_i3 w).2, (core_i4 w).1, (core_i4 w).2⟩

theorem iff_iterate {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k n, P n ↔ P (shortcutStep^[k] n)
  | 0, _ => Iff.rfl
  | k + 1, n => by
    rw [Function.iterate_succ_apply]
    exact (hp n).trans (iff_iterate hp k _)

/-- The one-gate reduction on the S ray: on the class `t ≡ 796 (mod 2187)`, the gate comparison
at `c` gives the (2;1,4) comparison at `B`, for every shortcut-invariant `P` labelled below
`B / 1769481`. -/
theorem one_gate (t : ℕ) (ht : t % 2187 = 796) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hlab : ∀ x, 0 < x → 1769481 * x < (2 ^ (37 + 162 * t) - 2) / 27 → (P x ↔ P 1)) :
    (P ((2 ^ (37 + 162 * t + 11) - 17110) / 59049) ↔
        P (9 * ((2 ^ (37 + 162 * t + 11) - 17110) / 59049) - 1)) →
      (P ((2 ^ (37 + 162 * t) - 2) / 27) ↔ P (9 * ((2 ^ (37 + 162 * t) - 2) / 27) - 1)) := by
  intro hq
  obtain ⟨-, -, -, -, -, h13, h2, p86, l86, p97, l97⟩ := sray_facts t ht
  set B := (2 ^ (37 + 162 * t) - 2) / 27
  set c := (2 ^ (37 + 162 * t + 11) - 17110) / 59049
  have hB1 : P B ↔ P 1 := (iff_iterate hp 97 B).trans (hlab _ p97 l97)
  have hc1 : P c ↔ P 1 := (iff_iterate hp 86 c).trans (hlab _ p86 l86)
  have hmid : P (9 * c - 1) ↔ P (9 * B - 1) := by
    rw [iff_iterate hp 13 (9 * c - 1), iff_iterate hp 2 (9 * B - 1), h13, h2]
  exact hB1.trans (hc1.symm.trans (hq.trans hmid))

#print axioms sray_facts
#print axioms one_gate

end CollatzConjecture.SRayOneGate
