import Mathlib.Tactic

/-!
# General Variable-Clock Trap Bridge for Height-1 `(X = 1, Y = -1)` Tiles

Drafted by Gemini for @jtsonis; compile fixes by Claude.

Generalizes the variable-clock reduction of `n-037d546c03` and the even-level
helper bridge of `n-1ba3448ddb` from `c = 2` (`(2, 5)`, `(2, 15)`) to **every**
`c : ℕ` — simultaneously covering all three `(X = 1, Y = -1)` trap tiles in
Height-1:
  - `(2, 5)`:  `B = 11026 + 18432*k`,   `t = 11`, `c = 2`, `w = 3925 + 6561*k`
  - `(2, 12)`: `B = 683794 + 2359296*k`, `t = 18`, `c = 1`, `w = 51343 + 177147*k`
  - `(2, 15)`: `B = 6582034 + 18874368*k`, `t = 21`, `c = 2`, `w = 185329 + 531441*k`

Note on rank / `OnFloor` (remarks only, NOT proved in this file):
  The helper `h = 2^(c + i - 1) * 3^(i - 1) * u` is proved to bridge
  `(1 + w, 3^c * w - 1)` purely from `T`-invariance of `P` for every `c : ℕ`,
  every `i ≥ 1`, and every odd `u`.
  - It does NOT by itself prove `h` is `OnFloor` or `h < B`.
  - On `(2, 5)` (`t ≡ 31 mod 32`) and `(2, 15)` (`t ≡ 19 mod 32`) at `c = 2, i = 1`,
    `h = w ≡ 244 (mod 288)` IS `OnFloor` and `h < B`.
  - For `i ≥ 2`, `3 ∣ h` and `8 ∣ h`, so `h` is never `OnFloor`.
  - For `(2, 12)` (`c = 1, i = 1`), `h = 2u ≡ 8 (mod 9)`, so `h` is never `OnFloor`.

Connection to Collatz: reduces the `(X = 1, Y = -1)` trap of every Height-1
tile with `T^t(B) = 1 + w`, `T^t(9B - 1) = 3^c * w - 1` to the single pair
comparison `P h ↔ P (9 * h - 1)` at variable depth `k = c + i - 1`. Supporting
lemma only; does not prove `noNontrivialCycle` or `noDivergentOrbit`.
-/

namespace CollatzConjecture.TrapClockBridge

/-- Shortcut Collatz step matching the repository definition. -/
def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem T_even {n : ℕ} (h : n % 2 = 0) : T n = n / 2 := by
  unfold T; exact ite_eq_left h

theorem T_odd {n : ℕ} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  unfold T; exact ite_eq_right (by omega)

theorem T_mul_two (n : ℕ) : T (2 * n) = n := by
  rw [T_even (by omega)]; omega

theorem T_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) : T (2 * n - 1) = 3 * n - 1 := by
  rw [T_odd (by omega)]; omega

theorem T_two_steps_one_branch (m : ℕ) : T (T (1 + 4 * m)) = 1 + 3 * m := by
  have h1 : T (1 + 4 * m) = 2 + 6 * m := by rw [T_odd (by omega)]; omega
  rw [h1, T_even (by omega)]
  omega

theorem T_one_branch_odd (m : ℕ) : T (1 + 2 * m) = 2 + 3 * m := by
  rw [T_odd (by omega)]; omega

/-- Key merge for the helper bridge: holds iff `v` is odd. -/
theorem T_merge_odd {v : ℕ} (hv : v % 2 = 1) : T v = T (1 + 3 * v) := by
  rw [T_odd hv, T_even (by omega)]
  omega

/-- Pure halving: `T^[k] (2^k * v) = v`. -/
theorem iter_two_pow_mul : ∀ k v : ℕ, T^[k] (2 ^ k * v) = v
  | 0, v => by simp
  | k + 1, v => by
    rw [Function.iterate_succ_apply]
    have hpow : 2 ^ (k + 1) * v = 2 * (2 ^ k * v) := by ring
    rw [hpow, T_mul_two]
    exact iter_two_pow_mul k v

/-- The `-1` branch: `T^[k] (2^k * n - 1) = 3^k * n - 1` for `n ≥ 1`. -/
theorem iter_minus_one : ∀ k {n : ℕ}, 1 ≤ n → T^[k] (2 ^ k * n - 1) = 3 ^ k * n - 1
  | 0, n, _ => by simp
  | k + 1, n, hn => by
    rw [Function.iterate_succ_apply]
    have hpow : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by ring
    have hpos : 1 ≤ 2 ^ k * n := Nat.mul_pos (Nat.pow_pos (by decide)) hn
    rw [hpow, T_two_mul_sub_one hpos]
    have ih := iter_minus_one k (n := 3 * n) (by omega)
    have hcomm : 2 ^ k * (3 * n) = 3 * (2 ^ k * n) := by ring
    have hpow3 : 3 ^ k * (3 * n) = 3 ^ (k + 1) * n := by ring
    rw [hcomm, hpow3] at ih
    exact ih

/-- The `1`-loop branch (even clock `2 * i`):
`T^[2 * i] (1 + 4^i * u) = 1 + 3^i * u` (no oddness assumption on `u`). -/
theorem iter_one_branch_even : ∀ i u : ℕ, T^[2 * i] (1 + 4 ^ i * u) = 1 + 3 ^ i * u
  | 0, u => by simp
  | i + 1, u => by
    have hsplit : 2 * (i + 1) = 2 * i + 2 := by ring
    rw [hsplit, Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
        Function.iterate_zero_apply]
    have hpow4 : 1 + 4 ^ (i + 1) * u = 1 + 4 * (4 ^ i * u) := by ring
    rw [hpow4, T_two_steps_one_branch]
    have ih := iter_one_branch_even i (3 * u)
    have hc4 : 4 ^ i * (3 * u) = 3 * (4 ^ i * u) := by ring
    have hc3 : 3 ^ i * (3 * u) = 3 ^ (i + 1) * u := by ring
    rw [hc4, hc3] at ih
    exact ih

/-- The `1`-loop branch (odd clock `2 * i + 1`):
`T^[2 * i + 1] (1 + 2 * 4^i * u) = 2 + 3^(i + 1) * u` (no oddness assumption on `u`). -/
theorem iter_one_branch_odd (i u : ℕ) :
    T^[2 * i + 1] (1 + 2 * 4 ^ i * u) = 2 + 3 ^ (i + 1) * u := by
  rw [Function.iterate_succ_apply']
  have heq : 1 + 2 * 4 ^ i * u = 1 + 4 ^ i * (2 * u) := by ring
  rw [heq, iter_one_branch_even]
  have h1 : 1 + 3 ^ i * (2 * u) = 1 + 2 * (3 ^ i * u) := by ring
  rw [h1, T_one_branch_odd]
  ring

/-- General even variable-clock arms for any `c, i, u : ℕ` with `1 ≤ u`:
`T^[2*i] (1 + 4^i * u) = 1 + 3^i * u` and `T^[2*i] (3^c * 4^i * u - 1) = 3^(c + 2*i) * u - 1`. -/
theorem arms_even (c i : ℕ) {u : ℕ} (hu : 1 ≤ u) :
    T^[2 * i] (1 + 4 ^ i * u) = 1 + 3 ^ i * u ∧
    T^[2 * i] (3 ^ c * 4 ^ i * u - 1) = 3 ^ (c + 2 * i) * u - 1 := by
  refine ⟨iter_one_branch_even i u, ?_⟩
  have h2 : 3 ^ c * 4 ^ i * u = 2 ^ (2 * i) * (3 ^ c * u) := by
    rw [show (4 : ℕ) ^ i = 2 ^ (2 * i) by rw [pow_mul]; norm_num]
    ring
  rw [h2, iter_minus_one (2 * i) (Nat.mul_pos (Nat.pow_pos (by decide)) hu)]
  congr 1
  rw [pow_add]
  ring

/-- General odd variable-clock arms for any `c, i, u : ℕ` with `1 ≤ u`. -/
theorem arms_odd (c i : ℕ) {u : ℕ} (hu : 1 ≤ u) :
    T^[2 * i + 1] (1 + 2 * 4 ^ i * u) = 2 + 3 ^ (i + 1) * u ∧
    T^[2 * i + 1] (3 ^ c * 2 * 4 ^ i * u - 1) = 3 ^ (c + 2 * i + 1) * u - 1 := by
  refine ⟨iter_one_branch_odd i u, ?_⟩
  have h2 : 3 ^ c * 2 * 4 ^ i * u = 2 ^ (2 * i + 1) * (3 ^ c * u) := by
    rw [show (4 : ℕ) ^ i = 2 ^ (2 * i) by rw [pow_mul]; norm_num]
    rw [pow_succ]
    ring
  rw [h2, iter_minus_one (2 * i + 1) (Nat.mul_pos (Nat.pow_pos (by decide)) hu)]
  congr 1
  rw [pow_add, pow_succ]
  ring

/-- Invariance of `P` along iterates of `T`. -/
theorem iter_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (T n)) :
    ∀ k n, P n ↔ P (T^[k] n)
  | 0, n => Iff.rfl
  | k + 1, n => by
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (iter_iff inv k (T n))

/-- **Main general bridge theorem** (covers `(2, 5)`, `(2, 12)`, `(2, 15)` simultaneously):
For any `T`-invariant `P`, any `c : ℕ`, any `i ≥ 1`, and any odd `u ≥ 1`,
with `k := c + i - 1`, `v := 3^(i - 1) * u`, and `h := 2^k * v`:
  `(P h ↔ P (9 * h - 1)) → (P (1 + 4^i * u) ↔ P (3^c * 4^i * u - 1))`. -/
theorem bridge_even {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (T n))
    (c : ℕ) {i u : ℕ} (hi : 1 ≤ i) (hu : u % 2 = 1) :
    let k := c + i - 1
    let h := 2 ^ k * (3 ^ (i - 1) * u)
    (P h ↔ P (9 * h - 1)) →
    (P (1 + 4 ^ i * u) ↔ P (3 ^ c * 4 ^ i * u - 1)) := by
  intro k h hpair
  have hu_pos : 1 ≤ u := by omega
  set v := 3 ^ (i - 1) * u
  have hv_pos : 1 ≤ v := Nat.mul_pos (Nat.pow_pos (by decide)) hu_pos
  have hv_odd : v % 2 = 1 := by
    have h3 : (3 ^ (i - 1)) % 2 = 1 :=
      Nat.odd_iff.mp ((by decide : Odd (3 : ℕ)).pow (n := i - 1))
    rw [Nat.mul_mod, h3, hu]
  have ⟨hx_eq, hy_eq⟩ := arms_even c i hu_pos
  have h1 : T^[k] h = v := iter_two_pow_mul k v
  have h3v : 3 * v = 3 ^ i * u := by
    dsimp [v]
    rw [← mul_assoc, show 3 * 3 ^ (i - 1) = 3 ^ i by
      rw [← pow_succ', show i - 1 + 1 = i by omega]]
  have hmerge : T v = T (1 + 3 ^ i * u) := by
    rw [← h3v]; exact T_merge_odd hv_odd
  have hx_fate : P (1 + 4 ^ i * u) ↔ P h := by
    have a := (iter_iff inv (2 * i) (1 + 4 ^ i * u)).trans (iff_of_eq (congrArg P hx_eq))
    have b := inv (1 + 3 ^ i * u)
    have c' := (iter_iff inv k h).trans (iff_of_eq (congrArg P h1))
    have d := inv v
    exact a.trans (b.trans ((iff_of_eq (congrArg P hmerge.symm)).trans (d.symm.trans c'.symm)))
  have h9h : T^[k] (9 * h - 1) = 3 ^ (c + 2 * i) * u - 1 := by
    have heq : 9 * h = 2 ^ k * (9 * v) := by dsimp [h]; ring
    rw [heq, iter_minus_one k (Nat.mul_pos (by decide) hv_pos)]
    congr 1
    dsimp [v]
    have hexp : k + 2 + (i - 1) = c + 2 * i := by omega
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num]
    rw [show 3 ^ k * (3 ^ 2 * (3 ^ (i - 1) * u)) = (3 ^ k * 3 ^ 2 * 3 ^ (i - 1)) * u by ring]
    rw [← pow_add, ← pow_add, hexp]
  have hy_fate : P (9 * h - 1) ↔ P (3 ^ c * 4 ^ i * u - 1) := by
    have a := (iter_iff inv k (9 * h - 1)).trans (iff_of_eq (congrArg P h9h))
    have b := (iter_iff inv (2 * i) (3 ^ c * 4 ^ i * u - 1)).trans (iff_of_eq (congrArg P hy_eq))
    exact a.trans b.symm
  exact hx_fate.trans (hpair.trans hy_fate)

/-- Lift `bridge_even` back across any prefix clock `t` landing at `(1 + w, 3^c * w - 1)`. -/
theorem tile_bridge_even {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (T n))
    (t c : ℕ) {B i u : ℕ} (hi : 1 ≤ i) (hu : u % 2 = 1)
    (hB : T^[t] B = 1 + 4 ^ i * u)
    (hU : T^[t] (9 * B - 1) = 3 ^ c * 4 ^ i * u - 1) :
    let h := 2 ^ (c + i - 1) * (3 ^ (i - 1) * u)
    (P h ↔ P (9 * h - 1)) → (P B ↔ P (9 * B - 1)) := by
  intro h hpair
  have a := (iter_iff inv t B).trans (iff_of_eq (congrArg P hB))
  have b := bridge_even inv c hi hu hpair
  have c' := (iter_iff inv t (9 * B - 1)).trans (iff_of_eq (congrArg P hU))
  exact a.trans (b.trans c'.symm)

end CollatzConjecture.TrapClockBridge
