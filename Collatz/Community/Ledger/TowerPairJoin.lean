import Collatz.Community.Ledger.BlockRunDescent

/-!
# (2;1,4) tower cells: the four-step identity, the peak, the sibling pair, the free fork

`T` is the shortcut map of `BlockRunDescent` (`T n = n/2` or `(3n+1)/2`).
A (2;1,4) parent is `B = 10 + 144 k`; its ray-0 request source is `4B - 1 = 576 k + 39`.
Write `243 k + 17 = 2^h · w` with `w` odd (`h` unbounded over the family).

* `four_step`: `T^4 (576 k + 39) = 972 k + 67 = 2^(h+2) w - 1`, for every `k`.
* `ascent`: if `y + 1 = 2^(j+m) · w` with `w > 0`, then `T^j y + 1 = 3^j · 2^m · w`
  (`j` odd steps in a row), for every `j, m`.
* `source_peak`: `T^(h+6) (576 k + 39) + 1 = 3^(h+2) · w`.
* `sibling_peak`: the smaller sibling `U₁ = 486 k + 33 = 2^(h+1) w - 1 < 576 k + 39`
  reaches `T^(h+1) U₁ + 1 = 3^(h+1) · w`; so the two peaks are `x₁ = 3^(h+1)w - 1` and
  `x = 3^(h+2) w - 1 = 3 x₁ + 2` (`peak_pair`).
* `tower_join`: any join `T^t x = T^t' x₁` of the peaks joins the source to the smaller
  sibling: `T^(t+h+6) (576k+39) = T^(t'+h+1) (486k+33)`.
* Pair chain on `{v, a·v + c}` (`a` odd): the four parity transitions
  `pair_odd_even`, `pair_odd_odd`, `pair_even_even`, `pair_even_odd`, and the
  coalescence step `pair_coalesce` (`v` odd: `T (3v+1) = T v`).
* `fork`: `y ≡ 2 (mod 4)` gives `T^2 (3y+2) = T^2 y`.
* `free_fork`: for **every** height `h`, if `3^h · w ≡ 1 (mod 4)` then
  `T^(h+8) (576 k + 39) = T^(h+3) (486 k + 33)` with `486 k + 33 < 576 k + 39`:
  the ray-0 source is joined to a smaller positive integer, hence is not a component
  minimum. This is half of all odd `w` (the class `w ≡ 3^h mod 4`), uniformly in `h`.

These make the height-uniform part of n-402bbeffec / n-8dae0cb362 (mali) Lean-checked.
No statement here claims either open Collatz step.
-/

namespace CollatzConjecture.TowerPairJoin

open CollatzConjecture.BlockRunDescent

theorem T_odd' {n : ℕ} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  have := two_mul_T_odd h; omega

theorem T_even' {n : ℕ} (h : n % 2 = 0) : T n = n / 2 := by
  have := two_mul_T_even h; omega

/-- **Four-step identity.** `T^4 (4B-1) = 4(243k+17) - 1` for `B = 10 + 144 k`. -/
theorem four_step (k : ℕ) : T^[4] (576 * k + 39) = 972 * k + 67 := by
  have h1 : T (576 * k + 39) = 864 * k + 59 := by rw [T_odd' (by omega)]; omega
  have h2 : T (864 * k + 59) = 1296 * k + 89 := by rw [T_odd' (by omega)]; omega
  have h3 : T (1296 * k + 89) = 1944 * k + 134 := by rw [T_odd' (by omega)]; omega
  have h4 : T (1944 * k + 134) = 972 * k + 67 := by rw [T_even' (by omega)]; omega
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, h1, h2, h3, h4]

/-- **Ascent.** `j` consecutive odd steps from `2^(j+m) w - 1`. -/
theorem ascent (j : ℕ) : ∀ (m w y : ℕ), 0 < w → y + 1 = 2 ^ (j + m) * w →
    T^[j] y + 1 = 3 ^ j * 2 ^ m * w := by
  induction j with
  | zero => intro m w y _ hy; simpa using hy
  | succ j ih =>
    intro m w y hw hy
    rw [Function.iterate_succ_apply]
    have hX : y + 1 = 2 * (2 ^ (j + m) * w) := by
      rw [hy, show j + 1 + m = (j + m) + 1 by omega, pow_succ]; ring
    have hpos : 0 < 2 ^ (j + m) * w := Nat.mul_pos (by positivity) hw
    have hT : T y + 1 = 2 ^ (j + m) * (3 * w) := by
      rw [T_odd' (by omega)]
      have : 2 ^ (j + m) * (3 * w) = 3 * (2 ^ (j + m) * w) := by ring
      rw [this]; omega
    rw [ih m (3 * w) (T y) (by omega) hT]; ring

/-- **Source peak.** -/
theorem source_peak {k h w : ℕ} (hk : 243 * k + 17 = 2 ^ h * w) :
    T^[h + 6] (576 * k + 39) + 1 = 3 ^ (h + 2) * w := by
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0] at hk; omega
    · exact h0
  rw [show h + 6 = (h + 2) + 4 by omega, Function.iterate_add_apply, four_step]
  have := ascent (h + 2) 0 w (972 * k + 67) hw (by rw [add_zero, pow_add]; nlinarith)
  simpa using this

/-- **Sibling peak.** -/
theorem sibling_peak {k h w : ℕ} (hk : 243 * k + 17 = 2 ^ h * w) :
    T^[h + 1] (486 * k + 33) + 1 = 3 ^ (h + 1) * w := by
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0] at hk; omega
    · exact h0
  have := ascent (h + 1) 0 w (486 * k + 33) hw (by rw [add_zero, pow_succ]; nlinarith)
  simpa using this

/-- The sibling is smaller than the source. -/
theorem sibling_lt (k : ℕ) : 486 * k + 33 < 576 * k + 39 := by omega

/-- The two peaks form the pair `(x₁, 3 x₁ + 2)`. -/
theorem peak_pair {k h w : ℕ} (hk : 243 * k + 17 = 2 ^ h * w) :
    T^[h + 6] (576 * k + 39) = 3 * T^[h + 1] (486 * k + 33) + 2 := by
  have h1 := source_peak hk
  have h2 := sibling_peak hk
  have : 3 ^ (h + 2) * w = 3 * (3 ^ (h + 1) * w) := by ring
  omega

/-- **Join transport.** A join of the peaks joins the source to the smaller sibling. -/
theorem tower_join {k h w : ℕ} (hk : 243 * k + 17 = 2 ^ h * w) {t t' : ℕ}
    (hj : T^[t] (3 * T^[h + 1] (486 * k + 33) + 2) = T^[t'] (T^[h + 1] (486 * k + 33))) :
    T^[t + (h + 6)] (576 * k + 39) = T^[t' + (h + 1)] (486 * k + 33) := by
  rw [Function.iterate_add_apply T t (h + 6), Function.iterate_add_apply T t' (h + 1), peak_pair hk, hj]

/-! ### The pair chain on `{v, a v + c}` -/

theorem pair_odd_even {a v c : ℕ} (ha : a % 2 = 1) (hv : v % 2 = 1) (hc : c % 2 = 0) :
    2 * T (a * v + c) + a = 2 * a * T v + 3 * c + 1 := by
  have hp : (a * v + c) % 2 = 1 := by simp [Nat.add_mod, Nat.mul_mod, ha, hv, hc]
  have e1 := two_mul_T_odd hp
  have e2 := two_mul_T_odd hv
  have e3 : 2 * a * T v = a * (3 * v + 1) := by rw [← e2]; ring
  nlinarith

theorem pair_odd_odd {b v c : ℕ} (hb : b % 2 = 1) (hv : v % 2 = 1) (hc : c % 2 = 1) :
    2 * T (3 * b * v + c) + b = 2 * b * T v + c := by
  have hp : (3 * b * v + c) % 2 = 0 := by simp [Nat.add_mod, Nat.mul_mod, hb, hv, hc]
  have e1 := two_mul_T_even hp
  have e2 := two_mul_T_odd hv
  have e3 : 2 * b * T v = b * (3 * v + 1) := by rw [← e2]; ring
  nlinarith

theorem pair_even_even {a v c : ℕ} (ha : a % 2 = 1) (hv : v % 2 = 0) (hc : c % 2 = 0) :
    2 * T (a * v + c) = 2 * a * T v + c := by
  have hp : (a * v + c) % 2 = 0 := by simp [Nat.add_mod, Nat.mul_mod, ha, hv, hc]
  have e1 := two_mul_T_even hp
  have e2 := two_mul_T_even hv
  have e3 : 2 * a * T v = a * v := by
    calc 2 * a * T v = a * (2 * T v) := by ring
      _ = a * v := by rw [e2]
  nlinarith

theorem pair_even_odd {a v c : ℕ} (ha : a % 2 = 1) (hv : v % 2 = 0) (hc : c % 2 = 1) :
    2 * T (a * v + c) = 6 * a * T v + 3 * c + 1 := by
  have hp : (a * v + c) % 2 = 1 := by simp [Nat.add_mod, Nat.mul_mod, ha, hv, hc]
  have e1 := two_mul_T_odd hp
  have e2 := two_mul_T_even hv
  have e3 : 6 * a * T v = 3 * (a * v) := by
    calc 6 * a * T v = 3 * (a * (2 * T v)) := by ring
      _ = 3 * (a * v) := by rw [e2]
  nlinarith

/-- Coalescence: the pair `(v, 3v+1)` with `v` odd meets in one step. -/
theorem pair_coalesce {v : ℕ} (hv : v % 2 = 1) : T (3 * v + 1) = T v := by
  rw [T_even' (by omega), T_odd' hv]

/-- **The free fork.** `y ≡ 2 (mod 4)`: `T^2 (3y+2) = T^2 y`. -/
theorem fork {y : ℕ} (hy : y % 4 = 2) : T^[2] (3 * y + 2) = T^[2] y := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  have h1 : T (3 * y + 2) = 3 * (y / 2) + 1 := by rw [T_even' (by omega)]; omega
  have h2 : T y = y / 2 := T_even' (by omega)
  rw [h1, h2, pair_coalesce (by omega)]

/-- **Free fork on every (2;1,4) tower cell, uniformly in the height `h`.**
If `243 k + 17 = 2^h w` and `3^h w ≡ 1 (mod 4)`, the ray-0 source `576 k + 39` and the
smaller sibling `486 k + 33` meet: `T^(h+8)` of the first equals `T^(h+3)` of the second. -/
theorem free_fork {k h w : ℕ} (hk : 243 * k + 17 = 2 ^ h * w) (hmod : 3 ^ h * w % 4 = 1) :
    T^[h + 8] (576 * k + 39) = T^[h + 3] (486 * k + 33) ∧ 486 * k + 33 < 576 * k + 39 := by
  refine ⟨?_, sibling_lt k⟩
  have h2 := sibling_peak hk
  have hy : T^[h + 1] (486 * k + 33) % 4 = 2 := by
    have : 3 ^ (h + 1) * w = 3 * (3 ^ h * w) := by ring
    omega
  have := tower_join hk (t := 2) (t' := 2) (fork hy)
  rw [show h + 8 = 2 + (h + 6) by omega, show h + 3 = 2 + (h + 1) by omega]
  exact this

/-- Concrete instance: `k = 0` (`B = 10`, `17 = 2^0 · 17`, `17 ≡ 1 mod 4`):
`T^8 39 = T^3 33`. -/
example : T^[8] 39 = T^[3] 33 := (free_fork (k := 0) (h := 0) (w := 17) (by norm_num)
  (by norm_num)).1

end CollatzConjecture.TowerPairJoin
