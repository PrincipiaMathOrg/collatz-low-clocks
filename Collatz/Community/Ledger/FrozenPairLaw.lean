import Mathlib
import Collatz.Community.Ledger.WalletCertifiedSharpTail

/-!
# Frozen pairs merge almost surely, with tail between `1/√(3D)` and `C (Δ + v + w)/√D`

Write `T = shortcutStep`. A *frozen pair* is `X = v + u`, `Y = w + 3^Δ u` with `u` odd.
`Merged v w Δ D u` says `T^D X = T^D Y` at the equal clock `D` for every lift `u + 2^D n` of `u`,
i.e. on the whole cylinder of `u` mod `2^D`. `tail v w Δ D` is the share of the `2^(D-1)` odd
residues `u mod 2^D` that are not merged at clock `D`. Read 2-adically, it is the Haar probability
that a uniformly random odd `u` has not merged by clock `D`: on each cylinder both sides are affine
in the lift, so they agree identically or at one point at most.

**Classification** (`identical_iff`, `trivial_tail`). Exactly two families of frozen pairs have
tail `0` from clock `1` on: `Y = X` (`Δ = 0`, `v = w`) and `Y = 3X + 1` with `X` odd (`Δ = 1`,
`v` even, `w = 3v + 1`). Both merge at clock `1` on every odd cylinder (`Trivial`).

**Two-sided law.** Every other frozen pair satisfies, at every clock `D ≥ 1`,
* `1 / √(3D) ≤ tail v w Δ D` (`le_tail`; `tail_floor` gives `1 / √(3D - 2)`);
* `(Δ - 1) / √((Δ - 1)² + 3D) ≤ tail v w Δ D` when `Δ ≥ 2` (`le_tail_gap`);
* `tail v w Δ D ≤ 2^424 (3 + Δ + v + w) / √D` (`tail_le`, for every frozen pair and every `D`).
So the tail is `Θ(1/√D)`, and for bounded `v, w` it is `Θ(Δ/√D)` while `Δ ≤ √D`: linear in the
gap on both sides. The constant `3` of the floor is optimal (`tail_constant_optimal`): the pair
`Y = 3X + 2`, i.e. `(v, w, Δ) = (1, 5, 1)`, has `tail 2 = 1/2 = 1 / √(1 + 3 · 1)`
(`tail_attained`). Consequences: `tail → 0`, so **every frozen pair merges for Haar-almost every
odd `u`** (`tail_tendsto`); the expected merge clock is infinite (`tail_mean`); and on natural
numbers the odd `u` whose pair never meets at equal clocks form a `PairedWalk.Sparse` set
(`never_sparse`): density zero in every long interval, uniformly.

**The floor in general.** Section 1 proves the floor for @kelvinleung's paired walk `PairedWalk`
(state `(k, c)` for the pair `x, 3^k x + c`). From every state other than `(0, 0)` the walk survives
`n` fair moves with probability at least `1 / √(1 + 3n)` (`survive_floor`), and at least
`k / √(k² + 3n)` when `k ≥ 1` (`survive_floor_level`). The proof kills the martingales `k` and
`k³ - 3kQ` (`Q` = number of moves of `k`) at `k = 0` and applies AM–GM against the level
`√(k² + 3n)`. From `k = 0` the walk climbs to `k = 1` while `c` loses its factors of two
(`survive_floor_zero`). With @kelvinleung's upper bound this gives the two-sided law
`1 / √(1 + 3n) ≤ P_s(alive after n) ≤ 2^424 · size s / √n` (`survive_law`). The constant `3` is
optimal (`floor_constant_optimal`): the state `(1, 1)` attains the floor at `n = 1`.

Section 2 restates the floor for compatible arms (`compatible_floor`, `holds_floor_level`): two
non-identical compatible arms leave at least a share `1 / √(1 + 3d)` of the residues mod `2^d`
unmerged at clock `d`. Section 3 identifies frozen pairs with arms of the walk (`tail_eq`) and
classifies the trivial ones. Section 4 makes the constants explicit. Section 5 shows that the
floor's constant cannot be lowered.

The upper rate, the almost-sure merge and the infinite mean come from @kelvinleung's
`WalletSharpTail.physical`, `PairedWalk.compatible_density`, `WalletFairTail.compatible` and
`PairedWalk.sparse_affine`. This file adds the explicit floors, linear in `k` and in `Δ`, the
identification of frozen pairs with arms, the classification of the trivial pairs, and the
explicit upper constant `2^424 (3 + Δ + v + w)`.
-/

namespace CollatzConjecture
namespace FrozenPairLaw

open Function Filter Topology
open PairedWalk (State lo hi avg live)
open WalletPairedWords (Arm val)

noncomputable section
open scoped Classical

/-! ## 1. A survival floor for the paired walk -/

/-- `1` when the offset is odd, i.e. when the exponent coordinate `k` moves. -/
def o (s : State) : ℕ := if s.2 % 2 = 0 then 0 else 1

theorem o_le (s : State) : o s ≤ 1 := by unfold o; split_ifs <;> omega

theorem lo_fst_even {s : State} (h : s.2 % 2 = 0) : (lo s).1 = s.1 := by
  unfold PairedWalk.lo; rw [ite_eq_left h]

theorem hi_fst_even {s : State} (h : s.2 % 2 = 0) : (hi s).1 = s.1 := by
  unfold PairedWalk.hi; rw [ite_eq_left h]

theorem lo_fst_odd {s : State} (h : s.2 % 2 = 1) : (lo s).1 = s.1 + 1 := by
  unfold PairedWalk.lo; rw [ite_eq_right (by omega)]

theorem hi_fst_odd {s : State} (h : s.2 % 2 = 1) (hk : 1 ≤ s.1) : (hi s).1 = s.1 - 1 := by
  unfold PairedWalk.hi; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- `K F n s Q`: the sum, over the `2^n` move words of length `n` from `s`, of `F` at the final
state and final count of `k`-moves (started at `Q`), restricted to the words along which `k ≥ 1`
at every time `0, …, n`. -/
def K (F : State → ℕ → ℝ) : ℕ → State → ℕ → ℝ
  | 0, s, Q => if 1 ≤ s.1 then F s Q else 0
  | n + 1, s, Q => if 1 ≤ s.1 then K F n (lo s) (Q + o s) + K F n (hi s) (Q + o s) else 0

theorem K_add (F G : State → ℕ → ℝ) (n : ℕ) : ∀ s Q,
    K (fun s Q => F s Q + G s Q) n s Q = K F n s Q + K G n s Q := by
  induction n with
  | zero => intro s Q; simp only [K]; split_ifs <;> simp
  | succ n ih => intro s Q; simp only [K]; split_ifs <;> simp [ih]; ring

theorem K_smul (F : State → ℕ → ℝ) (a : ℝ) (n : ℕ) : ∀ s Q,
    K (fun s Q => a * F s Q) n s Q = a * K F n s Q := by
  induction n with
  | zero => intro s Q; simp only [K]; split_ifs <;> simp
  | succ n ih => intro s Q; simp only [K]; split_ifs <;> simp [ih]; ring

theorem K_mono (F G : State → ℕ → ℝ) (n : ℕ) : ∀ s Q,
    (∀ s' Q', Q' ≤ Q + n → F s' Q' ≤ G s' Q') → K F n s Q ≤ K G n s Q := by
  induction n with
  | zero => intro s Q h; simp only [K]; split_ifs; exacts [h s Q (by omega), le_refl _]
  | succ n ih =>
    intro s Q h
    simp only [K]
    split_ifs
    · have ho := o_le s
      apply add_le_add <;> apply ih <;> intro s' Q' hQ' <;> exact h s' Q' (by omega)
    · exact le_refl _

/-- `k` is a martingale along the walk killed at `k = 0`. -/
theorem K_level (n : ℕ) : ∀ s Q, K (fun s _ => (s.1 : ℝ)) n s Q = 2 ^ n * s.1 := by
  induction n with
  | zero =>
    intro s Q
    simp only [K]
    split_ifs with h
    · simp
    · have : s.1 = 0 := by omega
      simp [this]
  | succ n ih =>
    intro s Q
    simp only [K]
    split_ifs with hm
    · rw [ih, ih]
      rcases Int.emod_two_eq_zero_or_one s.2 with h | h
      · rw [lo_fst_even h, hi_fst_even h]; ring
      · rw [lo_fst_odd h, hi_fst_odd h hm]
        push_cast [Nat.cast_sub hm]; ring
    · have : s.1 = 0 := by omega
      simp [this]

/-- `k³ - 3 k Q` is a martingale along the walk killed at `k = 0`. -/
theorem K_cubic (n : ℕ) : ∀ s Q,
    K (fun s Q => (s.1 : ℝ) ^ 3 - 3 * s.1 * Q) n s Q = 2 ^ n * ((s.1 : ℝ) ^ 3 - 3 * s.1 * Q) := by
  induction n with
  | zero =>
    intro s Q
    simp only [K]
    split_ifs with h
    · simp
    · have : s.1 = 0 := by omega
      simp [this]
  | succ n ih =>
    intro s Q
    simp only [K]
    split_ifs with hm
    · rw [ih, ih]
      rcases Int.emod_two_eq_zero_or_one s.2 with h | h
      · have ho : o s = 0 := by simp [o, h]
        rw [ho, lo_fst_even h, hi_fst_even h]; push_cast; ring
      · have ho : o s = 1 := by simp [o, h]
        rw [ho, lo_fst_odd h, hi_fst_odd h hm]
        push_cast [Nat.cast_sub hm]; ring
    · have : s.1 = 0 := by omega
      simp [this]

theorem K_one_nonneg (n : ℕ) : ∀ s Q, 0 ≤ K (fun _ _ => (1 : ℝ)) n s Q := by
  induction n with
  | zero => intro s Q; simp only [K]; split_ifs <;> norm_num
  | succ n ih =>
    intro s Q; simp only [K]; split_ifs
    exacts [add_nonneg (ih _ _) (ih _ _), le_refl _]

/-- **Word count.** From a state with `k ≥ 1`, the number `N` of move words of length `n` keeping
`k ≥ 1` throughout satisfies `k² 4^n ≤ N² (k² + 3n)`, i.e. `N ≥ 2^n k / √(k² + 3n)`. -/
theorem count_floor (s : State) (hk : 1 ≤ s.1) (n : ℕ) :
    (s.1 : ℝ) ^ 2 * 4 ^ n ≤ (K (fun _ _ => 1) n s 0) ^ 2 * ((s.1 : ℝ) ^ 2 + 3 * n) := by
  set j := s.1 with hj
  set N := K (fun _ _ => (1 : ℝ)) n s 0 with hN
  have hm : K (fun s _ => (s.1 : ℝ)) n s 0 = 2 ^ n * j := K_level n s 0
  have hc : K (fun s Q => (s.1 : ℝ) ^ 3 - 3 * s.1 * Q) n s 0 = 2 ^ n * (j : ℝ) ^ 3 := by
    rw [K_cubic]; simp [hj]
  have h3 : K (fun s _ => (s.1 : ℝ) ^ 3) n s 0 ≤ 2 ^ n * ((j : ℝ) ^ 3 + 3 * n * j) := by
    have e : K (fun s _ => (s.1 : ℝ) ^ 3) n s 0 =
        K (fun s Q => (s.1 : ℝ) ^ 3 - 3 * s.1 * Q) n s 0 +
          K (fun s Q => 3 * ((s.1 : ℝ) * Q)) n s 0 := by
      rw [← K_add]; congr 1; funext s Q; ring
    have hle : K (fun s Q => 3 * ((s.1 : ℝ) * Q)) n s 0 ≤
        K (fun s _ => (3 * n : ℝ) * (s.1 : ℝ)) n s 0 := by
      apply K_mono
      intro s' Q' hQ'
      have hq : (Q' : ℝ) ≤ n := by exact_mod_cast (by omega : Q' ≤ n)
      have h0 : (0 : ℝ) ≤ s'.1 := Nat.cast_nonneg _
      nlinarith
    have e2 : K (fun s _ => (3 * n : ℝ) * (s.1 : ℝ)) n s 0 =
        (3 * n) * K (fun s _ => (s.1 : ℝ)) n s 0 := K_smul (fun s _ => (s.1 : ℝ)) _ n _ _
    rw [e, hc]; rw [e2, hm] at hle; nlinarith
  set D : ℝ := (j : ℝ) ^ 2 + 3 * n with hD
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hk
  have hDpos : 0 < D := by positivity
  set a := Real.sqrt D with ha
  have hapos : 0 < a := Real.sqrt_pos.mpr hDpos
  have ha2 : a ^ 2 = D := Real.sq_sqrt hDpos.le
  have hamgm : K (fun s _ => (3 * a ^ 2 : ℝ) * (s.1 : ℝ)) n s 0 ≤
      K (fun s _ => (s.1 : ℝ) ^ 3 + 2 * a ^ 3 * 1) n s 0 := by
    apply K_mono
    intro s' Q' _
    have h0 : (0 : ℝ) ≤ s'.1 := Nat.cast_nonneg _
    nlinarith [mul_nonneg (sq_nonneg ((s'.1 : ℝ) - a)) (by positivity : (0 : ℝ) ≤ s'.1 + 2 * a)]
  have eL : K (fun s _ => (3 * a ^ 2 : ℝ) * (s.1 : ℝ)) n s 0 =
      (3 * a ^ 2) * K (fun s _ => (s.1 : ℝ)) n s 0 := K_smul (fun s _ => (s.1 : ℝ)) _ n _ _
  have eR : K (fun s _ => (s.1 : ℝ) ^ 3 + 2 * a ^ 3 * 1) n s 0 =
      K (fun s _ => (s.1 : ℝ) ^ 3) n s 0 + 2 * a ^ 3 * N := by
    rw [K_add (fun s _ => (s.1 : ℝ) ^ 3) (fun _ _ => 2 * a ^ 3 * 1)]
    congr 1
    exact K_smul (fun _ _ => (1 : ℝ)) _ n _ _
  rw [eL, eR, hm] at hamgm
  have hNnn : 0 ≤ N := K_one_nonneg n _ _
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have key : (2 : ℝ) ^ n * j ≤ a * N := by
    have e3 : (j : ℝ) ^ 3 + 3 * n * j = j * a ^ 2 := by rw [ha2, hD]; ring
    have : 3 * a ^ 2 * (2 ^ n * j) ≤ 2 ^ n * (j * a ^ 2) + 2 * a ^ 3 * N := by
      rw [← e3]; linarith
    have ha2pos : 0 < a ^ 2 := by positivity
    nlinarith
  have hsq : ((2 : ℝ) ^ n * j) ^ 2 ≤ (a * N) ^ 2 :=
    pow_le_pow_left₀ (by positivity) key 2
  have e4 : ((2 : ℝ) ^ n * j) ^ 2 = (j : ℝ) ^ 2 * 4 ^ n := by
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num; ring
  have e5 : (a * N) ^ 2 = N ^ 2 * D := by rw [mul_pow, ha2]; ring
  rw [e4, e5] at hsq
  exact hsq

theorem live_nonneg (t : State) : 0 ≤ live t := by
  unfold PairedWalk.live; split_ifs <;> norm_num

theorem live_of_level {t : State} (h : 1 ≤ t.1) : live t = 1 := by
  unfold PairedWalk.live
  rw [ite_eq_right]
  rintro rfl
  simp at h

theorem avg_nonneg (n : ℕ) (s : State) : 0 ≤ avg n live s := by
  have h := PairedWalk.mono (f := fun _ => (0 : ℝ)) (g := live) live_nonneg n s
  rwa [PairedWalk.const] at h

/-- Killed words are surviving words: `K 1 n s Q ≤ 2^n · P(alive after n moves)`. -/
theorem K_le_avg (n : ℕ) : ∀ s Q, K (fun _ _ => (1 : ℝ)) n s Q ≤ 2 ^ n * avg n live s := by
  induction n with
  | zero =>
    intro s Q
    simp only [K, PairedWalk.avg, pow_zero, one_mul]
    split_ifs with h
    · rw [live_of_level h]
    · exact live_nonneg s
  | succ n ih =>
    intro s Q
    simp only [K, PairedWalk.avg]
    split_ifs
    · have a := ih (lo s) (Q + o s)
      have b := ih (hi s) (Q + o s)
      rw [pow_succ]
      linarith
    · have := avg_nonneg n (lo s)
      have := avg_nonneg n (hi s)
      positivity

/-- Squared form of the floor at level `k ≥ 1`: `k² ≤ P² (k² + 3n)` for `P` the survival
probability after `n` moves. -/
theorem survive_floor_level_sq (s : State) (hk : 1 ≤ s.1) (n : ℕ) :
    (s.1 : ℝ) ^ 2 ≤ (avg n live s) ^ 2 * ((s.1 : ℝ) ^ 2 + 3 * n) := by
  have c := count_floor s hk n
  have b := K_le_avg n s 0
  have nn := K_one_nonneg n s 0
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have sq : (K (fun _ _ => 1) n s 0) ^ 2 ≤ (2 ^ n * avg n live s) ^ 2 :=
    pow_le_pow_left₀ nn b 2
  have e : ((2 : ℝ) ^ n * avg n live s) ^ 2 = 4 ^ n * (avg n live s) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  rw [e] at sq
  have hX : (0 : ℝ) ≤ (s.1 : ℝ) ^ 2 + 3 * n := by positivity
  have := mul_le_mul_of_nonneg_right sq hX
  have h5 : (s.1 : ℝ) ^ 2 * 4 ^ n ≤ 4 ^ n * ((avg n live s) ^ 2 * ((s.1 : ℝ) ^ 2 + 3 * n)) := by
    nlinarith
  nlinarith

/-- From `1 ≤ P² X` with `P ≥ 0` and `X > 0`: `1/√X ≤ P`. -/
theorem inv_sqrt_le {P X : ℝ} (hP : 0 ≤ P) (hX : 0 < X) (h : 1 ≤ P ^ 2 * X) :
    1 / Real.sqrt X ≤ P := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hX)]
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_one, Real.sqrt_mul (sq_nonneg P), Real.sqrt_sq hP] at this

/-- **Floor at level `k ≥ 1`.** The walk survives `n` moves with probability at least
`k / √(k² + 3n)`. -/
theorem survive_floor_level (s : State) (hk : 1 ≤ s.1) (n : ℕ) :
    (s.1 : ℝ) / Real.sqrt ((s.1 : ℝ) ^ 2 + 3 * n) ≤ avg n live s := by
  have h := survive_floor_level_sq s hk n
  have hjpos : (0 : ℝ) < s.1 := by exact_mod_cast hk
  have hX : (0 : ℝ) < (s.1 : ℝ) ^ 2 + 3 * n := by positivity
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hX)]
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq hjpos.le, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (avg_nonneg n s)] at this

/-- The level-`k` floor implies the universal one: `1 ≤ P² (1 + 3n)`. -/
theorem floor_sq_of_level (s : State) (hk : 1 ≤ s.1) (n : ℕ) :
    1 ≤ (avg n live s) ^ 2 * (1 + 3 * n) := by
  have h := survive_floor_level_sq s hk n
  have hj : (1 : ℝ) ≤ s.1 := by exact_mod_cast hk
  have hj2 : (1 : ℝ) ≤ (s.1 : ℝ) ^ 2 := by nlinarith
  have hP := sq_nonneg (avg n live s)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- `k² ≤ P² (k² + 3n) ≤ P² k² (1 + 3n)`
  have : (s.1 : ℝ) ^ 2 * 1 ≤ (s.1 : ℝ) ^ 2 * ((avg n live s) ^ 2 * (1 + 3 * n)) := by
    nlinarith [mul_nonneg hP (mul_nonneg hn (by linarith : (0 : ℝ) ≤ (s.1 : ℝ) ^ 2 - 1))]
  exact le_of_mul_le_mul_left (by simpa using this) (by positivity)

theorem floor_anti (n : ℕ) : (1 : ℝ) / Real.sqrt (1 + 3 * (n + 1 : ℕ)) ≤
    1 / Real.sqrt (1 + 3 * n) := by
  apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
  apply Real.sqrt_le_sqrt
  push_cast; linarith

theorem lo_zero_even {k : ℕ} (c : ℤ) : lo (0, 2 ^ (k + 1) * c) = (0, 2 ^ k * c) := by
  have e : (2 : ℤ) ^ (k + 1) * c = 2 * (2 ^ k * c) := by ring
  unfold PairedWalk.lo
  rw [ite_eq_left (by rw [e]; omega), e, Int.mul_ediv_cancel_left _ two_ne_zero]

theorem hi_zero_even {k : ℕ} (c : ℤ) : hi (0, 2 ^ (k + 1) * c) = (0, 2 ^ k * (3 * c)) := by
  have e : (2 : ℤ) ^ (k + 1) * c = 2 * (2 ^ k * c) := by ring
  have e2 : 3 * (2 * (2 ^ k * c)) + 1 - 3 ^ (0 : ℕ) = 2 * (2 ^ k * (3 * c)) := by ring
  unfold PairedWalk.hi
  rw [ite_eq_left (by rw [e]; omega)]
  simp only
  rw [e, e2, Int.mul_ediv_cancel_left _ two_ne_zero]

theorem lo_zero_odd {c : ℤ} (h : c % 2 = 1) : (lo (0, c)).1 = 1 := by
  rw [lo_fst_odd (s := (0, c)) h]

theorem hi_zero_odd {c : ℤ} (h : c % 2 = 1) : (hi (0, c)).1 = 1 := by
  unfold PairedWalk.hi; rw [ite_eq_right (by simp only; omega), ite_eq_left rfl]

theorem floor_of_level (t : State) (h : 1 ≤ t.1) (n : ℕ) :
    1 / Real.sqrt (1 + 3 * n) ≤ avg n live t :=
  inv_sqrt_le (avg_nonneg n t) (by positivity) (floor_sq_of_level t h n)

/-- **Floor at level `0`.** From `(0, c)` with `c ≠ 0` the walk climbs to `k = 1` without being
absorbed (`c` loses one factor of two per move), so it survives `n` moves with probability at least
`1 / √(1 + 3n)`. -/
theorem survive_floor_zero {c : ℤ} (hc : c ≠ 0) (n : ℕ) :
    1 / Real.sqrt (1 + 3 * n) ≤ avg n live (0, c) := by
  -- write `c = 2^m b` with `b` odd
  obtain ⟨m, b, hb, hcb⟩ : ∃ m : ℕ, ∃ b : ℤ, b % 2 = 1 ∧ c = 2 ^ m * b := by
    obtain ⟨m, r, hr, he⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hc)
    obtain ⟨t, rfl⟩ := hr
    rcases Int.natAbs_eq c with h | h
    · refine ⟨m, (2 * t + 1 : ℕ), by push_cast; omega, ?_⟩
      rw [h, he]; push_cast; ring
    · refine ⟨m, -((2 * t + 1 : ℕ) : ℤ), by push_cast; omega, ?_⟩
      rw [h, he]; push_cast; ring
  subst hcb
  clear hc
  induction m generalizing b n with
  | zero =>
    rw [pow_zero, one_mul]
    cases n with
    | zero =>
      simp only [PairedWalk.avg, Nat.cast_zero, mul_zero, add_zero, Real.sqrt_one]
      rw [PairedWalk.live, ite_eq_right (by intro e; simp only [Prod.mk.injEq] at e; omega)]
      norm_num
    | succ n =>
      rw [PairedWalk.avg]
      have l := floor_of_level (lo (0, b)) (by rw [lo_zero_odd hb]) n
      have r := floor_of_level (hi (0, b)) (by rw [hi_zero_odd hb]) n
      have := floor_anti n
      linarith
  | succ m ih =>
    cases n with
    | zero =>
      simp only [PairedWalk.avg, Nat.cast_zero, mul_zero, add_zero, Real.sqrt_one]
      have hne : (2 : ℤ) ^ (m + 1) * b ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero)
        (by intro e; rw [e] at hb; simp at hb)
      rw [PairedWalk.live, ite_eq_right (by intro e; simp only [Prod.mk.injEq] at e; exact hne e.2)]
      norm_num
    | succ n =>
      rw [PairedWalk.avg, lo_zero_even, hi_zero_even]
      have l := ih n b hb
      have r := ih n (3 * b) (by omega)
      have := floor_anti n
      linarith

/-- **Universal survival floor.** From every state other than the merge `(0, 0)`, the paired walk
survives `n` fair moves with probability at least `1 / √(1 + 3n)`. -/
theorem survive_floor {s : State} (hs : s ≠ (0, 0)) (n : ℕ) :
    1 / Real.sqrt (1 + 3 * n) ≤ avg n live s := by
  obtain ⟨k, c⟩ := s
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    exact survive_floor_zero (by intro e; exact hs (by rw [e])) n
  · exact floor_of_level (k, c) hk n

/-! ## 2. The floor for compatible arms -/

/-- For arms related by `Holds s p q`, the share of residues mod `2^d` whose arms are *not*
merged at clock `d` is the survival probability of the walk from `s`. -/
theorem unmerged_eq {s : State} {p q : Arm} (rel : PairedWalk.Holds s p q) (d : ℕ) :
    1 - PairedWalk.fraction p q d = avg d live s := by
  rw [PairedWalk.fraction, PairedWalk.exact_count rel,
    mul_div_cancel_left₀ _ (show (2 : ℝ) ^ d ≠ 0 by positivity)]
  ring

theorem holds_floor {s : State} {p q : Arm} (rel : PairedWalk.Holds s p q)
    (diff : ¬ ∀ n, val p n = val q n) (d : ℕ) :
    1 / Real.sqrt (1 + 3 * d) ≤ 1 - PairedWalk.fraction p q d := by
  rw [unmerged_eq rel]
  exact survive_floor (fun z => diff ((PairedWalk.same_iff rel).mpr z)) d

/-- At exponent gap `k ≥ 1` the floor is `k / √(k² + 3d)`. -/
theorem holds_floor_level {s : State} {p q : Arm} (rel : PairedWalk.Holds s p q) (hk : 1 ≤ s.1)
    (d : ℕ) : (s.1 : ℝ) / Real.sqrt ((s.1 : ℝ) ^ 2 + 3 * d) ≤ 1 - PairedWalk.fraction p q d := by
  rw [unmerged_eq rel]
  exact survive_floor_level s hk d

theorem order {p q : Arm} {i j : ℕ} (c : 3 ^ i * p.slope = 3 ^ j * q.slope) (lo : j ≤ i) :
    q.slope = 3 ^ (i - j) * p.slope := by
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (3 : ℕ) ^ j)
  rw [← c, ← Nat.mul_assoc, ← pow_add, show j + (i - j) = i by omega]

theorem holds_of_scale {p q : Arm} {k : ℕ} (scale : q.slope = 3 ^ k * p.slope) :
    PairedWalk.Holds (k, (q.base : ℤ) - 3 ^ k * (p.base : ℤ)) p q := by
  intro n
  dsimp only [val]
  rw [scale]
  push_cast
  ring

/-- **Floor for compatible arms.** Two compatible arms that are not identical leave at least a
share `1 / √(1 + 3d)` of the residues mod `2^d` unmerged at clock `d`. -/
theorem compatible_floor {p q : Arm} (comp : WalletPairedAll.Compatible p q)
    (diff : ¬ ∀ n, val p n = val q n) (d : ℕ) :
    1 / Real.sqrt (1 + 3 * d) ≤ 1 - PairedWalk.fraction p q d := by
  obtain ⟨i, j, eq⟩ := comp
  rcases Nat.le_total j i with l | r
  · exact holds_floor (holds_of_scale (order eq l)) diff d
  · have h : PairedWalk.fraction p q d = PairedWalk.fraction q p d := by
      unfold PairedWalk.fraction; rw [PairedWalk.swap_count]
    rw [h]
    exact holds_floor (holds_of_scale (order eq.symm r)) (fun e => diff (fun n => (e n).symm)) d

/-! ## 3. Frozen pairs -/

/-- The frozen pair `X = v + u`, `Y = w + 3^Δ u` agrees at clock `D` on every lift `u + 2^D n` of
`u`: for odd `u`, the pair is merged on the 2-adic cylinder `u + 2^D ℤ₂` at clock `D`. -/
def Merged (v w Δ D u : ℕ) : Prop :=
  ∀ n, shortcutStep^[D] (v + (u + 2 ^ D * n)) = shortcutStep^[D] (w + 3 ^ Δ * (u + 2 ^ D * n))

/-- The share, among the `2^(D-1)` odd residues `u mod 2^D`, of those not merged at clock `D`:
the Haar probability that the frozen pair of a uniformly random odd 2-adic `u` has not merged by
clock `D`. -/
def tail (v w Δ D : ℕ) : ℝ :=
  (((Finset.range (2 ^ D)).filter (fun u => u % 2 = 1 ∧ ¬ Merged v w Δ D u)).card : ℝ) /
    2 ^ (D - 1)

/-- The two frozen pairs that merge at clock `1` on every odd cylinder: `Y = X`, and
`Y = 3X + 1` with `X` odd. -/
def Trivial (v w Δ : ℕ) : Prop := (Δ = 0 ∧ v = w) ∨ (Δ = 1 ∧ v % 2 = 0 ∧ w = 3 * v + 1)

/-- The lower arm after one step: `t ↦ T(v + (2t + 1))`. -/
def lowArm (v : ℕ) : Arm := PairedWalk.armAfter 1 (v + 1) 1 odd_one

/-- The upper arm after one step: `t ↦ T(w + 3^Δ (2t + 1))`. -/
def highArm (w Δ : ℕ) : Arm := PairedWalk.armAfter 1 (w + 3 ^ Δ) (3 ^ Δ) (Odd.pow (by decide))

theorem lowArm_val (v t : ℕ) : val (lowArm v) t = shortcutStep (v + 1 + 2 * t) := by
  rw [lowArm, PairedWalk.after_val]; simp

theorem highArm_val (w Δ t : ℕ) :
    val (highArm w Δ) t = shortcutStep (w + 3 ^ Δ + 2 * 3 ^ Δ * t) := by
  rw [highArm, PairedWalk.after_val]; simp

theorem compatible (v w Δ : ℕ) : WalletPairedAll.Compatible (lowArm v) (highArm w Δ) := by
  refine ⟨shortcutOddCount 1 (w + 3 ^ Δ) + Δ, shortcutOddCount 1 (v + 1), ?_⟩
  simp only [lowArm, highArm, PairedWalk.armAfter, pow_add]
  ring

/-- Merging the frozen pair on the cylinder of the odd residue `2r + 1` at clock `d + 1` is
merging the two arms on the residue `r` at clock `d`. -/
theorem merged_iff_win (v w Δ d r : ℕ) :
    Merged v w Δ (d + 1) (2 * r + 1) ↔ PairedWalk.Win (lowArm v) (highArm w Δ) d r := by
  unfold Merged PairedWalk.Win
  apply forall_congr'
  intro n
  have e1 : v + (2 * r + 1 + 2 ^ (d + 1) * n) = v + 1 + 2 * (r + 2 ^ d * n) := by ring
  have e2 : w + 3 ^ Δ * (2 * r + 1 + 2 ^ (d + 1) * n) =
      w + 3 ^ Δ + 2 * 3 ^ Δ * (r + 2 ^ d * n) := by ring
  rw [lowArm_val, highArm_val, iterate_succ_apply, iterate_succ_apply, e1, e2]

theorem unmerged_set (v w Δ d : ℕ) :
    (Finset.range (2 ^ (d + 1))).filter (fun u => u % 2 = 1 ∧ ¬ Merged v w Δ (d + 1) u) =
      ((Finset.range (2 ^ d)).filter
        (fun r => ¬ PairedWalk.Win (lowArm v) (highArm w Δ) d r)).image (fun r => 2 * r + 1) := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hu, hodd, hm⟩
    refine ⟨u / 2, ⟨?_, ?_⟩, by omega⟩
    · rw [pow_succ] at hu; omega
    · rw [← merged_iff_win, show 2 * (u / 2) + 1 = u by omega]; exact hm
  · rintro ⟨r, ⟨hr, hw⟩, rfl⟩
    refine ⟨by rw [pow_succ]; omega, by omega, ?_⟩
    rw [merged_iff_win]; exact hw

/-- **Identification.** The tail of the frozen pair at clock `d + 1` is the unmerged share of the
two arms at clock `d`. -/
theorem tail_eq (v w Δ d : ℕ) :
    tail v w Δ (d + 1) = 1 - PairedWalk.fraction (lowArm v) (highArm w Δ) d := by
  unfold tail PairedWalk.fraction PairedWalk.count PairedWalk.words
  rw [unmerged_set, Finset.card_image_of_injective _ (fun a b h => by simpa using h),
    Nat.add_sub_cancel]
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.range (2 ^ d)) (fun r => PairedWalk.Win (lowArm v) (highArm w Δ) d r)
  rw [Finset.card_range] at h
  have h' : ((((Finset.range (2 ^ d)).filter
      (fun r => PairedWalk.Win (lowArm v) (highArm w Δ) d r)).card : ℕ) : ℝ) +
      ((((Finset.range (2 ^ d)).filter
      (fun r => ¬ PairedWalk.Win (lowArm v) (highArm w Δ) d r)).card : ℕ) : ℝ) = 2 ^ d := by
    exact_mod_cast h
  have hpos : (0 : ℝ) < 2 ^ d := by positivity
  field_simp
  linarith

/-- The two arms are identical exactly for the two trivial frozen pairs. -/
theorem identical_iff (v w Δ : ℕ) :
    (∀ n, val (lowArm v) n = val (highArm w Δ) n) ↔ Trivial v w Δ := by
  simp only [lowArm_val, highArm_val]
  have hP : (3 ^ Δ) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  have hP1 : 1 ≤ 3 ^ Δ := Nat.one_le_pow _ _ (by norm_num)
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [mul_zero, add_zero, mul_one] at h0 h1
    simp only [shortcutStep, Nat.even_iff] at h0 h1
    generalize hp : 3 ^ Δ = P at h0 h1 hP hP1
    have hP' : P = 1 ∨ (P = 3 ∧ v % 2 = 0 ∧ w = 3 * v + 1) := by
      split_ifs at h0 h1 <;> omega
    rcases hP' with e | ⟨e, hv, hw⟩
    · left
      have hΔ : Δ = 0 := by
        rw [e] at hp
        exact (Nat.pow_eq_one.mp hp).resolve_left (by norm_num)
      refine ⟨hΔ, ?_⟩
      subst e
      split_ifs at h0 h1 <;> omega
    · right
      have hΔ : Δ = 1 := by
        rw [e] at hp
        exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) (by simpa using hp)
      exact ⟨hΔ, hv, hw⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, hv, rfl⟩) n
    · simp
    · simp only [shortcutStep, Nat.even_iff, pow_one]
      split_ifs <;> omega

theorem tail_zero_index (v w Δ : ℕ) : tail v w Δ 0 = 0 := by
  unfold tail
  rw [show (Finset.range (2 ^ 0)).filter (fun u => u % 2 = 1 ∧ ¬ Merged v w Δ 0 u) = ∅ by
    ext u; simp only [pow_zero, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
      iff_false, not_and]; intro h; omega]
  simp

/-- **Trivial pairs.** `Y = X`, and `Y = 3X + 1` with `X` odd, merge at clock `1` on every odd
cylinder, so their tail vanishes. -/
theorem trivial_tail {v w Δ : ℕ} (h : Trivial v w Δ) (D : ℕ) : tail v w Δ D = 0 := by
  cases D with
  | zero => exact tail_zero_index v w Δ
  | succ d =>
    rw [tail_eq]
    have same := (identical_iff v w Δ).mpr h
    have hw : ∀ r, PairedWalk.Win (lowArm v) (highArm w Δ) d r := by
      intro r n; rw [same]
    unfold PairedWalk.fraction PairedWalk.count PairedWalk.words
    rw [Finset.filter_true_of_mem (fun r _ => hw r), Finset.card_range]
    push_cast
    field_simp
    ring

/-- **Explicit floor.** Every nontrivial frozen pair is unmerged at clock `d + 1` on at least a
share `1 / √(1 + 3d)` of the odd residues mod `2^(d+1)`. -/
theorem tail_floor {v w Δ : ℕ} (h : ¬ Trivial v w Δ) (d : ℕ) :
    1 / Real.sqrt (1 + 3 * d) ≤ tail v w Δ (d + 1) := by
  rw [tail_eq]
  exact compatible_floor (compatible v w Δ) (fun e => h ((identical_iff v w Δ).mp e)) d

/-- **mu(pair) = 1.** Every frozen pair merges for Haar-almost every odd `u`: its tail tends to
`0`. -/
theorem tail_tendsto (v w Δ : ℕ) : Tendsto (tail v w Δ) atTop (𝓝 0) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have h := PairedWalk.compatible_density (compatible v w Δ)
  have e : (fun d => tail v w Δ (d + 1)) =
      fun d => 1 - PairedWalk.fraction (lowArm v) (highArm w Δ) d := by
    funext d; exact tail_eq v w Δ d
  rw [e]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-- **Two-sided `1/√D` law.** For a nontrivial frozen pair there are `a, b > 0` with
`a ≤ (⌊√d⌋ + 1) · tail (d + 1)` and `⌊√d⌋ · tail (d + 1) ≤ b` for all `d > 0`. With `tail_floor`
the lower constant can be taken explicit. -/
theorem tail_law {v w Δ : ℕ} (h : ¬ Trivial v w Δ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ d : ℕ, 0 < d →
      a ≤ (d.sqrt + 1 : ℕ) * tail v w Δ (d + 1) ∧ (d.sqrt : ℝ) * tail v w Δ (d + 1) ≤ b := by
  obtain ⟨⟨a, b, ha, hb, hab⟩, _⟩ := WalletFairTail.compatible (compatible v w Δ)
    (fun e => h ((identical_iff v w Δ).mp e))
  refine ⟨a, b, ha, hb, fun d hd => ?_⟩
  rw [tail_eq]
  exact hab d hd

/-- **Infinite mean.** For a nontrivial frozen pair the tails are not summable: the expected merge
clock is infinite. -/
theorem tail_mean {v w Δ : ℕ} (h : ¬ Trivial v w Δ) (B : ℝ) :
    ∃ N : ℕ, B ≤ ∑ d ∈ Finset.range N, tail v w Δ (d + 1) := by
  obtain ⟨_, hsum⟩ := WalletFairTail.compatible (compatible v w Δ)
    (fun e => h ((identical_iff v w Δ).mp e))
  obtain ⟨N, hN⟩ := hsum B
  refine ⟨N, ?_⟩
  simpa only [tail_eq] using hN

/-- **Natural numbers.** The `t` for which the frozen pair at the odd number `u = 2t + 1` never
meets at equal clocks form a sparse set: density zero in every long interval, uniformly. -/
theorem never_sparse (v w Δ : ℕ) :
    PairedWalk.Sparse (fun t => ∀ i : ℕ,
      shortcutStep^[i] (v + (2 * t + 1)) ≠ shortcutStep^[i] (w + 3 ^ Δ * (2 * t + 1))) := by
  apply PairedWalk.sparse_affine (v + 1) (w + 3 ^ Δ) Δ 2 (by norm_num)
  intro t ht i
  have e1 : v + 1 + 2 * t = v + (2 * t + 1) := by ring
  have e2 : w + 3 ^ Δ + 3 ^ Δ * 2 * t = w + 3 ^ Δ * (2 * t + 1) := by ring
  rw [e1, e2]
  exact ht i

/-! ## 4. Explicit two-sided bounds, linear in the gap `Δ` -/

theorem oc_le (n : ℕ) : shortcutOddCount 1 n ≤ 1 := by
  simp only [shortcutOddCount]; split_ifs <;> simp

theorem step_le (n : ℕ) : shortcutStep n ≤ 2 * n := by
  simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega

theorem lowArm_base (v : ℕ) : (lowArm v).base = shortcutStep (v + 1) := by
  simp [lowArm, PairedWalk.armAfter]

theorem lowArm_slope (v : ℕ) : (lowArm v).slope = 3 ^ shortcutOddCount 1 (v + 1) := by
  simp [lowArm, PairedWalk.armAfter]

theorem highArm_base (w Δ : ℕ) : (highArm w Δ).base = shortcutStep (w + 3 ^ Δ) := by
  simp [highArm, PairedWalk.armAfter]

theorem highArm_slope (w Δ : ℕ) :
    (highArm w Δ).slope = 3 ^ (shortcutOddCount 1 (w + 3 ^ Δ) + Δ) := by
  simp [highArm, PairedWalk.armAfter, pow_add]

/-- The size of a state, bounded through its mass `|c| / 3^k`. -/
theorem size_le (k : ℕ) (c : ℤ) (M : ℝ) (h : (c.natAbs : ℝ) ≤ 3 ^ k * M) :
    WalletSharpTail.size (k, c) ≤ 1 + k + (M + 1) / 1000 := by
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  have hm : PairedWalk.mass (k, c) ≤ M := by
    unfold PairedWalk.mass
    rw [div_le_iff₀ h3]
    linarith
  have hm0 : 0 ≤ PairedWalk.mass (k, c) := by unfold PairedWalk.mass; positivity
  have hr := PairedWalk.rad_sq (k, c)
  have hr0 := PairedWalk.rad_nn (k, c)
  have hrad : PairedWalk.rad (k, c) ≤ M + 1 := by
    nlinarith [sq_nonneg (PairedWalk.rad (k, c) - 1 / 2)]
  have hden : (1000 : ℝ) ≤ WalletCubicRadius.den k := by
    unfold WalletCubicRadius.den
    calc (1000 : ℝ) ≤ 1000 ^ 3 := by norm_num
      _ ≤ ((k : ℝ) + 1000) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) 3
  have hdr : PairedWalk.rad (k, c) / WalletCubicRadius.den k ≤ (M + 1) / 1000 := by
    rw [div_le_div_iff₀ (WalletCubicRadius.den_pos k) (by norm_num)]
    nlinarith
  unfold WalletSharpTail.size WalletCubicRadius.dr
  show 1 + (k : ℝ) + PairedWalk.rad (k, c) / WalletCubicRadius.den k ≤ 1 + k + (M + 1) / 1000
  linarith

/-- **Explicit upper bound.** `⌊√d⌋ · tail (d + 1) ≤ 2^423 (3 + Δ + v + w)` for every frozen
pair, from @kelvinleung's `WalletSharpTail.physical`: linear in the gap `Δ`. -/
theorem tail_upper (v w Δ : ℕ) {d : ℕ} (hd : 0 < d) :
    (d.sqrt : ℝ) * tail v w Δ (d + 1) ≤ 2 ^ 423 * (3 + Δ + v + w) := by
  rw [tail_eq]
  have h1 := oc_le (v + 1)
  have h2 := oc_le (w + 3 ^ Δ)
  have hA : (lowArm v).base ≤ 2 * (v + 1) := by rw [lowArm_base]; exact step_le _
  have hB : (highArm w Δ).base ≤ 2 * (w + 3 ^ Δ) := by rw [highArm_base]; exact step_le _
  have hX : (0 : ℝ) ≤ 2 ^ 423 := by positivity
  rcases le_or_gt (shortcutOddCount 1 (v + 1)) (shortcutOddCount 1 (w + 3 ^ Δ) + Δ) with h | h
  · set k := shortcutOddCount 1 (w + 3 ^ Δ) + Δ - shortcutOddCount 1 (v + 1) with hk
    have scale : (highArm w Δ).slope = 3 ^ k * (lowArm v).slope := by
      rw [highArm_slope, lowArm_slope, ← pow_add]; congr 1; omega
    refine (WalletSharpTail.physical (holds_of_scale scale) d hd).trans ?_
    apply mul_le_mul_of_nonneg_left _ hX
    have h3 : 3 ^ Δ ≤ 3 * 3 ^ k := by
      calc 3 ^ Δ ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 3 * 3 ^ k := by ring
    have hc : (((highArm w Δ).base : ℤ) - 3 ^ k * ((lowArm v).base : ℤ)).natAbs ≤
        3 ^ k * (2 * (v + w) + 8) := by
      have e := Int.natAbs_sub_le ((highArm w Δ).base : ℤ) (3 ^ k * ((lowArm v).base : ℤ))
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast] at e
      have e3 : Int.natAbs 3 = 3 := rfl
      rw [e3] at e
      generalize (((highArm w Δ).base : ℤ) - 3 ^ k * ((lowArm v).base : ℤ)).natAbs = N at e ⊢
      have hk1 : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
      have f1 : 3 ^ k * (lowArm v).base ≤ 3 ^ k * (2 * (v + 1)) := Nat.mul_le_mul_left _ hA
      have f2 : w ≤ 3 ^ k * w := Nat.le_mul_of_pos_left w (by omega)
      have f3 : 3 ^ k * (2 * (v + w) + 8) = 2 * (3 ^ k * v) + 2 * (3 ^ k * w) + 8 * 3 ^ k := by
        ring
      have f4 : 3 ^ k * (2 * (v + 1)) = 2 * (3 ^ k * v) + 2 * 3 ^ k := by ring
      rw [f3]
      rw [f4] at f1
      generalize 3 ^ k * (lowArm v).base = PL at e f1
      generalize 3 ^ k * v = Pv at f1 ⊢
      generalize 3 ^ k * w = Pw at f2 ⊢
      generalize 3 ^ Δ = R at hB h3
      generalize 3 ^ k = P at *
      omega
    have hc' : ((((highArm w Δ).base : ℤ) - 3 ^ k * ((lowArm v).base : ℤ)).natAbs : ℝ) ≤
        3 ^ k * ((2 * (v + w) + 8 : ℕ) : ℝ) := by exact_mod_cast hc
    refine (size_le k _ _ hc').trans ?_
    have hkΔ : (k : ℝ) ≤ Δ + 1 := by exact_mod_cast (by omega : k ≤ Δ + 1)
    push_cast
    have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg v
    have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    linarith
  · have hΔ : Δ = 0 := by omega
    have he1 : shortcutOddCount 1 (v + 1) = 1 := by omega
    have he2 : shortcutOddCount 1 (w + 3 ^ Δ) = 0 := by omega
    have scale : (lowArm v).slope = 3 ^ 1 * (highArm w Δ).slope := by
      rw [highArm_slope, lowArm_slope, he1, he2, hΔ]; norm_num
    have swap : PairedWalk.fraction (lowArm v) (highArm w Δ) d =
        PairedWalk.fraction (highArm w Δ) (lowArm v) d := by
      unfold PairedWalk.fraction; rw [PairedWalk.swap_count]
    rw [swap]
    refine (WalletSharpTail.physical (holds_of_scale scale) d hd).trans ?_
    apply mul_le_mul_of_nonneg_left _ hX
    subst hΔ
    have hc : (((lowArm v).base : ℤ) - 3 ^ 1 * ((highArm w 0).base : ℤ)).natAbs ≤
        3 ^ 1 * (2 * (v + w) + 8) := by
      have e := Int.natAbs_sub_le ((lowArm v).base : ℤ) (3 ^ 1 * ((highArm w 0).base : ℤ))
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast] at e
      have e3 : Int.natAbs 3 = 3 := rfl
      rw [e3] at e
      generalize (((lowArm v).base : ℤ) - 3 ^ 1 * ((highArm w 0).base : ℤ)).natAbs = N at e ⊢
      simp only [pow_zero, pow_one] at hB e ⊢
      omega
    have hc' : ((((lowArm v).base : ℤ) - 3 ^ 1 * ((highArm w 0).base : ℤ)).natAbs : ℝ) ≤
        3 ^ 1 * ((2 * (v + w) + 8 : ℕ) : ℝ) := by exact_mod_cast hc
    refine (size_le 1 _ _ hc').trans ?_
    push_cast
    have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg v
    have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    linarith

theorem tail_nonneg (v w Δ D : ℕ) : 0 ≤ tail v w Δ D := by unfold tail; positivity

theorem tail_le_one (v w Δ D : ℕ) : tail v w Δ D ≤ 1 := by
  cases D with
  | zero => rw [tail_zero_index]; norm_num
  | succ d =>
    rw [tail_eq]
    have : 0 ≤ PairedWalk.fraction (lowArm v) (highArm w Δ) d := by
      unfold PairedWalk.fraction PairedWalk.count; positivity
    linarith

/-- **Upper bound at every clock.** `tail D ≤ 2^424 (3 + Δ + v + w) / √D` for every frozen pair and
every `D`. -/
theorem tail_le (v w Δ D : ℕ) :
    tail v w Δ D ≤ 2 ^ 424 * (3 + Δ + v + w) / Real.sqrt D := by
  rw [show (2 : ℝ) ^ 424 = 2 ^ 423 * 2 from pow_succ 2 423]
  have hB : (1 : ℝ) ≤ 2 ^ 423 := one_le_pow₀ (by norm_num)
  have up := fun {d : ℕ} (hd : 0 < d) => tail_upper v w Δ hd
  generalize (2 : ℝ) ^ 423 = B at hB up ⊢
  have hX : (3 : ℝ) ≤ 3 + Δ + v + w := by
    have : (0 : ℝ) ≤ Δ + v + w := by positivity
    linarith
  rcases Nat.lt_or_ge D 2 with hD | hD
  · interval_cases D
    · rw [tail_zero_index]
      simp only [Nat.cast_zero, Real.sqrt_zero, div_zero, le_refl]
    · simp only [Nat.cast_one, Real.sqrt_one, div_one]
      have := tail_le_one v w Δ 1
      have hBX : (3 : ℝ) ≤ B * (3 + Δ + v + w) := by nlinarith
      nlinarith
  · obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
    have hd : 0 < d := by omega
    have up := up hd
    have hs : 0 < d.sqrt := Nat.sqrt_pos.mpr hd
    have hs' : (0 : ℝ) < d.sqrt := by exact_mod_cast hs
    have hlt : d < (d.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' d
    have key : Real.sqrt ((d + 1 : ℕ) : ℝ) ≤ 2 * d.sqrt := by
      rw [show (2 : ℝ) * d.sqrt = Real.sqrt ((2 * d.sqrt : ℝ) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
      apply Real.sqrt_le_sqrt
      have : d + 1 ≤ (2 * d.sqrt) ^ 2 := by nlinarith
      exact_mod_cast this
    have hsq : 0 < Real.sqrt ((d + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have ht := tail_nonneg v w Δ (d + 1)
    rw [le_div_iff₀ hsq]
    calc tail v w Δ (d + 1) * Real.sqrt ((d + 1 : ℕ) : ℝ)
        ≤ tail v w Δ (d + 1) * (2 * d.sqrt) := mul_le_mul_of_nonneg_left key ht
      _ = 2 * ((d.sqrt : ℝ) * tail v w Δ (d + 1)) := by ring
      _ ≤ 2 * (B * (3 + Δ + v + w)) := by linarith
      _ = B * 2 * (3 + Δ + v + w) := by ring

/-- **Upper bound for the walk.** From every state, the walk is still alive after `n ≥ 1` moves
with probability at most `2^424 · size s / √n`, where `size (k, c) = 1 + k + √(|c|/3^k)/(k+1000)³`
(@kelvinleung's `WalletSharpTail.sqrt_bound`, restated with `√n` in place of `⌊√n⌋`). -/
theorem survive_le (s : State) {n : ℕ} (hn : 1 ≤ n) :
    avg n live s ≤ 2 ^ 424 * WalletSharpTail.size s / Real.sqrt n := by
  rw [show (2 : ℝ) ^ 424 = 2 ^ 423 * 2 from pow_succ 2 423]
  have up := WalletSharpTail.sqrt_bound n hn s
  generalize (2 : ℝ) ^ 423 = B at up ⊢
  have hs : 0 < n.sqrt := Nat.sqrt_pos.mpr hn
  have hlt : n < (n.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have key : Real.sqrt (n : ℝ) ≤ 2 * n.sqrt := by
    rw [show (2 : ℝ) * n.sqrt = Real.sqrt ((2 * n.sqrt : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    have : n ≤ (2 * n.sqrt) ^ 2 := by nlinarith
    exact_mod_cast this
  have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have ha := avg_nonneg n s
  rw [le_div_iff₀ hsq]
  calc avg n live s * Real.sqrt n ≤ avg n live s * (2 * n.sqrt) :=
        mul_le_mul_of_nonneg_left key ha
    _ = 2 * ((n.sqrt : ℝ) * avg n live s) := by ring
    _ ≤ 2 * (B * WalletSharpTail.size s) := by linarith
    _ = B * 2 * WalletSharpTail.size s := by ring

/-- **Two-sided law for the walk.** From every state `s ≠ (0, 0)` and at every `n ≥ 1`,
`1 / √(1 + 3n) ≤ P_s(alive after n moves) ≤ 2^424 · size s / √n`. The walk is absorbed at
`(0, 0)` almost surely: @kelvinleung's `PairedWalk.state_density`, or let `n → ∞` here. -/
theorem survive_law {s : State} (hs : s ≠ (0, 0)) {n : ℕ} (hn : 1 ≤ n) :
    1 / Real.sqrt (1 + 3 * n) ≤ avg n live s ∧
      avg n live s ≤ 2 ^ 424 * WalletSharpTail.size s / Real.sqrt n :=
  ⟨survive_floor hs n, survive_le s hn⟩

/-- **Lower bound at every clock.** `1 / √(3D) ≤ tail D` for every nontrivial frozen pair and
every `D ≥ 1`. -/
theorem le_tail {v w Δ : ℕ} (h : ¬ Trivial v w Δ) {D : ℕ} (hD : 1 ≤ D) :
    1 / Real.sqrt (3 * D) ≤ tail v w Δ D := by
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  refine le_trans ?_ (tail_floor h d)
  apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
  apply Real.sqrt_le_sqrt
  push_cast
  linarith

theorem ratio_mono {x y a : ℝ} (hx : 0 < x) (hxy : x ≤ y) (ha : 0 ≤ a) :
    x / Real.sqrt (x ^ 2 + a) ≤ y / Real.sqrt (y ^ 2 + a) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hP := Real.sqrt_pos.mpr (show 0 < x ^ 2 + a by positivity)
  have hQ := Real.sqrt_pos.mpr (show 0 < y ^ 2 + a by positivity)
  have eP := Real.sq_sqrt (show 0 ≤ x ^ 2 + a by positivity)
  have eQ := Real.sq_sqrt (show 0 ≤ y ^ 2 + a by positivity)
  rw [div_le_div_iff₀ hP hQ]
  set P := Real.sqrt (x ^ 2 + a)
  set Q := Real.sqrt (y ^ 2 + a)
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  have hxy2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx.le hxy 2
  rw [mul_pow, mul_pow, eP, eQ]
  nlinarith [mul_le_mul_of_nonneg_right hxy2 ha]

/-- **Lower bound linear in the gap.** For `Δ ≥ 2` (such a pair is never trivial),
`(Δ - 1) / √((Δ - 1)² + 3D) ≤ tail D` for every `D ≥ 1`. With `tail_le` this pins the tail
between two multiples of `Δ / √D` while `Δ ≤ √D`, for bounded `v, w`. -/
theorem le_tail_gap {v w Δ : ℕ} (hΔ : 2 ≤ Δ) {D : ℕ} (hD : 1 ≤ D) :
    ((Δ : ℝ) - 1) / Real.sqrt (((Δ : ℝ) - 1) ^ 2 + 3 * D) ≤ tail v w Δ D := by
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  rw [tail_eq]
  have h1 := oc_le (v + 1)
  have h2 := oc_le (w + 3 ^ Δ)
  set k := shortcutOddCount 1 (w + 3 ^ Δ) + Δ - shortcutOddCount 1 (v + 1) with hk
  have scale : (highArm w Δ).slope = 3 ^ k * (lowArm v).slope := by
    rw [highArm_slope, lowArm_slope, ← pow_add]; congr 1; omega
  have hk1 : 1 ≤ k := by omega
  have hkΔ : (Δ : ℝ) - 1 ≤ k := by
    have : (Δ : ℝ) ≤ k + 1 := by exact_mod_cast (by omega : Δ ≤ k + 1)
    linarith
  have hΔ1 : (0 : ℝ) < (Δ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith
  refine le_trans ?_ (holds_floor_level (holds_of_scale scale) hk1 d)
  calc ((Δ : ℝ) - 1) / Real.sqrt (((Δ : ℝ) - 1) ^ 2 + 3 * ((d + 1 : ℕ) : ℝ))
      ≤ ((Δ : ℝ) - 1) / Real.sqrt (((Δ : ℝ) - 1) ^ 2 + 3 * d) := by
        apply div_le_div_of_nonneg_left hΔ1.le (Real.sqrt_pos.mpr (by positivity))
        apply Real.sqrt_le_sqrt
        push_cast
        linarith
    _ ≤ (k : ℝ) / Real.sqrt ((k : ℝ) ^ 2 + 3 * d) := ratio_mono hΔ1 hkΔ (by positivity)

/-! ## 5. Sharpness: the constant `3` cannot be lowered -/

/-- From the state `(1, 1)` (the pair `x, 3x + 1`) one move absorbs the walk with probability
exactly `1/2`, which is `1 / √(1 + 3 · 1)`. -/
theorem survive_floor_attained : avg 1 live (1, 1) = 1 / 2 := by
  have hlo : lo (1, 1) = (2, 2) := by unfold PairedWalk.lo; norm_num
  have hhi : hi (1, 1) = (0, 0) := by unfold PairedWalk.hi; norm_num
  simp only [PairedWalk.avg]
  rw [hlo, hhi]
  unfold PairedWalk.live
  norm_num

theorem three_le_of_half {a : ℝ} (ha : 0 ≤ a) (h : 1 / Real.sqrt (1 + a * ((1 : ℕ) : ℝ)) ≤ 1 / 2) :
    3 ≤ a := by
  rw [Nat.cast_one, mul_one] at h
  by_contra hlt
  have hlt' : a < 3 := lt_of_not_ge hlt
  have hs : Real.sqrt (1 + a) < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by linarith) (by nlinarith)
  have hpos : 0 < Real.sqrt (1 + a) := Real.sqrt_pos.mpr (by linarith)
  have := one_div_lt_one_div_of_lt hpos hs
  linarith

/-- **The floor is optimal.** If `1 / √(1 + a n)` is a survival floor for every state other than
`(0, 0)` and every `n`, then `a ≥ 3`: `survive_floor` has the best constant of its shape, attained
at `n = 1` by the state `(1, 1)`. -/
theorem floor_constant_optimal {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ s : State, s ≠ (0, 0) → ∀ n : ℕ, 1 / Real.sqrt (1 + a * n) ≤ avg n live s) :
    3 ≤ a := by
  have h1 := h (1, 1) (by decide) 1
  rw [survive_floor_attained] at h1
  exact three_le_of_half ha h1

/-- The frozen pair `X = 1 + u`, `Y = 5 + 3u` (so `Y = 3X + 2`) is merged at clock `2` on exactly
one of the two odd classes mod `4` (`u ≡ 1`): its tail at clock `2` is `1/2 = 1 / √(1 + 3 · 1)`. -/
theorem tail_attained : tail 1 5 1 2 = 1 / 2 := by
  have scale : (highArm 5 1).slope = 3 ^ 1 * (lowArm 1).slope := by
    rw [highArm_slope, lowArm_slope]; decide
  have rel := holds_of_scale scale
  have hc : ((highArm 5 1).base : ℤ) - 3 ^ 1 * ((lowArm 1).base : ℤ) = 1 := by
    rw [highArm_base, lowArm_base]; decide
  rw [hc] at rel
  show tail 1 5 1 (1 + 1) = 1 / 2
  rw [tail_eq, unmerged_eq rel, survive_floor_attained]

/-- **The frozen-pair floor is optimal.** If `1 / √(1 + a d)` bounds `tail (d + 1)` from below
for every nontrivial frozen pair and every `d`, then `a ≥ 3`: `tail_floor` has the best constant
of its shape, attained at `d = 1` by the pair `Y = 3X + 2`. -/
theorem tail_constant_optimal {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ v w Δ : ℕ, ¬ Trivial v w Δ → ∀ d : ℕ,
      1 / Real.sqrt (1 + a * d) ≤ tail v w Δ (d + 1)) :
    3 ≤ a := by
  have h1 := h 1 5 1 (by unfold Trivial; omega) 1
  rw [show (1 + 1 : ℕ) = 2 from rfl, tail_attained] at h1
  exact three_le_of_half ha h1

end

end FrozenPairLaw
end CollatzConjecture
