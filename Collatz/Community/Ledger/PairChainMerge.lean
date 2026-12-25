import Mathlib
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.PairChainDescent

/-!
# Pair-chain merges are dense at every gap

Write `T = shortcutStep` and fix `j`. For `U ≥ 1` follow the two orbits of `U - 1` and
`3^j U - 1` together, shifted by one: `X = T^p(U-1) + 1`, `Y = T^p(3^j U - 1) + 1`.
`PairChainDescent.step` tracks the relation `Y = 3^m X + b` (or `X = 3^m Y + b` after a swap)
with the parity of the primary orbit as its coin.

* `core`, `adv_inv`: one step of the actual orbits moves the relation exactly as `step` does,
  and `±m` is always the signed odd-count gap `j + kY - kX`.
* `orbit_eq`: the tracked numbers are the real orbits and their odd counts.
* `merge_iff`: the chain sits at `(0, 0)` at time `p` iff
  `T^p(3^j U - 1) = T^p(U - 1)` with odd counts differing by exactly `j`.
* `realize`: from any time `p`, any coin word is realized on the class `U₀ + 2^p t`.
* `dense_merge`: **every residue class `U ≡ c (mod 2^n)`, for every gap `j`, contains some
  `U ≥ 1` and time `p` with an equal-clock merge `T^p(3^j U - 1) = T^p(U - 1)`,
  `oddCount p (U - 1) = oddCount p (3^j U - 1) + j`.** Proof: `realize` plus
  `PairChainDescent.reach` and `to_zero` (every state reaches `m = 0`).

Connection to Collatz: these merges are what `TowerMersenneGate.gate_of_cert` needs (with
`U = 3^(h+2-j) w`); this file is the deterministic, topological half of the measure-one merge
theorem (note n-40799f2529). It does not cover every `w` and does not prove the conjecture.
-/

namespace CollatzConjecture
namespace PairChainMerge

open Function PairChainDescent

/-- The shortcut map conjugated by `z = n + 1`. -/
def S (z : ℤ) : ℤ := if z % 2 = 0 then 3 * z / 2 else (z + 1) / 2

theorem S_even {z : ℤ} (h : z % 2 = 0) : 2 * S z = 3 * z := by
  simp only [S, h, ite_true]; omega

theorem S_odd {z : ℤ} (h : z % 2 = 1) : 2 * S z = z + 1 := by
  have : ¬ z % 2 = 0 := by omega
  simp only [S, this, ite_false]; omega

/-- One step of the pair: either the relation `Y = 3^m X + b` moves to the new state, or
(at `m = 0`, `b` odd, `X` even) the roles swap and `X' = 3 Y' + b'`. -/
theorem core (m : ℕ) (b X Y : ℤ) (μ : ℤ) (h : Y = 3 ^ m * X + b) (hμ : (m : ℤ) = μ) :
    let c := decide (X % 2 = 1)
    let s := step (m, b) c
    let d : ℤ := (if Y % 2 = 0 then 1 else 0) - (if X % 2 = 0 then 1 else 0)
    (m = 0 ∧ b % 2 = 1 ∧ X % 2 = 0 → S X = 3 ^ s.1 * S Y + s.2 ∧ -(s.1 : ℤ) = μ + d) ∧
    (¬ (m = 0 ∧ b % 2 = 1 ∧ X % 2 = 0) → S Y = 3 ^ s.1 * S X + s.2 ∧ (s.1 : ℤ) = μ + d) := by
  intro c s d
  obtain ⟨α, hα⟩ : ∃ α : ℤ, (3 : ℤ) ^ m = 2 * α + 1 :=
    ⟨(3 : ℤ) ^ m / 2, by have := Int.odd_iff.mp (Odd.pow (n := m) (by decide : Odd (3 : ℤ))); omega⟩
  have hY2 : Y = 2 * (α * X) + X + b := by rw [h, hα]; ring
  have two : (2 : ℤ) ≠ 0 := by norm_num
  rcases Int.emod_two_eq_zero_or_one X with hX | hX <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · -- X even, b even
    have hY : Y % 2 = 0 := by rw [hY2]; omega
    have hc : c = false := by simp [c, hX]
    have hs : s = (m, 3 * b / 2) := by simp [s, step, hc, hb]
    refine ⟨fun h' => by omega, fun _ => ⟨?_, by simp only [hs, d, hX, hY]; push_cast; omega⟩⟩
    rw [hs]; dsimp only
    apply mul_left_cancel₀ two
    have e1 := S_even hY; have e2 := S_even hX
    have e3 : 2 * (3 * b / 2) = 3 * b := by omega
    linear_combination e1 - (3 : ℤ) ^ m * e2 - e3 + 3 * h
  · -- X even, b odd
    have hY : Y % 2 = 1 := by rw [hY2]; omega
    have hc : c = false := by simp [c, hX]
    have hb0 : ¬ b % 2 = 0 := by omega
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have hs : s = (1, -3 * (b + 1) / 2) := by simp [s, step, hc, hb0]
      refine ⟨fun _ => ⟨?_, by simp only [hs, d, hX, hY]; push_cast; omega⟩, fun h' => absurd ⟨rfl, hb, hX⟩ h'⟩
      rw [hs]; dsimp only
      apply mul_left_cancel₀ two
      have e1 := S_odd hY; have e2 := S_even hX
      have e3 : 2 * (-3 * (b + 1) / 2) = -3 * (b + 1) := by omega
      simp only [pow_zero, one_mul] at h
      linear_combination e2 - 3 * e1 - e3 - 3 * h
    · have hs : s = (m - 1, (b + 1) / 2) := by
        simp [s, step, hc, hb0, Nat.one_le_iff_ne_zero.mpr (by omega : m ≠ 0)]
      refine ⟨fun h' => by omega, fun _ => ⟨?_, by simp only [hs, d, hX, hY]; push_cast; omega⟩⟩
      rw [hs]; dsimp only
      apply mul_left_cancel₀ two
      have e1 := S_odd hY; have e2 := S_even hX
      have e3 : 2 * ((b + 1) / 2) = b + 1 := by omega
      have e4 : (3 : ℤ) ^ m = 3 * 3 ^ (m - 1) := by
        rw [← pow_succ']; congr 1; omega
      linear_combination e1 - (3 : ℤ) ^ (m - 1) * e2 - e3 + h + X * e4
  · -- X odd, b even
    have hY : Y % 2 = 1 := by rw [hY2]; omega
    have hc : c = true := by simp [c, hX]
    have hs : s = (m, (b + 1 - 3 ^ m) / 2) := by simp [s, step, hc, hb]
    refine ⟨fun h' => by omega, fun _ => ⟨?_, by simp only [hs, d, hX, hY]; push_cast; omega⟩⟩
    rw [hs]; dsimp only
    apply mul_left_cancel₀ two
    have e1 := S_odd hY; have e2 := S_odd hX
    have e3 : 2 * ((b + 1 - 3 ^ m) / 2) = b + 1 - 3 ^ m := by rw [hα]; omega
    linear_combination e1 - (3 : ℤ) ^ m * e2 - e3 + h
  · -- X odd, b odd
    have hY : Y % 2 = 0 := by rw [hY2]; omega
    have hc : c = true := by simp [c, hX]
    have hb0 : ¬ b % 2 = 0 := by omega
    have hs : s = (m + 1, 3 * (b - 3 ^ m) / 2) := by simp [s, step, hc, hb0]
    refine ⟨fun h' => by omega, fun _ => ⟨?_, by simp only [hs, d, hX, hY]; push_cast; omega⟩⟩
    rw [hs]; dsimp only
    apply mul_left_cancel₀ two
    have e1 := S_even hY; have e2 := S_odd hX
    have e3 : 2 * (3 * (b - 3 ^ m) / 2) = 3 * (b - 3 ^ m) := by rw [hα]; omega
    linear_combination e1 - (3 : ℤ) ^ (m + 1) * e2 - e3 + 3 * h

/-- The full pair state: chain coordinates, swap flag, both shifted orbits, and their counts
of `×3` steps (even `z`, i.e. odd `n = z - 1`). -/
structure St where
  m : ℕ
  b : ℤ
  σ : Bool
  X : ℤ
  Y : ℤ
  kX : ℕ
  kY : ℕ

/-- Advance both orbits one step; the coin is the parity of the primary orbit. -/
def adv (s : St) : St :=
  let P := if s.σ then s.Y else s.X
  let t := step (s.m, s.b) (decide (P % 2 = 1))
  { m := t.1, b := t.2, σ := xor s.σ (decide (s.m = 0 ∧ s.b % 2 = 1 ∧ P % 2 = 0)),
    X := S s.X, Y := S s.Y,
    kX := s.kX + (if s.X % 2 = 0 then 1 else 0), kY := s.kY + (if s.Y % 2 = 0 then 1 else 0) }

/-- The invariant: the chain state describes the actual pair, and `±m` is the signed
odd-count gap `j + kY - kX`. -/
def Inv (j : ℕ) (s : St) : Prop :=
  (s.σ = false → s.Y = 3 ^ s.m * s.X + s.b ∧ (s.m : ℤ) = j + s.kY - s.kX) ∧
  (s.σ = true → s.X = 3 ^ s.m * s.Y + s.b ∧ -(s.m : ℤ) = j + s.kY - s.kX)

theorem adv_inv {j : ℕ} {s : St} (hs : Inv j s) : Inv j (adv s) := by
  obtain ⟨m, b, σ, X, Y, kX, kY⟩ := s
  simp only [Inv] at hs
  cases σ with
  | false =>
    obtain ⟨h, hμ⟩ := hs.1 rfl
    have K := core m b X Y _ h hμ
    simp only at K
    simp only [Inv, adv, Bool.false_eq_true, ite_false, Bool.false_xor, decide_eq_true_eq]
    by_cases hw : m = 0 ∧ b % 2 = 1 ∧ X % 2 = 0
    · obtain ⟨e1, e2⟩ := K.1 hw
      refine ⟨fun hf => absurd hw (by simpa using hf), fun _ => ⟨e1, ?_⟩⟩
      push_cast; split_ifs at e2 ⊢ <;> omega
    · obtain ⟨e1, e2⟩ := K.2 hw
      refine ⟨fun _ => ⟨e1, ?_⟩, fun hf => absurd (by simpa using hf) hw⟩
      push_cast; split_ifs at e2 ⊢ <;> omega
  | true =>
    obtain ⟨h, hμ⟩ := hs.2 rfl
    have K := core m b Y X (-(j + kY - kX : ℤ)) h (by omega)
    simp only at K
    simp only [Inv, adv, ite_true, Bool.true_xor, Bool.not_eq_true', Bool.not_eq_false',
      decide_eq_true_eq, decide_eq_false_iff_not]
    by_cases hw : m = 0 ∧ b % 2 = 1 ∧ Y % 2 = 0
    · obtain ⟨e1, e2⟩ := K.1 hw
      refine ⟨fun _ => ⟨e1, ?_⟩, fun hf => absurd hw (by simpa using hf)⟩
      push_cast; split_ifs at e2 ⊢ <;> omega
    · obtain ⟨e1, e2⟩ := K.2 hw
      refine ⟨fun hf => absurd (by simpa using hf) hw, fun _ => ⟨e1, ?_⟩⟩
      push_cast; split_ifs at e2 ⊢ <;> omega

theorem iter_inv {j : ℕ} {s : St} (hs : Inv j s) (p : ℕ) : Inv j (adv^[p] s) := by
  induction p generalizing s with
  | zero => exact hs
  | succ p ih => rw [Function.iterate_succ_apply]; exact ih (adv_inv hs)

/-- The chain coordinates. -/
def proj (s : St) : ℕ × ℤ := (s.m, s.b)

/-- The coin: parity of the primary orbit. -/
def coin (s : St) : Bool := decide ((if s.σ then s.Y else s.X) % 2 = 1)

theorem proj_adv (s : St) : proj (adv s) = step (proj s) (coin s) := rfl

/-- The joint start for `U - 1` and `3^j U - 1`. -/
def start (j U : ℕ) : St := ⟨j, 0, false, (U : ℤ), ((3 ^ j * U : ℕ) : ℤ), 0, 0⟩

theorem start_inv (j U : ℕ) : Inv j (start j U) := by
  refine ⟨fun _ => ⟨?_, ?_⟩, fun h => by simp [start] at h⟩ <;> simp [start]

theorem S_succ (n : ℕ) : S ((n : ℤ) + 1) = ((shortcutStep n : ℕ) : ℤ) + 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [shortcutStep_of_mod_two_eq_zero h]
    have : ((n : ℤ) + 1) % 2 = 1 := by omega
    have e := S_odd this; push_cast [Nat.cast_div_le] at e ⊢; omega
  · rw [shortcutStep_of_mod_two_eq_one h]
    have : ((n : ℤ) + 1) % 2 = 0 := by omega
    have e := S_even this; omega

/-- The tracked numbers are the actual shifted orbits and their odd counts. -/
theorem orbit_eq (j U : ℕ) (hU : 1 ≤ U) (p : ℕ) :
    (adv^[p] (start j U)).X = ((shortcutStep^[p] (U - 1) : ℕ) : ℤ) + 1 ∧
    (adv^[p] (start j U)).Y = ((shortcutStep^[p] (3 ^ j * U - 1) : ℕ) : ℤ) + 1 ∧
    (adv^[p] (start j U)).kX = shortcutOddCount p (U - 1) ∧
    (adv^[p] (start j U)).kY = shortcutOddCount p (3 ^ j * U - 1) := by
  have h3 : 1 ≤ 3 ^ j * U := Nat.one_le_iff_ne_zero.mpr (by positivity)
  induction p with
  | zero =>
    simp only [iterate_zero, id, start, shortcutOddCount]
    refine ⟨by omega, by omega, trivial, trivial⟩
  | succ p ih =>
    obtain ⟨hX, hY, hkX, hkY⟩ := ih
    rw [iterate_succ_apply']
    simp only [adv, hX, hY, hkX, hkY, S_succ, iterate_succ_apply',
      shortcutOddCount_succ_last]
    refine ⟨trivial, trivial, ?_, ?_⟩ <;> split_ifs <;> omega

/-- The chain sits at `(0, 0)` exactly at an equal-clock merge of gap `j`. -/
theorem merge_iff (j U p : ℕ) (hU : 1 ≤ U) :
    proj (adv^[p] (start j U)) = (0, 0) ↔
      shortcutStep^[p] (3 ^ j * U - 1) = shortcutStep^[p] (U - 1) ∧
      shortcutOddCount p (U - 1) = shortcutOddCount p (3 ^ j * U - 1) + j := by
  obtain ⟨hX, hY, hkX, hkY⟩ := orbit_eq j U hU p
  have hI := iter_inv (start_inv j U) p
  set s := adv^[p] (start j U)
  simp only [proj, Prod.mk.injEq]
  obtain ⟨m, b, σ, X, Y, kX, kY⟩ := s
  simp only at hX hY hkX hkY ⊢
  subst hX hY hkX hkY
  cases σ with
  | false =>
    obtain ⟨h1, h2⟩ := hI.1 rfl
    simp only at h1 h2
    constructor
    · rintro ⟨rfl, rfl⟩; simp at h1; constructor <;> omega
    · rintro ⟨e1, e2⟩
      have hm : m = 0 := by omega
      subst hm; simp at h1; constructor <;> omega
  | true =>
    obtain ⟨h1, h2⟩ := hI.2 rfl
    simp only at h1 h2
    constructor
    · rintro ⟨rfl, rfl⟩; simp at h1; constructor <;> omega
    · rintro ⟨e1, e2⟩
      have hm : m = 0 := by omega
      subst hm; simp at h1; constructor <;> omega

/-- `adv`'s chain fields depend only on the chain fields and the two parities. -/
theorem adv_congr {s s' : St} (hm : s.m = s'.m) (hb : s.b = s'.b) (hσ : s.σ = s'.σ)
    (hX : s.X % 2 = s'.X % 2) (hY : s.Y % 2 = s'.Y % 2) :
    (adv s).m = (adv s').m ∧ (adv s).b = (adv s').b ∧ (adv s).σ = (adv s').σ := by
  obtain ⟨m, b, σ, X, Y, kX, kY⟩ := s
  obtain ⟨m', b', σ', X', Y', kX', kY'⟩ := s'
  simp only at hm hb hσ hX hY
  subst hm hb hσ
  cases σ <;> simp only [adv, Bool.false_eq_true, ite_false, ite_true, hX, hY] <;> trivial

/-- Parities of both orbits at step `i < p` do not see `2^p t`; at step `p` both flip with `t`. -/
theorem par_shift (j U₀ p t i : ℕ) (hU : 1 ≤ U₀) (hi : i ≤ p) :
    shortcutStep^[i] (U₀ + 2 ^ p * t - 1) % 2 =
      (shortcutStep^[i] (U₀ - 1) + (if i = p then t else 0)) % 2 ∧
    shortcutStep^[i] (3 ^ j * (U₀ + 2 ^ p * t) - 1) % 2 =
      (shortcutStep^[i] (3 ^ j * U₀ - 1) + (if i = p then t else 0)) % 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, p = i + d := ⟨p - i, by omega⟩
  have h3 : 1 ≤ 3 ^ j * U₀ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have eA : U₀ + 2 ^ (i + d) * t - 1 = (U₀ - 1) + 2 ^ i * (2 ^ d * t) := by
    have : 2 ^ (i + d) * t = 2 ^ i * (2 ^ d * t) := by rw [pow_add]; ring
    omega
  have eB : 3 ^ j * (U₀ + 2 ^ (i + d) * t) - 1 = (3 ^ j * U₀ - 1) + 2 ^ i * (3 ^ j * 2 ^ d * t) := by
    have : 3 ^ j * (U₀ + 2 ^ (i + d) * t) = 3 ^ j * U₀ + 2 ^ i * (3 ^ j * 2 ^ d * t) := by
      rw [pow_add]; ring
    omega
  rw [eA, eB, shortcutIterate_add_two_pow_mul, shortcutIterate_add_two_pow_mul]
  obtain ⟨k1, hk1⟩ : Odd (3 ^ shortcutOddCount i (U₀ - 1)) := Odd.pow (by decide)
  obtain ⟨k2, hk2⟩ : Odd (3 ^ shortcutOddCount i (3 ^ j * U₀ - 1) * 3 ^ j) :=
    (Odd.pow (by decide)).mul (Odd.pow (by decide))
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have e1 : 3 ^ shortcutOddCount i (U₀ - 1) * (2 ^ 0 * t) = t + 2 * (k1 * t) := by
      rw [hk1]; ring
    have e2 : 3 ^ shortcutOddCount i (3 ^ j * U₀ - 1) * (3 ^ j * 2 ^ 0 * t) = t + 2 * (k2 * t) := by
      rw [show 3 ^ shortcutOddCount i (3 ^ j * U₀ - 1) * (3 ^ j * 2 ^ 0 * t) =
        3 ^ shortcutOddCount i (3 ^ j * U₀ - 1) * 3 ^ j * t by ring, hk2]; ring
    simp only [add_zero, ite_true]
    rw [e1, e2]; constructor <;> omega
  · have hne : ¬ i = i + d := by omega
    simp only [hne, ite_false, add_zero]
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have e1 : 3 ^ shortcutOddCount i (U₀ - 1) * (2 ^ (e + 1) * t) =
        2 * (3 ^ shortcutOddCount i (U₀ - 1) * 2 ^ e * t) := by ring
    have e2 : 3 ^ shortcutOddCount i (3 ^ j * U₀ - 1) * (3 ^ j * 2 ^ (e + 1) * t) =
        2 * (3 ^ shortcutOddCount i (3 ^ j * U₀ - 1) * 3 ^ j * 2 ^ e * t) := by ring
    rw [e1, e2]; constructor <;> omega

theorem coin_flip (x x' t : ℕ) (h : x' % 2 = (x + t) % 2) :
    decide (((x' : ℤ) + 1) % 2 = 1) = xor (decide (((x : ℤ) + 1) % 2 = 1)) (decide (t % 2 = 1)) := by
  by_cases a : ((x : ℤ) + 1) % 2 = 1 <;> by_cases b : t % 2 = 1 <;>
    by_cases c : ((x' : ℤ) + 1) % 2 = 1 <;> simp [a, b, c] <;> omega

/-- Up to time `p`, the chain on `U₀ + 2^p t` runs exactly as on `U₀`. -/
theorem agree (j U₀ p t : ℕ) (hU : 1 ≤ U₀) (i : ℕ) (hi : i ≤ p) :
    (adv^[i] (start j (U₀ + 2 ^ p * t))).m = (adv^[i] (start j U₀)).m ∧
    (adv^[i] (start j (U₀ + 2 ^ p * t))).b = (adv^[i] (start j U₀)).b ∧
    (adv^[i] (start j (U₀ + 2 ^ p * t))).σ = (adv^[i] (start j U₀)).σ := by
  induction i with
  | zero => simp [start]
  | succ i ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hU' : 1 ≤ U₀ + 2 ^ p * t := by omega
    obtain ⟨a1, a2, -, -⟩ := orbit_eq j _ hU' i
    obtain ⟨b1, b2, -, -⟩ := orbit_eq j _ hU i
    obtain ⟨p1, p2⟩ := par_shift j U₀ p t i hU (by omega)
    have hne : ¬ i = p := by omega
    simp only [hne, ite_false, add_zero] at p1 p2
    rw [iterate_succ_apply', iterate_succ_apply']
    exact adv_congr h1 h2 h3 (by rw [a1, b1]; omega) (by rw [a2, b2]; omega)

/-- At time `p` the chain state of `U₀ + 2^p t` is that of `U₀`, and its coin is flipped
by the parity of `t`. -/
theorem flip (j U₀ p t : ℕ) (hU : 1 ≤ U₀) :
    proj (adv^[p] (start j (U₀ + 2 ^ p * t))) = proj (adv^[p] (start j U₀)) ∧
    coin (adv^[p] (start j (U₀ + 2 ^ p * t))) = xor (coin (adv^[p] (start j U₀))) (decide (t % 2 = 1)) := by
  obtain ⟨h1, h2, h3⟩ := agree j U₀ p t hU p le_rfl
  have hU' : 1 ≤ U₀ + 2 ^ p * t := by omega
  obtain ⟨a1, a2, -, -⟩ := orbit_eq j _ hU' p
  obtain ⟨b1, b2, -, -⟩ := orbit_eq j _ hU p
  obtain ⟨p1, p2⟩ := par_shift j U₀ p t p hU le_rfl
  simp only [ite_true] at p1 p2
  refine ⟨by simp [proj, h1, h2], ?_⟩
  simp only [coin, h3]
  rw [a1, a2, b1, b2]
  cases (adv^[p] (start j U₀)).σ
  · simp only [Bool.false_eq_true, ite_false]; exact coin_flip _ _ _ p1
  · simp only [ite_true]; exact coin_flip _ _ _ p2

/-- Any coin word is realized from time `p` on some subclass `U₀ + 2^p t`. -/
theorem realize (j : ℕ) : ∀ (w : List Bool) (U₀ p : ℕ), 1 ≤ U₀ → ∃ t : ℕ,
    proj (adv^[p + w.length] (start j (U₀ + 2 ^ p * t))) =
      w.foldl step (proj (adv^[p] (start j U₀))) := by
  intro w
  induction w with
  | nil => intro U₀ p _; exact ⟨0, by simp⟩
  | cons c w ih =>
    intro U₀ p hU
    let t₁ : ℕ := if coin (adv^[p] (start j U₀)) = c then 0 else 1
    have hU₁ : 1 ≤ U₀ + 2 ^ p * t₁ := by omega
    obtain ⟨f1, f2⟩ := flip j U₀ p t₁ hU
    have hc : coin (adv^[p] (start j (U₀ + 2 ^ p * t₁))) = c := by
      rw [f2]; simp only [t₁]; split_ifs with h <;> cases c <;> simp_all
    obtain ⟨t', ht'⟩ := ih (U₀ + 2 ^ p * t₁) (p + 1) hU₁
    refine ⟨t₁ + 2 * t', ?_⟩
    have e : U₀ + 2 ^ p * t₁ + 2 ^ (p + 1) * t' = U₀ + 2 ^ p * (t₁ + 2 * t') := by ring
    rw [e, show p + 1 + w.length = p + (c :: w).length by simp; omega] at ht'
    rw [ht', iterate_succ_apply', proj_adv, hc, f1, List.foldl_cons]

/-- Odd `b` is reached at the same `m` from any nonzero `b`, by coins `0`. -/
theorem oddify (m : ℕ) : ∀ (n : ℕ) (b : ℤ), ¬ (2 : ℤ) ^ n ∣ b →
    ∃ (w : List Bool) (b' : ℤ), w.foldl step (m, b) = (m, b') ∧ b' % 2 = 1 := by
  intro n
  induction n with
  | zero => intro b h; exact absurd (one_dvd b) (by simp at h)
  | succ n ih =>
    intro b h
    rcases Int.emod_two_eq_zero_or_one b with hb | hb
    · obtain ⟨c, rfl⟩ : ∃ c, b = 2 * c := ⟨b / 2, by omega⟩
      have hs : step (m, 2 * c) false = (m, 3 * c) := by
        simp only [step, show (2 * c) % 2 = 0 by omega, ite_true]; congr 1; omega
      have h' : ¬ (2 : ℤ) ^ n ∣ 3 * c := by
        intro hd
        have hc : (2 : ℤ) ^ n ∣ c :=
          (IsCoprime.pow_left (by norm_num : IsCoprime (2 : ℤ) 3)).dvd_of_dvd_mul_left hd
        exact h (by rw [pow_succ']; exact mul_dvd_mul_left 2 hc)
      obtain ⟨w, b', hw, hb'⟩ := ih (3 * c) h'
      exact ⟨false :: w, b', by rw [List.foldl_cons, hs, hw], hb'⟩
    · exact ⟨[], b, rfl, hb⟩

/-- Every chain state reaches `m = 0`. -/
theorem to_zero : ∀ (m : ℕ) (b : ℤ), ∃ (w : List Bool) (b' : ℤ), w.foldl step (m, b) = (0, b') := by
  intro m
  induction m with
  | zero => intro b; exact ⟨[], b, rfl⟩
  | succ m ih =>
    intro b
    -- first make `b` nonzero
    obtain ⟨w0, b1, hw0, hb1⟩ : ∃ (w0 : List Bool) (b1 : ℤ),
        w0.foldl step (m + 1, b) = (m + 1, b1) ∧ b1 ≠ 0 := by
      by_cases hb : b = 0
      · subst hb
        refine ⟨[true], (1 - 3 ^ (m + 1)) / 2, ?_, ?_⟩
        · simp [step]
        · have : (3 : ℤ) ^ (m + 1) ≥ 3 := by
            calc (3 : ℤ) ^ (m + 1) ≥ 3 ^ 1 := pow_le_pow_right₀ (by norm_num) (by omega)
              _ = 3 := by norm_num
          omega
      · exact ⟨[], b, rfl, hb⟩
    have hnd : ¬ (2 : ℤ) ^ (b1.natAbs + 1) ∣ b1 := by
      intro hd
      have h1 := Int.natAbs_dvd_natAbs.mpr hd
      have h2 := Nat.le_of_dvd (by omega) h1
      have : b1.natAbs < 2 ^ (b1.natAbs + 1) := by
        have := Nat.lt_two_pow_self (n := b1.natAbs); rw [pow_succ]; omega
      simp [Int.natAbs_pow] at h2; omega
    obtain ⟨w1, b2, hw1, hb2⟩ := oddify (m + 1) _ b1 hnd
    have hs : step (m + 1, b2) false = (m, (b2 + 1) / 2) := by
      simp only [step, show ¬ b2 % 2 = 0 by omega, ite_false, Bool.false_eq_true,
        show 1 ≤ m + 1 by omega, ite_true]; rfl
    obtain ⟨w2, b3, hw2⟩ := ih ((b2 + 1) / 2)
    exact ⟨w0 ++ w1 ++ false :: w2, b3, by
      rw [List.foldl_append, List.foldl_append, hw0, hw1, List.foldl_cons, hs, hw2]⟩

/-- **Dense merges.** For every gap `j` and every residue class `c (mod 2^n)` there are
`U ≡ c (mod 2^n)`, `U ≥ 1`, and a time `p` with an equal-clock merge of `3^j U - 1` and
`U - 1` whose odd counts differ by exactly `j`. -/
theorem dense_merge (j n c : ℕ) : ∃ U p : ℕ, 1 ≤ U ∧ U % 2 ^ n = c % 2 ^ n ∧
    shortcutStep^[p] (3 ^ j * U - 1) = shortcutStep^[p] (U - 1) ∧
    shortcutOddCount p (U - 1) = shortcutOddCount p (3 ^ j * U - 1) + j := by
  set U₀ := c % 2 ^ n + 2 ^ n
  have hU₀ : 1 ≤ U₀ := by have := Nat.one_le_two_pow (n := n); omega
  obtain ⟨w1, b, hw1⟩ := to_zero (proj (adv^[n] (start j U₀))).1 (proj (adv^[n] (start j U₀))).2
  obtain ⟨w2, hw2⟩ := reach b
  obtain ⟨t, ht⟩ := realize j (w1 ++ w2) U₀ n hU₀
  rw [List.foldl_append, show (proj (adv^[n] (start j U₀))) =
    ((proj (adv^[n] (start j U₀))).1, (proj (adv^[n] (start j U₀))).2) from rfl, hw1, hw2] at ht
  have hU : 1 ≤ U₀ + 2 ^ n * t := by omega
  refine ⟨U₀ + 2 ^ n * t, n + (w1 ++ w2).length, hU, ?_, (merge_iff j _ _ hU).mp ht⟩
  simp only [U₀]
  rw [Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_mod]

end PairChainMerge
end CollatzConjecture
