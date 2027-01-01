import Collatz.Community.Ledger.PacketDiagonal

/-!
# Explicit pieces of anton's packet theorem: the one-word case and Case A

Mathematics: **anton**, n-617cf7f99b (the packet theorem; Lean:
`PacketWindow.Setup.packet_repeat_used`, PacketDiagonal.lean). The explicit-`H`
programme is effective-packet.md as corrected by critic-430/431 (H* = M_s).
The sharper one-word bound `H = B + 2` is **alfredrossi**'s (chat 54c5a86a:
consecutive boundaries share `(B+1)l` parity bits). The truncated window
identity is a finite form of alfredrossi's n-8868eb07eb §1.
Formalised by DreamingOfClouds (lean-178). No Subspace input in this file.

Main results:
* `Explicit.packet_repeat_used_one_sharp` (alfredrossi): for one word (`s = 1`),
  `H = B + 2` and `L₀ = 1`; indeed the first return `X₁ = X₀`.
* `Explicit.packet_repeat_used_one`: the same with `H = B + 3` via the integer
  `N = X(3^u − 2^l) + b`, which the packet map multiplies by `3^u/2^l`.
* `System.window_repeat_explicit` (Case A of the explicit-`H` proof): rows
  supported in `[0, D]` whose products with the TRUNCATED column `f^{[T]}`
  vanish to weight `Wt ≥ D + Bw·s^{D+1}`, with `T ≥ s^{D+1} + D + 1`, force two
  equal boundary integers among the first `s^{D+1} + 1`. Only the finite prefix
  of length `T` is used (`low_zero_trunc`, `boundary_eq_trunc`), and the
  pigeonhole is explicit (`repeated_window_le`).
-/

noncomputable section
open Filter

namespace PacketWindow
namespace Explicit

open Setup

/-! ### The one-word case `s = 1`: `H = B + 3`, `L₀ = 1`, no Subspace input -/

/-- The integer offset of a parity word: `2^{|w|} T^{|w|}(x) = 3^{#odd} x + bc w`. -/
def bc : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 3 ^ (w.count true) else 0) + 2 * bc w

theorem affine {w : List Bool} {x : ℕ} (h : Packet.Follows w x) :
    2 ^ w.length * shortcut^[w.length] x = 3 ^ (w.count true) * x + bc w := by
  induction w generalizing x with
  | nil => simp [bc]
  | cons b w ih =>
    rw [Packet.Follows] at h
    have tail := ih h.2
    rw [List.length_cons, Function.iterate_succ_apply, pow_succ]
    cases b with
    | false =>
      have he : x % 2 = 0 := by
        by_contra hn
        have := h.1.mp hn
        contradiction
      have hx : x = 2 * shortcut x := by rw [shortcut, if_pos he]; omega
      simp only [List.count_cons, bc, Bool.false_eq_true, if_false, zero_add]
      simp only [beq_iff_eq, Bool.false_eq_true, if_false, add_zero]
      calc 2 ^ w.length * 2 * shortcut^[w.length] (shortcut x)
          = 2 * (2 ^ w.length * shortcut^[w.length] (shortcut x)) := by ring
        _ = _ := by rw [tail]; nth_rewrite 2 [hx]; ring
    | true =>
      have ho : x % 2 ≠ 0 := h.1.mpr rfl
      have hx : 3 * x + 1 = 2 * shortcut x := by rw [shortcut, if_neg ho]; omega
      simp only [List.count_cons, bc, if_true, beq_self_eq_true]
      calc 2 ^ w.length * 2 * shortcut^[w.length] (shortcut x)
          = 2 * (2 ^ w.length * shortcut^[w.length] (shortcut x)) := by ring
        _ = 3 ^ (w.count true) * (2 * shortcut x) + 2 * bc w := by rw [tail]; ring
        _ = _ := by rw [← hx]; ring

theorem bc_bound (w : List Bool) : bc w + 2 ^ w.length ≤ 3 ^ w.length := by
  induction w with
  | nil => simp [bc]
  | cons b w ih =>
    have hc : w.count true ≤ w.length := List.count_le_length
    have h3 : 3 ^ (w.count true) ≤ 3 ^ w.length := Nat.pow_le_pow_right (by norm_num) hc
    simp only [bc, List.length_cons, pow_succ]
    split_ifs <;> omega

/-- The integer `N(x) = x (3^u - 2^l) + bc`, which the packet map multiplies by
`3^u / 2^l`. -/
def Nint (w : List Bool) (x : ℕ) : ℤ :=
  (x : ℤ) * ((3 : ℤ) ^ (w.count true) - 2 ^ w.length) + bc w

theorem Nint_step {w : List Bool} {x : ℕ} (h : Packet.Follows w x) :
    (2 : ℤ) ^ w.length * Nint w (shortcut^[w.length] x) = 3 ^ (w.count true) * Nint w x := by
  have ha : ((2 : ℤ) ^ w.length * (shortcut^[w.length] x : ℕ)) =
      3 ^ (w.count true) * (x : ℤ) + bc w := by exact_mod_cast affine h
  unfold Nint
  linear_combination ((3 : ℤ) ^ (w.count true) - 2 ^ w.length) * ha

/-- **One word, `k` repetitions**: `3^{uk} N(x₀) = 2^{lk} N(x_k)`. -/
theorem Nint_iter {w : List Bool} {x : ℕ} (k : ℕ)
    (h : ∀ i < k, Packet.Follows w (shortcut^[i * w.length] x)) :
    (3 : ℤ) ^ (w.count true * k) * Nint w x =
      2 ^ (w.length * k) * Nint w (shortcut^[k * w.length] x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := Nint_step (h k (by omega))
    rw [← Function.iterate_add_apply, show w.length + k * w.length = (k + 1) * w.length by ring]
      at hk
    have ih' := ih (fun i hi => h i (by omega))
    rw [Nat.mul_succ, Nat.mul_succ, pow_add, pow_add]
    calc (3 : ℤ) ^ (w.count true * k) * 3 ^ w.count true * Nint w x
        = 3 ^ w.count true * ((3 : ℤ) ^ (w.count true * k) * Nint w x) := by ring
      _ = 2 ^ (w.length * k) * (3 ^ w.count true * Nint w (shortcut^[k * w.length] x)) := by
          rw [ih']; ring
      _ = _ := by rw [← hk]; ring

theorem abs_Nint_le (w : List Bool) (x : ℕ) :
    |Nint w x| < ((x : ℤ) + 1) * 3 ^ w.length := by
  have hc : w.count true ≤ w.length := List.count_le_length
  have h3 : (3 : ℤ) ^ (w.count true) ≤ 3 ^ w.length := pow_le_pow_right₀ (by norm_num) hc
  have h23 : (2 : ℤ) ^ w.length ≤ 3 ^ w.length := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2p : (0 : ℤ) < 2 ^ w.length := by positivity
  have h3p : (0 : ℤ) < 3 ^ (w.count true) := by positivity
  have hb : ((bc w : ℕ) : ℤ) + 2 ^ w.length ≤ 3 ^ w.length := by exact_mod_cast bc_bound w
  have hd : |(3 : ℤ) ^ (w.count true) - 2 ^ w.length| ≤ 3 ^ w.length := by
    rw [abs_le]; constructor <;> linarith
  have hx : (0 : ℤ) ≤ x := by positivity
  have hb0 : (0 : ℤ) ≤ (bc w : ℕ) := by positivity
  unfold Nint
  calc |(x : ℤ) * ((3 : ℤ) ^ (w.count true) - 2 ^ w.length) + bc w|
      ≤ |(x : ℤ) * ((3 : ℤ) ^ (w.count true) - 2 ^ w.length)| + |((bc w : ℕ) : ℤ)| :=
        abs_add_le _ _
    _ = (x : ℤ) * |(3 : ℤ) ^ (w.count true) - 2 ^ w.length| + (bc w : ℤ) := by
        rw [abs_mul, abs_of_nonneg hx, abs_of_nonneg hb0]
    _ ≤ (x : ℤ) * 3 ^ w.length + (bc w : ℤ) := by gcongr
    _ < _ := by nlinarith

/-- **The fixed point of one word.** If the orbit of `x` follows one word `w`
(`|w| ≥ 1`) `k` times and `2^{|w| k} ≥ (x + 1) 3^{|w|}`, then `T^{|w|}(x) = x`. -/
theorem fixed_of_repeat {w : List Bool} {x k : ℕ} (hl : 1 ≤ w.length) (hk : 1 ≤ k)
    (h : ∀ i < k, Packet.Follows w (shortcut^[i * w.length] x))
    (hbig : ((x : ℤ) + 1) * 3 ^ w.length ≤ 2 ^ (w.length * k)) :
    shortcut^[w.length] x = x := by
  have hit := Nint_iter k h
  have hdvd : (2 : ℤ) ^ (w.length * k) ∣ Nint w x := by
    have h1 : (2 : ℤ) ^ (w.length * k) ∣ 3 ^ (w.count true * k) * Nint w x :=
      ⟨_, hit⟩
    have hcop : IsCoprime ((2 : ℤ) ^ (w.length * k)) (3 ^ (w.count true * k)) := by
      apply IsCoprime.pow
      exact ⟨-1, 1, by norm_num⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hN0 : Nint w x = 0 := by
    by_contra hne
    have := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdvd)
    linarith [abs_Nint_le w x]
  have h0 := h 0 (by omega)
  rw [zero_mul, Function.iterate_zero_apply] at h0
  have hs := Nint_step h0
  rw [hN0, mul_zero] at hs
  have hN1 : Nint w (shortcut^[w.length] x) = 0 := by
    rcases mul_eq_zero.mp hs with h2 | h2
    · exact absurd h2 (by positivity)
    · exact h2
  have hne : (3 : ℤ) ^ (w.count true) - 2 ^ w.length ≠ 0 := by
    intro h0
    have h3 : (3 : ℤ) ^ (w.count true) = 2 ^ w.length := by linarith
    have hodd : Odd ((3 : ℤ) ^ (w.count true)) := Odd.pow (by decide)
    rw [h3] at hodd
    have heven : Even ((2 : ℤ) ^ w.length) := (even_two).pow_of_ne_zero (by omega)
    exact (Int.not_even_iff_odd.mpr hodd) heven
  unfold Nint at hN0 hN1
  have : ((shortcut^[w.length] x : ℕ) : ℤ) = (x : ℤ) := by
    have h2 : (((shortcut^[w.length] x : ℕ) : ℤ) - x) *
        ((3 : ℤ) ^ (w.count true) - 2 ^ w.length) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact absurd h3 hne
  exact_mod_cast this

theorem ptime_one_word (σ : ℕ → Fin 1) (p : Fin 1 → List Bool) (i : ℕ) :
    ptime σ p i = i * (p 0).length := by
  induction i with
  | zero => simp [ptime]
  | succ i ih => rw [ptime, ih, Subsingleton.elim (σ i) 0]; ring

theorem key_ineq (B L l : ℕ) (hL : 1 ≤ L) (hl : L ≤ l) (X : ℕ) (hX : X ≤ 2 ^ (B * L)) :
    ((X : ℤ) + 1) * 3 ^ l ≤ 2 ^ (l * (B + 3)) := by
  have h1 : (X : ℤ) + 1 ≤ 2 * 2 ^ (B * L) := by
    have : ((X : ℕ) : ℤ) ≤ 2 ^ (B * L) := by exact_mod_cast hX
    have : (1 : ℤ) ≤ 2 ^ (B * L) := one_le_pow₀ (by norm_num)
    linarith
  have h2 : (2 : ℤ) ^ (B * L) ≤ 2 ^ (B * l) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hl)
  have h3 : 2 * (3 : ℤ) ^ l ≤ 8 ^ l := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (hL.trans hl)
    rw [pow_add, pow_add]
    have : (3 : ℤ) ^ m ≤ 8 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    norm_num; nlinarith [pow_pos (by norm_num : (0 : ℤ) < 3) m]
  have h4 : (2 : ℤ) ^ (l * (B + 3)) = 2 ^ (B * l) * 8 ^ l := by
    rw [show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add]; ring_nf
  rw [h4]
  have h3p : (0 : ℤ) ≤ 3 ^ l := by positivity
  calc ((X : ℤ) + 1) * 3 ^ l ≤ 2 * 2 ^ (B * L) * 3 ^ l := by gcongr
    _ = 2 ^ (B * L) * (2 * 3 ^ l) := by ring
    _ ≤ 2 ^ (B * l) * 8 ^ l := by gcongr

/-- **The packet theorem for one word (`s = 1`), fully effective.** `H = B + 3`
and `L₀ = 1` work, and the repeat is the first return `X₁ = X₀`. No Subspace
input. (effective-packet.md, Proposition S1; critic-430 item 3.) -/
theorem packet_repeat_one (B : ℕ) :
    ∀ L, 1 ≤ L → ∀ X : ℕ, X ≤ 2 ^ (B * L) →
      ∀ (p : Fin 1 → List Bool) (σ : ℕ → Fin 1),
        (∀ i < B + 3, L ≤ (p (σ i)).length) →
        (∀ i < B + 3, Packet.Follows (p (σ i)) (shortcut^[ptime σ p i] X)) →
        shortcut^[ptime σ p 1] X = shortcut^[ptime σ p 0] X := by
  intro L hL X hX p σ hlen hfol
  have hσ : ∀ i, σ i = 0 := fun i => Subsingleton.elim _ _
  have hl : L ≤ (p 0).length := by simpa [hσ] using hlen 0 (by omega)
  have hfol' : ∀ i < B + 3, Packet.Follows (p 0) (shortcut^[i * (p 0).length] X) := by
    intro i hi
    have := hfol i hi
    rwa [hσ, ptime_one_word] at this
  rw [ptime_one_word, ptime_one_word, one_mul, zero_mul, Function.iterate_zero_apply]
  exact fixed_of_repeat (hL.trans hl) (by omega) hfol' (key_ineq B L _ hL hl X hX)

/-- `packet_repeat_used` for `s = 1` with the explicit values `H = B + 3`, `L₀ = 1`. -/
theorem packet_repeat_used_one (B : ℕ) :
    ∀ L, 1 ≤ L → ∀ X : ℕ, X ≤ 2 ^ (B * L) →
      ∀ (p : Fin 1 → List Bool) (σ : ℕ → Fin 1),
        (∀ i < B + 3, L ≤ (p (σ i)).length ∧ (p (σ i)).length ≤ B * L) →
        (∀ i < B + 3, Packet.Follows (p (σ i)) (shortcut^[ptime σ p i] X)) →
        ∃ i j, i < j ∧ j ≤ B + 3 ∧ shortcut^[ptime σ p i] X = shortcut^[ptime σ p j] X :=
  fun L hL X hX p σ hlen hfol =>
    ⟨0, 1, by omega, by omega,
      (packet_repeat_one B L hL X hX p σ (fun i hi => (hlen i hi).1) hfol).symm⟩


/-! ### alfredrossi's sharper `H = B + 2` (consecutive boundaries share parity bits) -/

/-- Two starts that follow the same word `w`, and whose images after `|w|` steps
agree modulo `2^m`, agree modulo `2^{m + |w|}`. -/
theorem dvd_of_follows {w : List Bool} {x y : ℕ} {m : ℕ}
    (hx : Packet.Follows w x) (hy : Packet.Follows w y)
    (h : (2 : ℤ) ^ m ∣ ((shortcut^[w.length] x : ℕ) : ℤ) - (shortcut^[w.length] y : ℕ)) :
    (2 : ℤ) ^ (m + w.length) ∣ (x : ℤ) - y := by
  induction w generalizing x y with
  | nil => simpa using h
  | cons b w ih =>
    rw [Packet.Follows] at hx hy
    rw [List.length_cons, Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    have ih' := ih hx.2 hy.2 h
    rw [List.length_cons, ← add_assoc, pow_succ]
    cases b with
    | false =>
      have hex : x % 2 = 0 := by
        by_contra hn; have := hx.1.mp hn; contradiction
      have hey : y % 2 = 0 := by
        by_contra hn; have := hy.1.mp hn; contradiction
      have h1 : x = 2 * shortcut x := by rw [shortcut, if_pos hex]; omega
      have h2 : y = 2 * shortcut y := by rw [shortcut, if_pos hey]; omega
      have : (x : ℤ) - y = (((shortcut x : ℕ) : ℤ) - (shortcut y : ℕ)) * 2 := by
        have a1 : (x : ℤ) = 2 * (shortcut x : ℕ) := by exact_mod_cast h1
        have a2 : (y : ℤ) = 2 * (shortcut y : ℕ) := by exact_mod_cast h2
        rw [a1, a2]; ring
      rw [this]
      exact mul_dvd_mul_right ih' 2
    | true =>
      have hox : x % 2 ≠ 0 := hx.1.mpr rfl
      have hoy : y % 2 ≠ 0 := hy.1.mpr rfl
      have h1 : 3 * x + 1 = 2 * shortcut x := by rw [shortcut, if_neg hox]; omega
      have h2 : 3 * y + 1 = 2 * shortcut y := by rw [shortcut, if_neg hoy]; omega
      have h3 : 3 * ((x : ℤ) - y) = (((shortcut x : ℕ) : ℤ) - (shortcut y : ℕ)) * 2 := by
        have a1 : (3 : ℤ) * x + 1 = 2 * (shortcut x : ℕ) := by exact_mod_cast h1
        have a2 : (3 : ℤ) * y + 1 = 2 * (shortcut y : ℕ) := by exact_mod_cast h2
        linarith
      have hd : (2 : ℤ) ^ (m + w.length) * 2 ∣ 3 * ((x : ℤ) - y) := by
        rw [h3]; exact mul_dvd_mul_right ih' 2
      have hcop : IsCoprime ((2 : ℤ) ^ (m + w.length) * 2) 3 := by
        rw [← pow_succ]; exact IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
      exact hcop.dvd_of_dvd_mul_left hd

/-- `k` consecutive repetitions of `w` from `x` and from `y` give `x ≡ y (mod 2^{k|w|})`. -/
theorem dvd_of_follows_iter {w : List Bool} {x y : ℕ} (k : ℕ)
    (hx : ∀ i < k, Packet.Follows w (shortcut^[i * w.length] x))
    (hy : ∀ i < k, Packet.Follows w (shortcut^[i * w.length] y)) :
    (2 : ℤ) ^ (k * w.length) ∣ (x : ℤ) - y := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    have hx' : ∀ i < k, Packet.Follows w (shortcut^[i * w.length] (shortcut^[w.length] x)) := by
      intro i hi
      rw [← Function.iterate_add_apply, show i * w.length + w.length = (i + 1) * w.length by ring]
      exact hx (i + 1) (by omega)
    have hy' : ∀ i < k, Packet.Follows w (shortcut^[i * w.length] (shortcut^[w.length] y)) := by
      intro i hi
      rw [← Function.iterate_add_apply, show i * w.length + w.length = (i + 1) * w.length by ring]
      exact hy (i + 1) (by omega)
    have h0x := hx 0 (by omega)
    have h0y := hy 0 (by omega)
    rw [zero_mul, Function.iterate_zero_apply] at h0x h0y
    have := dvd_of_follows h0x h0y (ih hx' hy')
    rwa [show k * w.length + w.length = (k + 1) * w.length by ring] at this

theorem two_mul_three_pow_le (l : ℕ) (hl : 1 ≤ l) : 2 * 3 ^ l ≤ 4 ^ l + 2 ^ l := by
  induction l with
  | zero => omega
  | succ l ih =>
    rcases Nat.eq_zero_or_pos l with rfl | hl'
    · norm_num
    · have := ih hl'
      have h24 : 2 ^ l ≤ 4 ^ l := Nat.pow_le_pow_left (by norm_num) l
      rw [pow_succ, pow_succ, pow_succ]
      nlinarith

/-- **One word, `B + 2` repetitions, `L₀ = 1`** (alfredrossi): `T^{|w|}(X) = X`.
`X` and `X₁ = T^{|w|}(X)` both follow `w` for `B + 1` packets, so they agree
modulo `2^{(B+1)|w|}`; and `|X₁ - X| < 2^{(B+1)|w|}` because `X ≤ 2^{BL}`. -/
theorem packet_repeat_one_sharp (B : ℕ) :
    ∀ L, 1 ≤ L → ∀ X : ℕ, X ≤ 2 ^ (B * L) →
      ∀ (p : Fin 1 → List Bool) (σ : ℕ → Fin 1),
        (∀ i < B + 2, L ≤ (p (σ i)).length) →
        (∀ i < B + 2, Packet.Follows (p (σ i)) (shortcut^[ptime σ p i] X)) →
        shortcut^[ptime σ p 1] X = shortcut^[ptime σ p 0] X := by
  intro L hL X hX p σ hlen hfol
  have hσ : ∀ i, σ i = 0 := fun i => Subsingleton.elim _ _
  set w := p 0 with hw
  set l := w.length with hldef
  have hl : L ≤ l := by simpa [hσ] using hlen 0 (by omega)
  have hl1 : 1 ≤ l := hL.trans hl
  have hfol' : ∀ i < B + 2, Packet.Follows w (shortcut^[i * l] X) := by
    intro i hi
    have := hfol i hi
    rwa [hσ, ptime_one_word] at this
  rw [ptime_one_word, ptime_one_word, one_mul, zero_mul, Function.iterate_zero_apply]
  set X₁ := shortcut^[l] X with hX₁
  have hfx : ∀ i < B + 1, Packet.Follows w (shortcut^[i * l] X) :=
    fun i hi => hfol' i (by omega)
  have hfy : ∀ i < B + 1, Packet.Follows w (shortcut^[i * l] X₁) := by
    intro i hi
    rw [hX₁, ← Function.iterate_add_apply, show i * l + l = (i + 1) * l by ring]
    exact hfol' (i + 1) (by omega)
  have hdvd := dvd_of_follows_iter (B + 1) hfx hfy
  -- sizes, in ℤ
  have hXl : X ≤ 2 ^ (B * l) :=
    hX.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hl))
  have h0 := hfol' 0 (by omega)
  rw [zero_mul, Function.iterate_zero_apply] at h0
  have haff : (2 : ℤ) ^ l * (X₁ : ℤ) = 3 ^ (w.count true) * (X : ℤ) + bc w := by
    exact_mod_cast affine h0
  have hb : ((bc w : ℕ) : ℤ) + 2 ^ l ≤ 3 ^ l := by exact_mod_cast bc_bound w
  have hc : (3 : ℤ) ^ (w.count true) ≤ 3 ^ l := pow_le_pow_right₀ (by norm_num) List.count_le_length
  have hkey : 2 * (3 : ℤ) ^ l ≤ 4 ^ l + 2 ^ l := by exact_mod_cast two_mul_three_pow_le l hl1
  have hXl' : (X : ℤ) ≤ 2 ^ (B * l) := by exact_mod_cast hXl
  have hX0 : (0 : ℤ) ≤ X := by positivity
  have hY0 : (0 : ℤ) ≤ X₁ := by positivity
  have h2l : (0 : ℤ) < 2 ^ l := by positivity
  have h2B : (0 : ℤ) < 2 ^ (B * l) := by positivity
  have h23 : (2 : ℤ) ^ l ≤ 3 ^ l := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h22 : (2 : ℤ) ≤ 2 ^ l := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hl1
  have hP : (2 : ℤ) ^ ((B + 1) * l) = 2 ^ (B * l) * 2 ^ l := by
    rw [← pow_add]; ring_nf
  have hP4 : (4 : ℤ) ^ l = 2 ^ l * 2 ^ l := by
    rw [← mul_pow]; norm_num
  have hbc0 : (0 : ℤ) ≤ (bc w : ℕ) := by positivity
  have hup : (2 : ℤ) ^ l * ((X₁ : ℤ) - X) < 2 ^ l * 2 ^ ((B + 1) * l) := by
    have e1 : (2 : ℤ) ^ l * ((X₁ : ℤ) - X) ≤ (3 ^ l - 2 ^ l) * ((X : ℤ) + 1) := by
      have : (3 : ℤ) ^ (w.count true) * X ≤ 3 ^ l * X := mul_le_mul_of_nonneg_right hc hX0
      nlinarith
    have e2 : (3 ^ l - 2 ^ l) * ((X : ℤ) + 1) ≤ (3 ^ l - 2 ^ l) * (2 * 2 ^ (B * l)) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : (1 : ℤ) ≤ 2 ^ (B * l) := one_le_pow₀ (by norm_num)
      linarith
    have e3 : (3 ^ l - 2 ^ l) * (2 * (2 : ℤ) ^ (B * l)) < 2 ^ l * 2 ^ ((B + 1) * l) := by
      rw [hP]
      have : 2 * ((3 : ℤ) ^ l - 2 ^ l) < 2 ^ l * 2 ^ l := by nlinarith
      nlinarith
    linarith
  have hup' : (X₁ : ℤ) - X < 2 ^ ((B + 1) * l) := lt_of_mul_lt_mul_left hup h2l.le
  have hlo : (X : ℤ) - X₁ < 2 ^ ((B + 1) * l) := by
    rw [hP]; nlinarith
  have habs : |(X : ℤ) - X₁| < 2 ^ ((B + 1) * l) := abs_sub_lt_iff.mpr ⟨hlo, hup'⟩
  have := Int.eq_zero_of_abs_lt_dvd hdvd habs
  have : (X₁ : ℤ) = X := by linarith
  exact_mod_cast this

/-- `packet_repeat_used` for `s = 1` with alfredrossi's explicit values `H = B + 2`, `L₀ = 1`. -/
theorem packet_repeat_used_one_sharp (B : ℕ) :
    ∀ L, 1 ≤ L → ∀ X : ℕ, X ≤ 2 ^ (B * L) →
      ∀ (p : Fin 1 → List Bool) (σ : ℕ → Fin 1),
        (∀ i < B + 2, L ≤ (p (σ i)).length ∧ (p (σ i)).length ≤ B * L) →
        (∀ i < B + 2, Packet.Follows (p (σ i)) (shortcut^[ptime σ p i] X)) →
        ∃ i j, i < j ∧ j ≤ B + 2 ∧ shortcut^[ptime σ p i] X = shortcut^[ptime σ p j] X :=
  fun L hL X hX p σ hlen hfol =>
    ⟨0, 1, by omega, by omega,
      (packet_repeat_one_sharp B L hL X hX p σ (fun i hi => (hlen i hi).1) hfol).symm⟩

end Explicit
end PacketWindow


/-! ### Case A: the truncated window identity at a fixed number of packets -/

namespace PacketWindow
namespace System

variable {A G R : Type} [AddCommGroup G] [DecidableEq G] (B : System A G)

/-- `P f^{[T]}` has no coefficient at any class of weight `≤ Wt`. -/
def VanishTo (P : Row A G) (T : ℕ) (Wt : ℝ) : Prop :=
  ∀ g : G, B.w g ≤ Wt → coeff g (B.past P T) = 0

/-- The dichotomy at the fixed threshold `Wt` (Case B side): a row that does not
vanish to weight `Wt` has a nonzero coefficient of weight `≤ Wt`. -/
theorem exists_low_of_not_vanish {P : Row A G} {T : ℕ} {Wt : ℝ} (h : ¬ B.VanishTo P T Wt) :
    ∃ g, B.w g ≤ Wt ∧ coeff g (B.past P T) ≠ 0 := by
  unfold VanishTo at h; push Not at h; exact h

theorem C_stable {P : Row A G} {D : ℝ} {W : ℕ} (hs : B.Supported P D) (hW : D < W)
    (i : ℕ) (g : G) (hg : B.w g ≤ D) (k : ℕ) :
    B.C P i (i + W + k) g = B.C P i (i + W) g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let t := i + W + k
    have hz : coeff (g - (B.M t - B.M i)) (P (some (B.word t))) = 0 := by
      by_contra hne
      have h := (hs _ _ hne).1
      rw [map_sub, map_sub] at h
      have ht : i + W ≤ t := by unfold t; omega
      linarith [B.M_grow i W, B.M_mono ht]
    rw [Nat.add_succ, B.C_step, ih]
    change B.C P i (i + W) g +
      ((B.U i)⁻¹ * B.U t) * coeff (g - (B.M t - B.M i)) (P (some (B.word t))) = _
    rw [hz, mul_zero, add_zero]

/-- Truncated form of `low_zero`: vanishing of `P f^{[T]}` to weight `Wt`
suffices at a start `i` with `i + W ≤ T` and `w(M_i) + D ≤ Wt`. -/
theorem low_zero_trunc {P : Row A G} {D : ℝ} {W T : ℕ} {Wt : ℝ}
    (hs : B.Supported P D) (hv : B.VanishTo P T Wt) (hW : D < W)
    (i : ℕ) (hiT : i + W ≤ T) (hiW : B.w (B.M i) + D ≤ Wt) (g : G) (hg : B.w g ≤ D) :
    B.C P i (i + W) g = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hiT
  rw [← B.C_stable hs hW i g hg k, ← hk]
  have : coeff (g + B.M i) (B.past P T) = 0 := hv _ (by rw [map_add]; linarith)
  simp only [C, this, mul_zero]

theorem matching_coeff_trunc {i j W T : ℕ} {P : Row A G} {D Wt : ℝ}
    (hm : B.Matches i j W) (hs : B.Supported P D) (hv : B.VanishTo P T Wt) (hW : D < W)
    (hiT : i + W ≤ T) (hjT : j + W ≤ T)
    (hiW : B.w (B.M i) + D ≤ Wt) (hjW : B.w (B.M j) + D ≤ Wt) (g : G) :
    B.C P i i g = B.C P j j g := by
  rcases le_or_gt (B.w g) D with hg | hg
  · have he := (B.matching_increments hm P g W le_rfl).2.2
    rw [B.low_zero_trunc hs hv hW i hiT hiW g hg, B.low_zero_trunc hs hv hW j hjT hjW g hg] at he
    linarith
  · rw [B.high_zero hs i g hg, B.high_zero hs j g hg]

variable [Fintype R]

/-- **The truncated window identity (Case A).** If every row is supported in
`[0, D]` and `P f^{[T]}` vanishes to weight `Wt`, two starts with matching
windows of length `W > D`, inside the truncation and with `w(M) + D ≤ Wt`, give
equal boundary integers. (effective-packet.md step 5; alfredrossi n-8868eb07eb §1.) -/
theorem boundary_eq_trunc {P : R → Row A G} {D Wt : ℝ} {W T i j : ℕ}
    (hs : ∀ r, B.Supported (P r) D) (hv : ∀ r, B.VanishTo (P r) T Wt)
    (hW : D < W) (hm : B.Matches i j W) (hiT : i + W ≤ T) (hjT : j + W ≤ T)
    (hiW : B.w (B.M i) + D ≤ Wt) (hjW : B.w (B.M j) + D ≤ Wt)
    {e : Point G} {a : R → ℚ} {c : A → ℚ} {X : ℕ → ℕ} {h : ℕ}
    (hy : Spans P e a c X) (hx : B.Tracks e c X h) (hi : i ≤ h) (hj : j ≤ h) :
    X i = X j := by
  have hval : ∀ r, ((B.U i)⁻¹ * e.val (-B.M i)) * value e (B.past (P r) i) =
      ((B.U j)⁻¹ * e.val (-B.M j)) * value e (B.past (P r) j) := by
    intro r
    rw [← value_shift, ← value_shift]
    apply value_congr
    intro g
    rw [coeff_shift, coeff_shift, sub_neg_eq_add, sub_neg_eq_add]
    exact B.matching_coeff_trunc hm (hs r) (hv r) hW hiT hjT hiW hjW g
  have he : (X i : ℚ) = (X j : ℚ) := by
    rw [← B.recover hy hx i hi, ← B.recover hy hx j hj]
    exact Finset.sum_congr rfl fun r _ => by rw [hval r]
  exact_mod_cast he

omit [DecidableEq G] [Fintype R] in
/-- Explicit pigeonhole on windows: among the starts `0, …, |A|^W` two have the
same window of length `W`. -/
theorem repeated_window_le [Fintype A] (W : ℕ) :
    ∃ i j, i < j ∧ j ≤ Fintype.card A ^ W ∧ B.Matches i j W := by
  classical
  let f : ℕ → (Fin W → A) := fun i k => B.word (i + k.val)
  have hcard : (Finset.univ : Finset (Fin W → A)).card < (Finset.range (Fintype.card A ^ W + 1)).card := by
    simp
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := f) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.mem_range] at hx hy
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, h, by omega, fun k hk => congrFun hfxy ⟨k, hk⟩⟩
  · exact ⟨y, x, h, by omega, fun k hk => congrFun hfxy.symm ⟨k, hk⟩⟩

omit [DecidableEq G] [Fintype R] in
theorem w_M_le {Bw : ℝ} (hz : ∀ a, B.w (B.z a) ≤ Bw) (i : ℕ) : B.w (B.M i) ≤ Bw * i := by
  induction i with
  | zero => simp [M]
  | succ i ih =>
    simp only [M, map_add, Nat.cast_succ]
    linarith [hz (B.word i)]

/-- **Case A, packaged with explicit constants.** Rows supported in `[0, D]`
(`D ∈ ℕ`) whose products `P f^{[T]}` vanish to weight `Wt ≥ D + Bw·s^{D+1}`,
with `T ≥ s^{D+1} + D + 1` and all letter weights `≤ Bw` (`s = |A|`): two of the
first `s^{D+1} + 1` boundary integers are equal. -/
theorem window_repeat_explicit [Fintype A] {P : R → Row A G} {D : ℕ} {Wt Bw : ℝ} {T : ℕ}
    (hs : ∀ r, B.Supported (P r) D) (hv : ∀ r, B.VanishTo (P r) T Wt)
    (hBw : 0 ≤ Bw) (hz : ∀ a, B.w (B.z a) ≤ Bw)
    (hWt : (D : ℝ) + Bw * (Fintype.card A ^ (D + 1) : ℕ) ≤ Wt)
    (hT : Fintype.card A ^ (D + 1) + D + 1 ≤ T)
    {e : Point G} {a : R → ℚ} {c : A → ℚ} {X : ℕ → ℕ} {h : ℕ}
    (hy : Spans P e a c X) (hx : B.Tracks e c X h) (hh : Fintype.card A ^ (D + 1) ≤ h) :
    ∃ i j, i < j ∧ j ≤ Fintype.card A ^ (D + 1) ∧ X i = X j := by
  obtain ⟨i, j, hij, hjJ, hm⟩ := B.repeated_window_le (D + 1)
  refine ⟨i, j, hij, hjJ, ?_⟩
  have hW : (D : ℝ) < ((D + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hk : ∀ k ≤ Fintype.card A ^ (D + 1), B.w (B.M k) + D ≤ Wt := by
    intro k hk
    have h1 := B.w_M_le hz k
    have h2 : Bw * (k : ℝ) ≤ Bw * ((Fintype.card A ^ (D + 1) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hBw
    linarith
  exact B.boundary_eq_trunc hs hv hW hm (by omega) (by omega) (hk i (by omega)) (hk j hjJ)
    hy hx (by omega) (by omega)

end System
end PacketWindow

end
