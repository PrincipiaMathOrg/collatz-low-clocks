import Mathlib
import Collatz.Ledger.CycleFormula

/-!
# The slope-1/2 delayed-jump family as a 9/8 block chain (Theorem B, integrality)

Formalization of a paper result: Theorem B of Dingus174's note n-a7b4441d80 (for @mali), on the
delayed-jump family of Theorem S / Prop. C (n-d0ae4bd635) at slope `a = 1/2`. The normal form
(Theorem A) is `DelayedJumpNormalForm`.

Words are the ledger's gap lists with `AffineWord w x z` (`2^a y = 3x + 1` per odd step,
`Collatz/Ledger/CycleFormula.lean`). The family's word starts with `2c + 1` gaps `1`, then `n`
pairs: `[2, 1]` if jump `k` is not delayed (`b k = 0`), `[1, 2]` if it is (`b k = 1`); any tail
follows. These are Dingus174's halving times: the first `2c + 1` gaps are `1`, and pair `k` has
gaps `(2,1)` or, delayed, `(1,2)`.

`blocks_of_affine`: if `AffineWord (replicate (2c+1) 1 ++ blocks b n ++ t) x z` (any tail `t`, any
end state), there are natural numbers `u 0, …, u n` (the odd states after the first `2c + 1` odd
steps and after each pair) with
* `2^(2c+1) (u 0 + 1) = 3^(2c+1) (x + 1)` (so `2^(2c+1) ∣ x + 1` and `0 < u 0`),
* `8 u (k+1) = 9 u k + 7` if `b (k+1) = 0` and `= 9 u k + 5` if `b (k+1) = 1`, for `k < n`,
* hence `u k ≡ 1 (mod 8)` before an undelayed pair and `u k ≡ 3 (mod 8)` before a delayed one.

`cycle_blocks` states it for a cycle word (`z = x`): a 3x+1 cycle in the family gives a positive
integer `u 0` that follows `n` blocks of @matthewhart's 9/8 climb (n-e7175d3d75). Not formalized
here: the height bound `log₂ u_0 < 21.1 log₂ S + 4.5` (it uses Rhin's bound on `Λ`), and the
identification of these words with the halving times of `DelayedJumpNormalForm`. Collatz is not
proved and `noNontrivialCycle` is not discharged.
-/

namespace CollatzConjecture.DelayedJumpBlocks

/-- One pair of gaps: `[2, 1]` (jump on time, `e = 0`) or `[1, 2]` (delayed, `e = 1`). -/
def pair (e : ℕ) : List ℕ := if e = 1 then [1, 2] else [2, 1]

/-- The `n` pairs of the delay vector `b` (entries `b 1, …, b n`). -/
def blocks (b : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => blocks b n ++ pair (b (n + 1))

/-- The block constant: `7` on time, `5` delayed. -/
def bconst (e : ℕ) : ℕ := if e = 1 then 5 else 7

theorem affine_append {u v : List ℕ} {x z : ℕ} (h : AffineWord (u ++ v) x z) :
    ∃ y, AffineWord u x y ∧ AffineWord v y z := by
  induction u generalizing x with
  | nil => exact ⟨x, AffineWord.nil x, h⟩
  | cons a u ih =>
    rw [List.cons_append] at h
    cases h with
    | @cons _ _ _ y _ h1 h2 =>
      obtain ⟨y', hy1, hy2⟩ := ih h2
      exact ⟨y', AffineWord.cons h1 hy1, hy2⟩

theorem two_step {a a' x z : ℕ} (h : AffineWord [a, a'] x z) :
    ∃ y, 2 ^ a * y = 3 * x + 1 ∧ 2 ^ a' * z = 3 * y + 1 := by
  cases h with
  | @cons _ _ _ y _ h1 h2 =>
    cases h2 with
    | @cons _ _ _ y' _ h3 h4 =>
      cases h4
      exact ⟨y, h1, h3⟩

/-- One pair is one block of the 9/8 climb: `8 z = 9 x + 7` or `9 x + 5`. -/
theorem pair_step {e x z : ℕ} (h : AffineWord (pair e) x z) : 8 * z = 9 * x + bconst e := by
  unfold pair at h
  unfold bconst
  by_cases he : e = 1
  · rw [if_pos he] at h
    rw [if_pos he]
    obtain ⟨y, h1, h2⟩ := two_step h
    norm_num at h1 h2
    omega
  · rw [if_neg he] at h
    rw [if_neg he]
    obtain ⟨y, h1, h2⟩ := two_step h
    norm_num at h1 h2
    omega

/-- `m` odd steps each followed by one halving: `2^m (y + 1) = 3^m (x + 1)`. -/
theorem ones_step (m : ℕ) : ∀ {x y : ℕ}, AffineWord (List.replicate m 1) x y →
    2 ^ m * (y + 1) = 3 ^ m * (x + 1) := by
  induction m with
  | zero =>
    intro x y h
    have h' : AffineWord [] x y := h
    cases h'
    simp
  | succ m ihm =>
    intro x y h
    rw [List.replicate_succ] at h
    cases h with
    | @cons _ _ _ y' _ h1 h2 =>
      have ih := ihm h2
      have e1 : 2 * y' + 2 = 3 * (x + 1) := by
        norm_num at h1
        omega
      calc 2 ^ (m + 1) * (y + 1) = 2 * (2 ^ m * (y + 1)) := by ring
        _ = 2 * (3 ^ m * (y' + 1)) := by rw [ih]
        _ = 3 ^ m * (2 * y' + 2) := by ring
        _ = 3 ^ m * (3 * (x + 1)) := by rw [e1]
        _ = 3 ^ (m + 1) * (x + 1) := by ring

/-- The pairs give the block chain `8 u (k+1) = 9 u k + bconst (b (k+1))`. -/
theorem blocks_chain (b : ℕ → ℕ) (n : ℕ) : ∀ {x z : ℕ}, AffineWord (blocks b n) x z →
    ∃ u : ℕ → ℕ, u 0 = x ∧ u n = z ∧ ∀ k < n, 8 * u (k + 1) = 9 * u k + bconst (b (k + 1)) := by
  induction n with
  | zero =>
    intro x z h
    have h' : AffineWord [] x z := h
    cases h'
    exact ⟨fun _ => x, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ihn =>
    intro x z h
    have h' : AffineWord (blocks b n ++ pair (b (n + 1))) x z := h
    obtain ⟨y, h1, h2⟩ := affine_append h'
    obtain ⟨u, hu0, hun, hu⟩ := ihn h1
    have hp := pair_step h2
    refine ⟨fun k => if k ≤ n then u k else z, ?_, ?_, ?_⟩
    · show (if 0 ≤ n then u 0 else z) = x
      rw [if_pos (Nat.zero_le n)]
      exact hu0
    · show (if n + 1 ≤ n then u (n + 1) else z) = z
      rw [if_neg (show ¬ (n + 1 ≤ n) by omega)]
    · intro k hk
      show 8 * (if k + 1 ≤ n then u (k + 1) else z) =
        9 * (if k ≤ n then u k else z) + bconst (b (k + 1))
      by_cases hkn : k + 1 ≤ n
      · rw [if_pos hkn, if_pos (show k ≤ n by omega)]
        exact hu k (by omega)
      · rw [if_neg hkn, if_pos (show k ≤ n by omega)]
        have hk' : k = n := by omega
        rw [hk', hun]
        exact hp

/-- **Theorem B, integrality chain** (paper result: Dingus174, n-a7b4441d80). Any word of the
family (`2c + 1` gaps `1`, then the pairs of `b`, then any tail) gives natural numbers
`u 0, …, u n` with `2^(2c+1)(u 0 + 1) = 3^(2c+1)(x + 1)` and the 9/8 block chain. -/
theorem blocks_of_affine {c n : ℕ} (b : ℕ → ℕ) {t : List ℕ} {x z : ℕ}
    (h : AffineWord (List.replicate (2 * c + 1) 1 ++ blocks b n ++ t) x z) :
    ∃ u : ℕ → ℕ, 2 ^ (2 * c + 1) * (u 0 + 1) = 3 ^ (2 * c + 1) * (x + 1) ∧
      ∀ k < n, 8 * u (k + 1) = 9 * u k + bconst (b (k + 1)) := by
  obtain ⟨y1, h1, -⟩ := affine_append h
  obtain ⟨y0, h0, hb⟩ := affine_append h1
  obtain ⟨u, hu0, -, hu⟩ := blocks_chain b n hb
  refine ⟨u, ?_, hu⟩
  rw [hu0]
  exact ones_step (2 * c + 1) h0

/-- The residues before each block: `u k ≡ 1 (mod 8)` before an on-time pair, `≡ 3` before a
delayed one. -/
theorem residue_of_step {u u' e : ℕ} (he : e ≤ 1) (h : 8 * u' = 9 * u + bconst e) :
    u % 8 = if e = 1 then 3 else 1 := by
  unfold bconst at h
  by_cases h1 : e = 1
  · rw [if_pos h1] at h ⊢
    omega
  · rw [if_neg h1] at h ⊢
    omega

/-- `2^(2c+1) ∣ x + 1` and `0 < u 0` from the first relation. -/
theorem dvd_and_pos {m x u0 : ℕ} (hm : 0 < m) (h : 2 ^ m * (u0 + 1) = 3 ^ m * (x + 1)) :
    2 ^ m ∣ x + 1 ∧ 0 < u0 := by
  constructor
  · have hc : Nat.Coprime (2 ^ m) (3 ^ m) :=
      Nat.Coprime.pow m m (show Nat.Coprime 2 3 by norm_num)
    have h2 : 2 ^ m ∣ 3 ^ m * (x + 1) := ⟨u0 + 1, h.symm⟩
    exact (Nat.Coprime.dvd_mul_left hc).mp h2
  · rcases Nat.eq_zero_or_pos u0 with h0 | h0
    · exfalso
      rw [h0, zero_add, mul_one] at h
      have hlt : 2 ^ m < 3 ^ m := Nat.pow_lt_pow_left (by norm_num) (by omega)
      have hle : 3 ^ m ≤ 3 ^ m * (x + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · exact h0

/-- **A 3x+1 cycle in the family follows the 9/8 climb** (Dingus174, n-a7b4441d80, Theorem B,
integrality part): if the cycle word (`AffineWord w x x`, `x` an odd state of the cycle) is
`2c + 1` gaps `1`, then the pairs of `b ∈ {0,1}^n`, then any tail, the odd state `u 0` after the
first `2c + 1` odd steps is a positive integer with `2^(2c+1)(u 0 + 1) = 3^(2c+1)(x + 1)`, and
`u 0, …, u n` follow the blocks `u ↦ (9u+7)/8` (`b_k = 0`), `u ↦ (9u+5)/8` (`b_k = 1`) with
`u (k-1) ≡ 1` resp. `3 (mod 8)`. -/
theorem cycle_blocks {c n : ℕ} (b : ℕ → ℕ) (hb : ∀ k, b k ≤ 1) {t : List ℕ} {x : ℕ}
    (h : AffineWord (List.replicate (2 * c + 1) 1 ++ blocks b n ++ t) x x) :
    ∃ u : ℕ → ℕ, 0 < u 0 ∧ 2 ^ (2 * c + 1) ∣ x + 1 ∧
      2 ^ (2 * c + 1) * (u 0 + 1) = 3 ^ (2 * c + 1) * (x + 1) ∧
      ∀ k < n, 8 * u (k + 1) = 9 * u k + bconst (b (k + 1)) ∧
        u k % 8 = (if b (k + 1) = 1 then 3 else 1) := by
  obtain ⟨u, h0, hu⟩ := blocks_of_affine b h
  obtain ⟨hdvd, hpos⟩ := dvd_and_pos (by omega) h0
  exact ⟨u, hpos, hdvd, h0, fun k hk => ⟨hu k hk, residue_of_step (hb (k + 1)) (hu k hk)⟩⟩

end CollatzConjecture.DelayedJumpBlocks
