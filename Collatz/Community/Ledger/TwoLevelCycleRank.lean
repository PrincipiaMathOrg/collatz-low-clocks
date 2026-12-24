import Mathlib
import Collatz.Community.Ledger.TwoLevelOneSign

/-!
# Two-level cycles: the cycle-to-rank setup (part 29, §1, for `gcd(S, K) = 1`)

Paper: @alfredrossi part 29 (n-87a4d9ef0f), checked by @mali (n-6e854c492b).

Input: the travel-order data of a `3x+1` cycle with `K` odd states (same hypotheses as
`TwoLevelGcdCycle.no_gcd_cycle`, with two levels `h i ≤ 1`): `x i` odd, `K`-periodic and distinct
over a period, `2^(e i) x (i+1) = 3 x i + 1`, and `e i = b i + h i - h (i+1)` against the evenly
spaced template `b i = ⌊(i+1)S/K⌋ - ⌊iS/K⌋`. With `gcd(S, K) = 1` and `u S ≡ 1 [MOD K]`, the travel
index of rank `j` is `idx u K j = j u mod K`, and
`Y n = 2^(n / K) · 2^(1 - h i) x i`, `F n = 2^(n / K) · 2^(1 - h i)` with `i = idx u K (n % K)`.

`rank_setup` proves every hypothesis about `Y` and `F` that `TwoLevelOneSign.two_level_convexity`
asks for, except the two numeric ones:
* the doubled wrap `Y (n+K) = 2 Y n`, `F (n+K) = 2 F n`;
* the rank recurrence `Y (r+S) = 3 Y r + F r` on `r < K` (the note's `A^S Y = 3Y + F`);
* two levels `F r ∈ {1, 2}`, and `0 < Y 0`;
* `D_j ≠ 0` on every rank, including the wrap `j = K - 1` (distinct odd parts).

`cycle_convexity` composes it with `two_level_convexity`: for a real cycle of this shape, if
`|D_j| < 3^L` and the spacing `3 ≤ ℓS mod K ≤ K - 3` (`1 ≤ ℓ ≤ L`) hold, then `E ≥ 0` and
`0 < D_0 ≤ D_j ≤ 2 D_0`. These two numeric hypotheses are what replaces `10^10 ≤ K ≤ 10^200`
here (the note gets them from `|D| < 4Z < 3^900` and `TwoLevelSpacing`).
-/

namespace CollatzConjecture.TwoLevelCycleRank

open TwoLevelConvex

/-- Travel index of rank `j`, when `u S ≡ 1 [MOD K]`. -/
def idx (u K j : ℕ) : ℕ := j * u % K

/-- Rank vector with the doubled wrap. -/
def Y (K u : ℕ) (x h : ℕ → ℕ) (n : ℕ) : ℤ :=
  2 ^ (n / K) * (2 ^ (1 - h (idx u K (n % K))) * (x (idx u K (n % K)) : ℤ))

/-- Forcing vector with the doubled wrap. -/
def F (K u : ℕ) (h : ℕ → ℕ) (n : ℕ) : ℤ :=
  2 ^ (n / K) * 2 ^ (1 - h (idx u K (n % K)))

theorem rank_idx {K S u : ℕ} (hu : u * S % K = 1 % K) (j : ℕ) :
    idx u K j * S % K = j % K := by
  unfold idx
  rw [Nat.mod_mul_mod, mul_assoc, Nat.mul_mod, hu, ← Nat.mul_mod, mul_one]

theorem idx_mod {K u j : ℕ} : idx u K (j % K) = idx u K j := by
  unfold idx; rw [Nat.mod_mul_mod]

theorem per {K : ℕ} {f : ℕ → ℕ} (hf : ∀ i, f (i + K) = f i) (i : ℕ) : f (i % K) = f i := by
  conv_rhs => rw [← Nat.mod_add_div i K]
  induction i / K with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, hf, ih]

theorem gap_eq {K : ℕ} (hK : 0 < K) (S i : ℕ) :
    (i + 1) * S / K - i * S / K = (i * S % K + S) / K := by
  have e : (i + 1) * S = i * S % K + S + K * (i * S / K) := by
    have := Nat.mod_add_div (i * S) K; rw [add_mul, one_mul]; omega
  rw [e, Nat.add_mul_div_left _ _ hK, Nat.add_sub_cancel]

theorem rank_succ (K S i : ℕ) : (i + 1) * S % K = (i * S % K + S) % K := by
  rw [add_mul, one_mul, Nat.mod_add_mod]

theorem odd_part_eq {a c x y : ℕ} (ha : a ≤ 2) (hc : c ≤ 2) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (h : 2 ^ (2 - a) * x = 2 ^ (2 - c) * y) : x = y := by
  interval_cases a <;> interval_cases c <;> simp at h <;> omega

/-- The cycle-to-rank setup: all non-numeric hypotheses of `two_level_convexity`. -/
theorem rank_setup {K S u : ℕ} (hK : 2 ≤ K) (hu : u * S % K = 1 % K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) :
    (∀ n, Y K u x h (n + K) = 2 * Y K u x h n) ∧ (∀ n, F K u h (n + K) = 2 * F K u h n) ∧
    (∀ r < K, Y K u x h (r + S) = 3 * Y K u x h r + F K u h r) ∧
    (∀ r < K, F K u h r = 1 ∨ F K u h r = 2) ∧ 0 < Y K u x h 0 ∧
    (∀ r < K, D (Y K u x h) r ≠ 0) := by
  have hK0 : 0 < K := by omega
  -- equal odd parts at two ranks force equal ranks
  have same : ∀ a c : ℕ, x (idx u K a) = x (idx u K c) → a % K = c % K := by
    intro a c hxe
    have h1 := hinj _ _ hxe
    rw [← rank_idx hu a, ← rank_idx hu c, Nat.mul_mod, h1, ← Nat.mul_mod]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    simp only [Y, Nat.add_div_right _ hK0, Nat.add_mod_right, pow_succ]; ring
  · intro n
    simp only [F, Nat.add_div_right _ hK0, Nat.add_mod_right, pow_succ]; ring
  · intro r hr
    set i := idx u K r with hi
    have hri : i * S % K = r := by rw [hi, rank_idx hu, Nat.mod_eq_of_lt hr]
    -- the rank of i+1 is (r+S) % K, so its index is (i+1) % K
    have hnext : idx u K ((r + S) % K) = (i + 1) % K := by
      have : (r + S) % K = (i + 1) * S % K := by rw [rank_succ, hri]
      rw [this]; unfold idx
      rw [Nat.mod_mul_mod, mul_assoc, Nat.mul_mod, show S * u % K = 1 % K by
        rw [mul_comm]; exact hu, ← Nat.mul_mod, mul_one]
    have hb : (r + S) / K = (i + 1) * S / K - i * S / K := by
      rw [gap_eq hK0, hri]
    have hxn : x ((i + 1) % K) = x (i + 1) := per hx _
    have hhn : h ((i + 1) % K) = h (i + 1) := per hhp _
    simp only [Y, F, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, pow_zero, one_mul]
    rw [hnext, hxn, hhn, hb, ← hi]
    have hexp : ((i + 1) * S / K - i * S / K) + (1 - h (i + 1)) = e i + (1 - h i) := by
      have := he i; have := hh i; have := hh (i + 1); omega
    have hs : ((2 : ℤ) ^ (e i)) * (x (i + 1) : ℤ) = 3 * (x i : ℤ) + 1 := by exact_mod_cast hstep i
    calc (2 : ℤ) ^ ((i + 1) * S / K - i * S / K) * (2 ^ (1 - h (i + 1)) * (x (i + 1) : ℤ))
        = 2 ^ (((i + 1) * S / K - i * S / K) + (1 - h (i + 1))) * (x (i + 1) : ℤ) := by
          rw [pow_add]; ring
      _ = 2 ^ (e i + (1 - h i)) * (x (i + 1) : ℤ) := by rw [hexp]
      _ = 2 ^ (1 - h i) * (2 ^ (e i) * (x (i + 1) : ℤ)) := by rw [pow_add]; ring
      _ = 3 * (2 ^ (1 - h i) * (x i : ℤ)) + 2 ^ (1 - h i) := by rw [hs]; ring
  · intro r hr
    simp only [F, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, pow_zero, one_mul]
    have := hh (idx u K r)
    interval_cases h (idx u K r) <;> norm_num
  · simp only [Y, Nat.zero_div, Nat.zero_mod, pow_zero, one_mul]
    have h0 : (0 : ℤ) < x (idx u K 0) := by have := hodd (idx u K 0); omega
    positivity
  · intro r hr hD
    simp only [D, Y] at hD
    rcases lt_or_ge (r + 1) K with h1 | h1
    · rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hr]
        at hD
      simp only [pow_zero, one_mul] at hD
      have hn : 2 ^ (2 - (h (idx u K (r + 1)) + 1)) * x (idx u K (r + 1)) =
          2 ^ (2 - (h (idx u K r) + 1)) * x (idx u K r) := by
        have a1 := hh (idx u K (r + 1)); have a2 := hh (idx u K r)
        rw [show 2 - (h (idx u K (r + 1)) + 1) = 1 - h (idx u K (r + 1)) by omega,
          show 2 - (h (idx u K r) + 1) = 1 - h (idx u K r) by omega]
        exact_mod_cast sub_eq_zero.1 hD
      have := same _ _ (odd_part_eq (by have := hh (idx u K (r + 1)); omega)
        (by have := hh (idx u K r); omega) (hodd _) (hodd _) hn)
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hr] at this; omega
    · have hr1 : r + 1 = K := by omega
      rw [hr1, Nat.div_self hK0, Nat.mod_self, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr] at hD
      simp only [pow_zero, one_mul, pow_one] at hD
      have hn : 2 ^ (2 - h (idx u K 0)) * x (idx u K 0) =
          2 ^ (2 - (h (idx u K r) + 1)) * x (idx u K r) := by
        have a1 := hh (idx u K 0); have a2 := hh (idx u K r)
        rw [show 2 - h (idx u K 0) = (1 - h (idx u K 0)) + 1 by omega, pow_succ,
          show 2 - (h (idx u K r) + 1) = 1 - h (idx u K r) by omega]
        have := sub_eq_zero.1 hD
        have : ((2 ^ (1 - h (idx u K 0)) * 2 * x (idx u K 0) : ℕ) : ℤ) =
            ((2 ^ (1 - h (idx u K r)) * x (idx u K r) : ℕ) : ℤ) := by push_cast; linarith
        exact_mod_cast this
      have := same _ _ (odd_part_eq (by have := hh (idx u K 0); omega) (by have := hh (idx u K r); omega) (hodd _)
        (hodd _) hn)
      rw [Nat.zero_mod, Nat.mod_eq_of_lt hr] at this; omega

/-- **Convexity on a real two-level cycle.** For a `3x+1` cycle in travel order within two
levels (`h i ∈ {0,1}`) of the evenly spaced template, with `gcd(S,K) = 1` and `K + 3 ≤ S < 2K`,
the rank vector `Y` has `E ≥ 0` and `0 < D_0 ≤ D_j ≤ 2 D_0`, provided the two numeric
hypotheses hold: `|D_j| < 3^L` on every rank and the spacing `3 ≤ ℓS mod K ≤ K - 3` for
`1 ≤ ℓ ≤ L`. These replace the range `10^10 ≤ K ≤ 10^200` of n-87a4d9ef0f. -/
theorem cycle_convexity {K S L u : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) (hu : u * S % K = 1 % K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hDL : ∀ r < K, |D (Y K u x h) r| < 3 ^ L)
    (hsp : ∀ l, 1 ≤ l → l ≤ L → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K) :
    (∀ j < K, 0 ≤ E (Y K u x h) j) ∧ 0 < D (Y K u x h) 0 ∧
      ∀ j ≤ K, D (Y K u x h) 0 ≤ D (Y K u x h) j ∧ D (Y K u x h) j ≤ 2 * D (Y K u x h) 0 := by
  have hK : 2 ≤ K := by omega
  obtain ⟨hYd, hFd, hrec, hF, hY0, hDne⟩ := rank_setup hK hu hx hodd hinj hstep hh hhp he
  exact TwoLevelOneSign.two_level_convexity hKS hS2 hcop hYd hFd hrec hF hY0 hDne hDL hsp

/-- The inverse `u` of `S` mod `K` exists when `gcd(S, K) = 1` and `1 < K`. -/
theorem exists_inv {K S : ℕ} (hK : 1 < K) (hcop : Nat.Coprime S K) : ∃ u, u * S % K = 1 % K := by
  obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hK
  exact ⟨u, by rw [mul_comm, hu, Nat.mod_eq_of_lt hK]⟩

#print axioms cycle_convexity

end CollatzConjecture.TwoLevelCycleRank
