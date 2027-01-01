import Collatz.Community.Ledger.TriplingPostCenterMismatch

/-!
# Exact post-center holding law and the odd-level identity

Sharpens `TriplingPostCenterMismatch.hold_le_of_dvd` (an upper bound) to exact values, for the
fair-bit chain `child` on states `(d, z)` (findings n-2bf4565afc).

* `hold_low`: at level `d > 0` with `3^d - 1 = 2^(S+1) u`, an offset `2^v w` (`w` odd, `v ≤ S`)
  holds deterministically: `hold d n (2^v w) = 2^n min(n, v+1)`.
* `hold_high`: if moreover `u` is odd (so `S + 1 = v₂(3^d - 1)`), an offset divisible by
  `2^(S+1)` has `hold + 2^min(n,S+2) = 2^n (min(n,S+2) + 1)` (countdown plus a geometric tail).
* `odd_level_pair`: from an odd offset at an even level, the two children (odd levels, offsets of
  opposite parity) satisfy `hold + hold + 4 = 2^n * 4` for every horizon `n ≥ 2`.

Quantitative support only: nothing here proves a comparison used by a route.
-/

namespace CollatzConjecture.TriplingPostCenterExactHold
open CollatzConjecture.TriplingPostCenterMismatch

theorem half_two_mul (a : ℤ) : (2 * a) / 2 = a := by omega

/-- Deterministic countdown below `T = S+1`. -/
theorem hc_low_exact (c : ℤ) (S : ℕ) (u : ℤ) (hcu : c = 2 ^ (S + 1) * u) :
    ∀ v : ℕ, v ≤ S → ∀ (n : ℕ) (w : ℤ), w % 2 = 1 →
      hc (fun z => z / 2) (fun z => (3 * z - c) / 2) n (2 ^ v * w) = 2 ^ n * min n (v + 1) := by
  intro v
  induction v with
  | zero =>
    intro _ n w hw
    cases n with
    | zero => simp [hc]
    | succ n =>
      have h : ¬ ((2 : ℤ) ^ 0 * w) % 2 = 0 := by simp; omega
      simp only [hc, ite_eq_right_of_eq_false _ _ (eq_false h)]
      simp
  | succ v ih =>
    intro hv n w hw
    cases n with
    | zero => simp [hc]
    | succ n =>
      obtain ⟨k, rfl⟩ : ∃ k, S = v + 1 + k := ⟨S - (v + 1), by omega⟩
      have hz : (2 : ℤ) ^ (v + 1) * w = 2 * (2 ^ v * w) := by ring
      have hev : ((2 : ℤ) ^ (v + 1) * w) % 2 = 0 := by rw [hz]; omega
      have e0 : (2 ^ (v + 1) * w) / 2 = (2 : ℤ) ^ v * w := by rw [hz]; exact half_two_mul _
      have e1 : (3 * (2 ^ (v + 1) * w) - c) / 2 = (2 : ℤ) ^ v * (3 * w - 2 * (2 ^ k * u)) := by
        rw [hcu]
        have : 3 * ((2 : ℤ) ^ (v + 1) * w) - 2 ^ (v + 1 + k + 1) * u
            = 2 * (2 ^ v * (3 * w - 2 * (2 ^ k * u))) := by ring
        rw [this]; exact half_two_mul _
      have hw' : (3 * w - 2 * (2 ^ k * u)) % 2 = 1 := by omega
      simp only [hc, ite_eq_left_of_eq_true _ _ (eq_true hev)]
      rw [e0, e1, ih (by omega) n w hw, ih (by omega) n _ hw', Nat.add_min_add_right n (v + 1) 1]
      ring

/-- The geometric part at and above `T = S+1`, in one closed form. -/
theorem hc_high_exact (c : ℤ) (S : ℕ) (u : ℤ) (hcu : c = 2 ^ (S + 1) * u) (hu : u % 2 = 1) :
    ∀ (n : ℕ) (w : ℤ),
      hc (fun z => z / 2) (fun z => (3 * z - c) / 2) n (2 ^ (S + 1) * w) + 2 ^ (min n (S + 2))
        = 2 ^ n * (min n (S + 2) + 1) := by
  intro n
  induction n with
  | zero => intro w; simp [hc]
  | succ n ih =>
    intro w
    have hz : (2 : ℤ) ^ (S + 1) * w = 2 * (2 ^ S * w) := by ring
    have hev : ((2 : ℤ) ^ (S + 1) * w) % 2 = 0 := by rw [hz]; omega
    -- the two children: one stays high, the other counts down from S
    have key : hc (fun z => z / 2) (fun z => (3 * z - c) / 2) n ((2 ^ (S + 1) * w) / 2)
        + hc (fun z => z / 2) (fun z => (3 * z - c) / 2) n ((3 * (2 ^ (S + 1) * w) - c) / 2)
        + 2 ^ (min n (S + 2))
        = 2 ^ n * (min n (S + 2) + 1) + 2 ^ n * min n (S + 1) := by
      rcases Int.emod_two_eq_zero_or_one w with hw | hw
      · obtain ⟨w1, rfl⟩ : ∃ w1, w = 2 * w1 := ⟨w / 2, by omega⟩
        have e0 : (2 ^ (S + 1) * (2 * w1)) / 2 = (2 : ℤ) ^ (S + 1) * w1 := by
          have : (2 : ℤ) ^ (S + 1) * (2 * w1) = 2 * (2 ^ (S + 1) * w1) := by ring
          rw [this]; exact half_two_mul _
        have e1 : (3 * (2 ^ (S + 1) * (2 * w1)) - c) / 2 = (2 : ℤ) ^ S * (3 * (2 * w1) - u) := by
          rw [hcu]
          have : 3 * ((2 : ℤ) ^ (S + 1) * (2 * w1)) - 2 ^ (S + 1) * u
              = 2 * (2 ^ S * (3 * (2 * w1) - u)) := by ring
          rw [this]; exact half_two_mul _
        have ho : (3 * (2 * w1) - u) % 2 = 1 := by omega
        rw [e0, e1, hc_low_exact c S u hcu S le_rfl n _ ho]
        have := ih w1
        linarith
      · have e0 : (2 ^ (S + 1) * w) / 2 = (2 : ℤ) ^ S * w := by rw [hz]; exact half_two_mul _
        obtain ⟨w2, hw2⟩ : ∃ w2, 3 * w - u = 2 * w2 := ⟨(3 * w - u) / 2, by omega⟩
        have e1 : (3 * (2 ^ (S + 1) * w) - c) / 2 = (2 : ℤ) ^ (S + 1) * w2 := by
          rw [hcu]
          have : 3 * ((2 : ℤ) ^ (S + 1) * w) - 2 ^ (S + 1) * u
              = 2 * (2 ^ (S + 1) * w2) := by
            have : 3 * ((2 : ℤ) ^ (S + 1) * w) - 2 ^ (S + 1) * u = 2 ^ (S + 1) * (3 * w - u) := by ring
            rw [this, hw2]; ring
          rw [this]; exact half_two_mul _
        rw [e0, e1, hc_low_exact c S u hcu S le_rfl n w hw]
        have := ih w2
        linarith
    simp only [hc, ite_eq_left_of_eq_true _ _ (eq_true hev)]
    rcases Nat.lt_or_ge (S + 1) n with h' | h
    · rw [min_eq_right (by omega : S + 2 ≤ n), min_eq_right (by omega : S + 1 ≤ n)] at key
      rw [min_eq_right (by omega : S + 2 ≤ n + 1), pow_succ]
      nlinarith [key]
    · rw [min_eq_left (by omega : n ≤ S + 2), min_eq_left h] at key
      rw [min_eq_left (by omega : n + 1 ≤ S + 2), pow_succ]
      nlinarith [key]

/-- `hold` at a positive level in the standard form of `hc`. -/
theorem hold_eq_std (D : ℕ) (hD : 0 < D) (n : ℕ) (y : ℤ) :
    hold D n y = hc (fun z => z / 2) (fun z => (3 * z - (3 ^ D - 1)) / 2) n y := by
  rw [hold_eq_hc, hc_congr _ _ (fun z => z / 2) (fun z => (3 * z - (3 ^ D - 1)) / 2)
    (fun z h => child_false_snd D hD z h)
    (fun z h => by rw [child_true_snd D hD z h]; congr 1; ring)]

/-- **Exact holding law, countdown part.** At level `d > 0` with `3^d - 1 = 2^(S+1) u`, an offset
of exact valuation `v ≤ S` holds deterministically for `v` bits, then changes level. -/
theorem hold_low (d : ℕ) (hd : 0 < d) (S : ℕ) (u : ℤ) (hu : (3 : ℤ) ^ d - 1 = 2 ^ (S + 1) * u)
    (v : ℕ) (hv : v ≤ S) (n : ℕ) (w : ℤ) (hw : w % 2 = 1) :
    hold d n (2 ^ v * w) = 2 ^ n * min n (v + 1) := by
  rw [hold_eq_std d hd]
  exact hc_low_exact _ S u hu v hv n w hw

/-- **Exact holding law, geometric part.** If `2^(S+1) = 2^T` divides the offset, the number of
bits read before the level changes (changing bit included) is `T + 1 + G`, `G` geometric:
`hold + 2^min(n,T+1) = 2^n (min(n,T+1) + 1)`; for `n ≥ T+1` this is `2^n (T+2) - 2^(T+1)`. -/
theorem hold_high (d : ℕ) (hd : 0 < d) (S : ℕ) (u : ℤ) (hu : (3 : ℤ) ^ d - 1 = 2 ^ (S + 1) * u)
    (hu1 : u % 2 = 1) (n : ℕ) (w : ℤ) :
    hold d n (2 ^ (S + 1) * w) + 2 ^ (min n (S + 2)) = 2 ^ n * (min n (S + 2) + 1) := by
  rw [hold_eq_std d hd]
  exact hc_high_exact _ S u hu hu1 n w

theorem three_pow_odd_mod4 (k : ℕ) : (3 : ℤ) ^ (2 * k + 1) % 4 = 3 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h : (3 : ℤ) ^ (2 * (k + 1) + 1) = 9 * 3 ^ (2 * k + 1) := by ring
    rw [h]
    generalize (3 : ℤ) ^ (2 * k + 1) = x at ih ⊢
    omega

theorem odd_level_c (D : ℕ) (hD : D % 2 = 1) :
    ∃ u : ℤ, (3 : ℤ) ^ D - 1 = 2 ^ (0 + 1) * u ∧ u % 2 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, D = 2 * k + 1 := ⟨D / 2, by omega⟩
  have h := three_pow_odd_mod4 k
  refine ⟨((3 : ℤ) ^ (2 * k + 1) - 1) / 2, ?_, ?_⟩
  · norm_num
    generalize (3 : ℤ) ^ (2 * k + 1) = x at h ⊢
    omega
  · generalize (3 : ℤ) ^ (2 * k + 1) = x at h ⊢
    omega

theorem hold_odd_level_odd (D : ℕ) (hD : D % 2 = 1) (y : ℤ) (hy : y % 2 = 1) (n : ℕ)
    (hn : 1 ≤ n) : hold D n y = 2 ^ n := by
  obtain ⟨u, hu, _⟩ := odd_level_c D hD
  have h := hold_low D (by omega) 0 u hu 0 le_rfl n y hy
  rw [pow_zero, one_mul] at h
  rw [h, show min n (0 + 1) = 1 by omega, mul_one]

theorem hold_odd_level_even (D : ℕ) (hD : D % 2 = 1) (y : ℤ) (hy : y % 2 = 0) (n : ℕ)
    (hn : 2 ≤ n) : hold D n y + 4 = 2 ^ n * 3 := by
  obtain ⟨u, hu, hu1⟩ := odd_level_c D hD
  obtain ⟨w, rfl⟩ : ∃ w, y = 2 ^ (0 + 1) * w := ⟨y / 2, by norm_num; omega⟩
  have h := hold_high D (by omega) 0 u hu hu1 n w
  rw [show min n (0 + 2) = 2 by omega] at h
  have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
  rw [h4] at h
  linarith [h]

/-- **Odd levels are paid exactly.** From a mismatch at an even level `d` (offset `z` odd), the
two children sit at odd levels with offsets of opposite parity, so the expected number of bits
spent at the next level (its exit bit included) is exactly `2 - 2^(1-n)` within horizon `n ≥ 2`,
whatever `z` is. -/
theorem odd_level_pair (d : ℕ) (hd : d % 2 = 0) (z : ℤ) (hz : z % 2 = 1) (n : ℕ) (hn : 2 ≤ n) :
    hold (child (d, z) false).1 n (child (d, z) false).2
      + hold (child (d, z) true).1 n (child (d, z) true).2 + 4 = 2 ^ n * 4 := by
  have hz' : ¬ z % 2 = 0 := by omega
  have fin : ∀ (D1 D2 : ℕ) (y1 y2 : ℤ), D1 % 2 = 1 → D2 % 2 = 1 → (y1 + y2) % 2 = 1 →
      hold D1 n y1 + hold D2 n y2 + 4 = 2 ^ n * 4 := by
    intro D1 D2 y1 y2 h1 h2 hs
    rcases Int.emod_two_eq_zero_or_one y1 with a | a
    · have b : y2 % 2 = 1 := by omega
      have e := hold_odd_level_even D1 h1 y1 a n hn
      rw [hold_odd_level_odd D2 h2 y2 b n (by omega)]
      linarith
    · have b : y2 % 2 = 0 := by omega
      have e := hold_odd_level_even D2 h2 y2 b n hn
      rw [hold_odd_level_odd D1 h1 y1 a n (by omega)]
      linarith
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · have c0 : child (0, z) false = (1, (3 * z + 1) / 2) := by simp [child, hz']
    have c1 : child (0, z) true = (1, (1 - 3 * z) / 2) := by simp [child, hz']
    rw [c0, c1]
    dsimp only
    exact fin 1 1 _ _ rfl rfl (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 2 := ⟨d / 2 - 1, by omega⟩
    have c0 : child (2 * k + 2, z) false = (2 * k + 2 + 1, (3 * z + 1) / 2) := by
      simp [child, hz']
    have c1 : child (2 * k + 2, z) true = (2 * k + 1, (z - 3 ^ (2 * k + 1)) / 2) := by
      have e1 : 2 * k + 2 - 1 = 2 * k + 1 := by omega
      simp [child, hz', e1]
    rw [c0, c1]
    dsimp only
    apply fin _ _ _ _ (by omega) (by omega)
    have := three_pow_odd_mod4 k
    generalize (3 : ℤ) ^ (2 * k + 1) = x at this ⊢
    omega

end CollatzConjecture.TriplingPostCenterExactHold
