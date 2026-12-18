import Mathlib
import Collatz.Community.Ledger.ParityVectorBijection
import Collatz.Community.Ledger.ShortcutBasics

/-! # An eventually periodic parity sequence forces an eventually periodic orbit

Suppose the shortcut parities of `m` repeat with period `k > 0`:
`T^(i+k) m ≡ T^i m (mod 2)` for all `i`. Every `x_j = T^(kj) m` then has the same first `k`
parities as `m`, so (`affine_of_parity`, from Terras's residue lemma and the slope on a class)
`2^k x_{j+1} = 3^e x_j + C` with `e` the odd count of the word and a fixed integer `C`.
With `D = 2^k - 3^e ≠ 0`, `z_j = D x_j - C` satisfies `2^k z_{j+1} = 3^e z_j`
(`eventually_zero`): if `3^e < 2^k`, `|z_j|` strictly decreases until it hits `0`; if
`3^e > 2^k`, `2^(kj) ∣ z_0` for every `j`, so `z_0 = 0`. Either way `x_j` is eventually
constant: `T^k` fixes some `T^(kJ) m` (`orbit_periodic`).

`bounded_of_parity`: an orbit whose parity sequence is eventually periodic is bounded. So a
divergent orbit never has an eventually periodic parity sequence. -/

namespace CollatzConjecture.PeriodicParity



open CollatzConjecture Finset ParityVectorResidue ParityVectorBijection

theorem lt_two_pow_self' (N : ℕ) : N < 2 ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih => rw [pow_succ]; omega

theorem two_pow_ne_three_pow {k e : ℕ} (hk : 0 < k) : (2 : ℤ) ^ k ≠ 3 ^ e := by
  intro h
  have h' : (2 : ℕ) ^ k = 3 ^ e := by exact_mod_cast h
  have h2 : (2 : ℕ) ^ k % 2 = 0 := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ]; simp
  have h3 : (3 : ℕ) ^ e % 2 = 1 := by rw [Nat.pow_mod]; simp
  omega

/-- Integers with `2^k z_{j+1} = 3^e z_j` (`k > 0`) vanish from some index on. -/
theorem eventually_zero {k e : ℕ} (hk : 0 < k) (z : ℕ → ℤ)
    (h : ∀ j, (2 : ℤ) ^ k * z (j + 1) = 3 ^ e * z j) : ∃ J, ∀ j ≥ J, z j = 0 := by
  have h2 : (2 : ℤ) ^ k ≠ 0 := by positivity
  have hprop : ∀ J, z J = 0 → ∀ j ≥ J, z j = 0 := by
    intro J hJ j hj
    induction j, hj using Nat.le_induction with
    | base => exact hJ
    | succ j _ ih =>
      have := h j
      rw [ih, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_left h2
  have hne : (3 : ℕ) ^ e ≠ 2 ^ k := fun h' =>
    two_pow_ne_three_pow (e := e) hk (by exact_mod_cast h'.symm)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdec : ∀ j, z j ≠ 0 → (z (j + 1)).natAbs < (z j).natAbs := by
      intro j hj
      have hn : 2 ^ k * (z (j + 1)).natAbs = 3 ^ e * (z j).natAbs := by
        have := congrArg Int.natAbs (h j)
        simpa [Int.natAbs_mul, Int.natAbs_pow] using this
      have hpos : 0 < (z j).natAbs := Int.natAbs_pos.2 hj
      by_contra hge
      push_neg at hge
      have h4 : 3 ^ e * (z j).natAbs < 2 ^ k * (z j).natAbs :=
        Nat.mul_lt_mul_of_pos_right hlt hpos
      have h5 : 2 ^ k * (z j).natAbs ≤ 2 ^ k * (z (j + 1)).natAbs := Nat.mul_le_mul_left _ hge
      omega
    by_contra hno
    push_neg at hno
    have hall : ∀ j, z j ≠ 0 := fun j hj => by
      obtain ⟨j', hj', hz⟩ := hno j
      exact hz (hprop j hj j' hj')
    have hbound : ∀ j, (z j).natAbs + j ≤ (z 0).natAbs := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => have := hdec j (hall j); omega
    have := hbound ((z 0).natAbs + 1)
    omega
  · refine ⟨0, hprop 0 ?_⟩
    have hit : ∀ j, (2 : ℤ) ^ (k * j) * z j = 3 ^ (e * j) * z 0 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        calc (2 : ℤ) ^ (k * (j + 1)) * z (j + 1) = 2 ^ (k * j) * (2 ^ k * z (j + 1)) := by
              rw [mul_add, mul_one, pow_add]; ring
          _ = 2 ^ (k * j) * (3 ^ e * z j) := by rw [h j]
          _ = 3 ^ e * (2 ^ (k * j) * z j) := by ring
          _ = 3 ^ e * (3 ^ (e * j) * z 0) := by rw [ih]
          _ = 3 ^ (e * (j + 1)) * z 0 := by rw [mul_add, mul_one, pow_add]; ring
    have hc : IsCoprime ((2 : ℤ) ^ (k * (z 0).natAbs)) (3 ^ (e * (z 0).natAbs)) :=
      IsCoprime.pow ⟨-1, 1, by norm_num⟩
    have hdvd : (2 : ℤ) ^ (k * (z 0).natAbs) ∣ z 0 :=
      hc.dvd_of_dvd_mul_left ⟨z (z 0).natAbs, by rw [hit]⟩
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
    rw [Int.natAbs_pow]
    calc (z 0).natAbs < 2 ^ (z 0).natAbs := lt_two_pow_self' _
      _ ≤ 2 ^ (k * (z 0).natAbs) := Nat.pow_le_pow_right (by norm_num)
          (by simpa using Nat.mul_le_mul_right (z 0).natAbs (show 1 ≤ k by omega))
      _ = (Int.natAbs 2) ^ (k * (z 0).natAbs) := by norm_num

/-- Odd steps among the first `k` shortcut steps from `m`. -/
abbrev oddCount (k m : ℕ) : ℕ := ∑ i ∈ range k, shortcutStep^[i] m % 2

/-- A start with the same first `k` parities as `m` satisfies the same affine law
`2^k T^k y = 3^e y + C`. -/
theorem affine_of_parity {k m y : ℕ}
    (h : ∀ i < k, shortcutStep^[i] y % 2 = shortcutStep^[i] m % 2) :
    (2 : ℤ) ^ k * shortcutStep^[k] y - 3 ^ oddCount k m * y =
      2 ^ k * shortcutStep^[k] m - 3 ^ oddCount k m * m := by
  have hS : shortcutSlope k (m % 2 ^ k) = 3 ^ oddCount k m := by
    rw [slope_congr (Nat.mod_mod m (2 ^ k)), slope_eq_three_pow_sum]
  have key : ∀ x, x % 2 ^ k = m % 2 ^ k →
      (2 : ℤ) ^ k * shortcutStep^[k] x - 3 ^ oddCount k m * x =
        2 ^ k * shortcutStep^[k] (m % 2 ^ k) - 3 ^ oddCount k m * ((m % 2 ^ k : ℕ) : ℤ) := by
    intro x hx
    have e := Nat.mod_add_div x (2 ^ k)
    rw [hx] at e
    rw [← e, shortcutIterate_add_pow, hS]
    push_cast
    ring
  rw [key y ((parity_iff_mod_eq k y m).1 h), key m rfl]

theorem parity_shift {k m : ℕ}
    (hper : ∀ i, shortcutStep^[i + k] m % 2 = shortcutStep^[i] m % 2) :
    ∀ j i, shortcutStep^[i + k * j] m % 2 = shortcutStep^[i] m % 2 := by
  intro j
  induction j with
  | zero => intro i; simp
  | succ j ih => intro i; rw [show i + k * (j + 1) = (i + k * j) + k by ring, hper, ih]

/-- **Periodic parity.** If the parities of `m` repeat with period `k > 0`, then `T^k` fixes
some `T^(kJ) m`. -/
theorem orbit_periodic {k m : ℕ} (hk : 0 < k)
    (hper : ∀ i, shortcutStep^[i + k] m % 2 = shortcutStep^[i] m % 2) :
    ∃ J, shortcutStep^[k] (shortcutStep^[k * J] m) = shortcutStep^[k * J] m := by
  obtain ⟨C, hC⟩ : ∃ C : ℤ, C = 2 ^ k * (shortcutStep^[k] m : ℤ) - 3 ^ oddCount k m * m :=
    ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = 2 ^ k - 3 ^ oddCount k m := ⟨_, rfl⟩
  have hD0 : D ≠ 0 := by rw [hD]; exact sub_ne_zero.2 (two_pow_ne_three_pow hk)
  have hx : ∀ j, shortcutStep^[k] (shortcutStep^[k * j] m) = shortcutStep^[k * (j + 1)] m := by
    intro j
    rw [show k * (j + 1) = k + k * j by ring, Function.iterate_add_apply]
  have hrel : ∀ j, (2 : ℤ) ^ k * shortcutStep^[k * (j + 1)] m =
      3 ^ oddCount k m * shortcutStep^[k * j] m + C := by
    intro j
    have := affine_of_parity (k := k) (m := m) (y := shortcutStep^[k * j] m) fun i _ => by
      rw [← Function.iterate_add_apply]; exact parity_shift hper j i
    rw [hx j] at this
    linarith [hC]
  obtain ⟨J, hJ⟩ := eventually_zero hk (fun j => D * shortcutStep^[k * j] m - C) fun j => by
    show (2 : ℤ) ^ k * (D * shortcutStep^[k * (j + 1)] m - C) =
      3 ^ oddCount k m * (D * shortcutStep^[k * j] m - C)
    linear_combination D * hrel j + C * hD
  refine ⟨J, ?_⟩
  rw [hx J]
  have h1 := hJ (J + 1) (by omega)
  have h2 := hJ J le_rfl
  beta_reduce at h1 h2
  have h3 : D * (shortcutStep^[k * (J + 1)] m : ℤ) = D * shortcutStep^[k * J] m := by linarith
  exact_mod_cast mul_left_cancel₀ hD0 h3

theorem eventually_periodic {n k N : ℕ} (hk : 0 < k)
    (hper : ∀ i, N ≤ i → shortcutStep^[i + k] n % 2 = shortcutStep^[i] n % 2) :
    ∃ a, shortcutStep^[k] (shortcutStep^[a] n) = shortcutStep^[a] n := by
  obtain ⟨J, hJ⟩ := orbit_periodic (m := shortcutStep^[N] n) hk fun i => by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show i + k + N = (i + N) + k by ring]
    exact hper (i + N) (by omega)
  exact ⟨k * J + N, by rw [Function.iterate_add_apply]; exact hJ⟩

theorem bounded_of_periodic_point {n a k : ℕ} (hk : 0 < k)
    (h : shortcutStep^[k] (shortcutStep^[a] n) = shortcutStep^[a] n) :
    ∀ i, shortcutStep^[i] n ≤ ∑ j ∈ range (a + k), shortcutStep^[j] n := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.lt_or_ge i (a + k) with hi | hi
    · exact single_le_sum (f := fun j => shortcutStep^[j] n) (fun _ _ => Nat.zero_le _)
        (mem_range.2 hi)
    · obtain ⟨t, rfl⟩ : ∃ t, i = t + k + a := ⟨i - k - a, by omega⟩
      have e : shortcutStep^[t + k + a] n = shortcutStep^[t + a] n := by
        rw [show t + k + a = t + (k + a) by ring, Function.iterate_add_apply shortcutStep t (k + a) n,
          Function.iterate_add_apply shortcutStep k a n, h,
          ← Function.iterate_add_apply shortcutStep t a n]
      rw [e]
      exact ih _ (by omega)

/-- **No divergence with periodic parity.** An orbit whose parity sequence is eventually
periodic is bounded. -/
theorem bounded_of_parity {n k N : ℕ} (hk : 0 < k)
    (hper : ∀ i, N ≤ i → shortcutStep^[i + k] n % 2 = shortcutStep^[i] n % 2) :
    ∃ B, ∀ i, shortcutStep^[i] n ≤ B := by
  obtain ⟨a, ha⟩ := eventually_periodic hk hper
  exact ⟨_, bounded_of_periodic_point hk ha⟩

end CollatzConjecture.PeriodicParity
