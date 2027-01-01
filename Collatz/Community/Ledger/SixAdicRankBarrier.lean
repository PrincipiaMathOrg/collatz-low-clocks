import Mathlib
import Collatz.Community.Ledger.SRayOneGate

/-!
# Barrier: no 6-adically locally constant rank proves the conjecture by descent

Let `ρ : ℤ → α` take values in any well-founded order (ordinals, `ω^ω`, lexicographic tuples, …)
and let `k : ℤ → ℕ` be a clock. Suppose both are *locally constant in the 6-adic topology* at the
three points `-5, -7, -10` of the negative shortcut cycle: for each such `x` there is `a` with
`ρ y = ρ x` and `k y = k x` whenever `6^a ∣ y - x`.

Then the descent statement

  `∀ n > 1, ∃ i ≤ k n, ρ (T^i n) < ρ n`   (`T = shortcutStep`)

is false (`no_locally_constant_rank`). The descent at large positive `y ≡ x (mod 2^K 6^A)` transfers
to the cycle point `x` (`cong_iter`: `y ≡ x mod 2^i N` gives `T^i y ≡ T^i x mod N`), so every
point of the finite cycle would have a cycle point of strictly smaller rank.

Covered: every rank and clock computed from boundedly many base-2 and base-3 digits together with
finitely many valuations finite at `-5, -7, -10` (e.g. `v2(n+1)`, `v3(n+1)`, `v2(3n+1)`, `v3(2n+1)`)
and any well-founded combination of them. Not covered: ranks that use the size of `n` or quantify
over its orbit (total stopping time, stay-up prefix length), which is where any proof must use size.
-/

namespace CollatzConjecture.SixAdicRankBarrier

open Function

/-- The shortcut map on all integers. -/
def TZ (n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem cast_step (n : ℕ) : ((shortcutStep n : ℕ) : ℤ) = TZ (n : ℤ) := by
  rw [SRayOneGate.shortcutStep_eq_U]
  unfold SRayOneGate.U TZ
  split_ifs <;> omega

theorem cast_iter : ∀ (i : ℕ) (n : ℕ), ((shortcutStep^[i] n : ℕ) : ℤ) = TZ^[i] (n : ℤ)
  | 0, _ => rfl
  | i + 1, n => by rw [iterate_succ_apply, iterate_succ_apply, cast_iter i, cast_step]

/-- One step halves a modulus `2N`. -/
theorem cong_step {x y N : ℤ} (h : 2 * N ∣ y - x) : N ∣ TZ y - TZ x := by
  obtain ⟨c, hc⟩ := h
  have hm : y = x + 2 * (N * c) := by rw [← mul_assoc]; linarith
  have key : TZ y - TZ x = N * c ∨ TZ y - TZ x = N * (3 * c) := by
    have e3 : N * (3 * c) = 3 * (N * c) := by ring
    rw [e3]
    generalize N * c = m at hm ⊢
    subst hm
    unfold TZ
    split_ifs <;> omega
  rcases key with e | e
  · exact ⟨c, e⟩
  · exact ⟨3 * c, e⟩

/-- `i` steps: agreement mod `2^i N` gives agreement mod `N`. -/
theorem cong_iter : ∀ (i : ℕ) {x y N : ℤ}, 2 ^ i * N ∣ y - x → N ∣ TZ^[i] y - TZ^[i] x
  | 0, x, y, N, h => by simpa using h
  | i + 1, x, y, N, h => by
      rw [iterate_succ_apply, iterate_succ_apply]
      apply cong_iter i
      apply cong_step
      rw [show 2 * (2 ^ i * N) = 2 ^ (i + 1) * N by ring]
      exact h

/-- The negative cycle `-5 ↦ -7 ↦ -10 ↦ -5`. -/
def InCycle (x : ℤ) : Prop := x = -5 ∨ x = -7 ∨ x = -10

theorem tz5 : TZ (-5) = -7 := by unfold TZ; norm_num
theorem tz7 : TZ (-7) = -10 := by unfold TZ; norm_num
theorem tz10 : TZ (-10) = -5 := by unfold TZ; norm_num

theorem cycle_step {x : ℤ} (h : InCycle x) : InCycle (TZ x) := by
  rcases h with rfl | rfl | rfl
  · rw [tz5]; exact Or.inr (Or.inl rfl)
  · rw [tz7]; exact Or.inr (Or.inr rfl)
  · rw [tz10]; exact Or.inl rfl

theorem cycle_iter : ∀ (i : ℕ) {x : ℤ}, InCycle x → InCycle (TZ^[i] x)
  | 0, _, h => h
  | i + 1, _, h => by rw [iterate_succ_apply]; exact cycle_iter i (cycle_step h)

theorem cycle_ge {x : ℤ} (h : InCycle x) : -10 ≤ x := by
  rcases h with rfl | rfl | rfl <;> norm_num

/-- **Barrier.** No rank into a well-founded order, with any clock, both locally constant in the
6-adic topology at the cycle `-5, -7, -10`, witnesses descent for every `n > 1`. -/
theorem no_locally_constant_rank {α : Type*} {r : α → α → Prop} (wf : WellFounded r)
    (ρ : ℤ → α) (k : ℤ → ℕ)
    (cont : ∀ x, InCycle x → ∃ a : ℕ, ∀ y : ℤ, 6 ^ a ∣ y - x → ρ y = ρ x ∧ k y = k x)
    (descent : ∀ n : ℕ, 1 < n → ∃ i ≤ k n, r (ρ (shortcutStep^[i] n)) (ρ n)) : False := by
  -- one common exponent for the three cycle points
  obtain ⟨a5, h5⟩ := cont (-5) (Or.inl rfl)
  obtain ⟨a7, h7⟩ := cont (-7) (Or.inr (Or.inl rfl))
  obtain ⟨a10, h10⟩ := cont (-10) (Or.inr (Or.inr rfl))
  have cont' : ∀ x, InCycle x → ∀ y : ℤ, 6 ^ (a5 + a7 + a10) ∣ y - x →
      ρ y = ρ x ∧ k y = k x := by
    intro x hx y hy
    rcases hx with rfl | rfl | rfl
    · exact h5 y (dvd_trans (pow_dvd_pow 6 (by omega)) hy)
    · exact h7 y (dvd_trans (pow_dvd_pow 6 (by omega)) hy)
    · exact h10 y (dvd_trans (pow_dvd_pow 6 (by omega)) hy)
  generalize a5 + a7 + a10 = A at cont'
  -- every cycle point has a cycle point of smaller rank
  have key : ∀ x, InCycle x → ∃ i, r (ρ (TZ^[i] x)) (ρ x) := by
    intro x hx
    have hxge := cycle_ge hx
    have hMpos : (0 : ℤ) < 2 ^ k x * 6 ^ A := by positivity
    have hy0 : 2 ≤ x + 12 * (2 ^ k x * 6 ^ A) := by omega
    have hyx : x + 12 * (2 ^ k x * 6 ^ A) - x = 2 ^ k x * 6 ^ A * 12 := by ring
    obtain ⟨hρ, hk⟩ := cont' x hx (x + 12 * (2 ^ k x * 6 ^ A))
      ⟨12 * 2 ^ k x, by rw [hyx]; ring⟩
    generalize hY : x + 12 * (2 ^ k x * 6 ^ A) = y at hy0 hyx hρ hk
    have hn : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg (by omega)
    obtain ⟨i, hi, hr⟩ := descent y.toNat (by omega)
    rw [cast_iter, hn] at hr
    rw [hn, hk] at hi
    have e : (2 : ℤ) ^ i * 2 ^ (k x - i) = 2 ^ k x := by
      rw [← pow_add, Nat.add_sub_cancel' hi]
    have hd := cong_iter i (x := x) (y := y) (N := 2 ^ (k x - i) * 6 ^ A)
      ⟨12, by
        rw [hyx, show (2 : ℤ) ^ i * (2 ^ (k x - i) * 6 ^ A) * 12
          = (2 ^ i * 2 ^ (k x - i)) * 6 ^ A * 12 by ring, e]⟩
    have hd' : 6 ^ A ∣ TZ^[i] y - TZ^[i] x := dvd_trans (dvd_mul_left _ _) hd
    have hρi := (cont' _ (cycle_iter i hx) _ hd').1
    rw [hρi, hρ] at hr
    exact ⟨i, hr⟩
  -- a rank-minimal cycle point contradicts `key`
  obtain ⟨m, ⟨x0, hx0, rfl⟩, hmin⟩ :=
    wf.has_min (ρ '' {x | InCycle x}) ⟨ρ (-5), -5, Or.inl rfl, rfl⟩
  obtain ⟨i, hi⟩ := key x0 hx0
  exact hmin _ ⟨_, cycle_iter i hx0, rfl⟩ hi

end CollatzConjecture.SixAdicRankBarrier
