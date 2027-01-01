import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxRecDepth 8192
set_option exponentiation.threshold 512

/-!
# First-gate `v₂ = 9` placement classification (abstract core)

Formalizes jackrichardson's note `n-7abd9030ad`.  This is
verification/formalization of that argument, not a new mechanism, and it
discharges neither row-314 callback.

The endpoint data enter as explicit hypotheses, exactly as in the note:
the slope equation `3^o * S = 2^t * (3^(k_J+2) * 2^(9-J))` (cross-multiplied
form of `3^o * S / 2^t = 3^(k_J+2) * 2^(9-J)`), the prefix conclusion
`4 ≤ o` for `t ≥ 6` (odd positions `1,3,4,5` forced by `c ≡ 82 (mod 576)`),
and the affine identity `81 * c + 206 = 2^t * T^[J] c₀` coming from odd
positions exactly `{1,3,4,5}`.  From these we prove: `J ∈ {8, 9}`,
`o = 4`, `t ≡ 360 (mod 486)` for `J = 8` resp. `t ≡ 361 (mod 486)` for
`J = 9`, `c = (2^t * T^[J] c₀ - 206) / 81`, and
`S = 9 * 2^(t+1)` resp. `S = 9 * 2^t`.  In particular there is no such
placement with `6 ≤ t ≤ 359`.

Connection to Collatz: with `f = ⟨c, S⟩` a Book source form and the
`v₂ = 9` gate (`c₀ ∈ {4402, 9010}`, slope `4608`) the first gate of its
chain, this serves `noDivergentOrbit`/`noNontrivialCycle` via row-314
`Q(B)`, `B = 82 + 288 * h`, at `Row314ResidualBuyerRank.rank`
(`open_steps_iff_callbacks`): it closes the first-gate question at
ordinary scales for every source `f` and isolates the huge-clock
successor-chain obligation.  Remaining explicit links: identification of
the hypotheses with the actual `endpoint`/`Book`/`Eligible` definitions
(including the prefix-parity and affine derivations and the `t ≤ 5`
finite evaluation), the successor chain from `exit_J` to
`endpoint (upper f) t` at `t ≡ 360/361 (mod 486)`, the witness-none chain
through the predecessor gate, lower-arm contact, both row-314 callbacks,
and ChartAsk.  Neither callback is discharged and Collatz is not proved.
-/

namespace FirstGateV2Nine

/-- The shortcut Collatz map. -/
def T (x : ℕ) : ℕ := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

/-- Odd count `k_J` of the gate orbit `T^J c₀`, `J = 0, …, 9`
(same for `c₀ = 4402` and `c₀ = 9010`). -/
def kOf (J : ℕ) : ℕ := [0, 0, 1, 1, 2, 3, 3, 3, 4, 4].getD J 0

theorem kOf_le_four {J : ℕ} (hJ : J ≤ 9) : kOf J ≤ 4 := by
  interval_cases J <;> decide

theorem kOf_le_three_of_le_seven {J : ℕ} (hJ : J ≤ 7) : kOf J ≤ 3 := by
  interval_cases J <;> decide

theorem kOf_eight : kOf 8 = 4 := rfl

theorem kOf_nine : kOf 9 = 4 := rfl

/-- Gate endpoint constants at `J = 8, 9`, modulo `729`. -/
theorem gate_a8_mod {c₀ : ℕ} (hc₀ : c₀ = 4402 ∨ c₀ = 9010) :
    (T^[8] c₀) % 729 = 665 := by
  rcases hc₀ with rfl | rfl <;> decide

theorem gate_a9_mod {c₀ : ℕ} (hc₀ : c₀ = 4402 ∨ c₀ = 9010) :
    (T^[9] c₀) % 729 = 697 := by
  rcases hc₀ with rfl | rfl <;> decide

/-- `2^t * a ≡ 6848 (mod 729)` with `a ≡ 665 (mod 729)` forces
`t ≡ 360 (mod 486)`: `2` has order `486` modulo `729`, and the residue
check over one period has the unique solution `360`. -/
theorem t_mod_of_a665 {t a : ℕ} (ha : a % 729 = 665)
    (h : (2 ^ t * a) % 729 = 6848 % 729) : t % 486 = 360 := by
  have hperiod : (2 ^ t * a) % 729 = (2 ^ (t % 486) * 665) % 729 := by
    have h1 : 2 ^ t ≡ 2 ^ (t % 486) [MOD 729] := by
      conv_lhs => rw [← Nat.div_add_mod t 486]
      rw [pow_add, pow_mul]
      have h486 : (2 : ℕ) ^ 486 ≡ 1 [MOD 729] := by decide
      calc (2 ^ 486) ^ (t / 486) * 2 ^ (t % 486)
          ≡ 1 ^ (t / 486) * 2 ^ (t % 486) [MOD 729] :=
            Nat.ModEq.mul_right _ (h486.pow _)
        _ = 2 ^ (t % 486) := by simp
    have h2 : a ≡ 665 [MOD 729] := ha
    exact (h1.mul h2)
  rw [hperiod] at h
  have hfin : ∀ r < 486, (2 ^ r * 665) % 729 = 6848 % 729 → r = 360 := by
    decide
  exact hfin _ (Nat.mod_lt _ (by norm_num)) h

/-- `2^t * a ≡ 6848 (mod 729)` with `a ≡ 697 (mod 729)` forces
`t ≡ 361 (mod 486)`. -/
theorem t_mod_of_a697 {t a : ℕ} (ha : a % 729 = 697)
    (h : (2 ^ t * a) % 729 = 6848 % 729) : t % 486 = 361 := by
  have hperiod : (2 ^ t * a) % 729 = (2 ^ (t % 486) * 697) % 729 := by
    have h1 : 2 ^ t ≡ 2 ^ (t % 486) [MOD 729] := by
      conv_lhs => rw [← Nat.div_add_mod t 486]
      rw [pow_add, pow_mul]
      have h486 : (2 : ℕ) ^ 486 ≡ 1 [MOD 729] := by decide
      calc (2 ^ 486) ^ (t / 486) * 2 ^ (t % 486)
          ≡ 1 ^ (t / 486) * 2 ^ (t % 486) [MOD 729] :=
            Nat.ModEq.mul_right _ (h486.pow _)
        _ = 2 ^ (t % 486) := by simp
    have h2 : a ≡ 697 [MOD 729] := ha
    exact (h1.mul h2)
  rw [hperiod] at h
  have hfin : ∀ r < 486, (2 ^ r * 697) % 729 = 6848 % 729 → r = 361 := by
    decide
  exact hfin _ (Nat.mod_lt _ (by norm_num)) h

/-- Slope equation plus `9 ∣ S` bounds the odd count: `o ≤ k_J`. -/
theorem oddCount_le_kOf {o S t J : ℕ} (hJ : J ≤ 9) (h9 : 9 ∣ S)
    (hslope : 3 ^ o * S = 2 ^ t * (3 ^ (kOf J + 2) * 2 ^ (9 - J))) :
    o ≤ kOf J := by
  by_contra h
  push Not at h
  obtain ⟨s, hs⟩ := h9
  -- `3^(k_J+3)` divides the right-hand side `3^(k_J+2) * 2^(t+9-J)`.
  have hdvd : 3 ^ (kOf J + 3) ∣ 3 ^ (kOf J + 2) * 2 ^ (t + 9 - J) := by
    have hLHS : 3 ^ (kOf J + 3) ∣ 3 ^ o * S := by
      rw [hs]
      refine ⟨3 ^ (o - (kOf J + 1)) * s, ?_⟩
      have ho : o = (kOf J + 1) + (o - (kOf J + 1)) := by omega
      conv_lhs => rw [ho]
      ring
    rw [hslope] at hLHS
    convert hLHS using 1
    have hexp : t + (9 - J) = t + 9 - J := by omega
    calc 3 ^ (kOf J + 2) * 2 ^ (t + 9 - J)
        = 3 ^ (kOf J + 2) * (2 ^ t * 2 ^ (9 - J)) := by
          rw [← hexp, pow_add]; ring
      _ = 2 ^ t * (3 ^ (kOf J + 2) * 2 ^ (9 - J)) := by ring
  obtain ⟨q, hq⟩ := hdvd
  have hcancel : 2 ^ (t + 9 - J) = 3 * q := by
    have hpos : 0 < 3 ^ (kOf J + 2) := by positivity
    apply Nat.mul_left_cancel hpos (n := 3 ^ (kOf J + 2))
    rw [hq]
    have : kOf J + 3 = (kOf J + 2) + 1 := by ring
    rw [this, pow_succ]
    ring
  have h3dvd : 3 ∣ 2 ^ (t + 9 - J) := ⟨q, hcancel⟩
  have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3dvd)
  norm_num at this

/-- Main classification, `t ≥ 6` case of `n-7abd9030ad`. -/
theorem first_gate_classification {c₀ J t c S o : ℕ}
    (hc₀ : c₀ = 4402 ∨ c₀ = 9010) (hJ : J ≤ 9) (ht : 6 ≤ t)
    (hprefix : 4 ≤ o)
    (hslope : 3 ^ o * S = 2 ^ t * (3 ^ (kOf J + 2) * 2 ^ (9 - J)))
    (hS : S % 576 = 0)
    (haffine : 81 * c + 206 = 2 ^ t * T^[J] c₀)
    (hc : c % 576 = 82) :
    (J = 8 ∧ t % 486 = 360 ∧ o = 4 ∧
      c = (2 ^ t * T^[J] c₀ - 206) / 81 ∧ S = 9 * 2 ^ (t + 1)) ∨
    (J = 9 ∧ t % 486 = 361 ∧ o = 4 ∧
      c = (2 ^ t * T^[J] c₀ - 206) / 81 ∧ S = 9 * 2 ^ t) := by
  have h9 : 9 ∣ S := by
    have : S % 9 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero this
  have hok : o ≤ kOf J := oddCount_le_kOf hJ h9 hslope
  have hk4 : kOf J = 4 := by
    have h1 := kOf_le_four hJ
    omega
  have ho4 : o = 4 := by omega
  have hJ89 : J = 8 ∨ J = 9 := by
    by_contra h
    push Not at h
    have hle7 : J ≤ 7 := by omega
    have := kOf_le_three_of_le_seven hle7
    omega
  -- The affine identity and `c ≡ 82 (mod 576)` give the mod-729 congruence.
  have hcong : (2 ^ t * T^[J] c₀) % 729 = 6848 % 729 := by
    rw [← haffine]
    omega
  have hcform : c = (2 ^ t * T^[J] c₀ - 206) / 81 := by
    have h1 : 81 * c = 2 ^ t * T^[J] c₀ - 206 := by omega
    rw [← h1, Nat.mul_div_cancel_left _ (by norm_num)]
  -- Slope formula at `o = k_J = 4`: `81 * S = 729 * 2^(t+9-J)`.
  have hSform : S = 9 * 2 ^ (t + 9 - J) := by
    have h1 : 81 * S = 81 * (9 * 2 ^ (t + 9 - J)) := by
      have h2 := hslope
      rw [ho4, hk4] at h2
      have h3 : (2 : ℕ) ^ t * (3 ^ (4 + 2) * 2 ^ (9 - J))
          = 81 * (9 * 2 ^ (t + 9 - J)) := by
        have hexp : t + (9 - J) = t + 9 - J := by omega
        calc (2 : ℕ) ^ t * (3 ^ (4 + 2) * 2 ^ (9 - J))
            = 729 * (2 ^ t * 2 ^ (9 - J)) := by ring
          _ = 81 * (9 * 2 ^ (t + 9 - J)) := by
              rw [← hexp, pow_add]; ring
      rw [h3] at h2
      exact h2
    exact Nat.mul_left_cancel (by norm_num) h1
  rcases hJ89 with rfl | rfl
  · left
    refine ⟨rfl, t_mod_of_a665 (gate_a8_mod hc₀) hcong, ho4, hcform, ?_⟩
    rw [hSform]
    have hexp : t + 9 - 8 = t + 1 := by omega
    rw [hexp]
  · right
    refine ⟨rfl, t_mod_of_a697 (gate_a9_mod hc₀) hcong, ho4, hcform, ?_⟩
    rw [hSform]
    have hexp : t + 9 - 9 = t := by omega
    rw [hexp]

/-- No first-gate placement at ordinary clocks `6 ≤ t ≤ 359`. -/
theorem no_first_gate_of_clock_le_359 {c₀ J t c S o : ℕ}
    (hc₀ : c₀ = 4402 ∨ c₀ = 9010) (hJ : J ≤ 9) (ht : 6 ≤ t) (ht' : t ≤ 359)
    (hprefix : 4 ≤ o)
    (hslope : 3 ^ o * S = 2 ^ t * (3 ^ (kOf J + 2) * 2 ^ (9 - J)))
    (hS : S % 576 = 0)
    (haffine : 81 * c + 206 = 2 ^ t * T^[J] c₀)
    (hc : c % 576 = 82) : False := by
  rcases first_gate_classification hc₀ hJ ht hprefix hslope hS haffine hc with
    ⟨-, htmod, -⟩ | ⟨-, htmod, -⟩ <;> omega

#print axioms kOf_le_four
#print axioms gate_a8_mod
#print axioms gate_a9_mod
#print axioms t_mod_of_a665
#print axioms t_mod_of_a697
#print axioms oddCount_le_kOf
#print axioms first_gate_classification
#print axioms no_first_gate_of_clock_le_359

end FirstGateV2Nine
