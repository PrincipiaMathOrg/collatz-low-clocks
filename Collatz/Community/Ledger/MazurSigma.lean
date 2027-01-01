import Collatz.Community.Ledger.OddClockPredecessors

/-!
# A positive share of every octave reaches 1 in logarithmic time  (mazur-sigma)

Main theorem `octave_fast_share`: there are `δ > 0` and `k₀` such that for every
`k ≥ k₀`,
`δ · 2^k ≤ #{y ∈ [2^k, 2^(k+1)) : ∃ t ≤ 8k + 12, collatzStep^[t] y = 1}`.

Credit: this is a corollary of the landed
`Collatz.Community.Ledger.OddClockPredecessors` by @fabianfranz, whose
`odd_clock_predecessors` supplies the odd sources; only the octave lift is new here.

From the landed `OddClockPredecessors.odd_clock_predecessors` at target `a = 1`:
there are `δ > 0` and `k₀` with, for every `k ≥ k₀`, at least `δ·2^k` integers
`y ∈ [2^k, 2^(k+1))` reaching `1` within `8k + 12` ordinary Collatz steps.
The odd sources in `[2^(k+1)/32, 2^(k+1))` are lifted into the octave by doubling,
which is injective on odd numbers.
-/

namespace MazurSigma
open CollatzConjecture

theorem step_double (m : ℕ) : collatzStep (2 * m) = m := by
  delta collatzStep
  simp only [even_two_mul, ↓reduceIte]
  omega

theorem iter_double (i m : ℕ) : collatzStep^[i] (2 ^ i * m) = m := by
  induction i generalizing m with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, pow_succ, mul_comm (2 ^ i) 2, mul_assoc, step_double, ih]

theorem odd_cancel_aux {a d x x' : ℕ} (hx : Odd x) (_hx' : Odd x')
    (h : 2 ^ a * x = 2 ^ (a + d) * x') : x = x' := by
  rw [pow_add, mul_assoc] at h
  have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h
  cases d with
  | zero => simpa using h2
  | succ d =>
    exfalso
    have : Even x := by
      rw [h2, pow_succ]
      exact ⟨2 ^ d * x', by ring⟩
    exact (Nat.not_even_iff_odd.mpr hx) this

theorem odd_cancel {a b x x' : ℕ} (hx : Odd x) (hx' : Odd x')
    (h : 2 ^ a * x = 2 ^ b * x') : x = x' := by
  rcases le_total a b with hab | hab
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact odd_cancel_aux hx hx' h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact (odd_cancel_aux hx' hx h.symm).symm

/-- **(FS) for 3x+1, unconditional.** A positive proportion of every large octave
reaches `1` within `8k+12` ordinary steps (hence within `8k+12` shortcut steps). -/
theorem octave_fast_share :
    ∃ δ : ℝ, 0 < δ ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      δ * 2 ^ k ≤ (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun y => ∃ t, t ≤ 8 * k + 12 ∧ collatzStep^[t] y = 1)).card : ℝ) := by
  classical
  obtain ⟨c, hc, Y₀, h⟩ :=
    OddClockPredecessors.odd_clock_predecessors (a := 1) one_pos (by norm_num)
  refine ⟨2 * c, by positivity, Y₀, ?_⟩
  intro k hk
  have hY : 2 ^ (k + 1) ≥ Y₀ :=
    le_trans hk (le_trans (Nat.le_succ k) (Nat.lt_two_pow_self).le)
  obtain ⟨s, hcard, hs⟩ := h (2 ^ (k + 1)) hY
  let f : ℕ → ℕ := fun x => 2 ^ (k - Nat.log 2 x) * x
  have hinj : Set.InjOn f s := by
    intro x hx x' hx' hxx
    exact odd_cancel (hs x hx).2.2.1 (hs x' hx').2.2.1 hxx
  have hsub : s.image f ⊆ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun y => ∃ t, t ≤ 8 * k + 12 ∧ collatzStep^[t] y = 1) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hlo, hhi, hodd, t, ht, htb⟩ := hs x hx
    have hx0 : x ≠ 0 := hodd.pos.ne'
    set l := Nat.log 2 x with hl
    have h1 : 2 ^ l ≤ x := Nat.pow_log_le_self 2 hx0
    have h2 : x < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
    have hlk : l ≤ k := by
      have : 2 ^ l < 2 ^ (k + 1) := lt_of_le_of_lt h1 hhi
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp this
      omega
    have hkl : k ≤ l + 4 := by
      have : 2 ^ (k + 1) < 2 ^ (l + 6) := by
        calc 2 ^ (k + 1) ≤ 32 * x := hlo
          _ < 32 * 2 ^ (l + 1) := by omega
          _ = 2 ^ (l + 6) := by rw [pow_succ, pow_add]; ring
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp this
      omega
    have hsplit : 2 ^ k = 2 ^ (k - l) * 2 ^ l := by rw [← pow_add]; congr 1; omega
    have hsplit' : 2 ^ (k + 1) = 2 ^ (k - l) * 2 ^ (l + 1) := by rw [← pow_add]; congr 1; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [hsplit]; exact Nat.mul_le_mul_left _ h1
    · rw [hsplit']; exact Nat.mul_lt_mul_of_pos_left h2 (by positivity)
    · refine ⟨t + (k - l), ?_, ?_⟩
      · -- time bound
        have hxR : (x : ℝ) < 2 ^ (k + 1) := by exact_mod_cast hhi
        have hxpos : (0 : ℝ) < x := by exact_mod_cast hodd.pos
        have hlog : Real.log (x : ℝ) ≤ (k + 1) * Real.log 2 := by
          have := Real.log_le_log hxpos hxR.le
          rw [Real.log_pow] at this
          push_cast at this
          linarith
        have hl2 := Real.log_two_lt_d9
        have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have htb' : (t : ℝ) ≤ 523 / 50 * Real.log (x : ℝ) := by simpa using htb
        have hkR : (0 : ℝ) ≤ k := by positivity
        have : (t : ℝ) ≤ 8 * k + 8 := by nlinarith
        have : t ≤ 8 * k + 8 := by exact_mod_cast this
        omega
      · show collatzStep^[t + (k - l)] (2 ^ (k - Nat.log 2 x) * x) = 1
        rw [Function.iterate_add_apply, iter_double, ht]
  have hc1 : (s.card : ℝ) = ((s.image f).card : ℝ) := by
    rw [Finset.card_image_of_injOn hinj]
  have hc2 : ((s.image f).card : ℝ) ≤ (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun y => ∃ t, t ≤ 8 * k + 12 ∧ collatzStep^[t] y = 1)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have : (2 * c) * (2 : ℝ) ^ k = c * ((2 ^ (k + 1) : ℕ) : ℝ) := by push_cast; ring
  rw [this]
  linarith

#print axioms octave_fast_share

end MazurSigma
