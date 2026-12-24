import Mathlib
import Collatz.Community.Ledger.SignedPrefixGate
import Collatz.Community.Ledger.TenHalvingMerger

/-!
# How often a parity block can recur on an integer orbit

`T = shortcutStep`. If two integer states share their next `L` parities, `k` of them odd, then
`x - y = 2^L t` and `T^L x - T^L y = 3^k t` for one integer `t`. Hence a set of `r` dates with
distinct states, all reading the same block, spreads its entrances over at least `(r-1) 2^L`
and its exits over at least `(r-1) 3^k`. The statements need no periodicity, no return
structure and no bound on the word, so they apply to every cycle word and every escape.
-/

namespace CollatzConjecture.BlockRecurrence

open Function CollatzConjecture.SignedPrefixGate

/-- The next `L` parities of `x` and `y` agree. -/
def SameBlock (L x y : ℕ) : Prop :=
  ∀ i < L, shortcutStep^[i] x % 2 = shortcutStep^[i] y % 2

theorem transport : ∀ (L x y : ℕ), SameBlock L x y →
    oddCount L x = oddCount L y ∧
    (2 : ℤ) ^ L * ((shortcutStep^[L] x : ℤ) - shortcutStep^[L] y) =
      3 ^ oddCount L x * ((x : ℤ) - y)
  | 0, x, y, _ => by simp [oddCount]
  | L + 1, x, y, h => by
    have h0 : x % 2 = y % 2 := h 0 (by omega)
    obtain ⟨ic, ih⟩ := transport L (shortcutStep x) (shortcutStep y) (fun i hi => by
      have := h (i + 1) (by omega)
      simpa only [iterate_succ_apply] using this)
    rw [iterate_succ_apply, iterate_succ_apply]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have hy : y % 2 = 0 := by omega
      have ox : oddCount (L + 1) x = oddCount L (shortcutStep x) := by
        rw [oddCount, if_pos (Nat.even_iff.mpr hx)]; omega
      have oy : oddCount (L + 1) y = oddCount L (shortcutStep y) := by
        rw [oddCount, if_pos (Nat.even_iff.mpr hy)]; omega
      have s : 2 * ((shortcutStep x : ℤ) - shortcutStep y) = (x : ℤ) - y := by
        rw [TenHalvingMerger.step_of_even hx, TenHalvingMerger.step_of_even hy]; omega
      refine ⟨by rw [ox, oy, ic], ?_⟩
      rw [ox, pow_succ, ← s]
      linear_combination 2 * ih
    · have hy : y % 2 = 1 := by omega
      have nx : ¬ Even x := by rw [Nat.even_iff]; omega
      have ny : ¬ Even y := by rw [Nat.even_iff]; omega
      have ox : oddCount (L + 1) x = oddCount L (shortcutStep x) + 1 := by
        rw [oddCount, if_neg nx]; omega
      have oy : oddCount (L + 1) y = oddCount L (shortcutStep y) + 1 := by
        rw [oddCount, if_neg ny]; omega
      have s : 2 * ((shortcutStep x : ℤ) - shortcutStep y) = 3 * ((x : ℤ) - y) := by
        rw [TenHalvingMerger.step_of_odd hx, TenHalvingMerger.step_of_odd hy]; omega
      refine ⟨by rw [ox, oy, ic], ?_⟩
      rw [ox, pow_succ, pow_succ]
      linear_combination 2 * ih + 3 ^ oddCount L (shortcutStep x) * s

/-- One integer `t` measures both the entrance gap and the exit gap. -/
theorem common_quotient {L x y : ℕ} (h : SameBlock L x y) :
    ∃ t : ℤ, (x : ℤ) - y = 2 ^ L * t ∧
      (shortcutStep^[L] x : ℤ) - shortcutStep^[L] y = 3 ^ oddCount L x * t := by
  have e := (transport L x y h).2
  have hc : IsCoprime ((2 : ℤ) ^ L) (3 ^ oddCount L x) :=
    IsCoprime.pow (by rw [Int.isCoprime_iff_gcd_eq_one]; decide)
  obtain ⟨t, ht⟩ := hc.dvd_of_dvd_mul_left ⟨_, e.symm⟩
  refine ⟨t, ht, ?_⟩
  have h2 : (2 : ℤ) ^ L ≠ 0 := by positivity
  apply mul_left_cancel₀ h2
  rw [e, ht]; ring

/-- Pairwise congruent naturals in `[m, M]`. -/
theorem spread {F : Finset ℕ} {D m M : ℕ} (hD : 0 < D) (hF : F.Nonempty)
    (hb : ∀ x ∈ F, m ≤ x ∧ x ≤ M) (hc : ∀ x ∈ F, ∀ y ∈ F, (D : ℤ) ∣ (x : ℤ) - y) :
    (F.card - 1) * D + m ≤ M := by
  set a := F.min' hF with ha
  have haF : a ∈ F := F.min'_mem hF
  have key : ∀ x ∈ F, ∃ q, x = a + D * q := by
    intro x hx
    have hle : a ≤ x := F.min'_le x hx
    have hd := hc x hx a haF
    rw [← Nat.cast_sub hle, Int.natCast_dvd_natCast] at hd
    obtain ⟨q, hq⟩ := hd
    exact ⟨q, by omega⟩
  have hsub : F ⊆ (Finset.range ((M - a) / D + 1)).image (fun q => a + D * q) := by
    intro x hx
    obtain ⟨q, rfl⟩ := key x hx
    refine Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr ?_, rfl⟩
    have := (hb _ hx).2
    refine Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hD).mpr ?_)
    rw [mul_comm]; omega
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at hcard
  have h1 : (F.card - 1) * D ≤ (M - a) / D * D := Nat.mul_le_mul_right D (Nat.sub_le_of_le_add hcard)
  have h2 := Nat.div_mul_le_self (M - a) D
  have h3 := hb a haF
  omega

/-- **Recurrence bound.** `I` is a set of dates with distinct states, all reading the same
block of length `L` with `k` odd letters; the orbit stays in `[m, M]` at the entrances and
exits. Then `(|I| - 1) · max (2^L) (3^k) ≤ M - m`. -/
theorem recurrence_bound {n L k m M : ℕ} {I : Finset ℕ} (hI : I.Nonempty)
    (hinj : ∀ i ∈ I, ∀ j ∈ I, shortcutStep^[i] n = shortcutStep^[j] n → i = j)
    (hs : ∀ i ∈ I, ∀ j ∈ I, SameBlock L (shortcutStep^[i] n) (shortcutStep^[j] n))
    (hk : ∀ i ∈ I, oddCount L (shortcutStep^[i] n) = k)
    (h0 : ∀ i ∈ I, m ≤ shortcutStep^[i] n ∧ shortcutStep^[i] n ≤ M)
    (h1 : ∀ i ∈ I, m ≤ shortcutStep^[L + i] n ∧ shortcutStep^[L + i] n ≤ M) :
    (I.card - 1) * max (2 ^ L) (3 ^ k) + m ≤ M := by
  have a : (I.card - 1) * 2 ^ L + m ≤ M := by
    have hc : (I.image (fun i => shortcutStep^[i] n)).card = I.card :=
      Finset.card_image_of_injOn (fun i hi j hj h => hinj i hi j hj h)
    rw [← hc]
    refine spread (by positivity) (hI.image _) ?_ ?_
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact h0 i hi
    · intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨t, ht, -⟩ := common_quotient (hs i hi j hj)
      exact ⟨t, by rw [ht]; push_cast; ring⟩
  have b : (I.card - 1) * 3 ^ k + m ≤ M := by
    have hc : (I.image (fun i => shortcutStep^[L + i] n)).card = I.card := by
      refine Finset.card_image_of_injOn (fun i hi j hj h => hinj i hi j hj ?_)
      obtain ⟨t, ht, hu⟩ := common_quotient (hs i hi j hj)
      simp only [iterate_add_apply] at h
      rw [h, sub_self] at hu
      have h3 : (3 : ℤ) ^ oddCount L (shortcutStep^[i] n) ≠ 0 := by positivity
      have t0 : t = 0 := by
        rcases mul_eq_zero.mp hu.symm with h | h
        · exact absurd h h3
        · exact h
      rw [t0, mul_zero, sub_eq_zero] at ht
      exact_mod_cast ht
    rw [← hc]
    refine spread (by positivity) (hI.image _) ?_ ?_
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact h1 i hi
    · intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨t, -, hu⟩ := common_quotient (hs i hi j hj)
      rw [hk i hi] at hu
      refine ⟨t, ?_⟩
      simp only [iterate_add_apply]
      rw [hu]; push_cast; ring
  rcases max_cases (2 ^ L) (3 ^ k) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption

/-- Two dates with different states in `[m, M]` cannot share a block with `M < m + 2^L`. -/
theorem state_eq_of_long_block {L x y m M : ℕ} (h : SameBlock L x y)
    (hx : m ≤ x ∧ x ≤ M) (hy : m ≤ y ∧ y ≤ M) (hL : M < m + 2 ^ L) : x = y := by
  obtain ⟨t, ht, -⟩ := common_quotient h
  have hz : (x : ℤ) - y = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd ⟨t, ht⟩ ?_
    have : (M : ℤ) < m + 2 ^ L := by exact_mod_cast hL
    rw [abs_lt]; omega
  omega

/-- A block `Y` of length `p` read `d+1` times in a row from `x` is an overlap of length
`d p`; if the orbit does not close after `p`, then `m + max (2^(dp)) (3^k) ≤ M`, `k` the odd
letters in the first `d p` steps. No return structure of the word is used. -/
theorem power_bound {x p d m M : ℕ} (hne : shortcutStep^[p] x ≠ x)
    (hs : SameBlock (d * p) x (shortcutStep^[p] x))
    (hb : ∀ i, m ≤ shortcutStep^[i] x ∧ shortcutStep^[i] x ≤ M) :
    m + max (2 ^ (d * p)) (3 ^ oddCount (d * p) x) ≤ M := by
  have hp : p ≠ 0 := by rintro rfl; exact hne rfl
  have symm : SameBlock (d * p) (shortcutStep^[p] x) x := fun i hi => (hs i hi).symm
  have r := recurrence_bound (n := x) (L := d * p) (k := oddCount (d * p) x) (m := m) (M := M)
    (I := {0, p}) (by simp) ?_ ?_ ?_ (fun i _ => hb i) (fun i _ => hb _)
  · rw [Finset.card_pair (Ne.symm hp)] at r
    omega
  · intro i hi j hj h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · rfl
    · exact absurd h.symm hne
    · exact absurd h hne
    · rfl
  · intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact fun _ _ => rfl
    · exact hs
    · exact symm
    · exact fun _ _ => rfl
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · rfl
    · exact (transport _ _ _ hs).1.symm

end CollatzConjecture.BlockRecurrence
