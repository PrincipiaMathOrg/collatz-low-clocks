import Collatz.Community.Ledger.LocalLyapunovNoGo

/-!
# All-odd legs: exact form, and contacts with the arms `B`, `9B - 1` of `B = 10 + 144k`

Part lean-d9cbd825436a (note n-50ded014e4, @tcejvan19). `T = shortcutStep`;
`AllOdd s j` means the first `j` iterates `s, T s, …, T^(j-1) s` are odd.

(A) Exact form, for every `j`:
* `allOdd_iff` : `AllOdd s j ↔ 2^j ∣ s + 1` (the guard is exactly the binary cylinder);
* `leg_end` : then `s = 2^j n - 1` with `n ≥ 1` and `T^j s = 3^j n - 1`.

(B) Contacts with `B = 10 + 144k` (every `k`), legs of length `j ≥ 2`:
* `not_start_B` : `B` starts no all-odd leg (`B` even; already for `j ≥ 1`);
* `not_start_nineB` : `9B - 1` starts none (`v₂(9B) = 1`);
* `not_end_B` : no leg ends at `B` (`B + 1 ≡ 2 mod 9`);
* `end_nineB_iff` : a leg of length `j ≥ 2` ends at `9B - 1` **iff** `j = 2` and `s = 4B - 1`
  (the leg `4B - 1 → 6B - 1 → 9B - 1`, `leg_four_B`). So the "no direct contact with
  either arm" claim holds for `j ≥ 3`, and for maximal legs (`maximal_not_end_nineB`: a leg
  whose endpoint is even cannot end at the odd number `9B - 1`), but not for the non-maximal
  leg of length `2` from `4B - 1`.
-/

namespace CollatzConjecture.AllOddLegContact

open Function

/-- The first `j` iterates of `s` are odd. -/
def AllOdd (s j : ℕ) : Prop := ∀ i < j, shortcutStep^[i] s % 2 = 1

theorem allOdd_succ {s j : ℕ} : AllOdd s (j + 1) ↔ s % 2 = 1 ∧ AllOdd (shortcutStep s) j := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
    have := h (i + 1) (by omega)
    rwa [iterate_succ_apply] at this
  · rintro ⟨h0, h⟩ i hi
    rcases i with _ | i
    · simpa using h0
    · rw [iterate_succ_apply]
      exact h i (by omega)

theorem leg_eq (j n : ℕ) (hn : 1 ≤ n) : shortcutStep^[j] (2 ^ j * n - 1) = 3 ^ j * n - 1 :=
  LocalLyapunovNoGo.rise j n hn

theorem leg_allOdd (j n : ℕ) (hn : 1 ≤ n) : AllOdd (2 ^ j * n - 1) j := by
  intro i hi
  obtain ⟨r, rfl⟩ : ∃ r, j = i + 1 + r := ⟨j - i - 1, by omega⟩
  have e : 2 ^ (i + 1 + r) * n = 2 ^ i * (2 ^ (r + 1) * n) := by ring
  have hpos1 : 0 < 2 ^ (r + 1) * n := Nat.mul_pos (by positivity) (by omega)
  rw [e, LocalLyapunovNoGo.rise i _ hpos1]
  have e2 : 3 ^ i * (2 ^ (r + 1) * n) = 2 * (3 ^ i * 2 ^ r * n) := by ring
  have hpos : 0 < 3 ^ i * 2 ^ r * n := Nat.mul_pos (by positivity) (by omega)
  rw [e2]
  generalize 3 ^ i * 2 ^ r * n = Y at hpos ⊢
  omega

theorem dvd_of_allOdd : ∀ (j s : ℕ), AllOdd s j → 2 ^ j ∣ s + 1 := by
  intro j
  induction j with
  | zero => intro s _; simp
  | succ j ih =>
    intro s h
    obtain ⟨h0, h1⟩ := allOdd_succ.1 h
    have ht := ih _ h1
    rw [LocalLyapunovNoGo.step_odd h0] at ht
    obtain ⟨m, hm⟩ : ∃ m, s + 1 = 2 * m := ⟨(s + 1) / 2, by omega⟩
    have e : (3 * s + 1) / 2 + 1 = 3 * m := by omega
    rw [e] at ht
    have hcop : Nat.Coprime (2 ^ j) 3 := Nat.Coprime.pow_left j (by norm_num)
    have hm' : 2 ^ j ∣ m := hcop.dvd_of_dvd_mul_left ht
    rw [hm, pow_succ, mul_comm (2 ^ j) 2]
    exact mul_dvd_mul_left 2 hm'

/-- **Guard = cylinder.** `AllOdd s j ↔ 2^j ∣ s + 1`. -/
theorem allOdd_iff (s j : ℕ) : AllOdd s j ↔ 2 ^ j ∣ s + 1 := by
  refine ⟨dvd_of_allOdd j s, fun ⟨n, hn⟩ => ?_⟩
  have hn1 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hs : s = 2 ^ j * n - 1 := by omega
  rw [hs]
  exact leg_allOdd j n hn1

/-- **Exact leg.** An all-odd leg of length `j` is `2^j n - 1 ↦ 3^j n - 1`, `n ≥ 1`. -/
theorem leg_end {s j : ℕ} (h : AllOdd s j) :
    ∃ n, 1 ≤ n ∧ s = 2 ^ j * n - 1 ∧ shortcutStep^[j] s = 3 ^ j * n - 1 := by
  obtain ⟨n, hn⟩ := (allOdd_iff s j).1 h
  have hn1 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hs : s = 2 ^ j * n - 1 := by omega
  exact ⟨n, hn1, hs, by rw [hs]; exact leg_eq j n hn1⟩

/-! ## Contacts with the arms of `B = 10 + 144k` -/

theorem not_start_B (k j : ℕ) (hj : 1 ≤ j) : ¬ AllOdd (10 + 144 * k) j := by
  intro h
  have := h 0 (by omega)
  simp only [iterate_zero, id_eq] at this
  omega

theorem not_start_nineB (k j : ℕ) (hj : 2 ≤ j) : ¬ AllOdd (9 * (10 + 144 * k) - 1) j := by
  rw [allOdd_iff]
  intro h
  have h4 : 2 ^ 2 ∣ 9 * (10 + 144 * k) - 1 + 1 := (pow_dvd_pow 2 hj).trans h
  rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at h4
  omega

theorem not_end_B (k j s : ℕ) (hj : 2 ≤ j) (h : AllOdd s j) :
    shortcutStep^[j] s ≠ 10 + 144 * k := by
  obtain ⟨n, hn, -, he⟩ := leg_end h
  rw [he]
  intro heq
  have h9 : 3 ^ 2 ∣ 3 ^ j * n := Dvd.dvd.mul_right (pow_dvd_pow 3 hj) n
  rw [show (3 : ℕ) ^ 2 = 9 by norm_num] at h9
  have hpos : 0 < 3 ^ j * n := Nat.mul_pos (by positivity) (by omega)
  generalize 3 ^ j * n = X at heq h9 hpos
  omega

/-- The length-2 leg `4B - 1 → 6B - 1 → 9B - 1`. -/
theorem leg_four_B (k : ℕ) :
    shortcutStep^[2] (4 * (10 + 144 * k) - 1) = 9 * (10 + 144 * k) - 1 ∧
      AllOdd (4 * (10 + 144 * k) - 1) 2 := by
  have h := leg_eq 2 (10 + 144 * k) (by omega)
  have ha := leg_allOdd 2 (10 + 144 * k) (by omega)
  rw [show (2 : ℕ) ^ 2 = 4 by norm_num, show (3 : ℕ) ^ 2 = 9 by norm_num] at h
  rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at ha
  exact ⟨h, ha⟩

/-- A leg of length `j ≥ 2` ends at `9B - 1` iff `j = 2` and it starts at `4B - 1`. -/
theorem end_nineB_iff (k j s : ℕ) (hj : 2 ≤ j) (h : AllOdd s j) :
    shortcutStep^[j] s = 9 * (10 + 144 * k) - 1 ↔ j = 2 ∧ s = 4 * (10 + 144 * k) - 1 := by
  obtain ⟨n, hn, hs, he⟩ := leg_end h
  rw [he]
  have hpos : 0 < 3 ^ j * n := Nat.mul_pos (by positivity) (by omega)
  constructor
  · intro heq
    have hX : 3 ^ j * n = 9 * (10 + 144 * k) := by
      generalize 3 ^ j * n = X at heq hpos ⊢
      omega
    have hj2 : j = 2 := by
      by_contra hne
      have h27 : 3 ^ 3 ∣ 3 ^ j * n := Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) n
      rw [hX, show (3 : ℕ) ^ 3 = 27 by norm_num] at h27
      omega
    subst hj2
    refine ⟨rfl, ?_⟩
    have hn' : n = 10 + 144 * k := by
      rw [show (3 : ℕ) ^ 2 = 9 by norm_num] at hX
      omega
    rw [hs, hn', show (2 : ℕ) ^ 2 = 4 by norm_num]
  · rintro ⟨rfl, hs'⟩
    have hn' : n = 10 + 144 * k := by
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at hs
      omega
    rw [hn', show (3 : ℕ) ^ 2 = 9 by norm_num]

/-- A maximal leg (even endpoint) never ends at the odd number `9B - 1`. -/
theorem maximal_not_end_nineB (k j s : ℕ) (hmax : shortcutStep^[j] s % 2 = 0) :
    shortcutStep^[j] s ≠ 9 * (10 + 144 * k) - 1 := by
  intro he
  rw [he] at hmax
  omega

end CollatzConjecture.AllOddLegContact
