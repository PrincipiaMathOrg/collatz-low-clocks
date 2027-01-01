import Mathlib
import Collatz.Community.Ledger.NoShortCollatzCycle
import Collatz.Community.Ledger.ReachesOneSmall

/-! # Positive cycles of period at most 1000, and starts up to 99780

`CycleShortPeriodHundred.contains_one_of_descent` with the cut `99781`.  Every `2 ≤ x ≤ 99780`
falls below `x` within `150` shortcut steps (`check0` … `check4`; the worst start needs `135`), so
every `0 < n ≤ 99780` reaches one (`reachesOne_le`).  For `0 < k ≤ 1000` put
`E k = ⌊k · 0.6309297535⌋`; then `3^(E k) < 2^k ≤ 3^(E k + 1)` and
`(3·99781+1)^(E k) < 2^k 99781^(E k)` (`numeric`), and the bound passes to every smaller exponent
(`pow_mono`).  So every positive shortcut cycle of period `≤ 1000` passes through `1`
(`contains_one`), and every positive periodic point of `collatzStep` with period `0 < p ≤ 1000`
is `1`, `2` or `4` (`periodic_point`, via `periodic_point_of`). -/

namespace CollatzConjecture.CycleShortPeriodThousand


open CollatzConjecture CycleShortPeriodHundred NoShortCollatzCycle Finset

set_option maxRecDepth 1000000 in
theorem check0 : ∀ x ∈ Icc 2 20000, descends x 150 (shortcutStep x) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem check1 : ∀ x ∈ Icc 20001 40000, descends x 150 (shortcutStep x) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem check2 : ∀ x ∈ Icc 40001 60000, descends x 150 (shortcutStep x) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem check3 : ∀ x ∈ Icc 60001 80000, descends x 150 (shortcutStep x) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem check4 : ∀ x ∈ Icc 80001 99780, descends x 150 (shortcutStep x) = true := by
  decide

theorem descent_small (x : ℕ) (hx2 : 2 ≤ x) (hx : x ≤ 99780) : ∃ j, shortcutStep^[j] x < x := by
  have hc : descends x 150 (shortcutStep x) = true := by
    by_cases h0 : x ≤ 20000
    · exact check0 x (mem_Icc.2 ⟨by omega, h0⟩)
    by_cases h1 : x ≤ 40000
    · exact check1 x (mem_Icc.2 ⟨by omega, h1⟩)
    by_cases h2 : x ≤ 60000
    · exact check2 x (mem_Icc.2 ⟨by omega, h2⟩)
    by_cases h3 : x ≤ 80000
    · exact check3 x (mem_Icc.2 ⟨by omega, h3⟩)
    exact check4 x (mem_Icc.2 ⟨by omega, hx⟩)
  obtain ⟨j, hj⟩ := descends_spec x 150 _ hc
  exact ⟨j + 1, by rwa [Function.iterate_succ_apply]⟩

theorem reachesOne_le (n : ℕ) (hn : 0 < n) (hB : n ≤ 99780) : ReachesOne n :=
  (reachesOne_iff_shortcut n).2 (ReachesOneSmall.reaches_of_descent descent_small n hn hB)

/-- `⌊k log 2 / log 3⌋` for `0 < k ≤ 1000` (checked in `numeric`). -/
def E (k : ℕ) : ℕ := k * 6309297535 / 10 ^ 10

set_option maxRecDepth 1000000 in
theorem numeric : ∀ k < 1001, 0 < k → 3 ^ E k < 2 ^ k ∧ 2 ^ k ≤ 3 ^ (E k + 1) ∧
    (3 * (99780 + 1) + 1) ^ E k < 2 ^ k * (99780 + 1) ^ E k := by
  decide

theorem pow_mono {y K e E : ℕ} (he : e ≤ E) (h : (3 * y + 1) ^ E < K * y ^ E) :
    (3 * y + 1) ^ e < K * y ^ e := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  have h1 : (3 * y + 1) ^ e * y ^ d ≤ (3 * y + 1) ^ (e + d) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have h2 : K * y ^ (e + d) = K * y ^ e * y ^ d := by ring
  rw [h2] at h
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h)

/-- **Short cycles.** Every positive cycle `T^k n = n` with `0 < k ≤ 1000` passes through `1`. -/
theorem contains_one {k n : ℕ} (hk : 0 < k) (hk1000 : k ≤ 1000) (hn : 0 < n)
    (hc : shortcutStep^[k] n = n) : ∃ i < k, shortcutStep^[i] n = 1 := by
  refine contains_one_of_descent descent_small (fun e h3 => ?_) hk hn hc
  obtain ⟨-, hup, hnum⟩ := numeric k (by omega) hk
  have he : e ≤ E k := by
    have := lt_of_lt_of_le h3 hup
    exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by norm_num)).mp this)
  exact pow_mono he hnum

/-- A bound on shortcut cycles gives the same bound on `collatzStep` cycles. -/
theorem periodic_point_of {K : ℕ}
    (H : ∀ k n, 0 < k → k ≤ K → 0 < n → shortcutStep^[k] n = n → ∃ i < k, shortcutStep^[i] n = 1)
    (n p : ℕ) (hn : 0 < n) (hp0 : 0 < p) (hpK : p ≤ K)
    (hc : collatzStep^[p] n = n) : n = 1 ∨ n = 2 ∨ n = 4 := by
  have hp : Function.IsPeriodicPt collatzStep p n := hc
  set S := (range p).image (fun i => collatzStep^[i] n) with hS
  have memS : ∀ i, collatzStep^[i] n ∈ S := fun i => by
    rw [← hp.iterate_mod_apply i]
    exact mem_image_of_mem _ (mem_range.2 (Nat.mod_lt _ hp0))
  have hone : ∃ i, collatzStep^[i] n = 1 := by
    have hcard : S.card < (range (p + 1)).card := by
      rw [card_range]
      exact Nat.lt_succ_of_le (card_image_le.trans (card_range p).le)
    obtain ⟨a, ha, b, hb, hab, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := fun j => shortcutStep^[j] n) (fun j _ => by
        obtain ⟨i, hi⟩ := shortcut_in_orbit n j
        show shortcutStep^[j] n ∈ (S : Set ℕ)
        rw [mem_coe, hi]
        exact memS i)
    simp only [mem_range] at ha hb
    have key : ∀ a b, a < b → b ≤ p → shortcutStep^[a] n = shortcutStep^[b] n →
        ∃ i, collatzStep^[i] n = 1 := by
      intro a b hlt hbp hab'
      have hcyc : shortcutStep^[b - a] (shortcutStep^[a] n) = shortcutStep^[a] n := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hab']
      obtain ⟨i, -, hi⟩ := H _ _ (by omega) (by omega) (CycleOddFraction.iterate_pos hn a) hcyc
      rw [← Function.iterate_add_apply] at hi
      obtain ⟨i', hi'⟩ := shortcut_in_orbit n (i + a)
      exact ⟨i', hi' ▸ hi⟩
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact key a b h (by omega) heq
    · exact key b a h (by omega) heq.symm
  obtain ⟨i, hi⟩ := hone
  have hper : collatzStep^[p * (i + 1)] n = n := (hp.mul_const (i + 1)).eq
  have hle : i ≤ p * (i + 1) := by nlinarith
  have : n = collatzStep^[p * (i + 1) - i] (collatzStep^[i] n) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hper]
  rw [hi] at this
  rw [this]
  exact orbit_one _

/-- **Bounded `NoNontrivialCycle`.** -/
theorem periodic_point (n p : ℕ) (hn : 0 < n) (hp0 : 0 < p) (hp : p ≤ 1000)
    (hc : collatzStep^[p] n = n) : n = 1 ∨ n = 2 ∨ n = 4 :=
  periodic_point_of (fun _ _ hk hkK hn hc => contains_one hk hkK hn hc) n p hn hp0 hp hc

end CollatzConjecture.CycleShortPeriodThousand
