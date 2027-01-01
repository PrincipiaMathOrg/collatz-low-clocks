import Mathlib
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.TerrasBadCount
import Collatz.Community.Ledger.EscapingStart
import Collatz.Community.Ledger.StoppingTimeDensity

/-! # Escaping starts are few: a power saving

`T = shortcutStep`. An escaping start (`EscapingStart.Escaping`) is a positive `n` with
`n < T^k n` for all `k > 0`; one exists iff the open step `NoDivergentOrbit` fails.
`EscapingStart.not_escaping_density_one` shows that escaping starts have density zero. This file
makes the bound quantitative.

* `oddCount_eq_sum`, `iterate_mod_two_add`, `oddCount_add`, `oddCount_mod`: the number of odd
  steps among the first `k` depends only on `n mod 2^k`;
* `escaping_mod_mem_bad`: an escaping start `n ≥ 3^k` lies in a residue class mod `2^k` whose
  first `k` steps do not contract (`2^k ≤ 3^e`), one of Terras's bad classes
  (`TerrasBadCount`);
* `card_filter_mod_le`: at most `|B| (N / M + 1)` numbers below `N` have residue mod `M` in `B`;
* `card_escaping_le`: `#{n < N escaping} ≤ 3^k + |bad_k| (N / 2^k + 1)`;
* `card_escaping_six_pow`: `#{n < 6^k escaping}^8 · 1944^k ≤ 3^8 · (6561 · 390625)^k`;
* `card_nonStopping_six_pow`: the same bound for the larger set of starts with infinite stopping
  time (`NonStopping n`: `n ≤ T^j n` for all `j`); `card_le_of_mem_bad`,
  `card_six_pow_of_mem_bad` are the general forms for any set confined to the bad classes;
* `collatz_iff_stopping`: the conjecture holds iff no `n ≥ 2` has infinite stopping time.

Since `6561 · 390625 / 1944 < 6^8`, the last bound says that the escaping starts below `N = 6^k`
number at most `3 N^(1-δ)` with `δ = log(6^8 · 1944 / (6561 · 390625)) / (8 log 6) > 0.016`.
This is a counting statement; it does not exclude an escaping start. -/

namespace CollatzConjecture.EscapingCount

open CollatzConjecture Finset

/-! ## Odd counts are determined modulo `2^k` -/

theorem oddCount_eq_sum (k n : ℕ) :
    shortcutOddCount k n = ∑ i ∈ range k, shortcutStep^[i] n % 2 := by
  induction k with
  | zero =>
    rw [Finset.sum_range_zero]
    all_goals rfl
  | succ k ih => rw [shortcutOddCount_succ_last, ih, Finset.sum_range_succ]

theorem iterate_mod_two_add (k r t : ℕ) {i : ℕ} (hi : i < k) :
    shortcutStep^[i] (r + 2 ^ k * t) % 2 = shortcutStep^[i] r % 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = i + 1 + j := ⟨k - i - 1, by omega⟩
  have e : 2 ^ (i + 1 + j) * t = 2 ^ i * (2 * (2 ^ j * t)) := by ring
  have e2 : 3 ^ shortcutOddCount i r * (2 * (2 ^ j * t)) =
      2 * (3 ^ shortcutOddCount i r * (2 ^ j * t)) := by ring
  rw [e, shortcutIterate_add_two_pow_mul i r (2 * (2 ^ j * t)), e2]
  omega

theorem oddCount_add (k r t : ℕ) : shortcutOddCount k (r + 2 ^ k * t) = shortcutOddCount k r := by
  rw [oddCount_eq_sum, oddCount_eq_sum]
  exact Finset.sum_congr rfl fun i hi => iterate_mod_two_add k r t (Finset.mem_range.1 hi)

theorem oddCount_mod (k n : ℕ) : shortcutOddCount k (n % 2 ^ k) = shortcutOddCount k n := by
  have h := oddCount_add k (n % 2 ^ k) (n / 2 ^ k)
  rw [Nat.mod_add_div] at h
  exact h.symm

/-! ## Escaping starts lie in bad classes -/

/-- Terras's bad residues at level `k`: the first `k` steps do not contract. -/
def bad (k : ℕ) : Finset ℕ :=
  (range (2 ^ k)).filter (fun n => 2 ^ k ≤ 3 ^ TerrasBadCount.odd k n)

theorem bad_count (k : ℕ) : (bad k).card ^ 8 * 1944 ^ k ≤ 390625 ^ k :=
  TerrasBadCount.bad_count k

theorem escaping_mod_mem_bad {k n : ℕ} (hk : 1 ≤ k) (h : EscapingStart.Escaping n)
    (hn : 3 ^ k ≤ n) : n % 2 ^ k ∈ bad k := by
  unfold bad
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_range.2 (Nat.mod_lt _ (by positivity)), ?_⟩
  show 2 ^ k ≤ 3 ^ (∑ i ∈ range k, shortcutStep^[i] (n % 2 ^ k) % 2)
  rw [← oddCount_eq_sum, oddCount_mod]
  exact (h.slope_gt hk hn).le

/-! ## Counting -/

/-- At most `|B| (N / M + 1)` numbers below `N` have their residue mod `M` in `B`. -/
theorem card_filter_mod_le (M N : ℕ) (B : Finset ℕ) :
    ((range N).filter (fun n => n % M ∈ B)).card ≤ B.card * (N / M + 1) := by
  have hsub : (range N).filter (fun n => n % M ∈ B) ⊆
      (B ×ˢ range (N / M + 1)).image (fun p => p.1 + M * p.2) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_image]
    have hlt := Finset.mem_range.1 hn.1
    refine ⟨(n % M, n / M), Finset.mem_product.2 ⟨hn.2, Finset.mem_range.2 ?_⟩,
      Nat.mod_add_div n M⟩
    have hle : n ≤ N := hlt.le
    first
      | exact Nat.lt_succ_of_le (Nat.div_le_div_right hle)
      | exact Nat.lt_succ_of_le (by gcongr)
  calc ((range N).filter (fun n => n % M ∈ B)).card
      ≤ ((B ×ˢ range (N / M + 1)).image (fun p => p.1 + M * p.2)).card := Finset.card_le_card hsub
    _ ≤ (B ×ˢ range (N / M + 1)).card := Finset.card_image_le
    _ = B.card * (N / M + 1) := by rw [Finset.card_product, Finset.card_range]

open Classical in
/-- Any set of starts `n ≥ 3^k` confined to the bad classes mod `2^k` has at most
`3^k + |bad_k| (N / 2^k + 1)` elements below `N`. -/
theorem card_le_of_mem_bad (P : ℕ → Prop) (k N : ℕ)
    (hP : ∀ n, P n → 3 ^ k ≤ n → n % 2 ^ k ∈ bad k) :
    ((range N).filter P).card ≤ 3 ^ k + (bad k).card * (N / 2 ^ k + 1) := by
  have hsub : (range N).filter P ⊆
      range (3 ^ k) ∪ (range N).filter (fun n => n % 2 ^ k ∈ bad k) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rcases Nat.lt_or_ge n (3 ^ k) with h3 | h3
    · exact Finset.mem_union_left _ (Finset.mem_range.2 h3)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hn.1, hP n hn.2 h3⟩)
  calc ((range N).filter P).card
      ≤ (range (3 ^ k) ∪ (range N).filter (fun n => n % 2 ^ k ∈ bad k)).card :=
        Finset.card_le_card hsub
    _ ≤ (range (3 ^ k)).card + ((range N).filter (fun n => n % 2 ^ k ∈ bad k)).card :=
        Finset.card_union_le _ _
    _ ≤ 3 ^ k + (bad k).card * (N / 2 ^ k + 1) := by
        rw [Finset.card_range]
        exact Nat.add_le_add_left (card_filter_mod_le _ _ _) _

open Classical in
/-- The same below `6^k`, in the power-saving form. -/
theorem card_six_pow_of_mem_bad (P : ℕ → Prop) (k : ℕ)
    (hP : ∀ n, P n → 3 ^ k ≤ n → n % 2 ^ k ∈ bad k) :
    ((range (6 ^ k)).filter P).card ^ 8 * 1944 ^ k ≤ 3 ^ 8 * (6561 * 390625) ^ k := by
  set A := ((range (6 ^ k)).filter P).card with hA
  set b := (bad k).card with hb
  have hdiv : 6 ^ k / 2 ^ k = 3 ^ k := by
    have e : 6 ^ k = 2 ^ k * 3 ^ k := by
      rw [← mul_pow]
      all_goals norm_num
    rw [e, Nat.mul_div_cancel_left _ (by positivity)]
  have h1 : A ≤ 3 ^ k + b * (3 ^ k + 1) := by
    have h := card_le_of_mem_bad P k (6 ^ k) hP
    rw [hdiv] at h
    exact h
  have h3 : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have h6 : b ≤ b * 3 ^ k := Nat.le_mul_of_pos_right _ h3
  have h2 : A ≤ 3 ^ k * (1 + 2 * b) := by nlinarith [h6]
  have hbc : b ^ 8 * 1944 ^ k ≤ 390625 ^ k := bad_count k
  have key : (1 + 2 * b) ^ 8 * 1944 ^ k ≤ 3 ^ 8 * 390625 ^ k := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0]
      have h4 : 1944 ^ k ≤ 390625 ^ k := Nat.pow_le_pow_left (by norm_num) k
      calc (1 + 2 * 0) ^ 8 * 1944 ^ k = 1944 ^ k := by ring
        _ ≤ 390625 ^ k := h4
        _ ≤ 3 ^ 8 * 390625 ^ k := Nat.le_mul_of_pos_left _ (by norm_num)
    · have h5 : (1 + 2 * b) ^ 8 ≤ (3 * b) ^ 8 := Nat.pow_le_pow_left (by omega) 8
      calc (1 + 2 * b) ^ 8 * 1944 ^ k ≤ (3 * b) ^ 8 * 1944 ^ k := Nat.mul_le_mul_right _ h5
        _ = 3 ^ 8 * (b ^ 8 * 1944 ^ k) := by ring
        _ ≤ 3 ^ 8 * 390625 ^ k := Nat.mul_le_mul_left _ hbc
  have hA8 : A ^ 8 ≤ (3 ^ k) ^ 8 * (1 + 2 * b) ^ 8 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left h2 8
  calc A ^ 8 * 1944 ^ k ≤ (3 ^ k) ^ 8 * (1 + 2 * b) ^ 8 * 1944 ^ k :=
        Nat.mul_le_mul_right _ hA8
    _ = (3 ^ k) ^ 8 * ((1 + 2 * b) ^ 8 * 1944 ^ k) := by ring
    _ ≤ (3 ^ k) ^ 8 * (3 ^ 8 * 390625 ^ k) := Nat.mul_le_mul_left _ key
    _ = 3 ^ 8 * (6561 * 390625) ^ k := by
        have e3 : (3 ^ k) ^ 8 = 6561 ^ k := by
          rw [← pow_mul, mul_comm, pow_mul]
          all_goals norm_num
        rw [e3, mul_pow]
        ring

open Classical in
/-- The escaping starts below `N`: at most `3^k + |bad_k| (N / 2^k + 1)`. -/
theorem card_escaping_le (k N : ℕ) (hk : 1 ≤ k) :
    ((range N).filter (fun n => EscapingStart.Escaping n)).card ≤
      3 ^ k + (bad k).card * (N / 2 ^ k + 1) :=
  card_le_of_mem_bad _ k N fun _ h hn => escaping_mod_mem_bad hk h hn

open Classical in
/-- **Power saving.** `#{n < 6^k escaping}^8 · 1944^k ≤ 3^8 · (6561 · 390625)^k`. -/
theorem card_escaping_six_pow (k : ℕ) (hk : 1 ≤ k) :
    ((range (6 ^ k)).filter (fun n => EscapingStart.Escaping n)).card ^ 8 * 1944 ^ k ≤
      3 ^ 8 * (6561 * 390625) ^ k :=
  card_six_pow_of_mem_bad _ k fun _ h hn => escaping_mod_mem_bad hk h hn

/-! ## Starts with infinite stopping time -/

/-- `n` has infinite stopping time: no iterate is below `n`. -/
def NonStopping (n : ℕ) : Prop := ∀ k, n ≤ shortcutStep^[k] n

theorem nonStopping_of_escaping {n : ℕ} (h : EscapingStart.Escaping n) : NonStopping n := by
  intro k
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · rw [h0]
    exact le_refl n
  · exact (h.lt_iterate h0).le

theorem nonStopping_mod_mem_bad {k n : ℕ} (hk : 1 ≤ k) (h : NonStopping n) (hn : 3 ^ k ≤ n) :
    n % 2 ^ k ∈ bad k := by
  unfold bad
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_range.2 (Nat.mod_lt _ (by positivity)), ?_⟩
  show 2 ^ k ≤ 3 ^ (∑ i ∈ range k, shortcutStep^[i] (n % 2 ^ k) % 2)
  rw [← oddCount_eq_sum, oddCount_mod]
  exact ((StoppingTimeDensity.le_iterate_iff hk hn).1 (h k)).le

open Classical in
/-- **Power saving for infinite stopping time.**
`#{n < 6^k : n ≤ T^j n for all j}^8 · 1944^k ≤ 3^8 · (6561 · 390625)^k`. -/
theorem card_nonStopping_six_pow (k : ℕ) (hk : 1 ≤ k) :
    ((range (6 ^ k)).filter (fun n => NonStopping n)).card ^ 8 * 1944 ^ k ≤
      3 ^ 8 * (6561 * 390625) ^ k :=
  card_six_pow_of_mem_bad _ k fun _ h hn => nonStopping_mod_mem_bad hk h hn

/-- The 3x + 1 conjecture says exactly that every `n ≥ 2` has a finite stopping time. -/
theorem collatz_iff_stopping :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔ ∀ n : ℕ, 2 ≤ n → ¬NonStopping n := by
  constructor
  · intro H n hn hns
    obtain ⟨k, hk⟩ := (reachesOne_iff_shortcut n).1 (H n (by omega))
    have h1 := hns k
    omega
  · intro H n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases Nat.lt_or_ge n 2 with h1 | h2
      · obtain rfl : n = 1 := by omega
        exact reachesOne_one
      · have hns := H n h2
        unfold NonStopping at hns
        push Not at hns
        obtain ⟨k, hk⟩ := hns
        have hR := ih (shortcutStep^[k] n) hk (shortcutIterate_pos hn k)
        obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut _).1 hR
        refine (reachesOne_iff_shortcut n).2 ⟨j + k, ?_⟩
        rw [Function.iterate_add_apply shortcutStep j k n]
        exact hj

end CollatzConjecture.EscapingCount
