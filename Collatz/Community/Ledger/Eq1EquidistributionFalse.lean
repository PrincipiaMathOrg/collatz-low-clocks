import Mathlib

/-!
EQ1 equidistribution-false exact counting core.

Exact finite facts: the number of odd-position sets of size `13` in a
length-`20` word is `C(20,13) = 77520`, with density `13/20 = 0.65`.
Pigeonhole: a map from `1062882` words onto a support of `44802`
values has a fiber of size at least `24` (since `23 * 44802 < 1062882`),
so a claimed maximum fiber of `12` is impossible under those
total/support hypotheses.  Suffix representability: every integer in
`[0, 2^n)` is a sum of distinct powers `2^i`, `i < n`, hence suffix
sums hit consecutive values.

The identification of the word map, its support/total counts, the
`K_L` convention and any entropy/mu values are caller hypotheses,
not proved here.  Neither open Collatz step is discharged.
-/

namespace CollatzConjecture.Eq1EquidistributionFalse

open Finset

/-- Odd sets of size 13 in length 20: exact count. -/
theorem choose_20_13 : Nat.choose 20 13 = 77520 := by decide

/-- Density `13/20` clears the stated `0.6310` threshold. -/
theorem rho_13_20 : (6310 : ℚ) / 10000 ≤ 13 / 20 := by norm_num

/-- Card of 13-subsets of a 20-set. -/
theorem card_powersetCard_20_13 :
    (Finset.powersetCard 13 (Finset.range 20)).card = 77520 := by
  rw [Finset.card_powersetCard, Finset.card_range]
  decide

/-- Pigeonhole arithmetic: `23` per support value cannot cover the
stated total. -/
theorem support_arithmetic : 23 * 44802 < 1062882 ∧ 12 * 44802 < 1062882 := by
  constructor <;> norm_num

/-- Equidistribution false: any map from a finset of card `1062882`
into a finset of card `44802` has a fiber of card at least `24`;
in particular maximum fiber `12` is impossible. -/
theorem fiber_at_least_24 {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β)
    (hs : s.card = 1062882) (ht : t.card = 44802)
    (hf : ∀ x ∈ s, f x ∈ t) :
    ∃ y ∈ t, 24 ≤ (s.filter (fun x => f x = y)).card := by
  by_contra h
  push Not at h
  have hsum : s.card = ∑ y ∈ t, (s.filter (fun x => f x = y)).card :=
    Finset.card_eq_sum_card_fiberwise hf
  have hle : ∑ y ∈ t, (s.filter (fun x => f x = y)).card
      ≤ ∑ _y ∈ t, 23 := by
    apply Finset.sum_le_sum
    intro y hy
    have := h y hy
    omega
  simp only [Finset.sum_const, smul_eq_mul] at hle
  rw [hs] at hsum
  rw [ht] at hle
  omega

/-- General form: maximum fiber `m` forces `total ≤ m * support`. -/
theorem total_le_max_fiber_mul_support {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (m : ℕ)
    (hf : ∀ x ∈ s, f x ∈ t)
    (hm : ∀ y ∈ t, (s.filter (fun x => f x = y)).card ≤ m) :
    s.card ≤ m * t.card := by
  have hsum : s.card = ∑ y ∈ t, (s.filter (fun x => f x = y)).card :=
    Finset.card_eq_sum_card_fiberwise hf
  have hle : ∑ y ∈ t, (s.filter (fun x => f x = y)).card
      ≤ ∑ _y ∈ t, m := Finset.sum_le_sum hm
  simp only [Finset.sum_const, smul_eq_mul] at hle
  rw [mul_comm] at hle
  omega

/-- Suffix representability, consecutive: every `k < 2^n` is the sum
of a subfamily of `{2^i : i < n}`. -/
theorem suffix_representable (n k : ℕ) (hk : k < 2 ^ n) :
    ∃ s : Finset ℕ, s ⊆ Finset.range n ∧ ∑ i ∈ s, 2 ^ i = k := by
  induction n generalizing k with
  | zero =>
      interval_cases k
      exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
      by_cases h : k < 2 ^ n
      · obtain ⟨s, hs, hsum⟩ := ih k h
        exact ⟨s, hs.trans (by
          intro x hx
          simp only [Finset.mem_range] at hx ⊢
          omega), hsum⟩
      · obtain ⟨s, hs, hsum⟩ := ih (k - 2 ^ n) (by
          have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
          omega)
        refine ⟨insert n s, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_range] at hx ⊢
          rcases hx with rfl | hx
          · omega
          · have := hs hx
            simp only [Finset.mem_range] at this
            omega
        · have hnotin : n ∉ s := by
            intro hn
            have := hs hn
            simp only [Finset.mem_range] at this
            omega
          rw [Finset.sum_insert hnotin, hsum]
          omega

/-- Concentration arithmetic at `L = 24`: `C(24,12)` exact, and the
stated hit count `54` exceeds half of `100` (mu `0.656` scale check
as pure arithmetic on stated numerals). -/
theorem l24_arithmetic :
    Nat.choose 24 12 = 2704156 ∧ (656 : ℚ) / 1000 > 1 / 2
      ∧ (468 : ℚ) / 1000 < 1 / 2 := by
  refine ⟨by decide, by norm_num, by norm_num⟩

end CollatzConjecture.Eq1EquidistributionFalse
