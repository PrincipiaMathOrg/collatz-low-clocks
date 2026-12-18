import Collatz.Community.Ledger.TowerOriginalPriceDensity
import Collatz.Community.Ledger.TowerJumpIsCollatz

/-!
# An original-rank tower price is unpaid only if one of its three arms never reaches one

`TowerDyadicOriginalRank.Cash B s v` asks for one common clock at which the three arms
`3^(s+2)*v-1`, `3^(s+3)*v-1`, `3^(s+4)*v-1` are positive and cost less than `B/196609`.
The clock is unbounded, so the terminal cycle `1 → 2 → 1` is always an affordable endpoint
once `393218 < B`.

* `cash_of_reach`: for `393218 < B`, three convergent arms give `Cash B s v` (no parity, band,
  phase or wall hypothesis). `not_cash_arm` is the contrapositive: an unpaid price names an arm
  that never reaches one.
* `reach_of_lower_arm`: the lower arm of grade zero alone carries the whole conjecture: if
  every `9*v-1` (`v` odd, `v ≤ 2*B`, `393218 < B`) meets an affordable positive value, then
  every positive integer reaches one.
* `collatz_iff_all_cash`, `collatz_iff_unpaid_empty`: the conjecture is equivalent to "every
  price is paid" and to `TowerOriginalPriceDensity.unpaid B = ∅` for every `393218 < B`.

Hence the exceptional set counted by `TowerOriginalPriceDensity.unpaid_count` is not a
smaller obligation: a single member at any `B > 393218` is a counterexample to the conjecture,
and paying every price of grade zero is already the conjecture.
-/

namespace CollatzConjecture.TowerPaidIsConvergence

open Function TowerJumpIsCollatz
open TowerDyadicOriginalRank (Small Cash Paid)

private theorem ss_even (n : ℕ) (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  simp only [shortcutStep, Nat.even_iff, h, ↓reduceIte]

private theorem ss_odd (n : ℕ) (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  simp only [shortcutStep, Nat.even_iff]
  have h0 : ¬ n % 2 = 0 := by omega
  simp [h0]

private theorem s1 : shortcutStep 1 = 2 := by
  have h := ss_odd 1 (by norm_num)
  omega

private theorem s2 : shortcutStep 2 = 1 := by
  have h := ss_even 2 (by norm_num)
  omega

private theorem late (j : ℕ) : shortcutStep^[j] 1 = 1 ∨ shortcutStep^[j] 1 = 2 := by
  induction j with
  | zero => left; rfl
  | succ j ih =>
    rw [iterate_succ_apply']
    rcases ih with h | h
    · right; rw [h]; exact s1
    · left; rw [h]; exact s2

private theorem settle {x a : ℕ} (h : shortcutStep^[a] x = 1) {j : ℕ} (le : a ≤ j) :
    shortcutStep^[j] x = 1 ∨ shortcutStep^[j] x = 2 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [show a + l = l + a from Nat.add_comm a l, iterate_add_apply, h]
  exact late l

/-- Above `393218`, three convergent arms are paid at one common late clock. -/
theorem cash_of_reach {B s v : ℕ} (big : 393218 < B)
    (lo : ∃ a, shortcutStep^[a] (3^(s+2)*v-1) = 1)
    (mid : ∃ a, shortcutStep^[a] (3*(3^(s+2)*v)-1) = 1)
    (top : ∃ a, shortcutStep^[a] (9*(3^(s+2)*v)-1) = 1) : Cash B s v := by
  obtain ⟨a, ha⟩ := lo
  obtain ⟨b, hb⟩ := mid
  obtain ⟨c, hc⟩ := top
  have h1 := settle ha (j := a+b+c) (by omega)
  have h2 := settle hb (j := a+b+c) (by omega)
  have h3 := settle hc (j := a+b+c) (by omega)
  refine ⟨a+b+c, ?_, ?_, ?_⟩
  · unfold TowerDyadicOriginalRank.Small; omega
  · unfold TowerDyadicOriginalRank.Small; omega
  · unfold TowerDyadicOriginalRank.Small; omega

/-- An unpaid price above `393218` names an arm that never reaches one. -/
theorem not_cash_arm {B s v : ℕ} (big : 393218 < B) (unpaid : ¬Cash B s v) :
    (¬∃ a, shortcutStep^[a] (3^(s+2)*v-1) = 1) ∨
    (¬∃ a, shortcutStep^[a] (3*(3^(s+2)*v)-1) = 1) ∨
    (¬∃ a, shortcutStep^[a] (9*(3^(s+2)*v)-1) = 1) := by
  by_contra h
  apply unpaid
  have lo : ∃ a, shortcutStep^[a] (3^(s+2)*v-1) = 1 := by
    by_contra n1; exact h (Or.inl n1)
  have mid : ∃ a, shortcutStep^[a] (3*(3^(s+2)*v)-1) = 1 := by
    by_contra n2; exact h (Or.inr (Or.inl n2))
  have top : ∃ a, shortcutStep^[a] (9*(3^(s+2)*v)-1) = 1 := by
    by_contra n3; exact h (Or.inr (Or.inr n3))
  exact cash_of_reach big lo mid top

private theorem halve (k n : ℕ) : shortcutStep^[k] (2^k*n) = n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : 2^(k+1)*n = 2*(2^k*n) := by rw [pow_succ]; ring
    have e2 : 2*(2^k*n)/2 = 2^k*n := by omega
    rw [iterate_succ_apply, e, ss_even _ (by omega), e2]
    exact ih

private theorem halve' (j l n : ℕ) : shortcutStep^[j] (2^(j+l)*n) = 2^l*n := by
  rw [pow_add, Nat.mul_assoc]
  exact halve j (2^l*n)

private theorem drop
    (H : ∀ B v : ℕ, 393218 < B → Odd v → v ≤ 2*B →
      ∃ j, 0 < shortcutStep^[j] (9*v-1) ∧ 196609*shortcutStep^[j] (9*v-1) < B)
    {n : ℕ} (pn : 0 < n) (h3 : n % 3 ≠ 0) :
    ∃ i, 0 < shortcutStep^[i] n ∧ (shortcutStep^[i] n ≤ 2 ∨ 3*shortcutStep^[i] n < n) := by
  obtain ⟨k, c, hc, c64, hm⟩ : ∃ k c : ℕ, c = 2^k ∧ c ≤ 64 ∧ (c*n) % 18 = 8 := by
    have h9 : n%9=1 ∨ n%9=2 ∨ n%9=4 ∨ n%9=5 ∨ n%9=7 ∨ n%9=8 := by omega
    rcases h9 with h|h|h|h|h|h
    · exact ⟨3, 8, by norm_num, by norm_num, by omega⟩
    · exact ⟨2, 4, by norm_num, by norm_num, by omega⟩
    · exact ⟨1, 2, by norm_num, by norm_num, by omega⟩
    · exact ⟨4, 16, by norm_num, by norm_num, by omega⟩
    · exact ⟨5, 32, by norm_num, by norm_num, by omega⟩
    · exact ⟨6, 64, by norm_num, by norm_num, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, c*n = 18*q + 8 := ⟨c*n/18, by omega⟩
  have odd : Odd (2*q+1) := ⟨q, rfl⟩
  have arm : 9*(2*q+1)-1 = 2^k*n := by rw [← hc]; omega
  have cn : c*n ≤ 64*n := Nat.mul_le_mul_right n c64
  obtain ⟨j, yp, ysm⟩ := H (393219+(2*q+1)) (2*q+1) (by omega) odd (by omega)
  rw [arm] at yp ysm
  rcases Nat.lt_or_ge j k with lt | ge
  · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le lt.le
    rw [hl, halve'] at yp ysm
    have up : n ≤ 2^l*n := Nat.le_mul_of_pos_left n (by positivity)
    have n2 : n ≤ 2 := by omega
    refine ⟨0, ?_, Or.inl ?_⟩
    · change 0 < n; exact pn
    · change n ≤ 2; exact n2
  · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le ge
    have e : shortcutStep^[j] (2^k*n) = shortcutStep^[l] n := by
      rw [hl, show k + l = l + k from Nat.add_comm k l, iterate_add_apply, halve]
    rw [e] at yp ysm
    refine ⟨l, yp, ?_⟩
    omega

/-- The lower arm of grade zero alone: if every `9*v-1` with `v` odd, `v ≤ 2*B` and
`393218 < B` meets a positive value below `B/196609`, every positive integer reaches one. -/
theorem reach_of_lower_arm
    (H : ∀ B v : ℕ, 393218 < B → Odd v → v ≤ 2*B →
      ∃ j, 0 < shortcutStep^[j] (9*v-1) ∧ 196609*shortcutStep^[j] (9*v-1) < B)
    (n : ℕ) (pn : 0 < n) : ∃ m, shortcutStep^[m] n = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases small : n ≤ 2
    · rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, s2⟩
    have finish : ∀ i, 0 < shortcutStep^[i] n → shortcutStep^[i] n < n →
        ∃ m, shortcutStep^[m] n = 1 := by
      intro i p lt
      obtain ⟨m, hm⟩ := ih _ lt p
      exact ⟨m+i, by rw [iterate_add_apply]; exact hm⟩
    by_cases h3 : n % 3 = 0
    · by_cases ev : n % 2 = 0
      · have hw : shortcutStep n = n/2 := ss_even n ev
        apply finish 1
        · change 0 < shortcutStep n; omega
        · change shortcutStep n < n; omega
      · have od : n % 2 = 1 := by omega
        have hw : shortcutStep n = (3*n+1)/2 := ss_odd n od
        obtain ⟨i, p, d⟩ := drop H (n := shortcutStep n) (by omega) (by omega)
        apply finish (i+1)
        · rw [iterate_succ_apply]; exact p
        · rw [iterate_succ_apply]; omega
    · obtain ⟨i, p, d⟩ := drop H pn h3
      exact finish i p (by omega)

/-- Paying every price of grade zero above `393218` is already the whole conjecture. -/
theorem reach_of_cash_zero
    (H : ∀ B v : ℕ, 393218 < B → Odd v → v ≤ 2*B → Cash B 0 v)
    (n : ℕ) (pn : 0 < n) : ∃ m, shortcutStep^[m] n = 1 := by
  apply reach_of_lower_arm ?_ n pn
  intro B v big odd fee
  obtain ⟨j, ⟨p, sm⟩, -, -⟩ := H B v big odd fee
  have e : 3^(0+2)*v = 9*v := by norm_num
  rw [e] at p sm
  exact ⟨j, p, sm⟩

/-- The conjecture is equivalent to: above `393218` every tower price has `Cash`. -/
theorem collatz_iff_all_cash :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ B s v : ℕ, 393218 < B → Odd v → Cash B s v := by
  constructor
  · intro all B s v big odd
    have vp : 1 ≤ v := by obtain ⟨t, ht⟩ := odd; omega
    have p2 : (3:ℕ)^2 ≤ 3^(s+2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have nine : (3:ℕ)^2 = 9 := by norm_num
    have hX : 3^2*1 ≤ 3^(s+2)*v := Nat.mul_le_mul p2 vp
    have r1 : ∃ a, shortcutStep^[a] (3^(s+2)*v-1) = 1 :=
      (reachesOne_iff_shortcut _).mp (all _ (by omega))
    have r2 : ∃ a, shortcutStep^[a] (3*(3^(s+2)*v)-1) = 1 :=
      (reachesOne_iff_shortcut _).mp (all _ (by omega))
    have r3 : ∃ a, shortcutStep^[a] (9*(3^(s+2)*v)-1) = 1 :=
      (reachesOne_iff_shortcut _).mp (all _ (by omega))
    exact cash_of_reach big r1 r2 r3
  · intro H n pn
    exact (reachesOne_iff_shortcut n).mpr
      (reach_of_cash_zero (fun B v big odd _ => H B 0 v big odd) n pn)

/-- The conjecture is equivalent to: the set of unpaid prices counted by
`TowerOriginalPriceDensity.unpaid_count` is empty at every `B` above `393218`. -/
theorem collatz_iff_unpaid_empty :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ B : ℕ, 393218 < B → TowerOriginalPriceDensity.unpaid B = ∅ := by
  constructor
  · intro all B big
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨u, hu⟩
    obtain ⟨range, np⟩ := TowerOriginalPriceDensity.mem_unpaid.mp hu
    have u1 : 1 ≤ u := (Finset.mem_Icc.mp range).1
    obtain ⟨s, v, odd, eq⟩ := Nat.exists_eq_two_pow_mul_odd (show u ≠ 0 by omega)
    exact np ⟨s, v, odd, eq, collatz_iff_all_cash.mp all B s v big odd⟩
  · intro H n pn
    refine (reachesOne_iff_shortcut n).mpr (reach_of_cash_zero ?_ n pn)
    intro B v big odd fee
    have vp : 1 ≤ v := by obtain ⟨t, ht⟩ := odd; omega
    have paid : Paid B v := by
      by_contra np
      have mem : v ∈ TowerOriginalPriceDensity.unpaid B :=
        TowerOriginalPriceDensity.mem_unpaid.mpr ⟨Finset.mem_Icc.mpr ⟨vp, fee⟩, np⟩
      rw [H B big] at mem
      simp at mem
    obtain ⟨t, w, ow, eq, cash⟩ := paid
    obtain ⟨rfl, rfl⟩ := TowerReturnWords.odd_coordinates odd ow
      (show 2^0*v = 2^t*w by simpa using eq)
    exact cash


end CollatzConjecture.TowerPaidIsConvergence
