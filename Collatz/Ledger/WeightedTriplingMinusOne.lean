import Collatz.Ledger.MixedResiduesMore

/-! # Two weighted comparisons for the class near minus one -/

namespace CollatzConjecture

open Function

private theorem weightedTriplingMinusOne_replay {k a v p e : ℕ}
    (ha : a ≤ 2 ^ k) (hv : 0 < v) (he : e ≤ p)
    (hbase : shortcutStep^[k] (2 ^ k - a) = p - e)
    (hslope : shortcutSlope k (2 ^ k - a) = p) :
    shortcutStep^[k] (2 ^ k * v - a) = p * v - e := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  rw [show 2 ^ k * w.succ - a = 2 ^ k - a + 2 ^ k * w by
    rw [Nat.succ_eq_add_one, Nat.mul_add, mul_one]
    omega, shortcutIterate_add_pow, hbase, hslope, Nat.succ_eq_add_one, Nat.mul_add, mul_one]
  omega

private theorem weightedTriplingMinusOne_label {P : ℕ → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) {k a b : ℕ}
    (h : shortcutStep^[k] a = b) : P a ↔ P b := by
  subst b
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hP _)

private theorem weightedTriplingMinusOne_shallow {n : ℕ} (hn : n % 4 = 1 ∨ n % 4 = 2) :
    ¬ (2 ^ 40 ∣ n ∨ 2 ^ 40 ∣ n + 8 ∨ 2 ^ 40 ∣ n + 17 ∨ 2 ^ 40 ∣ n + 1) := by
  have hfour : 4 ∣ (2 : ℕ) ^ 40 := by decide
  intro h
  rcases h with h | h | h | h
  all_goals
    have hd := Nat.mod_eq_zero_of_dvd (hfour.trans h)
    omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- Two shallow smaller-weight comparisons settle the entire residue class
`-1 mod 2^40`. Forty bits of replay precision at the original base suffice. -/
theorem weightedTriplingMinusOne_witnesses {P : ℕ → Prop}
    (hP : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (hb : 2 ^ 40 ∣ b + 1) :
    ∃ c d : ℕ,
      (0 < c ∧ c % 9 = 1 ∧ c < 2 ^ 20 * b ∧
        ¬ (2 ^ 40 ∣ c ∨ 2 ^ 40 ∣ c + 8 ∨ 2 ^ 40 ∣ c + 17 ∨ 2 ^ 40 ∣ c + 1)) ∧
      (0 < d ∧ d % 9 = 1 ∧ d < 2 ^ 20 * b ∧
        ¬ (2 ^ 40 ∣ d ∨ 2 ^ 40 ∣ d + 8 ∨ 2 ^ 40 ∣ d + 17 ∨ 2 ^ 40 ∣ d + 1)) ∧
      ((P c ↔ P (9 * c - 1)) → (P d ↔ P (9 * d - 1)) → (P b ↔ P (9 * b - 1))) := by
  obtain ⟨t, ht⟩ := hb
  have htpos : 0 < t := by
    by_contra hn
    have hz : t = 0 := by omega
    rw [hz, mul_zero] at ht
    omega
  have hbform : b = 2 ^ 40 * t - 1 := by omega
  let c := 2 ^ 31 * 3 ^ 9 * t - 26
  let d := 9 * 2 ^ 50 * t - 1835
  have hcpos : 0 < c := by dsimp only [c]; norm_num; omega
  have hdpos : 0 < d := by dsimp only [d]; norm_num; omega
  have hc9 : c % 9 = 1 := by dsimp only [c]; norm_num; omega
  have hd9 : d % 9 = 1 := by dsimp only [d]; norm_num; omega
  have hc4 : c % 4 = 2 := by dsimp only [c]; norm_num; omega
  have hd4 : d % 4 = 1 := by dsimp only [d]; norm_num; omega
  have hclt : c < 2 ^ 20 * b := by rw [hbform]; dsimp only [c]; norm_num; omega
  have hdlt : d < 2 ^ 20 * b := by rw [hbform]; dsimp only [d]; norm_num; omega
  refine ⟨c, d, ⟨hcpos, hc9, hclt, weightedTriplingMinusOne_shallow (Or.inr hc4)⟩,
    ⟨hdpos, hd9, hdlt, weightedTriplingMinusOne_shallow (Or.inl hd4)⟩, ?_⟩
  intro hc hd
  have hbLeft : shortcutStep^[40] b = 3 ^ 40 * t - 1 := by
    rw [hbform]
    exact weightedTriplingMinusOne_replay (by decide) htpos (by decide) (by decide) (by decide)
  have hbRight : shortcutStep^[16] (9 * b - 1) = 2 ^ 24 * 3 ^ 12 * t - 5 := by
    have hw : 9 * b - 1 = 2 ^ 16 * (9 * 2 ^ 24 * t) - 10 := by
      rw [show (2 : ℕ) ^ 16 * (9 * 2 ^ 24 * t) = 9 * (2 ^ 40 * t) by ring]
      omega
    rw [hw, weightedTriplingMinusOne_replay (p := 3 ^ 10) (e := 5)
      (by decide) (by positivity) (by decide) (by decide) (by decide)]
    ring_nf
  have hcLeft : shortcutStep^[7] c = 2 ^ 24 * 3 ^ 12 * t - 5 := by
    dsimp only [c]
    rw [show (2 : ℕ) ^ 31 * 3 ^ 9 * t = 2 ^ 7 * (2 ^ 24 * 3 ^ 9 * t) by ring,
      weightedTriplingMinusOne_replay (p := 3 ^ 3) (e := 5)
        (by decide) (by positivity) (by decide) (by decide) (by decide)]
    ring_nf
  have hcRight : shortcutStep^[31] (9 * c - 1) = 3 ^ 33 * t - 1 := by
    have hw : 9 * c - 1 = 2 ^ 31 * (3 ^ 11 * t) - 235 := by
      rw [show (2 : ℕ) ^ 31 * (3 ^ 11 * t) = 9 * (2 ^ 31 * 3 ^ 9 * t) by ring]
      dsimp only [c] at hcpos ⊢
      omega
    rw [hw, weightedTriplingMinusOne_replay (p := 3 ^ 22) (e := 1)
      (by decide) (by positivity) (by decide) (by decide) (by decide)]
    ring_nf
  have hdLeft : shortcutStep^[50] d = 3 ^ 40 * t - 1 := by
    dsimp only [d]
    rw [show 9 * (2 : ℕ) ^ 50 * t = 2 ^ 50 * (9 * t) by ring,
      weightedTriplingMinusOne_replay (p := 3 ^ 38) (e := 1)
        (by decide) (by positivity) (by decide) (by decide) (by decide)]
    ring_nf
  have hdRight : shortcutStep^[50] (9 * d - 1) = 3 ^ 33 * t - 1 := by
    have hw : 9 * d - 1 = 2 ^ 50 * (81 * t) - 16516 := by
      rw [show (2 : ℕ) ^ 50 * (81 * t) = 9 * (9 * 2 ^ 50 * t) by ring]
      dsimp only [d] at hdpos ⊢
      omega
    rw [hw, weightedTriplingMinusOne_replay (p := 3 ^ 29) (e := 1)
      (by decide) (by positivity) (by decide) (by decide) (by decide)]
    ring_nf
  calc
    P b ↔ P (3 ^ 40 * t - 1) := weightedTriplingMinusOne_label hP hbLeft
    _ ↔ P d := (weightedTriplingMinusOne_label hP hdLeft).symm
    _ ↔ P (9 * d - 1) := hd
    _ ↔ P (3 ^ 33 * t - 1) := weightedTriplingMinusOne_label hP hdRight
    _ ↔ P (9 * c - 1) := (weightedTriplingMinusOne_label hP hcRight).symm
    _ ↔ P c := hc.symm
    _ ↔ P (2 ^ 24 * 3 ^ 12 * t - 5) := weightedTriplingMinusOne_label hP hcLeft
    _ ↔ P (9 * b - 1) := (weightedTriplingMinusOne_label hP hbRight).symm

#print axioms weightedTriplingMinusOne_witnesses

end CollatzConjecture
