import Collatz.Community.Ledger.ForcedWalkRecovery

/-!
# Forced-walk defmin characterization (item (ii) of lean-edafb881ab56)

Fix `k` and a target residue mod `2^k`. Words are exponent sequences
`e : ℕ → ℕ` with `e 0 = 0`, `e (j+1) ≥ e j + 1` and `e i ≤ L i` for `i < k`,
where `L i = Nat.log 2 (3^i)` (the bound `e_i < i * log₂ 3`).
`S e k` is the residue of the word mod `2^k` (see `ForcedWalkRecovery`).

The recovered word `boost e k` is built from any realizing word `e`: at each
level `i` it keeps `e i` when the residue `d e k i ≠ 0` (then `e i` is forced,
by `recover_dvd`) and takes the maximal allowed exponent `L i` when
`d e k i = 0`. We prove: `boost e k` realizes the same residue, is a valid
word on levels `≤ k`, agrees with every other realizing word at all levels
with nonzero residue, dominates every realizing word pointwise, and therefore
minimizes the deficit `∑_{i<k} (2^{L i} - 2^{e i}) / 3^i` of item (ii).
We use the scaled integer deficit
`deficitScaled k x = ∑_{i<k} (2^{L i} - 2^{x i}) * 3^{k-1-i}`, which is
`3^{k-1}` times the real deficit for `k ≥ 1`, so the ordering is the same.
-/

namespace ForcedWalkDefmin

open Finset

/-- The maximal exponent at level `i`: `e_i ≤ i * log₂ 3` means `e_i ≤ L i`. -/
def L (i : ℕ) : ℕ := Nat.log 2 (3 ^ i)

/-- The recovered word: keep `e i` at nonzero residues, take `L i` at zero residues. -/
def boost (e : ℕ → ℕ) (k i : ℕ) : ℕ :=
  if ForcedWalkRecovery.d e k i = 0 then L i else e i

/-- Scaled deficit: `3^{k-1}` times the deficit of item (ii). -/
def deficitScaled (k : ℕ) (x : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (2 ^ L i - 2 ^ x i) * 3 ^ (k - 1 - i)

theorem L_zero : L 0 = 0 := by simp [L]

theorem L_step (j : ℕ) : L j + 1 ≤ L (j + 1) := by
  unfold L
  have h1 : 2 ^ Nat.log 2 (3 ^ j) ≤ 3 ^ j :=
    Nat.pow_log_le_self 2 (pow_ne_zero j (by norm_num))
  have h2 : 2 ^ (Nat.log 2 (3 ^ j) + 1) ≤ 3 ^ (j + 1) := by
    calc (2 : ℕ) ^ (Nat.log 2 (3 ^ j) + 1) = 2 ^ Nat.log 2 (3 ^ j) * 2 := pow_succ _ _
      _ ≤ 3 ^ j * 3 := Nat.mul_le_mul h1 (by norm_num)
      _ = 3 ^ (j + 1) := (pow_succ 3 j).symm
  exact Nat.le_log_of_pow_le (by norm_num) h2

/-- The tail factors as `2^{e_i}` times an odd number. -/
theorem R_eq_two_pow_mul_odd (e : ℕ → ℕ) (hin : ∀ j, e j + 1 ≤ e (j + 1)) (k i : ℕ)
    (hi : i < k) :
    ∃ m, m % 2 = 1 ∧ ForcedWalkRecovery.R e k i = 2 ^ e i * m := by
  obtain ⟨c, hc⟩ := ForcedWalkRecovery.tail_dvd e hin k i
  have hsplit : ForcedWalkRecovery.R e k i
      = 3 ^ (k - 1 - i) * 2 ^ e i + ForcedWalkRecovery.R e k (i + 1) := by
    unfold ForcedWalkRecovery.R
    rw [Finset.sum_eq_sum_Ico_succ_bot hi]
  refine ⟨3 ^ (k - 1 - i) + 2 * c, ?_, ?_⟩
  · have h3 : (3 ^ (k - 1 - i)) % 2 = 1 := by
      rw [Nat.pow_mod]; norm_num
    omega
  · rw [hsplit, hc, pow_succ]; ring

/-- The residue `d_i` vanishes exactly when `k ≤ e_i`. -/
theorem d_eq_zero_iff (e : ℕ → ℕ) (hin : ∀ j, e j + 1 ≤ e (j + 1)) (k i : ℕ)
    (hi : i < k) :
    ForcedWalkRecovery.d e k i = 0 ↔ k ≤ e i := by
  rw [ForcedWalkRecovery.d_eq e k i hi.le]
  obtain ⟨m, hm1, hmR⟩ := R_eq_two_pow_mul_odd e hin k i hi
  constructor
  · intro hd
    by_contra hlt
    push_neg at hlt
    have hpow : 2 ^ k = 2 ^ e i * 2 ^ (k - e i) := by
      rw [← pow_add]; congr 1; omega
    have hmod : ForcedWalkRecovery.R e k i % 2 ^ k
        = 2 ^ e i * (m % 2 ^ (k - e i)) := by
      rw [hmR, hpow, Nat.mul_mod_mul_left]
    have hr : (m % 2 ^ (k - e i)) % 2 = 1 := by
      have h2 : 2 ∣ 2 ^ (k - e i) := dvd_pow_self 2 (by omega)
      rw [Nat.mod_mod_of_dvd _ h2]
      exact hm1
    have hne : m % 2 ^ (k - e i) ≠ 0 := by omega
    have hne2 : ForcedWalkRecovery.R e k i % 2 ^ k ≠ 0 := by
      rw [hmod]; exact mul_ne_zero (by positivity) hne
    exact hne2 (by exact_mod_cast hd)
  · intro hge
    have h0 : ForcedWalkRecovery.R e k i % 2 ^ k = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      rw [hmR]
      exact Dvd.dvd.mul_right (pow_dvd_pow 2 hge) _
    exact_mod_cast h0

/-- The 2-adic valuation of a nonzero natural is unique. -/
theorem valuation_unique {a b m : ℕ} (ha : 2 ^ a ∣ m) (ha1 : ¬ 2 ^ (a + 1) ∣ m)
    (hb : 2 ^ b ∣ m) (hb1 : ¬ 2 ^ (b + 1) ∣ m) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd (dvd_trans (pow_dvd_pow 2 (by omega : a + 1 ≤ b)) hb) ha1
  · exact h
  · exact absurd (dvd_trans (pow_dvd_pow 2 (by omega : b + 1 ≤ a)) ha) hb1

/-- Two words with the same residue agree at every level with nonzero residue. -/
theorem eq_at_ne_zero (e e' : ℕ → ℕ) (k : ℕ)
    (hin : ∀ j, e j + 1 ≤ e (j + 1)) (hin' : ∀ j, e' j + 1 ≤ e' (j + 1))
    (hS : ForcedWalkRecovery.S e' k = ForcedWalkRecovery.S e k) :
    ∀ i, i < k → ForcedWalkRecovery.d e k i ≠ 0 → e i = e' i := by
  have step : ∀ i, i < k → ForcedWalkRecovery.d e k i ≠ 0 →
      (∀ j, j < i → e j = e' j) → e i = e' i := by
    intro i hi hd hbefore
    have hPres : ForcedWalkRecovery.Pres e' k i = ForcedWalkRecovery.Pres e k i := by
      unfold ForcedWalkRecovery.Pres
      apply Finset.sum_congr rfl
      intro j hj
      rw [hbefore j (Finset.mem_range.mp hj)]
    have hd_eq' : ForcedWalkRecovery.d e' k i = ForcedWalkRecovery.d e k i := by
      show ((ForcedWalkRecovery.S e' k : ℤ) - (ForcedWalkRecovery.Pres e' k i : ℤ)) % 2 ^ k
        = ((ForcedWalkRecovery.S e k : ℤ) - (ForcedWalkRecovery.Pres e k i : ℤ)) % 2 ^ k
      rw [hS, hPres]
    have hd' : ForcedWalkRecovery.d e' k i ≠ 0 := by rw [hd_eq']; exact hd
    obtain ⟨h1, h2⟩ := ForcedWalkRecovery.recover_dvd e hin k i hi hd
    obtain ⟨h3, h4⟩ := ForcedWalkRecovery.recover_dvd e' hin' k i hi hd'
    have hReq : ForcedWalkRecovery.R e' k i % 2 ^ k
        = ForcedWalkRecovery.R e k i % 2 ^ k := by
      have hdd := hd_eq'
      rw [ForcedWalkRecovery.d_eq e' k i hi.le, ForcedWalkRecovery.d_eq e k i hi.le] at hdd
      exact_mod_cast hdd
    rw [← hReq] at h1 h2
    exact (valuation_unique h3 h4 h1 h2).symm
  have key : ∀ n, ∀ j, j ≤ n → j < k → ForcedWalkRecovery.d e k j ≠ 0 → e j = e' j := by
    intro n
    induction n with
    | zero =>
      intro j hj hjk hdj
      have hj0 : j = 0 := by omega
      subst hj0
      exact step 0 hjk hdj (fun t ht => (Nat.not_lt_zero t ht).elim)
    | succ n ih =>
      intro j hj hjk hdj
      by_cases hjn : j ≤ n
      · exact ih j hjn hjk hdj
      · have hjeq : j = n + 1 := by omega
        subst hjeq
        apply step (n + 1) hjk hdj
        intro t ht
        have hdt : ForcedWalkRecovery.d e k t ≠ 0 := by
          intro hz
          have ht1 : k ≤ e t := (d_eq_zero_iff e hin k t (by omega)).mp hz
          have ht2 : e t + 1 ≤ e (n + 1) := ForcedWalkRecovery.e_lt e hin t (n + 1) ht
          exact hdj ((d_eq_zero_iff e hin k (n + 1) hjk).mpr (by omega))
        exact ih t (by omega) (by omega) hdt
  intro i hi hd
  exact key i i le_rfl hi hd

theorem boost_of_ne (e : ℕ → ℕ) (k i : ℕ) (h : ForcedWalkRecovery.d e k i ≠ 0) :
    boost e k i = e i := by
  simp [boost, h]

theorem boost_of_zero (e : ℕ → ℕ) (k i : ℕ) (h : ForcedWalkRecovery.d e k i = 0) :
    boost e k i = L i := by
  simp [boost, h]

theorem boost_le_L (e : ℕ → ℕ) (k : ℕ) (hle : ∀ i, i < k → e i ≤ L i) (i : ℕ)
    (hi : i < k) :
    boost e k i ≤ L i := by
  rcases eq_or_ne (ForcedWalkRecovery.d e k i) 0 with h | h
  · rw [boost_of_zero e k i h]
  · rw [boost_of_ne e k i h]; exact hle i hi

/-- The recovered word dominates every realizing word pointwise. -/
theorem boost_ge (e e' : ℕ → ℕ) (k : ℕ)
    (hin : ∀ j, e j + 1 ≤ e (j + 1)) (hin' : ∀ j, e' j + 1 ≤ e' (j + 1))
    (hle' : ∀ i, i < k → e' i ≤ L i)
    (hS : ForcedWalkRecovery.S e' k = ForcedWalkRecovery.S e k) (i : ℕ) (hi : i < k) :
    e' i ≤ boost e k i := by
  rcases eq_or_ne (ForcedWalkRecovery.d e k i) 0 with h | h
  · rw [boost_of_zero e k i h]; exact hle' i hi
  · rw [boost_of_ne e k i h, eq_at_ne_zero e e' k hin hin' hS i hi h]

/-- The recovered word minimizes the scaled deficit. -/
theorem deficit_le (e e' : ℕ → ℕ) (k : ℕ)
    (hin : ∀ j, e j + 1 ≤ e (j + 1)) (hin' : ∀ j, e' j + 1 ≤ e' (j + 1))
    (hle : ∀ i, i < k → e i ≤ L i) (hle' : ∀ i, i < k → e' i ≤ L i)
    (hS : ForcedWalkRecovery.S e' k = ForcedWalkRecovery.S e k) :
    deficitScaled k (boost e k) ≤ deficitScaled k e' := by
  unfold deficitScaled
  apply Finset.sum_le_sum
  intro i hi
  have hik : i < k := Finset.mem_range.mp hi
  have hge := boost_ge e e' k hin hin' hle' hS i hik
  have hpow : (2 : ℕ) ^ e' i ≤ 2 ^ boost e k i :=
    Nat.pow_le_pow_right (by norm_num) hge
  have h1 : 2 ^ L i - 2 ^ boost e k i ≤ 2 ^ L i - 2 ^ e' i := by omega
  exact Nat.mul_le_mul h1 (le_refl _)

/-- The recovered word realizes the same residue. -/
theorem boost_S (e : ℕ → ℕ) (k : ℕ) (hin : ∀ j, e j + 1 ≤ e (j + 1))
    (hle : ∀ i, i < k → e i ≤ L i) :
    ForcedWalkRecovery.S (boost e k) k = ForcedWalkRecovery.S e k := by
  have hterm : ∀ i ∈ Finset.range k,
      (3 ^ (k - 1 - i) * 2 ^ boost e k i) % 2 ^ k
        = (3 ^ (k - 1 - i) * 2 ^ e i) % 2 ^ k := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    rcases eq_or_ne (ForcedWalkRecovery.d e k i) 0 with h | h
    · have hki : k ≤ e i := (d_eq_zero_iff e hin k i hik).mp h
      have hbki : k ≤ boost e k i := by
        rw [boost_of_zero e k i h]; exact le_trans hki (hle i hik)
      rw [Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (pow_dvd_pow 2 hbki) _),
        Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (pow_dvd_pow 2 hki) _)]
    · rw [boost_of_ne e k i h]
  unfold ForcedWalkRecovery.S
  calc (∑ i ∈ Finset.range k, 3 ^ (k - 1 - i) * 2 ^ boost e k i) % 2 ^ k
      = (∑ i ∈ Finset.range k, (3 ^ (k - 1 - i) * 2 ^ boost e k i) % 2 ^ k) % 2 ^ k :=
        Finset.sum_nat_mod _ _ _
    _ = (∑ i ∈ Finset.range k, (3 ^ (k - 1 - i) * 2 ^ e i) % 2 ^ k) % 2 ^ k := by
        congr 1
        exact Finset.sum_congr rfl hterm
    _ = (∑ i ∈ Finset.range k, 3 ^ (k - 1 - i) * 2 ^ e i) % 2 ^ k :=
        (Finset.sum_nat_mod _ _ _).symm

/-- The recovered word satisfies the increment condition on levels `≤ k`. -/
theorem boost_increments (e : ℕ → ℕ) (k : ℕ) (hin : ∀ j, e j + 1 ≤ e (j + 1))
    (hle : ∀ i, i < k → e i ≤ L i) :
    ∀ j, j + 1 ≤ k → boost e k j + 1 ≤ boost e k (j + 1) := by
  intro j hj
  have hjk : j < k := by omega
  rcases eq_or_ne (ForcedWalkRecovery.d e k (j + 1)) 0 with h1 | h1
  · rw [boost_of_zero e k (j + 1) h1]
    have hb := boost_le_L e k hle j hjk
    have hL := L_step j
    omega
  · have hj1k : j + 1 < k := by
      by_contra hcon
      push_neg at hcon
      have hjeq : j + 1 = k := by omega
      apply h1
      rw [ForcedWalkRecovery.d_eq e k (j + 1) (by omega)]
      have hR0 : ForcedWalkRecovery.R e k (j + 1) = 0 := by
        unfold ForcedWalkRecovery.R
        rw [hjeq, Finset.Ico_self, Finset.sum_empty]
      rw [hR0]; simp
    have hdj : ForcedWalkRecovery.d e k j ≠ 0 := by
      intro hz
      have h1' : k ≤ e j := (d_eq_zero_iff e hin k j hjk).mp hz
      have h2' : e j + 1 ≤ e (j + 1) := hin j
      exact h1 ((d_eq_zero_iff e hin k (j + 1) hj1k).mpr (by omega))
    rw [boost_of_ne e k (j + 1) h1, boost_of_ne e k j hdj]
    exact hin j

theorem boost_zero (e : ℕ → ℕ) (k : ℕ) (he0 : e 0 = 0) : boost e k 0 = 0 := by
  rcases eq_or_ne (ForcedWalkRecovery.d e k 0) 0 with h | h
  · rw [boost_of_zero e k 0 h]; exact L_zero
  · rw [boost_of_ne e k 0 h]; exact he0

/-- Item (ii): the recovered word realizes the residue, is valid, and has
minimal deficit among all words with the same residue. -/
theorem defmin_characterization (e e' : ℕ → ℕ) (k : ℕ)
    (he0 : e 0 = 0)
    (hin : ∀ j, e j + 1 ≤ e (j + 1)) (hin' : ∀ j, e' j + 1 ≤ e' (j + 1))
    (hle : ∀ i, i < k → e i ≤ L i) (hle' : ∀ i, i < k → e' i ≤ L i)
    (hS : ForcedWalkRecovery.S e' k = ForcedWalkRecovery.S e k) :
    ForcedWalkRecovery.S (boost e k) k = ForcedWalkRecovery.S e k ∧
    boost e k 0 = 0 ∧
    (∀ i, i < k → boost e k i ≤ L i) ∧
    (∀ j, j + 1 ≤ k → boost e k j + 1 ≤ boost e k (j + 1)) ∧
    deficitScaled k (boost e k) ≤ deficitScaled k e' :=
  ⟨boost_S e k hin hle, boost_zero e k he0,
   fun i hi => boost_le_L e k hle i hi,
   boost_increments e k hin hle,
   deficit_le e e' k hin hin' hle hle' hS⟩

/-- In particular the recovered word has no larger deficit than the word it
was recovered from. -/
theorem deficit_boost_le (e : ℕ → ℕ) (k : ℕ) (he0 : e 0 = 0)
    (hin : ∀ j, e j + 1 ≤ e (j + 1)) (hle : ∀ i, i < k → e i ≤ L i) :
    deficitScaled k (boost e k) ≤ deficitScaled k e :=
  (defmin_characterization e e k he0 hin hin hle hle rfl).2.2.2.2

end ForcedWalkDefmin
