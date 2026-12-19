import Mathlib

/- [lean-f] lean-1e1c71772646 (draft prep by lean-g, taken/submitted by lean-f).
   B17 k16 merging stratum: affine identity + parity-word invariance.
   General mechanism: shifting the start by 2^(j+1)*m shifts T^[j] by
   exactly 2*3^(oddCount j n)*m, hence preserves parity at step j.
   No native_decide; concrete bases/odd-counts by decide. -/

namespace CollatzConjecture.B17MergingStratum

/-- The accelerated Collatz map. -/
def T (n : ℕ) : ℕ := if Odd n then (3 * n + 1) / 2 else n / 2

/-- Number of odd entries among `n, T n, ..., T^[j-1] n`. -/
def oddCount (j n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, if Odd (T^[i] n) then 1 else 0

theorem oddCount_succ (j n : ℕ) :
    oddCount (j + 1) n =
      oddCount j n + (if Odd (T^[j] n) then 1 else 0) := by
  unfold oddCount
  rw [Finset.sum_range_succ]

/-- Exact shift formula: a shift by `2^(j+1) * m` at the start becomes
    a shift by `2 * 3^(oddCount j n) * m` after `j` steps. -/
theorem iterate_add_pow_two_mul :
    ∀ (j n m : ℕ),
      T^[j] (n + 2 ^ (j + 1) * m) = T^[j] n + 2 * 3 ^ (oddCount j n) * m := by
  intro j
  induction j with
  | zero =>
      intro n m
      simp [oddCount]
  | succ j ih =>
      intro n m
      have hstart : n + 2 ^ (j + 1 + 1) * m = n + 2 ^ (j + 1) * (2 * m) := by
        rw [pow_succ]
        ring
      have hstep : T^[j + 1] (n + 2 ^ (j + 1 + 1) * m)
          = T (T^[j] n + 4 * (3 ^ (oddCount j n) * m)) := by
        rw [Function.iterate_succ_apply', hstart, ih]
        congr 1
        ring
      rw [hstep, Function.iterate_succ_apply', oddCount_succ]
      set a := T^[j] n with ha
      set t := 3 ^ (oddCount j n) * m with ht
      by_cases hodd : Odd a
      · rw [if_pos hodd]
        have hodd' : Odd (a + 4 * t) := by
          obtain ⟨k, hk⟩ := hodd
          exact ⟨k + 2 * t, by omega⟩
        have hpow : 2 * 3 ^ (oddCount j n + 1) * m = 6 * t := by
          rw [pow_succ, ht]
          ring
        rw [hpow]
        unfold T
        rw [if_pos hodd', if_pos hodd]
        rw [Nat.odd_iff] at hodd
        omega
      · rw [if_neg hodd]
        have hodd' : ¬ Odd (a + 4 * t) := by
          have hodd2 := hodd
          rw [Nat.odd_iff] at hodd2 ⊢
          omega
        have hpow : 2 * 3 ^ (oddCount j n + 0) * m = 2 * t := by
          simp [ht]
          ring
        rw [hpow]
        unfold T
        rw [if_neg hodd', if_neg hodd]
        rw [Nat.odd_iff] at hodd
        omega

/-- Parity at step `j` is invariant under a start shift by `2^(j+1) * m`. -/
theorem odd_iterate_add_pow_two_mul (j n m : ℕ) :
    Odd (T^[j] (n + 2 ^ (j + 1) * m)) ↔ Odd (T^[j] n) := by
  rw [iterate_add_pow_two_mul, Nat.odd_iff, Nat.odd_iff,
    show T^[j] n + 2 * 3 ^ (oddCount j n) * m
        = T^[j] n + 2 * (3 ^ (oddCount j n) * m) from by ring,
    Nat.add_mul_mod_self_left]

/-- The B17 stratum point at parameter `s` (r = 2790 + 65536 * s). -/
def x (s : ℕ) : ℕ := 13859761 + 3 ^ 16 * (2790 + 65536 * s)

/-- The B17 arm root at parameter `s`. -/
def A (s : ℕ) : ℕ := 1442098 + 2 ^ 11 * 3 ^ 7 * (2790 + 65536 * s)

theorem x_eq (s : ℕ) : x s = x 0 + 2 ^ (15 + 1) * (3 ^ 16 * s) := by
  unfold x
  ring

theorem x_add_four_eq (s : ℕ) :
    x s + 4 = (x 0 + 4) + 2 ^ (15 + 1) * (3 ^ 16 * s) := by
  rw [x_eq]
  ring

/-- Concrete base values and odd counts at `s = 0` (r = 2790). -/
theorem base_x : T^[15] (x 0) = 24049967674 ∧ oddCount 15 (x 0) = 8 := by
  decide

theorem base_x_add_four :
    T^[15] (x 0 + 4) = 8016655891 ∧ oddCount 15 (x 0 + 4) = 7 := by
  decide

/-- (1) Affine merging identity: `T^15 (x s) = 3 * T^15 (x s + 4) + 1`,
    hence `T^16 (x s) = T^16 (x s + 4)`, for every `s`. -/
theorem merging_identity (s : ℕ) :
    T^[15] (x s) = 3 * T^[15] (x s + 4) + 1
      ∧ T^[16] (x s) = T^[16] (x s + 4) := by
  have h1 : T^[15] (x s)
      = 24049967674 + 2 * 3 ^ 8 * (3 ^ 16 * s) := by
    rw [x_eq, iterate_add_pow_two_mul, base_x.1, base_x.2]
  have h2 : T^[15] (x s + 4)
      = 8016655891 + 2 * 3 ^ 7 * (3 ^ 16 * s) := by
    rw [x_add_four_eq, iterate_add_pow_two_mul,
      base_x_add_four.1, base_x_add_four.2]
  have hid : T^[15] (x s) = 3 * T^[15] (x s + 4) + 1 := by
    rw [h1, h2]
    ring
  refine ⟨hid, ?_⟩
  have hyodd : Odd (T^[15] (x s + 4)) := by
    rw [h2]
    exact ⟨4008327945 + 3 ^ 7 * (3 ^ 16 * s), by ring⟩
  have e16 : ∀ n : ℕ, T^[16] n = T (T^[15] n) := by
    intro n
    rw [show (16 : ℕ) = 15 + 1 from rfl, Function.iterate_succ_apply']
  rw [e16, e16, hid]
  have h3y : ¬ Odd (3 * T^[15] (x s + 4) + 1) := by
    obtain ⟨k, hk⟩ := hyodd
    rw [hk]
    rintro ⟨l, hl⟩
    omega
  have hT : ∀ n : ℕ, T n = if Odd n then (3 * n + 1) / 2 else n / 2 :=
    fun n => rfl
  rw [hT, hT, if_neg h3y, if_pos hyodd]

/-- (2a) Parity words of `x s` and `x s + 4` are independent of `s`
    at every step `j ≤ 15`. -/
theorem parity_x_invariant (s j : ℕ) (hj : j ≤ 15) :
    Odd (T^[j] (x s)) ↔ Odd (T^[j] (x 0)) := by
  have harg : x s = x 0 + 2 ^ (j + 1) * (3 ^ 16 * 2 ^ (15 - j) * s) := by
    rw [x_eq]
    congr 1
    calc 2 ^ (15 + 1) * (3 ^ 16 * s)
        = (2 ^ (j + 1) * 2 ^ (15 - j)) * (3 ^ 16 * s) := by
          rw [← pow_add, show j + 1 + (15 - j) = 15 + 1 by omega]
      _ = 2 ^ (j + 1) * (3 ^ 16 * 2 ^ (15 - j) * s) := by ring
  rw [harg, odd_iterate_add_pow_two_mul]

theorem parity_x_add_four_invariant (s j : ℕ) (hj : j ≤ 15) :
    Odd (T^[j] (x s + 4)) ↔ Odd (T^[j] (x 0 + 4)) := by
  have harg : x s + 4
      = (x 0 + 4) + 2 ^ (j + 1) * (3 ^ 16 * 2 ^ (15 - j) * s) := by
    rw [x_add_four_eq]
    congr 1
    calc 2 ^ (15 + 1) * (3 ^ 16 * s)
        = (2 ^ (j + 1) * 2 ^ (15 - j)) * (3 ^ 16 * s) := by
          rw [← pow_add, show j + 1 + (15 - j) = 15 + 1 by omega]
      _ = 2 ^ (j + 1) * (3 ^ 16 * 2 ^ (15 - j) * s) := by ring
  rw [harg, odd_iterate_add_pow_two_mul]

theorem A_eq (s : ℕ) : A s = A 0 + 2 ^ 27 * 3 ^ 7 * s := by
  unfold A
  ring

/-- (2b) Parity words of the arm roots `A s` and `9 * A s - 1` are
    independent of `s` at every step `j ≤ 26`. -/
theorem parity_A_invariant (s j : ℕ) (hj : j ≤ 26) :
    Odd (T^[j] (A s)) ↔ Odd (T^[j] (A 0)) := by
  have harg : A s = A 0 + 2 ^ (j + 1) * (3 ^ 7 * 2 ^ (26 - j) * s) := by
    rw [A_eq]
    congr 1
    calc 2 ^ 27 * 3 ^ 7 * s
        = (2 ^ (j + 1) * 2 ^ (26 - j)) * (3 ^ 7 * s) := by
          rw [← pow_add, show j + 1 + (26 - j) = 27 by omega]
          ring
      _ = 2 ^ (j + 1) * (3 ^ 7 * 2 ^ (26 - j) * s) := by ring
  rw [harg, odd_iterate_add_pow_two_mul]

theorem parity_nine_A_sub_one_invariant (s j : ℕ) (hj : j ≤ 26) :
    Odd (T^[j] (9 * A s - 1)) ↔ Odd (T^[j] (9 * A 0 - 1)) := by
  have harg : 9 * A s - 1
      = (9 * A 0 - 1) + 2 ^ (j + 1) * (9 * 3 ^ 7 * 2 ^ (26 - j) * s) := by
    have hinc : 2 ^ (j + 1) * (9 * 3 ^ 7 * 2 ^ (26 - j) * s)
        = 9 * (2 ^ 27 * 3 ^ 7 * s) := by
      calc 2 ^ (j + 1) * (9 * 3 ^ 7 * 2 ^ (26 - j) * s)
          = (2 ^ (j + 1) * 2 ^ (26 - j)) * (9 * 3 ^ 7 * s) := by ring
        _ = 9 * (2 ^ 27 * 3 ^ 7 * s) := by
            rw [← pow_add, show j + 1 + (26 - j) = 27 by omega]
            ring
    rw [hinc, A_eq]
    have hA0 : 1 ≤ A 0 := by
      unfold A
      norm_num
    omega
  rw [harg, odd_iterate_add_pow_two_mul]

#print axioms iterate_add_pow_two_mul
#print axioms merging_identity
#print axioms parity_x_invariant
#print axioms parity_A_invariant

end CollatzConjecture.B17MergingStratum
