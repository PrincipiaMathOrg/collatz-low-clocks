import Mathlib

/-!
Staged 3-adic digit-DP exclusion soundness
(lean-bdbf18b25be9, thinking-h n-107d150717).

The helper congruence is `U(e) = sum_i 2^(i-e_i) * 3^(e_i) = T`
modulo `3^57`, with `e` nonincreasing and capped at `57`.
Multiplying through by `2^57` gives the integer scaled sum
`S(e) = sum_i 2^(57+i-e_i) * 3^(e_i)`, so no inverse of `2`
is needed.  This file proves, for a general modulus exponent
`J` (the `J = 57` instance is the delegated one):

* every term with `e_i > j` is divisible by `3^(j+1)`, so the
  staged partial sum over `e_i <= j` already determines
  `S(e)` modulo `3^(j+1)` (later DP stages cannot change it);
* hence a congruence `S(e) = T (mod 3^J)` forces every staged
  partial sum to match `T` modulo `3^(j+1)` -- a DP state that
  fails any stage prune has no completion, and if the DP over
  count vectors has no surviving state then no `e` satisfies
  the congruence;
* the stage increment is exactly the sum over the block
  `e_i = j`, and a constant block of length `n` starting at
  position `a` has the closed geometric form used as the DP
  transition.

The finite DP certificates for gaps 5..44 are computation,
not proved here; this is the soundness lemma they are checked
against.  The helper exclusion itself, S-cover Below and
Collatz are NOT established by this file.
-/

namespace DigitDPExclusion

/-- Scaled term `2^(J+i-e) * 3^e`: `2^J` times the helper
term `2^(i-e) * 3^e`, as an integer. -/
def scaledTerm (J i e : ℕ) : ℕ := 2 ^ (J + i - e) * 3 ^ e

/-- Scaled helper sum over positions `i : Fin m`. -/
def scaledSum (J m : ℕ) (e : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, scaledTerm J i.val (e i)

/-- Staged partial sum: terms with `e_i <= j` only.  In the
count-vector DP this is the partial sum after choosing
`n_0, ..., n_j`. -/
def partialSum (J m : ℕ) (e : Fin m → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => e i ≤ j),
    scaledTerm J i.val (e i)

/-- A term above the current stage is divisible by the next
power of three. -/
theorem dvd_scaledTerm_of_lt {J i e j : ℕ} (h : j < e) :
    3 ^ (j + 1) ∣ scaledTerm J i e := by
  unfold scaledTerm
  have hpow : (3 : ℕ) ^ e = 3 ^ (j + 1) * 3 ^ (e - (j + 1)) := by
    rw [← pow_add, Nat.add_sub_cancel' h]
  rw [hpow]
  exact ⟨2 ^ (J + i - e) * 3 ^ (e - (j + 1)), by ring⟩

/-- The staged partial sum determines the total modulo
`3^(j+1)`: all later terms vanish at that precision. -/
theorem scaledSum_mod_eq_partialSum_mod (J m : ℕ)
    (e : Fin m → ℕ) (j : ℕ) :
    scaledSum J m e % 3 ^ (j + 1) = partialSum J m e j % 3 ^ (j + 1) := by
  unfold scaledSum partialSum
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin m => e i ≤ j) (fun i : Fin m => scaledTerm J i.val (e i))]
  have hdvd : 3 ^ (j + 1) ∣
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ e i ≤ j),
        scaledTerm J i.val (e i) := by
    apply Finset.dvd_sum
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact dvd_scaledTerm_of_lt (Nat.lt_of_not_le hi)
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, Nat.add_mul_mod_self_left]

/-- Survival is necessary: if the scaled sum hits the target
modulo `3^J`, every staged partial sum matches the target at
its own precision.  This is exactly the DP prune rule. -/
theorem partialSum_mod_eq_of_scaledSum_mod_eq {J m : ℕ}
    (e : Fin m → ℕ) {T j : ℕ} (hj : j + 1 ≤ J)
    (h : scaledSum J m e % 3 ^ J = T % 3 ^ J) :
    partialSum J m e j % 3 ^ (j + 1) = T % 3 ^ (j + 1) := by
  have hdvd : 3 ^ (j + 1) ∣ 3 ^ J := pow_dvd_pow 3 hj
  have h1 : scaledSum J m e % 3 ^ (j + 1) = T % 3 ^ (j + 1) := by
    have := congrArg (fun x => x % 3 ^ (j + 1)) h
    rwa [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at this
  rw [scaledSum_mod_eq_partialSum_mod] at h1
  exact h1

/-- Exclusion form: one failed stage prune rules out the
congruence at full precision.  Applied to every count vector,
no surviving DP state implies no `e` hits the target. -/
theorem scaledSum_mod_ne_of_partialSum_mod_ne {J m : ℕ}
    (e : Fin m → ℕ) {T j : ℕ} (hj : j + 1 ≤ J)
    (h : partialSum J m e j % 3 ^ (j + 1) ≠ T % 3 ^ (j + 1)) :
    scaledSum J m e % 3 ^ J ≠ T % 3 ^ J :=
  fun hcon => h (partialSum_mod_eq_of_scaledSum_mod_eq e hj hcon)

/-- The last stage already determines the total: terms with
`e_i >= J` contribute `0` modulo `3^J` (in particular the
capped value `e_i = J`). -/
theorem scaledSum_mod_eq_partialSum_pred {J m : ℕ} (hJ : 1 ≤ J)
    (e : Fin m → ℕ) :
    scaledSum J m e % 3 ^ J = partialSum J m e (J - 1) % 3 ^ J := by
  have h := scaledSum_mod_eq_partialSum_mod J m e (J - 1)
  rwa [Nat.sub_add_cancel hJ] at h

/-- Stage increment: passing from stage `j-1` to stage `j`
adds exactly the block of terms with `e_i = j`. -/
theorem partialSum_eq_partialSum_lt_add_block (J m : ℕ)
    (e : Fin m → ℕ) (j : ℕ) :
    partialSum J m e j =
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => e i < j),
        scaledTerm J i.val (e i)) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => e i = j),
        scaledTerm J i.val (e i) := by
  unfold partialSum
  have hsplit : Finset.univ.filter (fun i : Fin m => e i ≤ j) =
      Finset.univ.filter (fun i : Fin m => e i < j) ∪
        Finset.univ.filter (fun i : Fin m => e i = j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    omega
  rw [hsplit, Finset.sum_union]
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
  omega

/-- DP transition closed form: a constant block `e_i = j` of
length `n` starting at position `a` (for nonincreasing `e`
the block position is determined by the cumulative counts)
contributes a geometric sum.  Stated without subtraction:
block sum plus its first term equals first term times `2^n`. -/
theorem block_sum_add_first (J a j n : ℕ) (hj : j ≤ J + a) :
    (∑ k ∈ Finset.range n, scaledTerm J (a + k) j) +
        2 ^ (J + a - j) * 3 ^ j =
      2 ^ (J + a - j) * 3 ^ j * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hterm : scaledTerm J (a + n) j =
        2 ^ (J + a - j) * 3 ^ j * 2 ^ n := by
      unfold scaledTerm
      have hexp : J + (a + n) - j = (J + a - j) + n := by omega
      rw [hexp, pow_add]
      ring
    rw [hterm]
    have h2 : (2 : ℕ) ^ (n + 1) = 2 ^ n + 2 ^ n := by
      rw [pow_succ]; ring
    rw [h2]
    linarith [ih]

/-- Delegated instance `J = 57`: a failed stage prune at any
`j <= 56` excludes the helper congruence modulo `3^57`. -/
theorem exclusion57 {m : ℕ} (e : Fin m → ℕ) {T j : ℕ}
    (hj : j ≤ 56)
    (h : partialSum 57 m e j % 3 ^ (j + 1) ≠ T % 3 ^ (j + 1)) :
    scaledSum 57 m e % 3 ^ 57 ≠ T % 3 ^ 57 :=
  scaledSum_mod_ne_of_partialSum_mod_ne e (by omega) h

/-- Delegated instance, survival direction at `J = 57`. -/
theorem survival57 {m : ℕ} (e : Fin m → ℕ) {T j : ℕ}
    (hj : j ≤ 56)
    (h : scaledSum 57 m e % 3 ^ 57 = T % 3 ^ 57) :
    partialSum 57 m e j % 3 ^ (j + 1) = T % 3 ^ (j + 1) :=
  partialSum_mod_eq_of_scaledSum_mod_eq e (by omega) h

end DigitDPExclusion
