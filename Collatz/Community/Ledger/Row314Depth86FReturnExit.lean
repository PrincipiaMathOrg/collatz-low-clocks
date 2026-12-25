import Mathlib.Tactic.Ring

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

/-!
Genuine `F` return and exit arithmetic on the depth-86 chart
(part `lean-c3cafe75863e`, triage `n-0b16f3c3b0`, building on
mingying `n-8132b97fa3` and `n-9ac6fe1d35`).

With `Y = T^136 (9B-1)` and `x = 3Y + 7`, the unpaid pair is
`(3x - 26, x)`.  One return requires `x = 79 + 256j` and replaces it
by `76 + 243j` after eight shortcut steps, preserving the pair shape.
The exit `x = 150 + 512j` merges both entries to `8 + 27j` after nine
steps.  This file proves those identities uniformly in `j`, their
finite iteration, the resulting meeting/Q consumer from explicit
depth-86 arm contacts, and the `k = 854` numerical threshold.

Explicit remaining inputs, not proved here: the depth-86 arm contacts
at actual `B,F,Y,x`, markedness and `old F < old B`, the literal
`Row314ExternalFrontier.Gap` alternatives and interval-cost bound,
and hence `¬Source` at actual rank.  Those enter only through
`q_of_exit` / `not_source_of_gap_interfaces`.  This arithmetic core
alone discharges neither callback.
-/

namespace Row314Depth86FReturnExit

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (if x % 2 = 1 then 1 else 0) + oddCount n (T x)

theorem iter_succ' (k x : Nat) : iter (k + 1) x = T (iter k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (T x)

theorem iter_add (m n x : Nat) : iter (m + n) x = iter n (iter m x) := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
      have h : m + (n + 1) = (m + n) + 1 := by omega
      rw [h, iter_succ', ih, iter_succ']

theorem oddCount_succ' (k x : Nat) :
    oddCount (k + 1) x
      = oddCount k x + (if iter k x % 2 = 1 then 1 else 0) := by
  induction k generalizing x with
  | zero =>
      by_cases h : x % 2 = 1 <;> simp [oddCount, iter, h]
  | succ k ih =>
      have h := ih (T x)
      show (if x % 2 = 1 then 1 else 0) + oddCount (k + 1) (T x)
          = ((if x % 2 = 1 then 1 else 0) + oddCount k (T x))
            + (if iter k (T x) % 2 = 1 then 1 else 0)
      rw [h]
      omega

theorem T_add_even (y t : Nat) :
    T (y + 2 * t) = T y + (if y % 2 = 1 then 3 * t else t) := by
  unfold T
  by_cases hy : y % 2 = 0
  · have h1 : (y + 2 * t) % 2 = 0 := by omega
    have h2 : ¬ y % 2 = 1 := by omega
    simp [h1, hy]
    omega
  · have h1 : ¬ (y + 2 * t) % 2 = 0 := by omega
    have h2 : y % 2 = 1 := by omega
    simp [h2]
    omega

/-- Exact dyadic transport of a high part through `k ≤ N` steps. -/
theorem transport (k N a u : Nat) (hk : k ≤ N) :
    iter k (a + 2 ^ N * u)
      = iter k a + 3 ^ oddCount k a * 2 ^ (N - k) * u := by
  induction k with
  | zero =>
      simp [iter, oddCount]
  | succ k ih =>
      have hkN : k < N := hk
      have ih' := ih (by omega)
      rw [iter_succ', iter_succ', ih', oddCount_succ']
      have hterm : 3 ^ oddCount k a * 2 ^ (N - k) * u
          = 2 * (3 ^ oddCount k a * 2 ^ (N - (k + 1)) * u) := by
        have hpow : 2 ^ (N - k) = 2 * 2 ^ (N - (k + 1)) := by
          have e : N - k = (N - (k + 1)) + 1 := by omega
          rw [e]
          exact (Nat.pow_succ 2 (N - (k + 1))).trans (Nat.mul_comm _ _)
        rw [hpow]
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hterm, T_add_even]
      by_cases hy : iter k a % 2 = 1
      · have h3 : 3 ^ (oddCount k a + 1) * 2 ^ (N - (k + 1)) * u
            = 3 * (3 ^ oddCount k a * 2 ^ (N - (k + 1)) * u) := by
          rw [Nat.pow_succ]
          simp [Nat.mul_left_comm, Nat.mul_comm]
        simp [hy, h3]
      · have hy0 : ¬ iter k a % 2 = 1 := hy
        simp [hy0]

/-- Odd count is unchanged by a dyadic shift through `k ≤ N` steps:
every prefix parity agrees because the transported high part is even. -/
theorem oddCount_shift (k N a u : Nat) (hk : k ≤ N) :
    oddCount k (a + 2 ^ N * u) = oddCount k a := by
  have hpar : ∀ m : Nat, m < N →
      iter m (a + 2 ^ N * u) % 2 = iter m a % 2 := by
    intro m hm
    have h := transport m N a u (by omega)
    rw [h]
    have heven : (3 ^ oddCount m a * 2 ^ (N - m) * u) % 2 = 0 := by
      obtain ⟨n, hn⟩ : ∃ n, N - m = n + 1 := ⟨N - m - 1, by omega⟩
      have hdvd : 2 ∣ 3 ^ oddCount m a * 2 ^ (N - m) * u :=
        ⟨3 ^ oddCount m a * 2 ^ n * u, by rw [hn]; ring⟩
      exact Nat.mod_eq_zero_of_dvd hdvd
    rw [Nat.add_mod, heven]
    simp
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [oddCount_succ', oddCount_succ', ih (by omega)]
      have hp := hpar k (by omega)
      by_cases h1 : iter k (a + 2 ^ N * u) % 2 = 1
      · rw [← hp, h1]
      · have h2 : ¬ iter k a % 2 = 1 := by rwa [hp] at h1
        simp [h1, h2]

/-- One return, upper entry, uniformly in `j`. -/
theorem return_upper (j : Nat) :
    iter 8 (79 + 256 * j) = 76 + 243 * j ∧
      oddCount 8 (79 + 256 * j) = 5 := by
  constructor
  · have hbase : iter 8 79 = 76 ∧ oddCount 8 79 = 5 := by decide +kernel
    have h := transport 8 8 79 j (le_refl 8)
    rw [show 79 + 256 * j = 79 + 2 ^ 8 * j by ring, h, hbase.1, hbase.2]
    ring
  · rw [show 79 + 256 * j = 79 + 2 ^ 8 * j by ring, oddCount_shift 8 8 79 j (le_refl 8)]
    decide +kernel

/-- One return, lower entry `3x - 26`, uniformly in `j`. -/
theorem return_lower (j : Nat) :
    iter 8 (3 * (79 + 256 * j) - 26) = 202 + 729 * j ∧
      oddCount 8 (3 * (79 + 256 * j) - 26) = 5 := by
  have hform : 3 * (79 + 256 * j) - 26 = 211 + 768 * j := by omega
  rw [hform]
  constructor
  · have hbase : iter 8 211 = 202 ∧ oddCount 8 211 = 5 := by decide +kernel
    have h := transport 8 8 211 (3 * j) (le_refl 8)
    rw [show 211 + 768 * j = 211 + 2 ^ 8 * (3 * j) by ring, h, hbase.1, hbase.2]
    ring
  · rw [show 211 + 768 * j = 211 + 2 ^ 8 * (3 * j) by ring, oddCount_shift _ _ 211 (3 * j) (le_refl _)]
    decide +kernel

/-- The return preserves the pair shape `(3x - 26, x)`. -/
theorem return_pair (j : Nat) :
    iter 8 (79 + 256 * j) = 76 + 243 * j ∧
      iter 8 (3 * (79 + 256 * j) - 26)
        = 3 * (76 + 243 * j) - 26 := by
  constructor
  · exact (return_upper j).1
  · rw [(return_lower j).1]
    omega

/-- Exit, upper entry: nine steps merge to `8 + 27j`. -/
theorem exit_upper (j : Nat) :
    iter 9 (150 + 512 * j) = 8 + 27 * j ∧
      oddCount 9 (150 + 512 * j) = 3 := by
  constructor
  · have hbase : iter 9 150 = 8 ∧ oddCount 9 150 = 3 := by decide +kernel
    have h := transport 9 9 150 j (le_refl 9)
    rw [show 150 + 512 * j = 150 + 2 ^ 9 * j by ring, h, hbase.1, hbase.2]
    ring
  · rw [show 150 + 512 * j = 150 + 2 ^ 9 * j by ring, oddCount_shift _ _ 150 (j) (le_refl _)]
    decide +kernel

/-- Exit, lower entry: nine steps merge to the same `8 + 27j`,
with corrected lower odd count `2`. -/
theorem exit_lower (j : Nat) :
    iter 9 (3 * (150 + 512 * j) - 26) = 8 + 27 * j ∧
      oddCount 9 (3 * (150 + 512 * j) - 26) = 2 := by
  have hform : 3 * (150 + 512 * j) - 26 = 424 + 1536 * j := by omega
  rw [hform]
  constructor
  · have hbase : iter 9 424 = 8 ∧ oddCount 9 424 = 2 := by decide +kernel
    have h := transport 9 9 424 (3 * j) (le_refl 9)
    rw [show 424 + 1536 * j = 424 + 2 ^ 9 * (3 * j) by ring, h, hbase.1, hbase.2]
    ring
  · rw [show 424 + 1536 * j = 424 + 2 ^ 9 * (3 * j) by ring, oddCount_shift _ _ 424 (3 * j) (le_refl _)]
    decide +kernel

/-- Finite iteration of the return: `Returns k x x'` means `k`
returns take the pair `(3x - 26, x)` to `(3x' - 26, x')`. -/
inductive Returns : Nat → Nat → Nat → Prop
  | zero (x : Nat) : Returns 0 x x
  | succ {k x x' j : Nat} (hx : x = 79 + 256 * j)
      (h : Returns k (76 + 243 * j) x') : Returns (k + 1) x x'

theorem returns_pair {k x x' : Nat} (h : Returns k x x') :
    iter (8 * k) x = x' ∧ iter (8 * k) (3 * x - 26) = 3 * x' - 26 := by
  induction h with
  | zero x => exact ⟨rfl, rfl⟩
  | succ hx h ih =>
      rename_i k x x' j
      subst hx
      constructor
      · have e : 8 * (k + 1) = 8 + 8 * k := by ring
        rw [e, iter_add, (return_pair j).1]
        exact ih.1
      · have e : 8 * (k + 1) = 8 + 8 * k := by ring
        rw [e, iter_add, (return_pair j).2]
        exact ih.2

/-- After `k` returns and the exit, both pair entries merge. -/
theorem returns_exit_merge {k x x' j : Nat} (h : Returns k x x')
    (hx' : x' = 150 + 512 * j) :
    iter (8 * k + 9) x = 8 + 27 * j ∧
      iter (8 * k + 9) (3 * x - 26) = 8 + 27 * j := by
  have hp := returns_pair h
  subst hx'
  constructor
  · rw [iter_add, hp.1, (exit_upper j).1]
  · rw [iter_add, hp.2, (exit_lower j).1]

/-- Meeting/Q consumer from explicit depth-86 arm contacts.
`B` lower arm reaches `3x - 26` at clock 136, `F` upper arm reaches
`x` at clock 152; after `k` returns and the exit both merge, so
`Q B` follows from `Q F` for shortcut-invariant `P`. -/
theorem q_of_exit (P : Nat → Prop) (hP : ∀ x, P x ↔ P (T x))
    {B F x x' j k : Nat}
    (hB : iter 136 B = 3 * x - 26)
    (hBup : iter 136 (9 * B - 1) = (x - 7) / 3)
    (_hx : x = 3 * ((x - 7) / 3) + 7)
    (hF : iter 152 F = (x - 7) / 3)
    (hFup : iter 152 (9 * F - 1) = x)
    (hret : Returns k x x') (hx' : x' = 150 + 512 * j)
    (hQF : P F ↔ P (9 * F - 1)) :
    P B ↔ P (9 * B - 1) := by
  have hiter : ∀ (n : Nat) (y : Nat), P y ↔ P (iter n y) := by
    intro n
    induction n with
    | zero => intro y; exact Iff.rfl
    | succ n ih =>
        intro y
        exact (hP y).trans (ih (T y))
  have hmerge := returns_exit_merge hret hx'
  -- B lower and F upper merge at clocks 136 + (8k+9) and 152 + (8k+9).
  have h1 : P B ↔ P (8 + 27 * j) := by
    have e : iter (136 + (8 * k + 9)) B = 8 + 27 * j := by
      rw [iter_add, hB, hmerge.2]
    exact (hiter _ B).trans (by rw [e])
  have h2 : P (9 * F - 1) ↔ P (8 + 27 * j) := by
    have e : iter (152 + (8 * k + 9)) (9 * F - 1) = 8 + 27 * j := by
      rw [iter_add, hFup, hmerge.1]
    exact (hiter _ (9 * F - 1)).trans (by rw [e])
  have h3 : P (9 * B - 1) ↔ P F := by
    have e1 : P (9 * B - 1) ↔ P ((x - 7) / 3) :=
      (hiter 136 (9 * B - 1)).trans (by rw [hBup])
    have e2 : P F ↔ P ((x - 7) / 3) :=
      (hiter 152 F).trans (by rw [hF])
    exact e1.trans e2.symm
  exact h1.trans (h2.symm.trans (hQF.symm.trans h3.symm))

/-- Numerical threshold at `k = 854` from `n-8132b97fa3`. -/
theorem threshold_854 :
    2 ^ 4096 * 196609 * 2 * 9 ^ 854 < 256 ^ 854 := by
  decide +kernel

/-- Abstract literal-Gap consumer: if both arms reach a common
endpoint `A` with `intervalCost * A < B`, and Gap says Source forces
one of two alternatives each contradicting that bound, then
`¬Source`.  Gap/interval-cost identification at actual rank is an
explicit hypothesis. -/
theorem not_source_of_gap_interfaces
    (Source GapAlt1 GapAlt2 : Prop) {intervalCost A B : Nat}
    (hgap : Source → GapAlt1 ∨ GapAlt2)
    (hbound : intervalCost * A < B)
    (hcontra1 : GapAlt1 → B ≤ intervalCost * A)
    (hcontra2 : GapAlt2 → B ≤ intervalCost * A) :
    ¬ Source := by
  intro hsource
  rcases hgap hsource with h | h
  · exact absurd (hcontra1 h) (by omega)
  · exact absurd (hcontra2 h) (by omega)

end Row314Depth86FReturnExit
