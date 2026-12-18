import Mathlib.Tactic.Ring

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

/-!
Four-return `F` language incompatible with `Source.crossed`
(part `lean-5a6f15c455d9`, triage `n-0b16f3c3b0`, building on
mingying `n-bd6fb9387d`; first row/exit also in the pending
`Row314Depth86FReturnExit` draft, rows 2-4 and arbitrary finite
word concatenation are new here).

On the depth-86 chart, with `Y = T^136 (9B-1)`, `x = 3Y + 7`,
`T^136 B = 3x - 26`, `T^152 F = Y`, `T^152 (9F-1) = x`, the pair
`(3x - 26, x)` is preserved by each of four returns
`(r, n, a, g) = (79,8,76,243), (3960,12,2119,2187),
(1810,13,1453,6561), (8128,14,1093,2187)`:
`x = r + 2^n j` maps in `n` steps to `a + g j`, lower entry to
`3(a + g j) - 26`, uniformly in `j`.  Any finite concatenation
(`Word`) followed by the exit `150 + 512j` merges both entries to
`8 + 27j`.  Hence such an `x` gives `Meets (3x-26) x`, contradicting
the crossed alternative, and gives `Q B` from `Q F`.

Explicit remaining inputs, not proved here: the depth-86 arm
contacts at actual `B,F,Y,x`, markedness/`old F < old B`, and the
identification of `Source.crossed` with `¬ Meets (3x-26) x` at
actual rank.  Those enter only through `not_source_of_crossed` /
`q_of_word`.  No Gap threshold is used.  This arithmetic core alone
discharges neither callback; not every `x` follows this language.
-/

namespace Row314Depth86FourReturn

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


/-- Generic return row from its base replay: if the upper base
reaches `a` with odd count `o`, `3^o = g`, and the lower base
reaches `3a - 26` with the same odd count `o`, the row holds uniformly. -/
theorem return_of_base {r n a g o : Nat}
    (hup : iter n r = a) (hoc : oddCount n r = o) (hg : 3 ^ o = g)
    (hlow : iter n (3 * r - 26) = 3 * a - 26)
    (hloc : oddCount n (3 * r - 26) = o)
    (hr : 26 ≤ 3 * r) (ha : 26 ≤ 3 * a) (j : Nat) :
    iter n (r + 2 ^ n * j) = a + g * j ∧
      iter n (3 * (r + 2 ^ n * j) - 26) = 3 * (a + g * j) - 26 := by
  constructor
  · rw [transport n n r j (le_refl n), hup, hoc, hg]
    simp
  · have hform : 3 * (r + 2 ^ n * j) - 26 = (3 * r - 26) + 2 ^ n * (3 * j) := by
      have h1 : 3 * (r + 2 ^ n * j) = 3 * r + 2 ^ n * (3 * j) := by ring
      omega
    rw [hform, transport n n (3 * r - 26) (3 * j) (le_refl n), hlow, hloc, hg]
    simp
    have h1 : 3 * (a + g * j) = 3 * a + g * (3 * j) := by ring
    omega

theorem return1 (j : Nat) :
    iter 8 (79 + 256 * j) = 76 + 243 * j ∧
      iter 8 (3 * (79 + 256 * j) - 26) = 3 * (76 + 243 * j) - 26 := by
  have h := return_of_base (r := 79) (n := 8) (a := 76) (g := 243) (o := 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) j
  simpa using h

theorem return2 (j : Nat) :
    iter 12 (3960 + 4096 * j) = 2119 + 2187 * j ∧
      iter 12 (3 * (3960 + 4096 * j) - 26) = 3 * (2119 + 2187 * j) - 26 := by
  have h := return_of_base (r := 3960) (n := 12) (a := 2119) (g := 2187) (o := 7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) j
  simpa using h

theorem return3 (j : Nat) :
    iter 13 (1810 + 8192 * j) = 1453 + 6561 * j ∧
      iter 13 (3 * (1810 + 8192 * j) - 26) = 3 * (1453 + 6561 * j) - 26 := by
  have h := return_of_base (r := 1810) (n := 13) (a := 1453) (g := 6561) (o := 8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) j
  simpa using h

theorem return4 (j : Nat) :
    iter 14 (8128 + 16384 * j) = 1093 + 2187 * j ∧
      iter 14 (3 * (8128 + 16384 * j) - 26) = 3 * (1093 + 2187 * j) - 26 := by
  have h := return_of_base (r := 8128) (n := 14) (a := 1093) (g := 2187) (o := 7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) j
  simpa using h

/-- Exit row: both entries merge to `8 + 27j` in nine steps. -/
theorem exit_pair (j : Nat) :
    iter 9 (150 + 512 * j) = 8 + 27 * j ∧
      iter 9 (3 * (150 + 512 * j) - 26) = 8 + 27 * j := by
  constructor
  · have hbase : iter 9 150 = 8 ∧ oddCount 9 150 = 3 := by decide +kernel
    have h := transport 9 9 150 j (le_refl 9)
    rw [show 150 + 512 * j = 150 + 2 ^ 9 * j by ring, h, hbase.1, hbase.2]
    ring
  · have hform : 3 * (150 + 512 * j) - 26 = 424 + 1536 * j := by omega
    rw [hform]
    have hbase : iter 9 424 = 8 ∧ oddCount 9 424 = 2 := by decide +kernel
    have h := transport 9 9 424 (3 * j) (le_refl 9)
    rw [show 424 + 1536 * j = 424 + 2 ^ 9 * (3 * j) by ring, h, hbase.1, hbase.2]
    ring

/-- Arbitrary finite concatenation of the four returns, with total
clock: `Word n x x'` takes the pair `(3x - 26, x)` to
`(3x' - 26, x')` in `n` steps.  Zero repeats included. -/
inductive Word : Nat → Nat → Nat → Prop
  | zero (x : Nat) : Word 0 x x
  | r1 {n x' j : Nat} (h : Word n (76 + 243 * j) x') :
      Word (8 + n) (79 + 256 * j) x'
  | r2 {n x' j : Nat} (h : Word n (2119 + 2187 * j) x') :
      Word (12 + n) (3960 + 4096 * j) x'
  | r3 {n x' j : Nat} (h : Word n (1453 + 6561 * j) x') :
      Word (13 + n) (1810 + 8192 * j) x'
  | r4 {n x' j : Nat} (h : Word n (1093 + 2187 * j) x') :
      Word (14 + n) (8128 + 16384 * j) x'

theorem word_pair {n x x' : Nat} (h : Word n x x') :
    iter n x = x' ∧ iter n (3 * x - 26) = 3 * x' - 26 := by
  induction h with
  | zero x => exact ⟨rfl, rfl⟩
  | r1 h ih =>
      rename_i n x' j
      constructor
      · rw [iter_add, (return1 j).1]; exact ih.1
      · rw [iter_add, (return1 j).2]; exact ih.2
  | r2 h ih =>
      rename_i n x' j
      constructor
      · rw [iter_add, (return2 j).1]; exact ih.1
      · rw [iter_add, (return2 j).2]; exact ih.2
  | r3 h ih =>
      rename_i n x' j
      constructor
      · rw [iter_add, (return3 j).1]; exact ih.1
      · rw [iter_add, (return3 j).2]; exact ih.2
  | r4 h ih =>
      rename_i n x' j
      constructor
      · rw [iter_add, (return4 j).1]; exact ih.1
      · rw [iter_add, (return4 j).2]; exact ih.2

/-- Word then exit: both pair entries merge at clock `n + 9`. -/
theorem word_exit_merge {n x x' j : Nat} (h : Word n x x')
    (hx' : x' = 150 + 512 * j) :
    iter (n + 9) x = 8 + 27 * j ∧
      iter (n + 9) (3 * x - 26) = 8 + 27 * j := by
  have hp := word_pair h
  subst hx'
  constructor
  · rw [iter_add, hp.1, (exit_pair j).1]
  · rw [iter_add, hp.2, (exit_pair j).2]

def Meets (a b : Nat) : Prop := ∃ m n, iter m a = iter n b

theorem meets_of_word_exit {n x x' j : Nat} (h : Word n x x')
    (hx' : x' = 150 + 512 * j) : Meets (3 * x - 26) x := by
  have hm := word_exit_merge h hx'
  exact ⟨n + 9, n + 9, by rw [hm.2, hm.1]⟩

/-- Crossed consumer, no Gap threshold: if `Source` forbids the
meeting `Meets (3x - 26) x` (the `Source.crossed` identification at
actual rank, with markedness/`old F < old B`, is the explicit
hypothesis `hcross`), then no word-plus-exit `x` is `Source`. -/
theorem not_source_of_crossed (Source : Prop) {n x x' j : Nat}
    (hcross : Source → ¬ Meets (3 * x - 26) x)
    (h : Word n x x') (hx' : x' = 150 + 512 * j) :
    ¬ Source :=
  fun hs => hcross hs (meets_of_word_exit h hx')

/-- Meeting/Q consumer from explicit depth-86 arm contacts:
`Q B` follows from `Q F` for shortcut-invariant `P`, for any word. -/
theorem q_of_word (P : Nat → Prop) (hP : ∀ x, P x ↔ P (T x))
    {B F Y x x' j n : Nat}
    (hB : iter 136 B = 3 * x - 26)
    (hBup : iter 136 (9 * B - 1) = Y)
    (_hx : x = 3 * Y + 7)
    (hF : iter 152 F = Y)
    (hFup : iter 152 (9 * F - 1) = x)
    (hword : Word n x x') (hx' : x' = 150 + 512 * j)
    (hQF : P F ↔ P (9 * F - 1)) :
    P B ↔ P (9 * B - 1) := by
  have hiter : ∀ (m : Nat) (y : Nat), P y ↔ P (iter m y) := by
    intro m
    induction m with
    | zero => intro y; exact Iff.rfl
    | succ m ih => intro y; exact (hP y).trans (ih (T y))
  have hmerge := word_exit_merge hword hx'
  have h1 : P B ↔ P (8 + 27 * j) := by
    have e : iter (136 + (n + 9)) B = 8 + 27 * j := by
      rw [iter_add, hB, hmerge.2]
    exact (hiter _ B).trans (by rw [e])
  have h2 : P (9 * F - 1) ↔ P (8 + 27 * j) := by
    have e : iter (152 + (n + 9)) (9 * F - 1) = 8 + 27 * j := by
      rw [iter_add, hFup, hmerge.1]
    exact (hiter _ (9 * F - 1)).trans (by rw [e])
  have h3 : P (9 * B - 1) ↔ P F := by
    have e1 : P (9 * B - 1) ↔ P Y :=
      (hiter 136 (9 * B - 1)).trans (by rw [hBup])
    have e2 : P F ↔ P Y :=
      (hiter 152 F).trans (by rw [hF])
    exact e1.trans e2.symm
  exact h1.trans (h2.symm.trans (hQF.symm.trans h3.symm))

#print axioms return1
#print axioms return2
#print axioms return3
#print axioms return4
#print axioms exit_pair
#print axioms word_exit_merge
#print axioms not_source_of_crossed
#print axioms q_of_word

end Row314Depth86FourReturn
