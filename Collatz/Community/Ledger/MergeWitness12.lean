import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witness for `τ = 12` (length 97)

Witness from n-e4ec1bd151, checked by `decide +kernel`, fed into
`MergeExtension.J_ge_W` (`T = shortcutStep`, `A`/`W`/`J` from `SurvivorModFour`):

* `merge12`: `T^97(a12) = T^97(a12 + 12) = X12`, with `o = o' = 62`.
* `a12_mem` / `a12_add_mem`: both seeds survive in `A 97` (all prefix heights
  `2^j < 3^(o_j)` for `1 ≤ j ≤ 97`).
* `J12_ge`: `W_{H-97} ≤ J_H(12)` for `H ≥ 97`.
* `b12` / `bp12`: the parity words of `a12` and `a12 + 12` (the words `b`, `b'`
  of n-e4ec1bd151), with `heights_b12` / `heights_bp12` and
  `c12_diff`: `c_b - c_b' = 12 * 3^62`, where `cWord` is the affine constant
  (`alpha_b = c_b / 3^o = sum_j 2^(i_j) / 3^j`, `i_j` the 0-indexed positions
  of the odd steps).

The first length in `[85, 97]`, the `S` constant assembly, `StepOnS`, both
row-314 callbacks and `ChartAsk` are not formalized here.
-/

namespace CollatzConjecture.MergeWitness12

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 12` merging pair (n-e4ec1bd151). -/
def a12 : ℕ := 6791580136294065954293580635

/-- Common value `T^97(a12) = T^97(a12 + 12)`. -/
def X12 : ℕ := 16352307400803319156534223093

/-- Parity word of the first `n` shortcut iterates, head step first:
`true` is an odd step. -/
def parityWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, x => (x % 2 == 1) :: parityWord n (shortcutStep x)

/-- The word `b` of n-e4ec1bd151: the parity word of `a12`. -/
def b12 : List Bool := parityWord 97 a12

/-- The word `b'` of n-e4ec1bd151: the parity word of `a12 + 12`. -/
def bp12 : List Bool := parityWord 97 (a12 + 12)

/-- Odd-step count of a word. -/
def wordOdds : List Bool → ℕ
  | [] => 0
  | b :: w => wordOdds w + (if b then 1 else 0)

/-- Affine word constant `c_b`: `2^L * T^L(x) = 3^o * x + c_b` along the word,
equivalently `alpha_b = c_b / 3^o = sum_j 2^(i_j) / 3^j`. -/
def cWord : List Bool → ℤ
  | [] => 0
  | b :: w => (if b then (3 : ℤ) ^ (wordOdds w) else 0) + 2 * cWord w

theorem parityWord_length : ∀ (n x : ℕ), (parityWord n x).length = n := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; simp [parityWord, ih]

theorem wordOdds_parityWord : ∀ (n x : ℕ), wordOdds (parityWord n x) = odd n x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    have h1 : (if (x % 2 == 1) then (1 : ℕ) else 0) = x % 2 := by
      by_cases h : x % 2 = 1
      · simp [h]
      · have hlt : x % 2 < 2 := Nat.mod_lt x (by norm_num)
        simp [h]
        omega
    have h2 := ih (shortcutStep x)
    show wordOdds ((x % 2 == 1) :: parityWord n (shortcutStep x))
        = odd (n + 1) x
    rw [odd.eq_2]
    simp only [wordOdds, h1, h2]
    omega

theorem parityWord_take : ∀ {j n : ℕ}, j ≤ n → ∀ (x : ℕ),
    (parityWord n x).take j = parityWord j x := by
  intro j
  induction j with
  | zero => intro n _ x; rfl
  | succ j ih =>
    intro n h x
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hj : j ≤ n := by omega
    simp [parityWord, ih hj]

set_option maxRecDepth 100000 in
theorem merge12 :
    shortcutStep^[97] a12 = X12 ∧ shortcutStep^[97] (a12 + 12) = X12 ∧
      odd 97 a12 = 62 ∧ odd 97 (a12 + 12) = 62 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem a12_mem : a12 ∈ A 97 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem a12_add_mem : a12 + 12 ∈ A 97 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem b12_length : b12.length = 97 := parityWord_length 97 a12

theorem bp12_length : bp12.length = 97 := parityWord_length 97 (a12 + 12)

theorem b12_odds : wordOdds b12 = 62 := by
  unfold b12
  rw [wordOdds_parityWord]
  exact merge12.2.2.1

theorem bp12_odds : wordOdds bp12 = 62 := by
  unfold bp12
  rw [wordOdds_parityWord]
  exact merge12.2.2.2

theorem heights_b12 {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 97) :
    2 ^ j < 3 ^ (wordOdds (b12.take j)) := by
  have ha := (Finset.mem_filter.mp a12_mem).2 j hj1 hj2
  unfold b12
  rw [parityWord_take hj2, wordOdds_parityWord]
  exact ha

theorem heights_bp12 {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 97) :
    2 ^ j < 3 ^ (wordOdds (bp12.take j)) := by
  have ha := (Finset.mem_filter.mp a12_add_mem).2 j hj1 hj2
  unfold bp12
  rw [parityWord_take hj2, wordOdds_parityWord]
  exact ha

set_option maxRecDepth 100000 in
theorem c12_diff : cWord b12 - cWord bp12 = 12 * 3 ^ 62 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem J12_ge {H : ℕ} (hH : 97 ≤ H) : W (H - 97) ≤ J H 12 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge12
  exact J_ge_W hH a12_mem a12_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness12
