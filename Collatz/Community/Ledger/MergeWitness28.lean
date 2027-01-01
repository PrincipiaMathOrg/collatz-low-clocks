import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witness for `τ = 28` (length 229)

Witness from n-3c3f457e4e, checked by `decide +kernel`, fed into
`MergeExtension.J_ge_W` (`T = shortcutStep`, `A`/`W`/`J` from `SurvivorModFour`):

* `merge28`: `T^229(a28) = T^229(a28 + 28) = X28`, with `o = o' = 145`.
* `a28_mem` / `a28_add_mem`: both seeds survive in `A 229` (all prefix heights
  `2^j < 3^(o_j)` for `1 ≤ j ≤ 229`).
* `J28_ge`: `W_{H-229} ≤ J_H(28)` for `H ≥ 229`.
* `b28` / `bp28`: the parity words of `a28` and `a28 + 28` (the words `b`, `b'`
  of n-3c3f457e4e), with `heights_b28` / `heights_bp28` and
  `c28_diff`: `c_b - c_b' = 28 * 3^145`, where `cWord` is the affine constant
  (`alpha_b = c_b / 3^o = sum_j 2^(i_j) / 3^j`, `i_j` the 0-indexed positions
  of the odd steps).

The first length in `[181, 229]`, the `S` constant assembly, `StepOnS`, both
row-314 callbacks and `ChartAsk` are not formalized here.
-/

namespace CollatzConjecture.MergeWitness28

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 28` merging pair (n-3c3f457e4e). -/
def a28 : ℕ := 141068300634461175882670872742729878606440076864390340120686052012255

/-- Common value `T^229(a28) = T^229(a28 + 28)`. -/
def X28 : ℕ := 248967330091496956234196184631469791983364230800395397582806954829993

/-- Parity word of the first `n` shortcut iterates, head step first:
`true` is an odd step. -/
def parityWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, x => (x % 2 == 1) :: parityWord n (shortcutStep x)

/-- The word `b` of n-3c3f457e4e: the parity word of `a28`. -/
def b28 : List Bool := parityWord 229 a28

/-- The word `b'` of n-3c3f457e4e: the parity word of `a28 + 28`. -/
def bp28 : List Bool := parityWord 229 (a28 + 28)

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
theorem merge28 :
    shortcutStep^[229] a28 = X28 ∧ shortcutStep^[229] (a28 + 28) = X28 ∧
      odd 229 a28 = 145 ∧ odd 229 (a28 + 28) = 145 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem a28_mem : a28 ∈ A 229 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem a28_add_mem : a28 + 28 ∈ A 229 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem b28_length : b28.length = 229 := parityWord_length 229 a28

theorem bp28_length : bp28.length = 229 := parityWord_length 229 (a28 + 28)

theorem b28_odds : wordOdds b28 = 145 := by
  unfold b28
  rw [wordOdds_parityWord]
  exact merge28.2.2.1

theorem bp28_odds : wordOdds bp28 = 145 := by
  unfold bp28
  rw [wordOdds_parityWord]
  exact merge28.2.2.2

theorem heights_b28 {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 229) :
    2 ^ j < 3 ^ (wordOdds (b28.take j)) := by
  have ha := (Finset.mem_filter.mp a28_mem).2 j hj1 hj2
  unfold b28
  rw [parityWord_take hj2, wordOdds_parityWord]
  exact ha

theorem heights_bp28 {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 229) :
    2 ^ j < 3 ^ (wordOdds (bp28.take j)) := by
  have ha := (Finset.mem_filter.mp a28_add_mem).2 j hj1 hj2
  unfold bp28
  rw [parityWord_take hj2, wordOdds_parityWord]
  exact ha

set_option maxRecDepth 100000 in
theorem c28_diff : cWord b28 - cWord bp28 = 28 * 3 ^ 145 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem J28_ge {H : ℕ} (hH : 229 ≤ H) : W (H - 229) ≤ J H 28 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge28
  exact J_ge_W hH a28_mem a28_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness28
