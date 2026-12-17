import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witness for `τ = 36` (length 283)

Witness from n-f9298bbebb, checked by `decide +kernel`, fed into
`MergeExtension.J_ge_W` (`T = shortcutStep`, `A`/`W`/`J` from `SurvivorModFour`):

* `merge36`: `T^283(a36) = T^283(a36 + 36) = X36`, with `o = o' = 179`.
* `a36_mem` / `a36_add_mem`: both seeds survive in `A 283` (all prefix heights
  `2^j < 3^(o_j)` for `1 ≤ j ≤ 283`).
* `J36_ge`: `W_{H-283} ≤ J_H(36)` for `H ≥ 283`.
* `b36` / `bp36`: the parity words of `a36` and `a36 + 36` (the words `b`, `b'`
  of n-f9298bbebb), with `heights_b36` / `heights_bp36` and
  `c36_diff`: `c_b - c_b' = 36 * 3^179`, where `cWord` is the affine constant
  (`alpha_b = c_b / 3^o = sum_j 2^(i_j) / 3^j`, `i_j` the 0-indexed positions
  of the odd steps).

The first length in `[242, 283]`, the `S` constant assembly, `StepOnS`, both
row-314 callbacks and `ChartAsk` are not formalized here.
-/

namespace CollatzConjecture.MergeWitness36

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 36` merging pair (n-f9298bbebb). -/
def a36 : ℕ := 959621778916386278897261381621671138319084797671933635063777483102726192744715495003

/-- Common value `T^283(a36) = T^283(a36 + 36)`. -/
def X36 : ℕ := 1567891182620124425715227322790378679762495103856851055092824438564985864227661744194

/-- Parity word of the first `n` shortcut iterates, head step first:
`true` is an odd step. -/
def parityWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, x => (x % 2 == 1) :: parityWord n (shortcutStep x)

/-- The word `b` of n-f9298bbebb: the parity word of `a36`. -/
def b36 : List Bool := parityWord 283 a36

/-- The word `b'` of n-f9298bbebb: the parity word of `a36 + 36`. -/
def bp36 : List Bool := parityWord 283 (a36 + 36)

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
theorem merge36 :
    shortcutStep^[283] a36 = X36 ∧ shortcutStep^[283] (a36 + 36) = X36 ∧
      odd 283 a36 = 179 ∧ odd 283 (a36 + 36) = 179 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem a36_mem : a36 ∈ A 283 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem a36_add_mem : a36 + 36 ∈ A 283 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem b36_length : b36.length = 283 := parityWord_length 283 a36

theorem bp36_length : bp36.length = 283 := parityWord_length 283 (a36 + 36)

theorem b36_odds : wordOdds b36 = 179 := by
  unfold b36
  rw [wordOdds_parityWord]
  exact merge36.2.2.1

theorem bp36_odds : wordOdds bp36 = 179 := by
  unfold bp36
  rw [wordOdds_parityWord]
  exact merge36.2.2.2

theorem heights_b36 {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 283) :
    2 ^ j < 3 ^ (wordOdds (b36.take j)) := by
  have ha := (Finset.mem_filter.mp a36_mem).2 j hj1 hj2
  unfold b36
  rw [parityWord_take hj2, wordOdds_parityWord]
  exact ha

theorem heights_bp36 {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 283) :
    2 ^ j < 3 ^ (wordOdds (bp36.take j)) := by
  have ha := (Finset.mem_filter.mp a36_add_mem).2 j hj1 hj2
  unfold bp36
  rw [parityWord_take hj2, wordOdds_parityWord]
  exact ha

set_option maxRecDepth 100000 in
theorem c36_diff : cWord b36 - cWord bp36 = 36 * 3 ^ 179 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem J36_ge {H : ℕ} (hH : 283 ≤ H) : W (H - 283) ≤ J H 36 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge36
  exact J_ge_W hH a36_mem a36_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness36
