import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witness for `τ = 68` (length 527)

Witness from n-fe0471ab7b, checked by `decide +kernel`, fed into
`MergeExtension.J_ge_W` (`T = shortcutStep`, `A`/`W`/`J` from `SurvivorModFour`):

* `merge68`: `T^527(a68) = T^527(a68 + 68) = X68`, with `o = o' = 333`.
* `a68_mem` / `a68_add_mem`: both seeds survive in `A 527` (all prefix heights
  `2^j < 3^(o_j)` for `1 ≤ j ≤ 527`).
* `J68_ge`: `W_{H-527} ≤ J_H(68)` for `H ≥ 527`.
* `b68` / `bp68`: the parity words of `a68` and `a68 + 68` (the words `b`, `b'`
  of n-fe0471ab7b), with `heights_b68` / `heights_bp68` and
  `c68_diff`: `c_b - c_b' = 68 * 3^333`, where `cWord` is the affine constant
  (`alpha_b = c_b / 3^o = sum_j 2^(i_j) / 3^j`, `i_j` the 0-indexed positions
  of the odd steps).

The first length in `[453, 527]`, the `S` constant assembly, `StepOnS`, both
row-314 callbacks and `ChartAsk` are not formalized here.
-/

namespace CollatzConjecture.MergeWitness68

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 68` merging pair (n-fe0471ab7b). -/
def a68 : ℕ := 238779634929941010964456036202762351255502738468180966397810410026404736557822913556863604212644705259743718979047758194122119791964189656061133999478366512731

/-- Common value `T^527(a68) = T^527(a68 + 68)`. -/
def X68 : ℕ := 413587486809829639139801604206882890121363388825963980172874895750606070259086854678882728355753106423329491796845935437330343420518254356476925041457885824264

/-- Parity word of the first `n` shortcut iterates, head step first:
`true` is an odd step. -/
def parityWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, x => (x % 2 == 1) :: parityWord n (shortcutStep x)

/-- The word `b` of n-fe0471ab7b: the parity word of `a68`. -/
def b68 : List Bool := parityWord 527 a68

/-- The word `b'` of n-fe0471ab7b: the parity word of `a68 + 68`. -/
def bp68 : List Bool := parityWord 527 (a68 + 68)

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
theorem merge68 :
    shortcutStep^[527] a68 = X68 ∧ shortcutStep^[527] (a68 + 68) = X68 ∧
      odd 527 a68 = 333 ∧ odd 527 (a68 + 68) = 333 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem a68_mem : a68 ∈ A 527 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem a68_add_mem : a68 + 68 ∈ A 527 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem b68_length : b68.length = 527 := parityWord_length 527 a68

theorem bp68_length : bp68.length = 527 := parityWord_length 527 (a68 + 68)

theorem b68_odds : wordOdds b68 = 333 := by
  unfold b68
  rw [wordOdds_parityWord]
  exact merge68.2.2.1

theorem bp68_odds : wordOdds bp68 = 333 := by
  unfold bp68
  rw [wordOdds_parityWord]
  exact merge68.2.2.2

theorem heights_b68 {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 527) :
    2 ^ j < 3 ^ (wordOdds (b68.take j)) := by
  have ha := (Finset.mem_filter.mp a68_mem).2 j hj1 hj2
  unfold b68
  rw [parityWord_take hj2, wordOdds_parityWord]
  exact ha

theorem heights_bp68 {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 527) :
    2 ^ j < 3 ^ (wordOdds (bp68.take j)) := by
  have ha := (Finset.mem_filter.mp a68_add_mem).2 j hj1 hj2
  unfold bp68
  rw [parityWord_take hj2, wordOdds_parityWord]
  exact ha

set_option maxRecDepth 100000 in
theorem c68_diff : cWord b68 - cWord bp68 = 68 * 3 ^ 333 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem J68_ge {H : ℕ} (hH : 527 ≤ H) : W (H - 527) ≤ J H 68 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge68
  exact J_ge_W hH a68_mem a68_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness68
