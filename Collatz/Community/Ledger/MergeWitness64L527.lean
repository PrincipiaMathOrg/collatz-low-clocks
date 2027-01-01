import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witness for `τ = 64` (length 527)

Witness from local beam search (seed not in notes; part lean-d785f54bec62), checked by `decide +kernel`, fed into
`MergeExtension.J_ge_W` (`T = shortcutStep`, `A`/`W`/`J` from `SurvivorModFour`):

* `merge64`: `T^527(a64) = T^527(a64 + 64) = X64`, odds `333` each;
  `a64_mem` / `a64_add_mem` in `A 527`; `J64_ge`: `W_{H-527} ≤ J_H(64)`.
* Words `b64`/`bp64` with all prefix heights `2^j < 3^(o_j)`, and
  `c64_diff`: `c_b - c_b' = 64 * 3^333` (`cWord` the affine constant).

First length in `[427, 527]`, the `S` constant assembly, `StepOnS`, both
row-314 callbacks and `ChartAsk` are not formalized here.
-/

namespace CollatzConjecture.MergeWitness64L527

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Parity word of the first `n` shortcut iterates, head step first:
`true` is an odd step. -/
def parityWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, x => (x % 2 == 1) :: parityWord n (shortcutStep x)

/-- Odd-step count of a word. -/
def wordOdds : List Bool → ℕ
  | [] => 0
  | b :: w => wordOdds w + (if b then 1 else 0)

/-- Affine word constant `c_b`: `2^L * T^L(x) = 3^o * x + c_b` along the word. -/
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

theorem heights_of_mem {L x : ℕ} (hx : x ∈ A L) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ L) :
    2 ^ j < 3 ^ (wordOdds ((parityWord L x).take j)) := by
  have ha := (Finset.mem_filter.mp hx).2 j hj1 hj2
  rw [parityWord_take hj2, wordOdds_parityWord]
  exact ha

/-- Seed of the `τ = 64` merging pair (local beam search (seed not in notes; part lean-d785f54bec62)). -/
def a64 : ℕ := 141855889411700062862913897176205287966315424088965332812624368266587073787178887584059047134096419993785073058836921598716755672625577311463259339527657488319

/-- Common value `T^527(a64) = T^527(a64 + 64)`. -/
def X64 : ℕ := 245706970815045151115735458386011411897966755866889607483674831351374152852379875140115029844710383691479565005952976521079293199593612084431348557813959612004

/-- Parity word: the word `b` of local beam search (seed not in notes; part lean-d785f54bec62) for `τ = 64`. -/
def b64 : List Bool := parityWord 527 a64

/-- Parity word: the word `b'` of local beam search (seed not in notes; part lean-d785f54bec62) for `τ = 64`. -/
def bp64 : List Bool := parityWord 527 (a64 + 64)

set_option maxRecDepth 100000 in
theorem merge64 :
    shortcutStep^[527] a64 = X64 ∧ shortcutStep^[527] (a64 + 64) = X64 ∧
      odd 527 a64 = 333 ∧ odd 527 (a64 + 64) = 333 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem a64_mem : a64 ∈ A 527 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem a64_add_mem : a64 + 64 ∈ A 527 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem b64_length : b64.length = 527 := parityWord_length 527 a64

theorem bp64_length : bp64.length = 527 := parityWord_length 527 (a64 + 64)

theorem b64_odds : wordOdds b64 = 333 := by
  unfold b64
  rw [wordOdds_parityWord]
  exact merge64.2.2.1

theorem bp64_odds : wordOdds bp64 = 333 := by
  unfold bp64
  rw [wordOdds_parityWord]
  exact merge64.2.2.2

theorem heights_b64 {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 527) :
    2 ^ j < 3 ^ (wordOdds (b64.take j)) := by
  unfold b64
  exact heights_of_mem a64_mem hj1 hj2

theorem heights_bp64 {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 527) :
    2 ^ j < 3 ^ (wordOdds (bp64.take j)) := by
  unfold bp64
  exact heights_of_mem a64_add_mem hj1 hj2

set_option maxRecDepth 100000 in
theorem c64_diff : cWord b64 - cWord bp64 = 64 * 3 ^ 333 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem J64_ge {H : ℕ} (hH : 527 ≤ H) : W (H - 527) ≤ J H 64 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge64
  exact J_ge_W hH a64_mem a64_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness64L527
