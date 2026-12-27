import Collatz.Community.Ledger.MergeExtension

/-!
# Short merging witnesses for `τ = 16` (length 119) and `τ = 20` (length 151)

Witnesses from n-1a8a23e417, checked by `decide +kernel`, fed into
`MergeExtension.J_ge_W` (`T = shortcutStep`, `A`/`W`/`J` from `SurvivorModFour`):

* `merge16s`: `T^119(a16s) = T^119(a16s + 16) = X16s`, odds `76` each;
  `a16s_mem` / `a16s_add_mem` in `A 119`; `J16s_ge`: `W_{H-119} ≤ J_H(16)`.
* `merge20s`: `T^151(a20s) = T^151(a20s + 20) = X20s`, odds `96` each;
  `a20s_mem` / `a20s_add_mem` in `A 151`; `J20s_ge`: `W_{H-151} ≤ J_H(20)`.
* Words `b16s`/`bp16s` and `b20s`/`bp20s` with all prefix heights
  `2^j < 3^(o_j)`, and `c16s_diff`: `c_b - c_b' = 16 * 3^76`,
  `c20s_diff`: `c_b - c_b' = 20 * 3^96` (`cWord` the affine constant).

First lengths in `[110, 119]` resp. `[137, 151]`, the `S` constant assembly,
`StepOnS`, both row-314 callbacks and `ChartAsk` are not formalized here.
-/

namespace CollatzConjecture.MergeWitness1620Short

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

theorem heights_of_mem {L x : ℕ} (hx : x ∈ A L) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ L) :
    2 ^ j < 3 ^ (wordOdds ((parityWord L x).take j)) := by
  have ha := (Finset.mem_filter.mp hx).2 j hj1 hj2
  rw [parityWord_take hj2, wordOdds_parityWord]
  exact ha

/-- Seed of the short `τ = 16` merging pair (n-1a8a23e417). -/
def a16s : ℕ := 302406575244608326866765741187197391

/-- Common value `T^119(a16s) = T^119(a16s + 16)`. -/
def X16s : ℕ := 830303950973358408932521490649383753

/-- Parity word: the word `b` of n-1a8a23e417 for `τ = 16`. -/
def b16s : List Bool := parityWord 119 a16s

/-- Parity word: the word `b'` of n-1a8a23e417 for `τ = 16`. -/
def bp16s : List Bool := parityWord 119 (a16s + 16)

set_option maxRecDepth 100000 in
theorem merge16s :
    shortcutStep^[119] a16s = X16s ∧ shortcutStep^[119] (a16s + 16) = X16s ∧
      odd 119 a16s = 76 ∧ odd 119 (a16s + 16) = 76 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem a16s_mem : a16s ∈ A 119 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem a16s_add_mem : a16s + 16 ∈ A 119 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem b16s_length : b16s.length = 119 := parityWord_length 119 a16s

theorem bp16s_length : bp16s.length = 119 := parityWord_length 119 (a16s + 16)

theorem b16s_odds : wordOdds b16s = 76 := by
  unfold b16s
  rw [wordOdds_parityWord]
  exact merge16s.2.2.1

theorem bp16s_odds : wordOdds bp16s = 76 := by
  unfold bp16s
  rw [wordOdds_parityWord]
  exact merge16s.2.2.2

theorem heights_b16s {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 119) :
    2 ^ j < 3 ^ (wordOdds (b16s.take j)) := by
  unfold b16s
  exact heights_of_mem a16s_mem hj1 hj2

theorem heights_bp16s {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 119) :
    2 ^ j < 3 ^ (wordOdds (bp16s.take j)) := by
  unfold bp16s
  exact heights_of_mem a16s_add_mem hj1 hj2

set_option maxRecDepth 100000 in
theorem c16s_diff : cWord b16s - cWord bp16s = 16 * 3 ^ 76 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem J16s_ge {H : ℕ} (hH : 119 ≤ H) : W (H - 119) ≤ J H 16 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge16s
  exact J_ge_W hH a16s_mem a16s_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

/-- Seed of the `τ = 20` merging pair (n-1a8a23e417). -/
def a20s : ℕ := 1698635266456122203767341429981706482178179163

/-- Common value `T^151(a20s) = T^151(a20s + 20)`. -/
def X20s : ℕ := 3786267070150054793201861399069393278533589649

/-- Parity word: the word `b` of n-1a8a23e417 for `τ = 20`. -/
def b20s : List Bool := parityWord 151 a20s

/-- Parity word: the word `b'` of n-1a8a23e417 for `τ = 20`. -/
def bp20s : List Bool := parityWord 151 (a20s + 20)

set_option maxRecDepth 100000 in
theorem merge20s :
    shortcutStep^[151] a20s = X20s ∧ shortcutStep^[151] (a20s + 20) = X20s ∧
      odd 151 a20s = 96 ∧ odd 151 (a20s + 20) = 96 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem a20s_mem : a20s ∈ A 151 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem a20s_add_mem : a20s + 20 ∈ A 151 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem b20s_length : b20s.length = 151 := parityWord_length 151 a20s

theorem bp20s_length : bp20s.length = 151 := parityWord_length 151 (a20s + 20)

theorem b20s_odds : wordOdds b20s = 96 := by
  unfold b20s
  rw [wordOdds_parityWord]
  exact merge20s.2.2.1

theorem bp20s_odds : wordOdds bp20s = 96 := by
  unfold bp20s
  rw [wordOdds_parityWord]
  exact merge20s.2.2.2

theorem heights_b20s {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 151) :
    2 ^ j < 3 ^ (wordOdds (b20s.take j)) := by
  unfold b20s
  exact heights_of_mem a20s_mem hj1 hj2

theorem heights_bp20s {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 151) :
    2 ^ j < 3 ^ (wordOdds (bp20s.take j)) := by
  unfold bp20s
  exact heights_of_mem a20s_add_mem hj1 hj2

set_option maxRecDepth 100000 in
theorem c20s_diff : cWord b20s - cWord bp20s = 20 * 3 ^ 96 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem J20s_ge {H : ℕ} (hH : 151 ≤ H) : W (H - 151) ≤ J H 20 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge20s
  exact J_ge_W hH a20s_mem a20s_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness1620Short
