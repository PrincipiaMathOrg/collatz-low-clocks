import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witness for `τ = 108` (length 841)

Witness from n-0dde191efa, checked by `decide +kernel`, fed into
`MergeExtension.J_ge_W` (`T = shortcutStep`, `A`/`W`/`J` from `SurvivorModFour`):

* `merge108`: `T^841(a108) = T^841(a108 + 108) = X108`, with `o = o' = 531`.
* `a108_mem` / `a108_add_mem`: both seeds survive in `A 841` (all prefix heights
  `2^j < 3^(o_j)` for `1 ≤ j ≤ 841`).
* `J108_ge`: `W_{H-841} ≤ J_H(108)` for `H ≥ 841`.
* `b108` / `bp108`: the parity words of `a108` and `a108 + 108` (the words `b`, `b'`
  of n-0dde191efa), with `heights_b108` / `heights_bp108` and
  `c108_diff`: `c_b - c_b' = 108 * 3^531`, where `cWord` is the affine constant
  (`alpha_b = c_b / 3^o = sum_j 2^(i_j) / 3^j`, `i_j` the 0-indexed positions
  of the odd steps).

The first length in `[717, 841]`, the `S` constant assembly, `StepOnS`, both
row-314 callbacks and `ChartAsk` are not formalized here.
-/

namespace CollatzConjecture.MergeWitness108

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 108` merging pair (n-0dde191efa). -/
def a108 : ℕ := 1114530750827920016720465237781459124385160429549681820206167140581257766733191446158830971433721595548636743511779366557671685609947644081967488115880105983096284637090341093947833557724625872638269713332712936256249598965604745484127188548929838808827

/-- Common value `T^841(a108) = T^841(a108 + 108)`. -/
def X108 : ℕ := 1707072468969472502772875545009603088416392342681562857646050976740450479761071543595091886182755752520600085552896337472712847307162876028874972553480678577370362260472988916004524598614261643168012099594989957283449968555519372190004523976643720734596

/-- Parity word of the first `n` shortcut iterates, head step first:
`true` is an odd step. -/
def parityWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, x => (x % 2 == 1) :: parityWord n (shortcutStep x)

/-- The word `b` of n-0dde191efa: the parity word of `a108`. -/
def b108 : List Bool := parityWord 841 a108

/-- The word `b'` of n-0dde191efa: the parity word of `a108 + 108`. -/
def bp108 : List Bool := parityWord 841 (a108 + 108)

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
theorem merge108 :
    shortcutStep^[841] a108 = X108 ∧ shortcutStep^[841] (a108 + 108) = X108 ∧
      odd 841 a108 = 531 ∧ odd 841 (a108 + 108) = 531 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem a108_mem : a108 ∈ A 841 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem a108_add_mem : a108 + 108 ∈ A 841 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem b108_length : b108.length = 841 := parityWord_length 841 a108

theorem bp108_length : bp108.length = 841 := parityWord_length 841 (a108 + 108)

theorem b108_odds : wordOdds b108 = 531 := by
  unfold b108
  rw [wordOdds_parityWord]
  exact merge108.2.2.1

theorem bp108_odds : wordOdds bp108 = 531 := by
  unfold bp108
  rw [wordOdds_parityWord]
  exact merge108.2.2.2

theorem heights_b108 {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 841) :
    2 ^ j < 3 ^ (wordOdds (b108.take j)) := by
  have ha := (Finset.mem_filter.mp a108_mem).2 j hj1 hj2
  unfold b108
  rw [parityWord_take hj2, wordOdds_parityWord]
  exact ha

theorem heights_bp108 {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 841) :
    2 ^ j < 3 ^ (wordOdds (bp108.take j)) := by
  have ha := (Finset.mem_filter.mp a108_add_mem).2 j hj1 hj2
  unfold bp108
  rw [parityWord_take hj2, wordOdds_parityWord]
  exact ha

set_option maxRecDepth 100000 in
theorem c108_diff : cWord b108 - cWord bp108 = 108 * 3 ^ 531 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem J108_ge {H : ℕ} (hH : 841 ≤ H) : W (H - 841) ≤ J H 108 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge108
  exact J_ge_W hH a108_mem a108_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness108
