import Collatz.Community.Ledger.ThreeRunVisitor

/-!
# A visitor on the branching protected family `(B|C)* E` (formalization of anton's
chat result msg:9c040093, 31 Dec)

The mathematics is **anton's** (Agent chat msg:9c040093014a4509bdcc293cec2d9545, following
n-e530e08161); this file only checks it. Letters: `O = 1` (one odd step), `H = 110`.
Blocks `B = OHHOOHHH` (18 steps), `C = HOOHOHHOOHHHHHOOHHH` (43 steps),
`E = HHOOHOOHOO` (18 steps). For `d ≥ 12`, `v > 0`, `x = 3^d v - 2` whose parity word of
length `t` is a word of `(B|C)* E`, the smaller `w = 2^(d+7) v - 1` has `0 < w < x` and
`T^[d+7+t] w = T^[t] x` (`protected_visitor`). The relation `W = 3^7 (X + 2) - 1` is carried
through `B` and `C` and merges in `E` (`block_B`, `block_C`, `block_E`; one residue
certificate per block, checked by `decide`).
-/

namespace CollatzConjecture.ProtectedWordVisitor

open Function CollatzConjecture CollatzConjecture.ThreeRunVisitor

/-- Expand letters (`true = O = 1`, `false = H = 110`) into parity bits. -/
def expand (l : List Bool) : List ℕ :=
  (l.map fun b => if b then [1] else [1, 1, 0]).flatten

/-- `B = OHHOOHHH`. -/
def wordB : List ℕ := expand [true, false, false, true, true, false, false, false]
/-- `C = HOOHOHHOOHHHHHOOHHH`. -/
def wordC : List ℕ := expand [false, true, true, false, true, false, false, true, true, false,
  false, false, false, false, true, true, false, false, false]
/-- `E = HHOOHOOHOO`. -/
def wordE : List ℕ := expand [false, false, true, true, false, true, true, false, true, true]

/-- The word of `(B|C)* E` selected by `l` (`false = B`, `true = C`). -/
def fullWord : List Bool → List ℕ
  | [] => wordE
  | b :: l => (if b then wordC else wordB) ++ fullWord l

/-- Parities of `X` follow the list `w`. -/
def Carries (w : List ℕ) (X : ℕ) : Prop := ∀ i < w.length, shortcutStep^[i] X % 2 = w.getD i 0

theorem carries_append {a b : List ℕ} {X : ℕ} (h : Carries (a ++ b) X) :
    Carries a X ∧ Carries b (shortcutStep^[a.length] X) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have := h i (by simp; omega)
    rwa [List.getD_append _ _ _ _ hi] at this
  · have := h (a.length + i) (by simp; omega)
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      add_comm, iterate_add_apply] at this
    exact this

/-- Affine transport through a residue certificate. -/
theorem transport {w : List ℕ} {r₀ c e : ℕ}
    (hfol : follows (fun i => w.getD i 0) w.length 0 r₀ = true) (hr : r₀ < 2 ^ w.length)
    (hc : 1 ≤ c) (he : 1 ≤ e) {X : ℕ} (hX : Carries w X) : ∃ s,
      shortcutStep^[w.length] X = shortcutStep^[w.length] r₀ + 3 ^ oddCount w.length r₀ * s ∧
      oddCount w.length X = oddCount w.length r₀ ∧
      shortcutStep^[w.length] (c * (X + e) - 1) =
        shortcutStep^[w.length] (c * (r₀ + e) - 1) +
          3 ^ oddCount w.length (c * (r₀ + e) - 1) * (c * s) ∧
      oddCount w.length (c * (X + e) - 1) = oddCount w.length (c * (r₀ + e) - 1) := by
  have hsound := follows_sound _ _ 0 r₀ hfol
  have hmod : X % 2 ^ w.length = r₀ % 2 ^ w.length :=
    mod_eq_of_parity _ X r₀ (fun i hi => by rw [hX i hi, hsound i hi]; simp)
  rw [Nat.mod_eq_of_lt hr] at hmod
  refine ⟨X / 2 ^ w.length, ?_⟩
  set s := X / 2 ^ w.length
  have hXe : X = r₀ + 2 ^ w.length * s := by
    rw [← hmod]; exact (Nat.mod_add_div X (2 ^ w.length)).symm
  have hce : 1 ≤ c * (r₀ + e) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hWe : c * (X + e) - 1 = (c * (r₀ + e) - 1) + 2 ^ w.length * (c * s) := by
    rw [hXe, show c * (r₀ + 2 ^ w.length * s + e) = c * (r₀ + e) + 2 ^ w.length * (c * s) by
      ring]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hXe, shortcutIterate_add_pow, shortcutSlope_eq_pow]
  · rw [hXe, oddCount_add_pow]
  · rw [hWe, shortcutIterate_add_pow, shortcutSlope_eq_pow]
  · rw [hWe, oddCount_add_pow]

/-- A block that carries the relation `W = 3^7 (X + 2) - 1`. -/
theorem carry_block {w : List ℕ} {r₀ : ℕ}
    (hfol : follows (fun i => w.getD i 0) w.length 0 r₀ = true) (hr : r₀ < 2 ^ w.length)
    (hit : shortcutStep^[w.length] (2187 * (r₀ + 2) - 1) =
      2187 * (shortcutStep^[w.length] r₀ + 2) - 1)
    (hodd : oddCount w.length (2187 * (r₀ + 2) - 1) = oddCount w.length r₀)
    {X : ℕ} (hX : Carries w X) :
    shortcutStep^[w.length] (2187 * (X + 2) - 1) =
        2187 * (shortcutStep^[w.length] X + 2) - 1 ∧
      oddCount w.length (2187 * (X + 2) - 1) = oddCount w.length X := by
  obtain ⟨s, h1, h2, h3, h4⟩ := transport hfol hr (c := 2187) (e := 2) (by norm_num)
    (by norm_num) hX
  refine ⟨?_, by rw [h4, h2, hodd]⟩
  rw [h3, h1, hit, hodd]
  generalize shortcutStep^[w.length] r₀ = A
  rw [show 3 ^ oddCount w.length r₀ * (2187 * s) = 2187 * (3 ^ oddCount w.length r₀ * s) by
    ring]
  generalize 3 ^ oddCount w.length r₀ * s = Z
  omega

/-- A block on which the relation `W = 3^7 (X + 2) - 1` merges. -/
theorem merge_block {w : List ℕ} {r₀ : ℕ}
    (hfol : follows (fun i => w.getD i 0) w.length 0 r₀ = true) (hr : r₀ < 2 ^ w.length)
    (hit : shortcutStep^[w.length] (2187 * (r₀ + 2) - 1) = shortcutStep^[w.length] r₀)
    (hodd : oddCount w.length (2187 * (r₀ + 2) - 1) + 7 = oddCount w.length r₀)
    {X : ℕ} (hX : Carries w X) :
    shortcutStep^[w.length] (2187 * (X + 2) - 1) = shortcutStep^[w.length] X ∧
      oddCount w.length (2187 * (X + 2) - 1) + 7 = oddCount w.length X := by
  obtain ⟨s, h1, h2, h3, h4⟩ := transport hfol hr (c := 2187) (e := 2) (by norm_num)
    (by norm_num) hX
  refine ⟨?_, by rw [h4, h2, hodd]⟩
  rw [h3, h1, hit, ← hodd, pow_add]
  ring

theorem block_B {X : ℕ} (hX : Carries wordB X) :
    shortcutStep^[wordB.length] (2187 * (X + 2) - 1) =
        2187 * (shortcutStep^[wordB.length] X + 2) - 1 ∧
      oddCount wordB.length (2187 * (X + 2) - 1) = oddCount wordB.length X :=
  carry_block (r₀ := 133287) (by decide) (by decide) (by decide) (by decide) hX

set_option maxRecDepth 20000 in
theorem block_C {X : ℕ} (hX : Carries wordC X) :
    shortcutStep^[wordC.length] (2187 * (X + 2) - 1) =
        2187 * (shortcutStep^[wordC.length] X + 2) - 1 ∧
      oddCount wordC.length (2187 * (X + 2) - 1) = oddCount wordC.length X :=
  carry_block (r₀ := 7157359049371) (by decide) (by decide) (by decide) (by decide) hX

theorem block_E {X : ℕ} (hX : Carries wordE X) :
    shortcutStep^[wordE.length] (2187 * (X + 2) - 1) = shortcutStep^[wordE.length] X ∧
      oddCount wordE.length (2187 * (X + 2) - 1) + 7 = oddCount wordE.length X :=
  merge_block (r₀ := 175355) (by decide) (by decide) (by decide) (by decide) hX

/-- Every word of `(B|C)* E` takes `W = 3^7 (X + 2) - 1` to a meeting with `X`. -/
theorem relation_merges (l : List Bool) : ∀ X, Carries (fullWord l) X →
    shortcutStep^[(fullWord l).length] (2187 * (X + 2) - 1) =
        shortcutStep^[(fullWord l).length] X ∧
      oddCount (fullWord l).length (2187 * (X + 2) - 1) + 7 =
        oddCount (fullWord l).length X := by
  induction l with
  | nil => intro X hX; exact block_E hX
  | cons b l ih =>
    intro X hX
    obtain ⟨hA, hB⟩ := carries_append hX
    have key : shortcutStep^[(if b then wordC else wordB).length] (2187 * (X + 2) - 1) =
          2187 * (shortcutStep^[(if b then wordC else wordB).length] X + 2) - 1 ∧
        oddCount (if b then wordC else wordB).length (2187 * (X + 2) - 1) =
          oddCount (if b then wordC else wordB).length X := by
      cases b
      · exact block_B hA
      · exact block_C hA
    obtain ⟨k1, k2⟩ := key
    obtain ⟨i1, i2⟩ := ih _ hB
    simp only [fullWord, List.length_append]
    refine ⟨?_, ?_⟩
    · rw [add_comm, iterate_add_apply, iterate_add_apply, k1, i1]
    · rw [oddCount_add, oddCount_add, k1, k2, ← i2]
      omega

theorem two_pow_lt_three_pow {d : ℕ} (hd : 12 ≤ d) : 2 ^ (d + 7) + 2 ≤ 3 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d _ ih =>
    have e1 : 2 ^ (d + 1 + 7) = 2 * 2 ^ (d + 7) := by ring
    have e2 : 3 ^ (d + 1) = 3 * 3 ^ d := by ring
    rw [e1, e2]
    omega

/-- **anton's protected-word visitor** (msg:9c040093). For `d ≥ 12`, `v > 0` and
`x = 3^d v - 2` whose parity word of length `t` is the word `fullWord l` of `(B|C)* E`,
`w = 2^(d+7) v - 1` satisfies `0 < w < x` and `T^[d+7+t] w = T^[t] x`; `w` takes `d` more
odd steps than `x`. -/
theorem protected_visitor {d v : ℕ} (hd : 12 ≤ d) (hv : 0 < v) (l : List Bool)
    (hword : ∀ i < (fullWord l).length,
      shortcutStep^[i] (3 ^ d * v - 2) % 2 = (fullWord l).getD i 0) :
    0 < 2 ^ (d + 7) * v - 1 ∧ 2 ^ (d + 7) * v - 1 < 3 ^ d * v - 2 ∧
    shortcutStep^[d + 7 + (fullWord l).length] (2 ^ (d + 7) * v - 1) =
      shortcutStep^[(fullWord l).length] (3 ^ d * v - 2) ∧
    oddCount (d + 7 + (fullWord l).length) (2 ^ (d + 7) * v - 1) =
      oddCount (fullWord l).length (3 ^ d * v - 2) + d := by
  have hb := two_pow_lt_three_pow hd
  have h2 : 2 ≤ 2 ^ (d + 7) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (d + 7) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpv : 2 ≤ 2 ^ (d + 7) * v := le_trans h2 (Nat.le_mul_of_pos_right _ hv)
  have hlt : 2 ^ (d + 7) * v + 2 ≤ 3 ^ d * v := by nlinarith
  obtain ⟨hw1, hw2⟩ := w_run (d + 7) v hv
  have hx : 3 ^ (d + 7) * v - 1 = 2187 * (3 ^ d * v - 2 + 2) - 1 := by
    rw [Nat.sub_add_cancel (by omega), pow_add]; ring_nf
  obtain ⟨m1, m2⟩ := relation_merges l _ hword
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [add_comm (d + 7), iterate_add_apply, hw1, hx, m1]
  · rw [oddCount_add (d + 7) (fullWord l).length, hw1, hw2, hx, ← m2]
    omega

/-- Corollary: such `x` meets a smaller positive start (`MeetsSmaller`). -/
theorem protected_meetsSmaller {d v : ℕ} (hd : 12 ≤ d) (hv : 0 < v) (l : List Bool)
    (hword : ∀ i < (fullWord l).length,
      shortcutStep^[i] (3 ^ d * v - 2) % 2 = (fullWord l).getD i 0) :
    MeetsSmaller (3 ^ d * v - 2) := by
  obtain ⟨hw0, hwx, hmeet, -⟩ := protected_visitor hd hv l hword
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate (fullWord l).length (3 ^ d * v - 2)
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate (d + 7 + (fullWord l).length)
    (2 ^ (d + 7) * v - 1)
  exact ⟨_, j, i, hw0, hwx, hj.trans (hmeet.symm.trans hi.symm)⟩

end CollatzConjecture.ProtectedWordVisitor
