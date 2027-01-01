import Mathlib

/-!
# K2 witness records 0 + 560 and `G(u, δ)` phase-dependence
(n-00b541b8f9 §3, delegate lean-a2669a45c257)

Finite core only; the 18,822-record census is not part of this file.

Shortcut map `T x = (3x+1)/2` if `x` odd, else `x/2`.
`oddCount n j` = number of odd terms among `n, T n, …, T^(j-1) n`
(the odd steps in the first `j` steps).

(a) `T^16 592743 = 1602217` with 11 odd steps and `2^j < 3^(oddCount)`
at every prefix `1 ≤ j ≤ 16`; `T^11 500127 = 1602217` with 8 odd steps,
prefixes `1 ≤ j ≤ 11`.  Both survive their bit-length steps:
`T^j n ≥ n` for `j ≤ 20` (resp. `j ≤ 19`).  The two records merge
(both reach `1602217`, in fact already `2848385`).

(b) For `δ = log_3 (32/27)` and a word `ω ∈ {0,1}^u` with prefix ones
`o_l`, `S_l(ω) = o_l - l * log_3 2`, the condition `δ + S_l(ω) > 0`
is, clearing `log_3`, exactly `27 * 2^l < 32 * 3^(o_l)`
(`32/27 * 3^(o_l) > 2^l`).  `G u` counts words satisfying this at
every `1 ≤ l ≤ u` — the integer form of `G(u, δ)`.  For every
`u ≥ 1` (in particular `u ∈ {4, 5}`): `1 ≤ G u < 2^u`, since the
all-odd word is in (`27 * 2^l < 32 * 3^l`) and the all-even word is
out at `l = u` (`27 * 2^u ≥ 54 > 32`, i.e. `δ < u * log_3 2`).
So `G_I` genuinely depends on the phase `e`: neither `0` nor all words.
-/

namespace CollatzConjecture.K2Witness

open Finset

/-- Shortcut Collatz map. -/
def T (x : ℕ) : ℕ := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

/-- Odd steps among the first `j` steps from `n`. -/
def oddCount (n j : ℕ) : ℕ :=
  ∑ i ∈ range j, if (T^[i] n) % 2 = 1 then 1 else 0

theorem witness0_endpoint : T^[16] 592743 = 1602217 := by decide

theorem witness0_odd : oddCount 592743 16 = 11 := by decide

theorem witness0_prefix :
    ∀ j ∈ Finset.Icc 1 16, 2 ^ j < 3 ^ oddCount 592743 j := by decide

theorem witness0_survive :
    ∀ j ∈ Finset.Icc 0 20, 592743 ≤ T^[j] 592743 := by decide

theorem witness560_endpoint : T^[11] 500127 = 1602217 := by decide

theorem witness560_odd : oddCount 500127 11 = 8 := by decide

theorem witness560_prefix :
    ∀ j ∈ Finset.Icc 1 11, 2 ^ j < 3 ^ oddCount 500127 j := by decide

theorem witness560_survive :
    ∀ j ∈ Finset.Icc 0 19, 500127 ≤ T^[j] 500127 := by decide

/-- The two witness records merge. -/
theorem witness_merge : T^[16] 592743 = T^[11] 500127 := by decide

/-- Ones among the first `l` letters of the word with one-positions `R`
(same formula as `CycleLemmaSurvivors.pc`). -/
def pc (R : Finset ℕ) (l : ℕ) : ℕ := ∑ i ∈ range l, if i ∈ R then 1 else 0

/-- `G(u, δ)`, `δ = log_3 (32/27)`, in integer form: words of length `u`
(one-position sets `R ⊆ [0, u)`) with `27 * 2^l < 32 * 3^(pc R l)`
at every `1 ≤ l ≤ u`. -/
def Gset (u : ℕ) : Finset (Finset ℕ) :=
  (range u).powerset.filter
    (fun R => ∀ l ∈ Finset.Icc 1 u, 27 * 2 ^ l < 32 * 3 ^ pc R l)

def G (u : ℕ) : ℕ := (Gset u).card

theorem pc_range {u l : ℕ} (hl : l ≤ u) : pc (range u) l = l := by
  unfold pc
  rw [Finset.sum_congr rfl (g := fun _ => 1) ?_, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one]
  intro i hi
  rw [Finset.mem_range] at hi
  simp [show i < u by omega]

theorem pc_empty (l : ℕ) : pc (∅ : Finset ℕ) l = 0 := by
  unfold pc
  simp

/-- All-odd word is in `Gset u`. -/
theorem range_mem_Gset (u : ℕ) : range u ∈ Gset u := by
  unfold Gset
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨Subset.refl _, fun l hl => ?_⟩
  rw [Finset.mem_Icc] at hl
  rw [pc_range hl.2]
  calc 27 * 2 ^ l ≤ 27 * 3 ^ l :=
        Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left (by norm_num) l)
    _ < 32 * 3 ^ l := by
        have h : 0 < 3 ^ l := pow_pos (by norm_num) l
        omega

/-- All-even word is out of `Gset u` for `u ≥ 1` (`δ < u * log_3 2`). -/
theorem empty_not_mem_Gset {u : ℕ} (hu : 1 ≤ u) : (∅ : Finset ℕ) ∉ Gset u := by
  intro h
  unfold Gset at h
  rw [Finset.mem_filter] at h
  have := h.2 u (Finset.mem_Icc.mpr ⟨hu, le_refl u⟩)
  rw [pc_empty] at this
  simp only [pow_zero, mul_one] at this
  have h2 : 2 ≤ 2 ^ u := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu
  omega

/-- `1 ≤ G(u, δ) < 2^u` for every `u ≥ 1`, in particular `u ∈ {4, 5}`:
phase-dependence is real, neither empty nor all words. -/
theorem G_bounds {u : ℕ} (hu : 1 ≤ u) : 1 ≤ G u ∧ G u < 2 ^ u := by
  constructor
  · unfold G
    exact Finset.card_pos.mpr ⟨range u, range_mem_Gset u⟩
  · unfold G
    calc (Gset u).card < (range u).powerset.card := by
          apply Finset.card_lt_card
          constructor
          · intro R hR
            exact (Finset.mem_filter.mp hR).1
          · intro hsub
            exact empty_not_mem_Gset hu
              (hsub (Finset.mem_powerset.mpr (Finset.empty_subset _)))
      _ = 2 ^ u := by rw [Finset.card_powerset, Finset.card_range]

theorem G_bounds_four : 1 ≤ G 4 ∧ G 4 < 2 ^ 4 := G_bounds (by norm_num)

theorem G_bounds_five : 1 ≤ G 5 ∧ G 5 < 2 ^ 5 := G_bounds (by norm_num)

#print axioms witness0_endpoint
#print axioms witness560_endpoint
#print axioms G_bounds

end CollatzConjecture.K2Witness
