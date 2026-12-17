import Mathlib
import Collatz.Community.Ledger.FirstFailureCriteria

/-!
# Sharp floor deficit for the K2 count `G_I` (n-9b48fcae83, n-92f5a8fafe)

Integer form (multiply `j · 3^{o_l} ≤ 2^{c+l-s} 3^q` by `2^s`).  `j` is *bad* if some word
`ω ∈ {0,1}^u` and prefix `l ≤ u` have `j · 3^{o_l(ω)} · 2^s ≤ 2^{c+l} · 3^q`
(`o_l = FirstFailureCriteria.oc`).
* `bad_iff` : bad ⇔ `j · 2^s ≤ 2^{c+u} 3^q` (all-even word, `l = u`).
* `count_eq` : `#{1 ≤ j ≤ J bad} = min J ⌊2^{c+u} 3^q / 2^s⌋` (covers both signs of `c+u-s`).
* `G s q u c j = #{ω : ∀ l ≤ u, 2^{c+l} 3^q < j 3^{o_l} 2^s}`; `G_full` : not bad ⇒ `G = 2^u`.
* `deficit_sum` : `∑_{j=1}^{J} (2^u - G j) ≤ 2^u · min J ⌊2^{c+u} 3^q / 2^s⌋`.
* `deficit_avg` : `(∑_{j=1}^{J} (2^u - G j)) / 2^u ≤ 2^{c+u} 3^q / 2^s` in `ℚ`, i.e. the average
  normalized deficit `(1/J) ∑ (1 - G/2^u)` is at most `2^c 2^{u-s} 3^q / J`.
  (The deficit must be normalized by `2^u`; the un-normalized `∑ (2^u - G)` can be `2^u` times
  larger.)  No hypothesis `u ≤ s` is needed.
-/

namespace CollatzConjecture.FloorDeficitBound

open FirstFailureCriteria Classical

def Bad (s q u c j : ℕ) : Prop :=
  ∃ ω : Fin u → Bool, ∃ l ≤ u, j * 3 ^ oc ω l * 2 ^ s ≤ 2 ^ (c + l) * 3 ^ q

theorem bad_iff (s q u c j : ℕ) : Bad s q u c j ↔ j * 2 ^ s ≤ 2 ^ (c + u) * 3 ^ q := by
  constructor
  · rintro ⟨ω, l, hl, h⟩
    have h3 : 1 ≤ 3 ^ oc ω l := Nat.one_le_pow _ _ (by norm_num)
    calc j * 2 ^ s ≤ j * 3 ^ oc ω l * 2 ^ s :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h3)
      _ ≤ 2 ^ (c + l) * 3 ^ q := h
      _ ≤ 2 ^ (c + u) * 3 ^ q :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  · intro h
    exact ⟨fun _ => false, u, le_rfl, by rw [oc_false, pow_zero, mul_one]; exact h⟩

theorem count_eq (s q u c J : ℕ) :
    ((Finset.Icc 1 J).filter (fun j => Bad s q u c j)).card =
      min J (2 ^ (c + u) * 3 ^ q / 2 ^ s) := by
  have e : (Finset.Icc 1 J).filter (fun j => Bad s q u c j) =
      Finset.Icc 1 (min J (2 ^ (c + u) * 3 ^ q / 2 ^ s)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, bad_iff, le_min_iff,
      Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ s)]
    tauto
  rw [e, Nat.card_Icc, Nat.add_sub_cancel]

noncomputable def G (s q u c j : ℕ) : ℕ :=
  (Finset.univ.filter (fun ω : Fin u → Bool =>
    ∀ l ≤ u, 2 ^ (c + l) * 3 ^ q < j * 3 ^ oc ω l * 2 ^ s)).card

theorem G_full (s q u c j : ℕ) (h : ¬ Bad s q u c j) : G s q u c j = 2 ^ u := by
  unfold G
  rw [Finset.filter_true_of_mem]
  · simp
  · intro ω _ l hl
    by_contra h'
    exact h ⟨ω, l, hl, not_lt.mp h'⟩

theorem deficit_sum (s q u c J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, (2 ^ u - G s q u c j) ≤ 2 ^ u * min J (2 ^ (c + u) * 3 ^ q / 2 ^ s) := by
  rw [← count_eq]
  calc ∑ j ∈ Finset.Icc 1 J, (2 ^ u - G s q u c j)
      ≤ ∑ j ∈ Finset.Icc 1 J, (if Bad s q u c j then 2 ^ u else 0) := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs with h
        · exact Nat.sub_le _ _
        · rw [G_full s q u c j h]
          simp
    _ = 2 ^ u * ((Finset.Icc 1 J).filter (fun j => Bad s q u c j)).card := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          mul_comm]

theorem deficit_avg (s q u c J : ℕ) :
    ((∑ j ∈ Finset.Icc 1 J, (2 ^ u - G s q u c j) : ℕ) : ℚ) / 2 ^ u ≤
      (2 ^ (c + u) * 3 ^ q : ℚ) / 2 ^ s := by
  set D := ∑ j ∈ Finset.Icc 1 J, (2 ^ u - G s q u c j) with hD
  have h := deficit_sum s q u c J
  rw [← hD] at h
  have h2 : D ≤ 2 ^ u * (2 ^ (c + u) * 3 ^ q / 2 ^ s) :=
    h.trans (Nat.mul_le_mul_left _ (min_le_right _ _))
  have h3 : (((2 ^ (c + u) * 3 ^ q / 2 ^ s : ℕ)) : ℚ) ≤ (2 ^ (c + u) * 3 ^ q : ℚ) / 2 ^ s := by
    have := Nat.cast_div_le (α := ℚ) (m := 2 ^ (c + u) * 3 ^ q) (n := 2 ^ s)
    push_cast at this
    exact this
  have h4 : (D : ℚ) ≤ 2 ^ u * (((2 ^ (c + u) * 3 ^ q / 2 ^ s : ℕ)) : ℚ) := by
    exact_mod_cast h2
  rw [div_le_iff₀ (by positivity)]
  calc (D : ℚ) ≤ 2 ^ u * (((2 ^ (c + u) * 3 ^ q / 2 ^ s : ℕ)) : ℚ) := h4
    _ ≤ 2 ^ u * ((2 ^ (c + u) * 3 ^ q : ℚ) / 2 ^ s) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (2 ^ (c + u) * 3 ^ q : ℚ) / 2 ^ s * 2 ^ u := by ring

end CollatzConjecture.FloorDeficitBound
