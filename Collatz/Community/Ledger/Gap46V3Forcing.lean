import Mathlib

/-!
# Gap46 rem1 v3 forcing (abstract, conditional)

Formalizes the v3-forcing step of findings note `n-9db320832c`
(thinking-h, slice 2) as a standalone conditional statement.

Given a nondecreasing sequence `O` with `O 1 = 0`, `O 46 ≤ x`, and the
exact equation

  `3^x * (S46 - 8) = 1 + K * 2^x + 9 * 2^c * 3^(x-c)`,

where `S46 = ∑ m ∈ [1,46], 2^(m-1) * (2/3)^(O m)`, `3 ∣ K`
(the note has the stronger `v3(K) = 1`, `K/3 ≡ 1 [MOD 3]`), and
`c + 71 < x + 2` (the note's `e1 = x + 2 - c > 71`), we prove

  `O 46 = x`, `Odd x`, and `Odd #{m ∈ [1,46] : O m = x}`.

Only the mod-3 shadow of the note's argument is needed for these three
conclusions: the right-hand side is `≡ 1 [MOD 3]`, while
`3^x * (S46 - 8) = 3^(x - O 46) * A46` with `A46` an integer, forcing
`O 46 = x`; then `A46 ≡ 2^x * (2^46 - 2^(46-k)) [MOD 3]` where `k` is
the trailing count, and `(-1)^x * (1 - (-1)^k) = 1` in `ZMod 3`
forces both parities.

Scope: this is conditional on the stated equation and hypotheses. The
decoder identification producing the equation, the values of `K`, and
any route callback are NOT proved here.
-/

open Finset

namespace CollatzConjecture.Gap46V3

theorem gap46_v3_forcing (O : ℕ → ℕ) (x K c : ℕ)
    (hO1 : O 1 = 0) (hmono : Monotone O) (hOx : O 46 ≤ x)
    (hK : 3 ∣ K) (hc : c + 71 < x + 2)
    (hEq : (3 : ℚ) ^ x *
        ((∑ m ∈ Icc 1 46, (2 : ℚ) ^ (m - 1) * (2 / 3) ^ (O m)) - 8)
      = ((1 + K * 2 ^ x + 9 * 2 ^ c * 3 ^ (x - c) : ℕ) : ℚ)) :
    O 46 = x ∧ Odd x ∧
      Odd (Finset.filter (fun m => O m = x) (Icc 1 46)).card := by
  have hcx : c < x := by omega
  have hx : 0 < x := by omega
  have hOle : ∀ m ∈ Icc 1 46, O m ≤ O 46 := by
    intro m hm
    exact hmono (mem_Icc.mp hm).2
  -- The integer `A46 = 3^(O 46) * (S46 - 8)`.
  set A46 : ℤ := (∑ m ∈ Icc 1 46,
      (2 : ℤ) ^ (m - 1) * 2 ^ (O m) * 3 ^ (O 46 - O m)) - 8 * 3 ^ (O 46) with hA46
  have hterm : ∀ m ∈ Icc 1 46,
      (3 : ℚ) ^ (O 46) * ((2 : ℚ) ^ (m - 1) * (2 / 3) ^ (O m))
        = (2 : ℚ) ^ (m - 1) * 2 ^ (O m) * 3 ^ (O 46 - O m) := by
    intro m hm
    have hle : O m ≤ O 46 := hOle m hm
    have hsplit : (3 : ℚ) ^ (O 46) = 3 ^ (O m) * 3 ^ (O 46 - O m) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hsplit, div_pow]
    field_simp
  have hA46Q : (A46 : ℚ) = (3 : ℚ) ^ (O 46) *
      ((∑ m ∈ Icc 1 46, (2 : ℚ) ^ (m - 1) * (2 / 3) ^ (O m)) - 8) := by
    rw [hA46, mul_sub, Finset.mul_sum]
    push_cast
    rw [Finset.sum_congr rfl (fun m hm => (hterm m hm).symm)]
    ring
  -- Integer form of the equation.
  have hInt : (3 : ℤ) ^ (x - O 46) * A46
      = ((1 + K * 2 ^ x + 9 * 2 ^ c * 3 ^ (x - c) : ℕ) : ℤ) := by
    have hQ : (((3 : ℤ) ^ (x - O 46) * A46 : ℤ) : ℚ)
        = ((1 + K * 2 ^ x + 9 * 2 ^ c * 3 ^ (x - c) : ℕ) : ℚ) := by
      push_cast
      rw [hA46Q, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hOx]
      exact_mod_cast hEq
    exact_mod_cast hQ
  -- Right-hand side is `1` in `ZMod 3`.
  have hRHS : (((1 + K * 2 ^ x + 9 * 2 ^ c * 3 ^ (x - c) : ℕ) : ℤ) : ZMod 3)
      = 1 := by
    have hK0 : (K : ZMod 3) = 0 := by
      obtain ⟨t, ht⟩ := hK
      rw [ht]
      push_cast
      simp [show (3 : ZMod 3) = 0 from by decide]
    push_cast
    rw [hK0]
    simp [show (3 : ZMod 3) = 0 from by decide,
      show x - c ≠ 0 from by omega]
  -- Hence `O 46 = x`: otherwise the left side is `0` in `ZMod 3`.
  have hO46 : O 46 = x := by
    by_contra hne
    have hlt : O 46 < x := lt_of_le_of_ne hOx hne
    have hcast := congrArg (fun z : ℤ => (z : ZMod 3)) hInt
    rw [hRHS] at hcast
    push_cast at hcast
    rw [show (3 : ZMod 3) = 0 from by decide,
      zero_pow (by omega : x - O 46 ≠ 0), zero_mul] at hcast
    exact one_ne_zero hcast.symm
  -- Now `(A46 : ZMod 3) = 1`.
  have hA46Z : (A46 : ZMod 3) = 1 := by
    have h1 : (3 : ℤ) ^ (x - O 46) = 1 := by rw [hO46]; simp
    rw [h1, one_mul] at hInt
    have hcast := congrArg (fun z : ℤ => (z : ZMod 3)) hInt
    rw [hRHS] at hcast
    exact hcast
  -- Compute `(A46 : ZMod 3)` via the trailing block.
  set s := Finset.filter (fun m => O m = x) (Icc 1 46) with hs
  have h46s : 46 ∈ s := by
    rw [hs, mem_filter, mem_Icc]
    exact ⟨⟨by norm_num, le_refl 46⟩, hO46⟩
  set j0 := s.min' ⟨46, h46s⟩ with hj0
  have hj0s : j0 ∈ s := s.min'_mem _
  have hj0mem : j0 ∈ Icc 1 46 ∧ O j0 = x := by
    have := hj0s
    rw [hs, mem_filter] at this
    exact this
  have hs_eq : s = Icc j0 46 := by
    ext m
    constructor
    · intro hm
      rw [mem_Icc]
      have hm46 : m ≤ 46 := (mem_Icc.mp (mem_filter.mp hm).1).2
      exact ⟨s.min'_le m hm, hm46⟩
    · intro hm
      rw [mem_Icc] at hm
      rw [hs, mem_filter, mem_Icc]
      have hj0ge : 1 ≤ j0 := (mem_Icc.mp hj0mem.1).1
      refine ⟨⟨by omega, hm.2⟩, ?_⟩
      have hge : x ≤ O m := by
        rw [← hj0mem.2]
        exact hmono hm.1
      have hle : O m ≤ x := by
        rw [← hO46]
        exact hmono hm.2
      omega
  have hk : s.card = 47 - j0 := by
    rw [hs_eq, Nat.card_Icc]
  have hgeom : (∑ m ∈ Icc j0 46, (2 : ZMod 3) ^ (m - 1))
      = 2 ^ 46 - 2 ^ (j0 - 1) := by
    have hj0le : j0 ≤ 46 := (mem_Icc.mp hj0mem.1).2
    have hj0ge : 1 ≤ j0 := (mem_Icc.mp hj0mem.1).1
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Order.succ_eq_add_one]
    have hshift : ∀ i ∈ range (46 + 1 - j0),
        (2 : ZMod 3) ^ (j0 + i - 1) = 2 ^ (j0 - 1) * 2 ^ i := by
      intro i _
      rw [← pow_add]
      congr 1
      omega
    rw [Finset.sum_congr rfl hshift, ← Finset.mul_sum]
    have hsum : (∑ i ∈ range (46 + 1 - j0), (2 : ZMod 3) ^ i)
        = 2 ^ (46 + 1 - j0) - 1 := by
      rw [geom_sum_eq (by decide : (2 : ZMod 3) ≠ 1)]
      ring
    rw [hsum]
    have hprod : (2 : ZMod 3) ^ (j0 - 1) * 2 ^ (46 + 1 - j0) = 2 ^ 46 := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination hprod
  have hA46calc : (A46 : ZMod 3)
      = (2 : ZMod 3) ^ x * (2 ^ 46 - 2 ^ (46 - s.card)) := by
    have htermZ : ∀ m ∈ Icc 1 46,
        (2 : ZMod 3) ^ (m - 1) * 2 ^ (O m) * 3 ^ (O 46 - O m)
          = if O m = x then (2 : ZMod 3) ^ (m - 1) * 2 ^ x else 0 := by
      intro m hm
      by_cases hmx : O m = x
      · rw [if_pos hmx, hO46, hmx]
        simp
      · rw [if_neg hmx]
        have hle : O m ≤ x := by
          rw [← hO46]
          exact hmono (mem_Icc.mp hm).2
        have hpos : 0 < O 46 - O m := by omega
        rw [show (3 : ZMod 3) = 0 from by decide,
          zero_pow (by omega : O 46 - O m ≠ 0)]
        simp
    rw [hA46]
    push_cast
    rw [Finset.sum_congr rfl htermZ, ← Finset.sum_filter]
    have h8 : (8 : ZMod 3) * (3 : ZMod 3) ^ (O 46) = 0 := by
      rw [show (3 : ZMod 3) = 0 from by decide,
        zero_pow (by omega : O 46 ≠ 0)]
      simp
    rw [h8, sub_zero, ← hs, hs_eq]
    rw [Finset.sum_congr rfl (g := fun m => (2 : ZMod 3) ^ x * 2 ^ (m - 1))
      (fun m _ => by ring), ← Finset.mul_sum, hgeom]
    congr 2
    congr 1
    rw [Nat.card_Icc]
    have hj0le : j0 ≤ 46 := (mem_Icc.mp hj0mem.1).2
    have hj0ge : 1 ≤ j0 := (mem_Icc.mp hj0mem.1).1
    omega
  -- Parity conclusion in `ZMod 3`.
  have hZ : (2 : ZMod 3) ^ x * (2 ^ 46 - 2 ^ (46 - s.card)) = 1 := by
    rw [← hA46calc]
    exact hA46Z
  have hk46 : s.card ≤ 46 := by
    have h := Finset.card_filter_le (Icc 1 46) (fun m => O m = x)
    rw [Nat.card_Icc] at h
    omega
  have hpar : ∀ n : ℕ, (2 : ZMod 3) ^ n = if Even n then 1 else -1 := by
    intro n
    have h2 : (2 : ZMod 3) = -1 := by decide
    rw [h2]
    by_cases hn : Even n
    · rw [if_pos hn, hn.neg_one_pow]
    · rw [if_neg hn, (Nat.not_even_iff_odd.mp hn).neg_one_pow]
  rw [hpar x, hpar 46, hpar (46 - s.card)] at hZ
  have h46even : Even 46 := by decide
  rw [if_pos h46even] at hZ
  have hcard_par : Even (46 - s.card) ↔ Even s.card := by
    constructor <;> intro h <;> obtain ⟨t, ht⟩ := h
    · exact ⟨23 - t, by omega⟩
    · exact ⟨23 - t, by omega⟩
  by_cases hxpar : Even x
  · rw [if_pos hxpar] at hZ
    by_cases hkpar : Even s.card
    · rw [if_pos (hcard_par.mpr hkpar)] at hZ
      exact absurd hZ (by decide)
    · rw [if_neg (fun h => hkpar (hcard_par.mp h))] at hZ
      exact absurd hZ (by decide)
  · have hxodd : Odd x := Nat.not_even_iff_odd.mp hxpar
    rw [if_neg hxpar] at hZ
    by_cases hkpar : Even s.card
    · rw [if_pos (hcard_par.mpr hkpar)] at hZ
      exact absurd hZ (by decide)
    · exact ⟨hO46, hxodd, Nat.not_even_iff_odd.mp hkpar⟩

#print axioms gap46_v3_forcing

end CollatzConjecture.Gap46V3
