import Mathlib

/-!
Optimal subprogression density (abstract core).

Consumer chain: Row314 extremal-cylinder pointwise avoidance toward
`noDivergentOrbit` / `noNontrivialCycle`. This file proves the exact
density core for a residue-class subprogression: in `[0, k*d)` the
class `a mod d` (with `a < d`) has exactly `k` elements, so its
density is exactly `1/d` on complete blocks and cannot be improved;
in a general interval `[0, N)` the count is within `1` of `N/d`.
The identification of the extremal constant `g*` with this density
and the uniform condition bound in the Row314 setting are NOT claimed
here; they remain caller hypotheses.
-/

namespace SubprogressionDensity

/-- Count of `x < N` with `x % d = a`. -/
def cnt (a d N : ℕ) : ℕ :=
  ((Finset.range N).filter fun x => x % d = a).card

/-- Lower bound by the explicit representatives `a, a+d, a+2d, ...`. -/
theorem le_cnt (a d N : ℕ) (ha : a < d) :
    (N - a) / d ≤ cnt a d N ∨ N ≤ a := by
  by_cases hN : N ≤ a
  · exact Or.inr hN
  · left
    push_neg at hN
    -- injection k ↦ a + d*k from range ((N-a)/d) into the filter
    have hmaps : ∀ k ∈ Finset.range ((N - a) / d),
        a + d * k ∈ (Finset.range N).filter (fun x => x % d = a) := by
      intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · have h1 : d * k ≤ N - a - 1 ∨ d * k < N - a := by
          have h2 : k < (N - a) / d := hk
          have h3 : d * k < d * ((N - a) / d) ∨ d = 0 := by
            by_cases hd : d = 0
            · exact Or.inr hd
            · left
              exact Nat.mul_lt_mul_of_pos_left h2 (Nat.pos_of_ne_zero hd)
          rcases h3 with h3 | hd
          · right
            calc d * k < d * ((N - a) / d) := h3
              _ ≤ N - a := Nat.mul_div_le _ _
          · omega
        omega
      · have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
        rw [Nat.add_mul_mod_self_left a d k]
        exact Nat.mod_eq_of_lt ha
    have hinj : Set.InjOn (fun k => a + d * k) (Finset.range ((N - a) / d)) := by
      intro x _ y _ hxy
      simp only at hxy
      have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
      have : d * x = d * y := by omega
      exact Nat.eq_of_mul_eq_mul_left hd this
    calc (N - a) / d = (Finset.range ((N - a) / d)).card := by
            rw [Finset.card_range]
      _ ≤ cnt a d N :=
          Finset.card_le_card_of_injOn _ hmaps hinj

/-- Upper bound by the quotient map `x ↦ x / d`, injective on a class. -/
theorem cnt_le (a d N : ℕ) (ha : a < d) :
    cnt a d N ≤ N / d + 1 := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have hmaps : ∀ x ∈ (Finset.range N).filter (fun x => x % d = a),
      x / d ∈ Finset.range (N / d + 1) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    have : x / d ≤ N / d := Nat.div_le_div_right (le_of_lt hx.1)
    omega
  have hinj : Set.InjOn (fun x => x / d)
      ((Finset.range N).filter (fun x => x % d = a)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hx hy
    simp only at hxy
    have hx2 : x = d * (x / d) + a := by
      rw [← hx.2]; exact (Nat.div_add_mod x d).symm
    have hy2 : y = d * (y / d) + a := by
      rw [← hy.2]; exact (Nat.div_add_mod y d).symm
    rw [hx2, hy2, hxy]
  calc cnt a d N ≤ (Finset.range (N / d + 1)).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = N / d + 1 := Finset.card_range _

/-- Floor bound: `N / d` representatives always fit. -/
theorem div_le_cnt (a d N : ℕ) (ha : a < d) : N / d ≤ cnt a d N := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have hmaps : ∀ j ∈ Finset.range (N / d),
      a + d * j ∈ (Finset.range N).filter (fun x => x % d = a) := by
    intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · have h1 : d * j ≤ d * (N / d - 1) ∨ N / d = 0 := by
        rcases Nat.eq_zero_or_pos (N / d) with hq | hq
        · exact Or.inr hq
        · left
          exact Nat.mul_le_mul_left d (by omega)
      rcases h1 with h1 | hq
      · have h2 : d * (N / d - 1) = d * (N / d) - d := by
          rw [Nat.mul_sub, mul_one]
        have h3 : d * (N / d) ≤ N := Nat.mul_div_le N d
        have h4 : d ≤ d * (N / d) := by
          calc d = d * 1 := by ring
            _ ≤ d * (N / d) := Nat.mul_le_mul_left d (by omega)
        calc a + d * j ≤ a + (d * (N / d) - d) := by omega
          _ < d * (N / d) := by omega
          _ ≤ N := h3
      · omega
    · rw [Nat.add_mul_mod_self_left a d j]
      exact Nat.mod_eq_of_lt ha
  have hinj : Set.InjOn (fun j => a + d * j) (Finset.range (N / d)) := by
    intro x _ y _ hxy
    simp only at hxy
    have : d * x = d * y := by omega
    exact Nat.eq_of_mul_eq_mul_left hd this
  calc N / d = (Finset.range (N / d)).card := by rw [Finset.card_range]
    _ ≤ cnt a d N := Finset.card_le_card_of_injOn _ hmaps hinj

/-- Exact count on complete blocks: density exactly `1/d`, optimal. -/
theorem cnt_mul (a d k : ℕ) (ha : a < d) :
    cnt a d (k * d) = k := by
  apply le_antisymm
  · -- quotient injection into range k
    have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
    have hmaps : ∀ x ∈ (Finset.range (k * d)).filter (fun x => x % d = a),
        x / d ∈ Finset.range k := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
      by_contra h
      push_neg at h
      have : k * d ≤ x := by
        calc k * d ≤ (x / d) * d := Nat.mul_le_mul_right d h
          _ ≤ x := Nat.div_mul_le_self x d
      omega
    have hinj : Set.InjOn (fun x => x / d)
        ((Finset.range (k * d)).filter (fun x => x % d = a)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hx hy
      simp only at hxy
      have hx2 : x = d * (x / d) + a := by
        rw [← hx.2]; exact (Nat.div_add_mod x d).symm
      have hy2 : y = d * (y / d) + a := by
        rw [← hy.2]; exact (Nat.div_add_mod y d).symm
      rw [hx2, hy2, hxy]
    calc cnt a d (k * d) ≤ (Finset.range k).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ = k := Finset.card_range _
  · -- representatives a + d*j for j < k
    have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
    have hmaps : ∀ j ∈ Finset.range k,
        a + d * j ∈ (Finset.range (k * d)).filter (fun x => x % d = a) := by
      intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · have h1 : d * j ≤ d * (k - 1) ∨ k = 0 := by
          rcases Nat.eq_zero_or_pos k with hk | hk
          · exact Or.inr hk
          · left
            exact Nat.mul_le_mul_left d (by omega)
        rcases h1 with h1 | hk
        · have h2 : d * (k - 1) = k * d - d := by
            rw [Nat.mul_sub, mul_one, Nat.mul_comm k d]
          have hkd : d ≤ k * d := by
            calc d = 1 * d := by ring
              _ ≤ k * d := Nat.mul_le_mul_right d (by omega)
          calc a + d * j ≤ a + (k * d - d) := by omega
            _ < k * d := by omega
        · omega
      · rw [Nat.add_mul_mod_self_left a d j]
        exact Nat.mod_eq_of_lt ha
    have hinj : Set.InjOn (fun j => a + d * j) (Finset.range k) := by
      intro x _ y _ hxy
      simp only at hxy
      have : d * x = d * y := by omega
      exact Nat.eq_of_mul_eq_mul_left hd this
    calc k = (Finset.range k).card := by rw [Finset.card_range]
      _ ≤ cnt a d (k * d) := Finset.card_le_card_of_injOn _ hmaps hinj

/-- Rational density bounds: count within `1` of `N/d`. -/
theorem cnt_density_bounds (a d N : ℕ) (ha : a < d) :
    (N : ℚ) / d - 1 ≤ cnt a d N ∧ (cnt a d N : ℚ) ≤ N / d + 1 := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  constructor
  · have h1 : N / d ≤ cnt a d N := div_le_cnt a d N ha
    have h2 : (N : ℚ) / d - 1 ≤ ((N / d : ℕ) : ℚ) := by
      have h4 := Nat.div_add_mod N d
      have h5 : N % d < d := Nat.mod_lt _ hd
      have h6 : (d : ℚ) * ((N / d : ℕ) : ℚ) + ((N % d : ℕ) : ℚ) = N := by
        exact_mod_cast h4
      have h8 : ((N % d : ℕ) : ℚ) < d := by exact_mod_cast h5
      rw [div_sub_one (by positivity : (d : ℚ) ≠ 0),
        div_le_iff₀ (by positivity : (0 : ℚ) < d)]
      have h10 : (((N / d : ℕ) : ℚ)) * d = d * (((N / d : ℕ) : ℚ)) := by ring
      linarith [h6, h8, h10]
    exact le_trans h2 (by exact_mod_cast h1)
  · have h := cnt_le a d N ha
    have h2 : (N / d : ℕ) ≤ (N : ℚ) / d := Nat.cast_div_le
    have h3 : (cnt a d N : ℚ) ≤ ((N / d + 1 : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at h3
    linarith

end SubprogressionDensity
