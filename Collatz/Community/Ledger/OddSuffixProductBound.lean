import Mathlib

/-!
Uniform suffix product bound (n-60c7d210cc): for pairwise distinct odd naturals
`x ≥ 3`, `(∏ 3x/(3x-1))^4 ≤ length + 1`.  Proof: induct by removing the maximum
`a`; with `n` other elements, `a ≥ 2n+3`, and `(3a/(3a-1))^4 · (n+1) ≤ n+2`.
-/

namespace CollatzConjecture.OddSuffixProductBound

/-- A finset of odd numbers in `[3, a]` has at most `a/2` elements. -/
theorem card_le_half (t : Finset ℕ) (a : ℕ) (h : ∀ x ∈ t, Odd x ∧ 3 ≤ x ∧ x ≤ a) :
    t.card ≤ a / 2 := by
  calc t.card ≤ (Finset.Icc 1 (a / 2)).card := by
        apply Finset.card_le_card_of_injOn (fun x => x / 2)
        · intro x hx
          obtain ⟨h1, h2, h3⟩ := h x hx
          rw [Nat.odd_iff] at h1
          simp only [Finset.mem_coe, Finset.mem_Icc]
          constructor <;> omega
        · intro x hx y hy hxy
          have hx' := (h x hx).1
          have hy' := (h y hy).1
          rw [Nat.odd_iff] at hx' hy'
          simp only at hxy
          omega
    _ = a / 2 := by simp

/-- One factor: for `x ≥ 2n+3`, `(3x/(3x-1))^4 · (n+1) ≤ n+2`. -/
theorem factor_bound (n x : ℕ) (hx : 2 * n + 3 ≤ x) :
    ((3 * x : ℚ) / (3 * x - 1)) ^ 4 * (n + 1) ≤ n + 2 := by
  have hxq : (2 * n + 3 : ℚ) ≤ x := by exact_mod_cast hx
  have hy : (6 * n + 8 : ℚ) ≤ 3 * x - 1 := by linarith
  have hn : (0 : ℚ) ≤ n := by positivity
  have ypos : (0 : ℚ) < 3 * x - 1 := by linarith
  set c : ℚ := 1 / (3 * x - 1) with hc
  have hf : (3 * x : ℚ) / (3 * x - 1) = 1 + c := by
    rw [hc]; field_simp; ring
  have c0 : 0 ≤ c := by positivity
  have hcy : c * (3 * x - 1) = 1 := by rw [hc]; field_simp
  have c1 : c * (6 * n + 8) ≤ 1 := by
    calc c * (6 * n + 8) ≤ c * (3 * x - 1) := mul_le_mul_of_nonneg_left hy c0
      _ = 1 := hcy
  have c8 : c ≤ 1 / 8 := by nlinarith
  have c2 : c ^ 2 ≤ c / 8 := by nlinarith
  have c3 : c ^ 3 ≤ c / 64 := by nlinarith
  have c4 : c ^ 4 ≤ c / 512 := by nlinarith
  have hpow : (1 + c) ^ 4 ≤ 1 + 5 * c := by nlinarith
  rw [hf]
  have hn1 : (0 : ℚ) ≤ n + 1 := by positivity
  calc (1 + c) ^ 4 * (n + 1) ≤ (1 + 5 * c) * (n + 1) := mul_le_mul_of_nonneg_right hpow hn1
    _ ≤ n + 2 := by nlinarith

theorem prod_pow_le (s : Finset ℕ) (h : ∀ x ∈ s, Odd x ∧ 3 ≤ x) :
    (∏ x ∈ s, (3 * x : ℚ) / (3 * x - 1)) ^ 4 ≤ s.card + 1 := by
  revert h
  refine Finset.induction_on_max s (by intro _; simp) ?_
  intro a s ha ih h
  have has : a ∉ s := fun hm => lt_irrefl a (ha a hm)
  have hcard : (insert a s).card = s.card + 1 := by simp [has]
  have ih' := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
  have hle : (insert a s).card ≤ a / 2 :=
    card_le_half (insert a s) a (fun x hx => by
      refine ⟨(h x hx).1, (h x hx).2, ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hm
      · exact le_rfl
      · exact (ha x hm).le)
  have hodd := (h a (Finset.mem_insert_self a s)).1
  rw [Nat.odd_iff] at hodd
  have ha2 : 2 * s.card + 3 ≤ a := by omega
  have key := factor_bound s.card a ha2
  rw [Finset.prod_insert has, hcard, mul_pow]
  push_cast
  have hP : 0 ≤ (∏ x ∈ s, (3 * x : ℚ) / (3 * x - 1)) ^ 4 := by positivity
  have hF : 0 ≤ ((3 * a : ℚ) / (3 * a - 1)) ^ 4 := by positivity
  calc ((3 * a : ℚ) / (3 * a - 1)) ^ 4 * (∏ x ∈ s, (3 * x : ℚ) / (3 * x - 1)) ^ 4
      ≤ ((3 * a : ℚ) / (3 * a - 1)) ^ 4 * (s.card + 1) := mul_le_mul_of_nonneg_left ih' hF
    _ ≤ s.card + 1 + 1 := by linarith

/-- List form: pairwise distinct odd naturals `≥ 3`. -/
theorem list_prod_pow_le (l : List ℕ) (hl : l.Nodup) (h : ∀ x ∈ l, Odd x ∧ 3 ≤ x) :
    ((l.map fun x : ℕ => (3 * (x : ℚ)) / (3 * (x : ℚ) - 1)).prod) ^ 4 ≤ l.length + 1 := by
  have := prod_pow_le l.toFinset (fun x hx => h x (List.mem_toFinset.mp hx))
  rwa [List.prod_toFinset _ hl, List.toFinset_card_of_nodup hl] at this

end CollatzConjecture.OddSuffixProductBound
