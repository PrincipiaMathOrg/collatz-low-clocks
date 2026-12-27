import Mathlib.Tactic

namespace CollatzConjecture.V3Fiber

/-- Exact 3-adic valuation layer: divisible by `3^k`, not by `3^(k+1)`. -/
def V3Layer (k n : ℕ) : Prop := 3 ^ k ∣ n ∧ ¬ 3 ^ (k + 1) ∣ n

instance (k n : ℕ) : Decidable (V3Layer k n) := by
  unfold V3Layer
  infer_instance

theorem v3Layer_unique {k l n : ℕ} (hk : V3Layer k n) (hl : V3Layer l n) :
    k = l := by
  by_contra hne
  wlog hlt : k < l generalizing k l with H
  · exact H hl hk (Ne.symm hne) (by omega)
  · obtain ⟨-, hnot⟩ := hk
    obtain ⟨hdvd, -⟩ := hl
    exact hnot (dvd_trans (pow_dvd_pow 3 (by omega : k + 1 ≤ l)) hdvd)

/-- Multiplying by a unit mod 3 preserves the exact layer: the
    invariant realizability fiber is stable under unit multipliers. -/
theorem v3Layer_mul_unit {k n u : ℕ} (hu : ¬ 3 ∣ u) (h : V3Layer k n) :
    V3Layer k (u * n) := by
  obtain ⟨hdvd, hnot⟩ := h
  constructor
  · exact dvd_mul_of_dvd_right hdvd u
  · intro hdvd2
    apply hnot
    -- 3^(k+1) prime-power factor: use coprimality with u
    have hcop : Nat.Coprime (3 ^ (k + 1)) u := by
      apply Nat.Coprime.pow_left
      exact (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hu
    exact (Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd2)

/-- The fiber over one modulus step: residues mod `3^(k+1)` in layer `k`
    are exactly `3^k` and `2 * 3^k`. -/
theorem fiber_eq {k : ℕ} :
    (Finset.range (3 ^ (k + 1))).filter (fun n => V3Layer k n)
      = {3 ^ k, 2 * 3 ^ k} := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hn, hdvd, hnot⟩
    obtain ⟨m, hm⟩ := hdvd
    have hpos : 0 < 3 ^ k := by positivity
    have hm3 : m < 3 := by
      rw [hm, pow_succ] at hn
      exact Nat.lt_of_mul_lt_mul_left hn
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hm
      subst hm
      exact hnot (dvd_zero _)
    have hm12 : m = 1 ∨ m = 2 := by omega
    rcases hm12 with rfl | rfl
    · left; rw [hm]; ring
    · right; rw [hm]; ring
  · rintro (rfl | rfl)
    · refine ⟨by rw [pow_succ]; nlinarith [pow_pos (show 0 < 3 by norm_num) k],
        dvd_refl _, ?_⟩
      intro hdvd
      obtain ⟨m, hm⟩ := hdvd
      have hpos : 0 < 3 ^ k := by positivity
      rw [pow_succ] at hm
      have h1 : 1 = 3 * m :=
        Nat.eq_of_mul_eq_mul_left hpos (by linear_combination hm)
      omega
    · refine ⟨by rw [pow_succ]; nlinarith [pow_pos (show 0 < 3 by norm_num) k],
        ⟨2, by ring⟩, ?_⟩
      intro hdvd
      obtain ⟨m, hm⟩ := hdvd
      have hpos : 0 < 3 ^ k := by positivity
      rw [pow_succ] at hm
      have h2 : 2 = 3 * m :=
        Nat.eq_of_mul_eq_mul_left hpos (by linear_combination hm)
      omega

/-- Fiber bound: exactly two residues per modulus step, so the layer
    has density `2 / 3^(k+1)` among residues mod `3^(k+1)`. -/
theorem fiber_card {k : ℕ} :
    ((Finset.range (3 ^ (k + 1))).filter (fun n => V3Layer k n)).card = 2 := by
  rw [fiber_eq]
  have hpos : 0 < 3 ^ k := by positivity
  rw [Finset.card_pair]
  omega

end CollatzConjecture.V3Fiber
