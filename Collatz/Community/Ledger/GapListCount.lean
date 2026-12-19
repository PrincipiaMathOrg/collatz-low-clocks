import Mathlib

/-!
# Gap-list count and entropy bound

Formalization of `lean-660cace94bd7`:

(1) The number of lists `(g_1, ..., g_s)` of naturals with sum `≤ j`
equals `binom(s + j, j)` (stars and bars).

(2) For `j ≤ β * s` with `β = log₂ 3 - 1`, `binom(s + j, j) ≤ 3 ^ s`;
the explicit rational constant is `C = 3`, from
`binom(s + j, j) ≤ 2 ^ (s + j) ≤ 3 ^ s`, using `2 ^ (log₂ 3) = 3`.
(The sharper `2.84` from `n-bcff68cb46` would need monotonicity of
`f(r) = (1 + r) ^ (1 + r) / r ^ r` plus a numeric bound at
`r = log₂ 3 - 1`.)

Serves the thin hitting-set size for `G_σ` in
`EQ ⇒ N₀ = o(3 ^ M) ⇒ StepOnS` toward `noDivergentOrbit` /
`noNontrivialCycle`. Neither open step is discharged here.
-/

namespace GapListCount

open Finset

/-- Hockey-stick identity. -/
lemma hockey (s j : ℕ) :
    ∑ m ∈ Finset.range (j + 1), Nat.choose (s + m) s =
      Nat.choose (s + j + 1) (s + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    have e1 : s + (j + 1) = s + j + 1 := by omega
    rw [e1]
    have h := Nat.choose_succ_succ (s + j + 1) s
    simp only [Nat.succ_eq_add_one] at h
    omega

/-- Number of lists `g : Fin s → ℕ` with entries `≤ j` and sum `≤ j`. -/
def cnt (s j : ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin s => Finset.range (j + 1))).filter
    (fun g => ∑ i, g i ≤ j)).card

/-- Stars and bars: `cnt s j = binom(s + j, j)`. -/
lemma cnt_eq (s j : ℕ) : cnt s j = Nat.choose (s + j) j := by
  induction s generalizing j with
  | zero => simp [cnt, Fintype.card_piFinset]
  | succ s ih =>
    have hfiber : ∀ a ∈ Finset.range (j + 1),
        (((Fintype.piFinset (fun _ : Fin (s + 1) => Finset.range (j + 1))).filter
          (fun g => ∑ i, g i ≤ j)).filter (fun g => g 0 = a)).card =
          cnt s (j - a) := by
      intro a ha
      rw [Finset.mem_range] at ha
      rw [cnt]
      apply Finset.card_bij (fun g _ => Fin.tail g)
      · intro g hg
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hg ⊢
        obtain ⟨⟨hg0, hgsum⟩, hghead⟩ := hg
        have hsum : g 0 + ∑ i : Fin s, g i.succ = ∑ i : Fin (s + 1), g i :=
          (Fin.sum_univ_succ g).symm
        constructor
        · intro i
          have hle : g i.succ ≤ ∑ k : Fin s, g k.succ :=
            Finset.single_le_sum (f := fun k : Fin s => g k.succ)
              (fun k _ => Nat.zero_le _) (Finset.mem_univ i)
          have hti : Fin.tail g i = g i.succ := rfl
          rw [hti]
          omega
        · have htail : ∑ i : Fin s, Fin.tail g i = ∑ i : Fin s, g i.succ := rfl
          omega
      · intro g₁ hg₁ g₂ hg₂ hgg
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hg₁ hg₂
        funext i
        refine Fin.cases ?_ ?_ i
        · rw [hg₁.2, hg₂.2]
        · intro i
          have := congr_fun hgg i
          exact this
      · intro h hh
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hh
        obtain ⟨hh0, hhsum⟩ := hh
        refine ⟨Fin.cons a h, ?_, ?_⟩
        · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
          constructor
          · constructor
            · intro i
              refine Fin.cases ?_ ?_ i
              · simp only [Fin.cons_zero]
                omega
              · intro i
                simp only [Fin.cons_succ]
                have := hh0 i
                omega
            · rw [Fin.sum_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ]
              omega
          · simp only [Fin.cons_zero]
        · funext i
          exact Fin.cons_succ (α := fun _ : Fin (s + 1) => ℕ) a h i
    have hcard : cnt (s + 1) j =
        ∑ a ∈ Finset.range (j + 1), cnt s (j - a) := by
      rw [cnt, Finset.card_eq_sum_card_fiberwise (f := fun g : Fin (s + 1) → ℕ => g 0)
        (t := Finset.range (j + 1))]
      · exact Finset.sum_congr rfl hfiber
      · intro g hg
        obtain ⟨hg0, hgsum⟩ := Finset.mem_filter.mp hg
        simp only [Finset.mem_coe, Finset.mem_range]
        have hle : g 0 ≤ ∑ k : Fin (s + 1), g k :=
          Finset.single_le_sum (fun k _ => Nat.zero_le _) (Finset.mem_univ _)
        have hg0' : g 0 < j + 1 :=
          Finset.mem_range.mp (Fintype.mem_piFinset.mp hg0 0)
        omega
    rw [hcard]
    have h1 : ∀ a ∈ Finset.range (j + 1),
        cnt s (j - a) = Nat.choose (s + (j - a)) (j - a) := fun a _ => ih (j - a)
    rw [Finset.sum_congr rfl h1]
    have h2 : ∑ a ∈ Finset.range (j + 1), Nat.choose (s + (j - a)) (j - a) =
        ∑ m ∈ Finset.range (j + 1), Nat.choose (s + m) m := by
      have h := Finset.sum_range_reflect (fun m => Nat.choose (s + m) m) (j + 1)
      have e : ∀ a : ℕ, j + 1 - 1 - a = j - a := fun a => by omega
      simp only [e] at h
      exact h
    rw [h2]
    have h3 : ∀ m : ℕ, Nat.choose (s + m) m = Nat.choose (s + m) s := by
      intro m
      have e : s + m - m = s := by omega
      rw [← Nat.choose_symm (Nat.le_add_left m s), e]
    rw [Finset.sum_congr rfl (fun m _ => h3 m), hockey]
    have e4 : s + j + 1 = s + 1 + j := by omega
    rw [e4, ← Nat.choose_symm (show j ≤ s + 1 + j by omega)]
    congr 2
    omega

/-- Entropy bound with the explicit rational constant `C = 3`:
for `j ≤ (log₂ 3 - 1) * s`, `binom(s + j, j) ≤ 3 ^ s`. -/
lemma choose_le_pow_three {s j : ℕ}
    (hj : (j : ℝ) ≤ (Real.log 3 / Real.log 2 - 1) * (s : ℝ)) :
    (Nat.choose (s + j) j : ℝ) ≤ (3 : ℝ) ^ s := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hnat : Nat.choose (s + j) j ≤ 2 ^ (s + j) := by
    have hsum : ∑ k ∈ Finset.range (s + j + 1), Nat.choose (s + j) k =
        2 ^ (s + j) := Nat.sum_range_choose _
    have hle := Finset.single_le_sum (s := Finset.range (s + j + 1))
      (fun k _ => Nat.zero_le (Nat.choose (s + j) k))
      (Finset.mem_range.mpr (show j < s + j + 1 by omega))
    rwa [hsum] at hle
  have h2L : (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have e : Real.log 2 * (Real.log 3 / Real.log 2) = Real.log 3 := by
      field_simp
    rw [e, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have hexp : (s : ℝ) + (j : ℝ) ≤ (Real.log 3 / Real.log 2) * (s : ℝ) := by
    linarith [hj]
  have hcast : ((Nat.choose (s + j) j : ℕ) : ℝ) ≤ (2 : ℝ) ^ (s + j) := by
    exact_mod_cast hnat
  have hpow : (2 : ℝ) ^ (s + j) ≤ (3 : ℝ) ^ s := by
    have h3 : (2 : ℝ) ^ (s + j) = (2 : ℝ) ^ ((s : ℝ) + (j : ℝ)) := by
      rw [← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    have h2 : (2 : ℝ) ^ ((Real.log 3 / Real.log 2) * (s : ℝ)) = (3 : ℝ) ^ s := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), h2L, Real.rpow_natCast]
    calc (2 : ℝ) ^ (s + j) = (2 : ℝ) ^ ((s : ℝ) + (j : ℝ)) := h3
      _ ≤ (2 : ℝ) ^ ((Real.log 3 / Real.log 2) * (s : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (3 : ℝ) ^ s := h2
  exact le_trans hcast hpow

end GapListCount
