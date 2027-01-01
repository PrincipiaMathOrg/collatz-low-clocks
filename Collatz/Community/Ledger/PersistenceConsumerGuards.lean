import Mathlib

/-!
Abstract persistence-consumer guards (thinking-j).

Share-weighted interpolation bounds, the uniform-floor
obstruction/repair (average `>= 1/2` does not imply every
coordinate `>= 1/2`; the sharp repair is
`x_i >= n*c - (n-1)*M`), and ICC maximal-`m` floor maximality
for `cap = 705319/500000`.  Abstract/model-scoped only: no
identification with Collatz route objects, no persistence or
uniform-floor claim for Collatz.
-/

namespace CollatzConjecture.PersistenceConsumerGuards

/-- Share-weighted mean lies between its endpoints. -/
theorem share_weighted_between {a b s : ℝ} (hab : a ≤ b)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    a ≤ (1 - s) * a + s * b ∧ (1 - s) * a + s * b ≤ b ∧
      (1 - s) * a + s * b - a = s * (b - a) := by
  refine ⟨?_, ?_, by ring⟩ <;> nlinarith

/-- Hitting an interior target determines the share exactly. -/
theorem share_weighted_eq_iff {a b s t : ℝ} (hat : a < t)
    (htb : t < b) :
    (1 - s) * a + s * b = t ↔ s = (t - a) / (b - a) := by
  have hba : (0 : ℝ) < b - a := by linarith
  constructor
  · intro h
    rw [eq_div_iff (ne_of_gt hba)]
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- Sharp uniform-floor repair: coordinates bounded above by
`M` with sum at least `n*c` each satisfy
`x_i >= n*c - (n-1)*M`. -/
theorem uniform_floor_repair {n : ℕ} {x : Fin n → ℝ} {c M : ℝ}
    (hM : ∀ i, x i ≤ M) (hsum : n * c ≤ ∑ i, x i) (i : Fin n) :
    n * c - (n - 1 : ℕ) * M ≤ x i := by
  have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
  have herase : ∑ j ∈ Finset.univ.erase i, x j ≤
      (n - 1 : ℕ) * M := by
    calc ∑ j ∈ Finset.univ.erase i, x j
        ≤ ∑ _j ∈ Finset.univ.erase i, M :=
          Finset.sum_le_sum (fun j _ => hM j)
      _ = (n - 1 : ℕ) * M := by
          rw [Finset.sum_const, Finset.card_erase_of_mem
            (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          simp [nsmul_eq_mul]
  have hn : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inr h
    · left; rw [Nat.cast_sub h]; simp
  rcases hn with hn | hn
  · rw [hn] at herase ⊢
    push_cast at herase ⊢
    linarith
  · subst hn; exact Fin.elim0 i

/-- Uniform-floor obstruction: for `n >= 2`, average at least
`1/2` does not imply every coordinate is at least `1/2`
(one `0`, the rest `1`). -/
theorem average_not_uniform_floor {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : Fin n → ℝ, (n : ℝ) / 2 ≤ ∑ i, x i ∧
      ∃ i, x i < 1 / 2 := by
  set z : Fin n := ⟨0, by omega⟩ with hz
  refine ⟨fun j => if j = z then 0 else 1, ?_, z, by simp⟩
  have hzmem : z ∈ Finset.univ := Finset.mem_univ z
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin n => if j = z then (0 : ℝ) else 1) hzmem
  have herase : ∑ j ∈ Finset.univ.erase z,
      (if j = z then (0 : ℝ) else 1) = n - 1 := by
    calc ∑ j ∈ Finset.univ.erase z,
          (if j = z then (0 : ℝ) else 1)
        = ∑ _j ∈ Finset.univ.erase z, (1 : ℝ) :=
          Finset.sum_congr rfl (fun j hj => by
            simp only [Finset.mem_erase, Finset.mem_univ,
              and_true] at hj
            simp [hj])
      _ = n - 1 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hzmem,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one, Nat.cast_sub (by omega : 1 ≤ n)]
          simp
  have hsum : ∑ i, (if i = z then (0 : ℝ) else 1) = n - 1 := by
    have h2 := hsplit
    simp only [↓reduceIte, zero_add] at h2
    rw [← h2, herase]
  rw [hsum]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- ICC cap constant. -/
noncomputable def iccCap : ℝ := 705319 / 500000

theorem iccCap_pos : 0 < iccCap := by norm_num [iccCap]

theorem iccCap_bounds : 1 < iccCap ∧ iccCap < 3 / 2 := by
  norm_num [iccCap]

/-- `m = floor(1 + cap/rho)` is the maximal natural with
`(m - 1) * rho <= cap`, for `rho > 0`. -/
theorem icc_maximal {rho : ℝ} (hrho : 0 < rho) :
    let m := ⌊1 + iccCap / rho⌋₊
    1 ≤ m ∧ ((m : ℝ) - 1) * rho ≤ iccCap ∧
      ∀ k : ℕ, ((k : ℝ) - 1) * rho ≤ iccCap → k ≤ m := by
  intro m
  have hcap : 0 < iccCap := iccCap_pos
  have harg : (0 : ℝ) ≤ 1 + iccCap / rho := by positivity
  have hfloor_le : (m : ℝ) ≤ 1 + iccCap / rho :=
    Nat.floor_le harg
  have hlt : 1 + iccCap / rho < m + 1 :=
    Nat.lt_floor_add_one _
  have hm1 : 1 ≤ m := by
    by_contra h
    push Not at h
    interval_cases m
    · simp only [Nat.cast_zero, zero_add] at hlt
      have hpos : (0 : ℝ) < iccCap / rho := by positivity
      linarith
  refine ⟨hm1, ?_, ?_⟩
  · have h : ((m : ℝ) - 1) ≤ iccCap / rho := by linarith
    rw [le_div_iff₀ hrho] at h
    linarith [h]
  · intro k hk
    by_contra hkm
    push_neg at hkm
    have hk1 : (m : ℝ) + 1 ≤ k := by exact_mod_cast hkm
    have h : iccCap / rho < (k : ℝ) - 1 := by linarith
    rw [div_lt_iff₀ hrho] at h
    linarith

/-- Safe truncated thresholds are sufficient: meeting a
smaller cap `cap' <= cap` implies meeting `cap`.  (Necessity
is not claimed for truncated values.) -/
theorem truncated_threshold_sufficient {rho cap' : ℝ}
    {k : ℕ} (hcap : cap' ≤ iccCap)
    (h : ((k : ℝ) - 1) * rho ≤ cap') :
    ((k : ℝ) - 1) * rho ≤ iccCap :=
  le_trans h hcap

end CollatzConjecture.PersistenceConsumerGuards
