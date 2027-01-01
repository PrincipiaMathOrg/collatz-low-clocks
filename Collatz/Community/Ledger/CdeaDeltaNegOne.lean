import Mathlib.Tactic

namespace CollatzConjecture.CdeaDeltaNegOne

/-- Order values for `delta = -1` (counts `A^a C^(s-1) D^d E^s`,
`r = s + a`, `k = s + d`), from the closed forms in n-b20879ab02 and
the block maps `A: v ↦ (v-2)/2`, `C: v ↦ (v+c)/2`, `D: v ↦ (3v+c)/2`,
`E: v ↦ (3v-2)/2` iterated over each block, starting at `v = 0`.
Identification with concrete Q(B) data is a caller hypothesis. -/
noncomputable def valCDEA (c : ℝ) (s a d : ℕ) : ℝ :=
  c * (3 / 2) ^ (s + d) * (1 / 2) ^ a * (2 - (1 / 2) ^ (s - 1))
    - (c + 2) * (1 / 2) ^ a * (3 / 2) ^ s + 4 * (1 / 2) ^ a - 2

noncomputable def valACDE (c : ℝ) (r k t : ℕ) : ℝ :=
  (3 / 2) ^ k * (2 * c - (1 / 2) ^ (t - 1) * ((c + 2) - 2 * (1 / 2) ^ (r - t)))
    + 2 - (c + 2) * (3 / 2) ^ t

noncomputable def valDEAC (c : ℝ) (r k t : ℕ) : ℝ :=
  (1 / 2) ^ (t - 1) * ((1 / 2) ^ (r - t)
      * ((3 / 2) ^ t * (c * ((3 / 2) ^ (k - t) - 1)) + 2 * (1 - (3 / 2) ^ t))
      - 2 * (1 - (1 / 2) ^ (r - t))) + c * (1 - (1 / 2) ^ (t - 1))

noncomputable def valEACD (c : ℝ) (r k t : ℕ) : ℝ :=
  (3 / 2) ^ (k - t) * ((1 / 2) ^ (t - 1)
      * ((1 / 2) ^ (r - t) * (2 * (1 - (3 / 2) ^ t)) - 2 * (1 - (1 / 2) ^ (r - t)))
      + c * (1 - (1 / 2) ^ (t - 1))) + c * ((3 / 2) ^ (k - t) - 1)

/-- A rescue partner exists in `[1, min r k]`. -/
def PartnerExists (c : ℝ) (s a d : ℕ) : Prop :=
  ∃ t : ℕ, 1 ≤ t ∧ t ≤ min (s + a) (s + d) ∧
    (valCDEA c s a d ≤ valACDE c (s + a) (s + d) t ∨
     valCDEA c s a d ≤ valDEAC c (s + a) (s + d) t ∨
     valCDEA c s a d ≤ valEACD c (s + a) (s + d) t)

theorem pow_half_le {n : ℕ} (hn : 1 ≤ n) : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ]
  have h : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [h, show (0:ℝ) ≤ (1/2)^m by positivity]

theorem pow_three_half_ge {m n : ℕ} (h : m ≤ n) :
    (3 / 2 : ℝ) ^ m ≤ (3 / 2) ^ n :=
  pow_le_pow_right₀ (by norm_num) h

-- Main theorem (paper n-838d188f73): for 2/3 <= c <= 8/9, CDEA is
-- eliminated by a partner in [1, min r k], except possibly at
-- (s, a, d) = (2, 1, 2) with 36/47 < c < 8/9.
set_option maxHeartbeats 1600000 in
theorem cdea_eliminated {c : ℝ} {s a d : ℕ} (hs : 1 ≤ s)
    (hc1 : 2 / 3 ≤ c) (hc2 : c ≤ 8 / 9)
    (hnex : ¬ ((s = 2 ∧ a = 1 ∧ d = 2) ∧ 36 / 47 < c ∧ c < 8 / 9)) :
    PartnerExists c s a d := by
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨s, hs, by simp, Or.inl ?_⟩
    unfold valCDEA valACDE
    simp
    ring_nf
    exact le_refl _
  by_cases hs1 : s = 1
  · subst hs1
    refine ⟨1, le_refl 1, by simp, Or.inr (Or.inl ?_)⟩
    unfold valCDEA valDEAC
    simp [pow_succ]
    ring_nf
    exact le_refl _
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
  have hs2 : 2 ≤ s := by omega
  -- Exception tuple with c outside the open window.
  by_cases hexc : s = 2 ∧ a = 1 ∧ d = 2
  · obtain ⟨rfl, rfl, rfl⟩ := hexc
    by_cases hc89 : c = 8 / 9
    · refine ⟨3, by norm_num, by norm_num, Or.inl ?_⟩
      unfold valCDEA valACDE
      norm_num [hc89]
    · have hc36 : c ≤ 36 / 47 := by
        by_contra h
        push_neg at h
        exact hnex ⟨⟨rfl, rfl, rfl⟩, h, lt_of_le_of_ne hc2 hc89⟩
      refine ⟨2, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
      unfold valCDEA valDEAC
      norm_num
      linarith
  -- Common bounds.
  have hX : (1 / 2 : ℝ) ^ a ≤ 1 / 2 := pow_half_le ha1
  have hX0 : (0 : ℝ) < (1 / 2) ^ a := by positivity
  have hY : (1 / 2 : ℝ) ^ (s - 1) ≤ 1 / 2 := pow_half_le (by omega)
  have hY0 : (0 : ℝ) < (1 / 2) ^ (s - 1) := by positivity
  have hV : (9 / 4 : ℝ) ≤ (3 / 2) ^ s := by
    calc (9 / 4 : ℝ) = (3 / 2) ^ 2 := by norm_num
      _ ≤ (3 / 2) ^ s := pow_three_half_ge hs2
  have hW0 : (0 : ℝ) < (3 / 2) ^ (s + d) := by positivity
  have hCDEA : valCDEA c s a d ≤ c * (3 / 2) ^ (s + d) := by
    have hXY1 : (1 / 2 : ℝ) ^ a * (2 - (1 / 2) ^ (s - 1)) ≤ 1 := by
      nlinarith [hX, hX0, hY, hY0, mul_pos hX0 hY0]
    have hterm1 : c * (3 / 2) ^ (s + d) * (1 / 2) ^ a * (2 - (1 / 2) ^ (s - 1))
        ≤ c * (3 / 2) ^ (s + d) := by
      have h := mul_le_mul_of_nonneg_left hXY1
        (show (0:ℝ) ≤ c * (3/2)^(s+d) by positivity)
      nlinarith [h]
    have hterm2 : -(c + 2) * (1 / 2) ^ a * (3 / 2) ^ s + 4 * (1 / 2) ^ a - 2 ≤ 0 := by
      nlinarith [hX, hX0, hV, hc1,
        mul_le_mul (show (8:ℝ)/3 ≤ c + 2 by linarith) hV
          (by norm_num) (by linarith : (0:ℝ) ≤ c + 2),
        mul_pos hX0 (show (0:ℝ) < (3/2)^s by positivity)]
    unfold valCDEA
    linarith [hterm1, hterm2]
  by_cases hk9 : 9 ≤ s + d
  · by_cases hr4 : 4 ≤ s + a
    · -- Case r ≥ 4, k ≥ 9: partner ACDE(4).
      refine ⟨4, by norm_num, by simp; omega, Or.inl ?_⟩
      have hW : (19683 / 512 : ℝ) ≤ (3 / 2) ^ (s + d) := by
        calc (19683 / 512 : ℝ) = (3 / 2) ^ 9 := by norm_num
          _ ≤ (3 / 2) ^ (s + d) := pow_three_half_ge hk9
      have hXp : (1 / 2 : ℝ) ^ (s + a - 4) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have hXp0 : (0 : ℝ) ≤ (1 / 2) ^ (s + a - 4) := by positivity
      unfold valACDE
      norm_num
      nlinarith [hCDEA, hW, hc1, hc2, hXp, hXp0, hW0,
        mul_nonneg (show (0:ℝ) ≤ (3/2)^(s+d) - 19683/512 by linarith)
          (show (0:ℝ) ≤ c - 2/3 by linarith)]
    · -- Case r ≤ 3, k ≥ 5: (s, a) = (2, 1), partner ACDE(3).
      have hsa : s = 2 ∧ a = 1 := by omega
      obtain ⟨rfl, rfl⟩ := hsa
      refine ⟨3, by norm_num, by simp; omega, Or.inl ?_⟩
      have hW : (243 / 32 : ℝ) ≤ (3 / 2) ^ (2 + d) := by
        calc (243 / 32 : ℝ) = (3 / 2) ^ 5 := by norm_num
          _ ≤ (3 / 2) ^ (2 + d) := pow_three_half_ge (by omega)
      unfold valCDEA valACDE
      norm_num
      nlinarith [hW, hc1, hW0]
  · have hk8 : s + d ≤ 8 := by omega
    by_cases ha5 : 5 ≤ a
    · -- Case k ≤ 8, a ≥ 5: same-s DEAC.
      refine ⟨s, hs, by simp, Or.inr (Or.inl ?_)⟩
      have hWle : (3 / 2 : ℝ) ^ (s + d) ≤ 6561 / 256 := by
        calc (3 / 2 : ℝ) ^ (s + d) ≤ (3 / 2) ^ 8 := pow_three_half_ge hk8
          _ = 6561 / 256 := by norm_num
      have hX32 : (1 / 2 : ℝ) ^ a ≤ 1 / 32 := by
        obtain ⟨m, rfl⟩ : ∃ m, a = m + 5 := ⟨a - 5, by omega⟩
        rw [pow_add]
        have h : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        norm_num
        nlinarith [h, show (0:ℝ) ≤ (1/2)^m by positivity]
      have hgap : valDEAC c (s + a) (s + d) s - valCDEA c s a d
          = (1 - (1 / 2) ^ (s - 1)) * ((c + 2) * (1 + (3 / 2) ^ s * (1 / 2) ^ a)
              - 2 * (1 / 2) ^ a * (2 + c * (3 / 2) ^ (s + d))) := by
        unfold valDEAC valCDEA
        have h1 : s + a - s = a := by omega
        have h2 : s + d - s = d := by omega
        rw [h1, h2, pow_add]
        ring
      have hbracket : (1717 / 1536 : ℝ)
          ≤ (c + 2) * (1 + (3 / 2) ^ s * (1 / 2) ^ a)
            - 2 * (1 / 2) ^ a * (2 + c * (3 / 2) ^ (s + d)) := by
        nlinarith [hX32, hX0, hWle, hW0, hc1, hc2,
          mul_nonneg (show (0:ℝ) ≤ (3/2)^s by positivity) hX0.le,
          mul_le_mul hX32 (show (0:ℝ) ≤ 2 + c * (3/2)^(s+d) by positivity)
            (by positivity) (by norm_num : (0:ℝ) ≤ 1/32)]
      have : (0:ℝ) ≤ valDEAC c (s + a) (s + d) s - valCDEA c s a d := by
        rw [hgap]
        exact mul_nonneg (by linarith) (by linarith)
      linarith
    · -- Finite box k ≤ 8, a ≤ 4, s ≤ 8: exact partner per tuple.
      have ha4 : a ≤ 4 := by omega
      have hs8 : s ≤ 8 := by omega
      have hd6 : d ≤ 6 := by omega
      interval_cases s <;> interval_cases a <;> interval_cases d <;>
        first
          | omega
          | exact ⟨3, by norm_num, by norm_num, Or.inl (by
              unfold valCDEA valACDE; norm_num; linarith)⟩
          | exact ⟨2, by norm_num, by norm_num, Or.inl (by
              unfold valCDEA valACDE; norm_num; linarith)⟩
          | exact ⟨1, by norm_num, by norm_num, Or.inr (Or.inl (by
              unfold valCDEA valDEAC; norm_num; linarith))⟩
          | exact ⟨2, by norm_num, by norm_num, Or.inr (Or.inl (by
              unfold valCDEA valDEAC; norm_num; linarith))⟩

/-- Sharpness: at `(s, a, d) = (2, 1, 2)` with `36/47 < c < 8/9`, CDEA
strictly exceeds every partner value; ties at the endpoints. -/
theorem cdea_exception_strict {c : ℝ} (hc1 : 36 / 47 < c) (hc2 : c < 8 / 9) :
    ∀ t : ℕ, 1 ≤ t → t ≤ 3 →
      valACDE c 3 4 t < valCDEA c 2 1 2 ∧
      valDEAC c 3 4 t < valCDEA c 2 1 2 ∧
      valEACD c 3 4 t < valCDEA c 2 1 2 := by
  intro t ht1 ht3
  interval_cases t <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [valCDEA, valACDE, valDEAC, valEACD] <;> linarith

theorem cdea_exception_ties :
    valDEAC (36 / 47) 3 4 2 = valCDEA (36 / 47) 2 1 2 ∧
    valACDE (8 / 9) 3 4 3 = valCDEA (8 / 9) 2 1 2 := by
  norm_num [valCDEA, valACDE, valDEAC]

end CollatzConjecture.CdeaDeltaNegOne
