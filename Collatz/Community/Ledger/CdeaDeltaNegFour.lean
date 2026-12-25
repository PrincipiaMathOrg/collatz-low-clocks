import Mathlib.Tactic

namespace CollatzConjecture.CdeaDeltaNegFour

/-- Order values for `delta = -4` (counts `A^a C^(s-4) D^d E^s`,
`r = s + a`, `k = s + d`), from the block maps `A: v ↦ (v-2)/2`,
`C: v ↦ (v+c)/2`, `D: v ↦ (3v+c)/2`, `E: v ↦ (3v-2)/2` iterated
over each block, starting at `v = 0` (paper n-6ab481fd9a).
Identification with concrete Q(B) data is a caller hypothesis. -/
noncomputable def valCDEA (c : ℝ) (s a d : ℕ) : ℝ :=
  c * (1 / 2) ^ a * (3 / 2) ^ (s + d) * (2 - (1 / 2) ^ (s - 4))
    - (c + 2) * (1 / 2) ^ a * (3 / 2) ^ s + 4 * (1 / 2) ^ a - 2

noncomputable def valACDE (c : ℝ) (r k t : ℕ) : ℝ :=
  (3 / 2) ^ k * (2 * c - (1 / 2) ^ (t - 4) * ((c + 2) - 2 * (1 / 2) ^ (r - t)))
    + 2 - (c + 2) * (3 / 2) ^ t

noncomputable def valDEAC (c : ℝ) (r k t : ℕ) : ℝ :=
  (1 / 2) ^ (t - 4) * ((1 / 2) ^ (r - t)
      * ((3 / 2) ^ t * (c * ((3 / 2) ^ (k - t) - 1)) + 2 * (1 - (3 / 2) ^ t))
      - 2 * (1 - (1 / 2) ^ (r - t))) + c * (1 - (1 / 2) ^ (t - 4))

noncomputable def valEACD (c : ℝ) (r k t : ℕ) : ℝ :=
  (3 / 2) ^ (k - t) * ((1 / 2) ^ (t - 4)
      * ((1 / 2) ^ (r - t) * (2 * (1 - (3 / 2) ^ t)) - 2 * (1 - (1 / 2) ^ (r - t)))
      + c * (1 - (1 / 2) ^ (t - 4))) + c * ((3 / 2) ^ (k - t) - 1)

/-- A rescue partner exists in `[4, min r k]`. -/
def PartnerExists (c : ℝ) (s a d : ℕ) : Prop :=
  ∃ t : ℕ, 4 ≤ t ∧ t ≤ min (s + a) (s + d) ∧
    (valCDEA c s a d ≤ valACDE c (s + a) (s + d) t ∨
     valCDEA c s a d ≤ valDEAC c (s + a) (s + d) t ∨
     valCDEA c s a d ≤ valEACD c (s + a) (s + d) t)

/-- The 14 exception tuples/windows of n-6ab481fd9a. -/
def ExceptionWindow (c : ℝ) (s a d : ℕ) : Prop :=
    (s = 5 ∧ a = 1 ∧ d = 3 ∧ 32/81 < c ∧ c < 3376/4617) ∨
    (s = 6 ∧ a = 1 ∧ d = 3 ∧ 18416/48305 < c ∧ c < 77830/114453) ∨
    (s = 6 ∧ a = 2 ∧ d = 3 ∧ 6856/15743 < c ∧ c < 77830/114453) ∨
    (s = 5 ∧ a = 2 ∧ d = 3 ∧ 2456/5077 < c ∧ c < 15286/17577) ∨
    (s = 6 ∧ a = 3 ∧ d = 3 ∧ 8904/14719 < c ∧ c < 77830/114453) ∨
    (s = 6 ∧ a = 1 ∧ d = 2 ∧ 9208/14311 < c ∧ c < 32354/34263) ∨
    (s = 5 ∧ a = 1 ∧ d = 2 ∧ 1040/1539 < c ∧ c < 1688/1215) ∨
    (s = 6 ∧ a = 2 ∧ d = 2 ∧ 3428/4591 < c ∧ c < 32354/34263) ∨
    (s = 5 ∧ a = 3 ∧ d = 3 ∧ 3532/4539 < c ∧ c < 110566/121257) ∨
    (s = 5 ∧ a = 2 ∧ d = 2 ∧ 1228/1445 < c ∧ c < 6914/4779) ∨
    (s = 6 ∧ a = 1 ∧ d = 1 ∧ 4604/3875 < c ∧ c < 13990/9477) ∨
    (s = 5 ∧ a = 1 ∧ d = 1 ∧ 104/81 < c ∧ c < 2) ∨
    (s = 6 ∧ a = 2 ∧ d = 1 ∧ 857/601 < c ∧ c < 13990/9477) ∨
    (s = 5 ∧ a = 2 ∧ d = 1 ∧ 307/179 < c ∧ c < 2)

theorem pow_half_le {n : ℕ} (hn : 1 ≤ n) : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ]
  have h : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [h, show (0:ℝ) ≤ (1/2)^m by positivity]

theorem pow_three_half_ge {m n : ℕ} (h : m ≤ n) :
    (3 / 2 : ℝ) ^ m ≤ (3 / 2) ^ n :=
  pow_le_pow_right₀ (by norm_num) h

-- Main theorem (paper n-6ab481fd9a): for 2/3 <= c < 2, CDEA is
-- eliminated by a partner in [4, min r k], except on the 14
-- exception windows.
set_option maxHeartbeats 3200000 in
theorem cdea_classification {c : ℝ} {s a d : ℕ} (hs : 4 ≤ s)
    (hc1 : 2 / 3 ≤ c) (hc2 : c < 2) :
    PartnerExists c s a d ∨ ExceptionWindow c s a d := by
  by_cases ha0 : a = 0
  · subst ha0
    refine Or.inl ⟨s, hs, by simp, Or.inl ?_⟩
    unfold valCDEA valACDE
    simp
    ring_nf
    exact le_refl _
  by_cases hs4 : s = 4
  · subst hs4
    refine Or.inl ⟨4, le_refl 4, by simp, Or.inr (Or.inl ?_)⟩
    unfold valCDEA valDEAC
    simp [pow_succ]
    ring_nf
    exact le_refl _
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
  have hs5 : 5 ≤ s := by omega
  have hX : (1 / 2 : ℝ) ^ a ≤ 1 / 2 := pow_half_le ha1
  have hX0 : (0:ℝ) < (1 / 2) ^ a := by positivity
  have hY : (1 / 2 : ℝ) ^ (s - 4) ≤ 1 / 2 := pow_half_le (by omega)
  have hY0 : (0:ℝ) < (1 / 2) ^ (s - 4) := by positivity
  have hV0 : (0:ℝ) < (3 / 2) ^ s := by positivity
  have hW0 : (0:ℝ) < (3 / 2) ^ (s + d) := by positivity
  by_cases hk13 : 13 ≤ s + d
  · by_cases hr7 : 7 ≤ s + a
    · -- Case r ≥ 7, k ≥ 13: partner ACDE(7).
      refine Or.inl ⟨7, by norm_num, by simp; omega, Or.inl ?_⟩
      have hW : (1594323 / 8192 : ℝ) ≤ (3 / 2) ^ (s + d) := by
        calc (1594323 / 8192 : ℝ) = (3 / 2) ^ 13 := by norm_num
          _ ≤ (3 / 2) ^ (s + d) := pow_three_half_ge hk13
      have hxt : (1 / 2 : ℝ) ^ (s + a - 7) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have hxt0 : (0:ℝ) ≤ (1 / 2) ^ (s + a - 7) := by positivity
      have hgap : valACDE c (s + a) (s + d) 7 - valCDEA c s a d
          = (3 / 2) ^ (s + d) * (15 * c / 8 - 1 / 4
              + (1 / 2) ^ (s + a - 7) / 4 - 2 * c * (1 / 2) ^ a
              + c * (1 / 2) ^ a * (1 / 2) ^ (s - 4))
            + (3 / 2) ^ s * (1 / 2) ^ a * (c + 2) - 4 * (1 / 2) ^ a + 4
            - (c + 2) * 2187 / 128 := by
        unfold valACDE valCDEA
        norm_num
        ring
      by_cases ha2 : 2 ≤ a
      · have hX4 : (1 / 2 : ℝ) ^ a ≤ 1 / 4 := by
          obtain ⟨m, rfl⟩ : ∃ m, a = m + 2 := ⟨a - 2, by omega⟩
          rw [pow_add]
          have h : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          norm_num
          nlinarith [h, show (0:ℝ) ≤ (1/2)^m by positivity]
        have hbracket : (2:ℝ) / 3 ≤ 15 * c / 8 - 1 / 4
            + (1 / 2) ^ (s + a - 7) / 4 - 2 * c * (1 / 2) ^ a
            + c * (1 / 2) ^ a * (1 / 2) ^ (s - 4) := by
          nlinarith [hc1, hxt0, hX4, hX0, hY0,
            mul_nonneg (show (0:ℝ) ≤ c by linarith)
              (mul_nonneg hX0.le hY0.le),
            mul_le_mul_of_nonneg_left hX4 (show (0:ℝ) ≤ 2 * c by linarith)]
        have hprod := mul_le_mul hW hbracket (by norm_num)
          (by positivity : (0:ℝ) ≤ (3 / 2) ^ (s + d))
        nlinarith [hgap, hprod, hc2, hX4,
          mul_nonneg (mul_nonneg hV0.le hX0.le)
            (show (0:ℝ) ≤ c + 2 by linarith)]
      · have ha1' : a = 1 := by omega
        subst ha1'
        have hs6 : 6 ≤ s := by omega
        have hV : (729 / 64 : ℝ) ≤ (3 / 2) ^ s := by
          calc (729 / 64 : ℝ) = (3 / 2) ^ 6 := by norm_num
            _ ≤ (3 / 2) ^ s := pow_three_half_ge hs6
        have hbracket : (1:ℝ) / 3 ≤ 15 * c / 8 - 1 / 4
            + (1 / 2) ^ (s + 1 - 7) / 4 - 2 * c * (1 / 2) ^ 1
            + c * (1 / 2) ^ 1 * (1 / 2) ^ (s - 4) := by
          norm_num
          nlinarith [hc1, show (0:ℝ) ≤ (1 / 2) ^ (s - 6) by positivity, hY0,
            mul_nonneg (show (0:ℝ) ≤ c by linarith) hY0.le]
        have hprod := mul_le_mul hW hbracket (by norm_num)
          (by positivity : (0:ℝ) ≤ (3 / 2) ^ (s + d))
        have hVX : (243:ℝ) / 16 ≤ (3 / 2) ^ s * (1 / 2) ^ 1 * (c + 2) := by
          have h1 := mul_le_mul hV (show (8:ℝ) / 3 ≤ c + 2 by linarith)
            (by norm_num) (by positivity : (0:ℝ) ≤ (3 / 2) ^ s)
          norm_num at h1 ⊢
          nlinarith [h1]
        nlinarith [hgap, hprod, hVX, hc2]
    · -- Case r ≤ 6, k ≥ 13: (s, a) = (5, 1), partner ACDE(6).
      have hsa : s = 5 ∧ a = 1 := by omega
      obtain ⟨rfl, rfl⟩ := hsa
      refine Or.inl ⟨6, by norm_num, by simp; omega, Or.inl ?_⟩
      have hW : (1594323 / 8192 : ℝ) ≤ (3 / 2) ^ (5 + d) := by
        calc (1594323 / 8192 : ℝ) = (3 / 2) ^ 13 := by norm_num
          _ ≤ (3 / 2) ^ (5 + d) := pow_three_half_ge hk13
      have hcW : (2:ℝ) / 3 * (1594323 / 8192) ≤ c * (3 / 2) ^ (5 + d) :=
        mul_le_mul hc1 hW (by norm_num) (by linarith)
      unfold valCDEA valACDE
      norm_num
      nlinarith [hcW, hc2, hW]
  · have hk12 : s + d ≤ 12 := by omega
    by_cases ha8 : 8 ≤ a
    · -- Case k ≤ 12, a ≥ 8: same-s DEAC.
      refine Or.inl ⟨s, by omega, by simp, Or.inr (Or.inl ?_)⟩
      have hWle : (3 / 2 : ℝ) ^ (s + d) ≤ 531441 / 4096 := by
        calc (3 / 2 : ℝ) ^ (s + d) ≤ (3 / 2) ^ 12 := pow_three_half_ge hk12
          _ = 531441 / 4096 := by norm_num
      have hX256 : (1 / 2 : ℝ) ^ a ≤ 1 / 256 := by
        obtain ⟨m, rfl⟩ : ∃ m, a = m + 8 := ⟨a - 8, by omega⟩
        rw [pow_add]
        have h : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        norm_num
        nlinarith [h, show (0:ℝ) ≤ (1/2)^m by positivity]
      have hgap : valDEAC c (s + a) (s + d) s - valCDEA c s a d
          = (1 - (1 / 2) ^ (s - 4)) * ((c + 2) * (1 + (3 / 2) ^ s * (1 / 2) ^ a)
              - 2 * (1 / 2) ^ a * (2 + c * (3 / 2) ^ (s + d))) := by
        unfold valDEAC valCDEA
        have h1 : s + a - s = a := by omega
        have h2 : s + d - s = d := by omega
        rw [h1, h2, pow_add]
        ring
      have hcW : c * (3 / 2) ^ (s + d) ≤ 2 * (531441 / 4096) :=
        mul_le_mul hc2.le hWle (by positivity) (by norm_num)
      have hbracket : (1:ℝ) / 2
          ≤ (c + 2) * (1 + (3 / 2) ^ s * (1 / 2) ^ a)
            - 2 * (1 / 2) ^ a * (2 + c * (3 / 2) ^ (s + d)) := by
        nlinarith [hc1, hX256, hX0, hcW, hV0,
          mul_nonneg (show (0:ℝ) ≤ c + 2 by linarith)
            (mul_nonneg hV0.le hX0.le),
          mul_le_mul hX256 (show (0:ℝ) ≤ 2 + c * (3 / 2) ^ (s + d) by positivity)
            (by positivity) (by norm_num : (0:ℝ) ≤ 1 / 256)]
      have hpos : (0:ℝ) ≤ valDEAC c (s + a) (s + d) s - valCDEA c s a d := by
        rw [hgap]
        exact mul_nonneg (by linarith) (by linarith)
      linarith
    · -- Finite box k ≤ 12, a ≤ 7, s ≤ 12: exact partner / exception.
      have ha7 : a ≤ 7 := by omega
      have hs12 : s ≤ 12 := by omega
      have hd7 : d ≤ 7 := by omega
      interval_cases s <;> interval_cases a <;> interval_cases d <;>
        first
          | omega
          | exact Or.inl ⟨6, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩
          | exact Or.inl ⟨5, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩
          | exact Or.inl ⟨4, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩
          | exact Or.inl ⟨5, by norm_num, by norm_num, Or.inr (Or.inr (by unfold valCDEA valEACD; norm_num; linarith))⟩
          | exact Or.inl ⟨5, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩
          | exact Or.inl ⟨6, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩
          | exact Or.inl ⟨6, by norm_num, by norm_num, Or.inr (Or.inr (by unfold valCDEA valEACD; norm_num; linarith))⟩
          | exact Or.inl ⟨4, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩
          | exact Or.inl ⟨4, by norm_num, by norm_num, Or.inr (Or.inr (by unfold valCDEA valEACD; norm_num; linarith))⟩
          | exact Or.inl ⟨7, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩
          | exact (le_or_gt c (3/2)).elim (fun h => Or.inl ⟨6, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩) (fun h => Or.inl ⟨6, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩)
          | exact (le_or_gt c (1)).elim (fun h => Or.inl ⟨6, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩) (fun h => Or.inl ⟨6, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩)
          | exact (le_or_gt c (3/4)).elim (fun h => Or.inl ⟨4, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩) (fun h => Or.inl ⟨6, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩)
          | exact (le_or_gt c (1)).elim (fun h => Or.inl ⟨4, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩) (fun h => Or.inl ⟨6, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩)
          | exact (le_or_gt c (3/4)).elim (fun h => Or.inl ⟨5, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩) (fun h => Or.inl ⟨6, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩)
          | exact (le_or_gt c (32/81)).elim (fun h => Or.inl ⟨4, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩) (fun h => (le_or_gt (3376/4617) c).elim (fun h2 => Or.inl ⟨6, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩) (fun h2 => Or.inr (by unfold ExceptionWindow; exact Or.inl ⟨rfl, rfl, rfl, h, h2⟩)))
          | exact (le_or_gt c (18416/48305)).elim (fun h => Or.inl ⟨4, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩) (fun h => (le_or_gt (77830/114453) c).elim (fun h2 => Or.inl ⟨6, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩) (fun h2 => Or.inr (by unfold ExceptionWindow; exact Or.inr (Or.inl ⟨rfl, rfl, rfl, h, h2⟩))))
          | exact (le_or_gt c (6856/15743)).elim (fun h => Or.inl ⟨4, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩) (fun h => (le_or_gt (77830/114453) c).elim (fun h2 => Or.inl ⟨6, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩) (fun h2 => Or.inr (by unfold ExceptionWindow; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h, h2⟩)))))
          | exact (le_or_gt c (2456/5077)).elim (fun h => Or.inl ⟨4, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩) (fun h => (le_or_gt (15286/17577) c).elim (fun h2 => Or.inl ⟨6, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩) (fun h2 => Or.inr (by unfold ExceptionWindow; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h, h2⟩))))))
          | exact (le_or_gt c (8904/14719)).elim (fun h => Or.inl ⟨6, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩) (fun h => (le_or_gt (77830/114453) c).elim (fun h2 => Or.inl ⟨6, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩) (fun h2 => Or.inr (by unfold ExceptionWindow; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h, h2⟩)))))))
          | exact (le_or_gt c (9208/14311)).elim (fun h => Or.inl ⟨4, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩) (fun h => (le_or_gt (32354/34263) c).elim (fun h2 => Or.inl ⟨6, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩) (fun h2 => Or.inr (by unfold ExceptionWindow; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h, h2⟩))))))))
          | exact (le_or_gt c (1040/1539)).elim (fun h => Or.inl ⟨4, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩) (fun h => (le_or_gt (1688/1215) c).elim (fun h2 => Or.inl ⟨6, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩) (fun h2 => Or.inr (by unfold ExceptionWindow; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h, h2⟩)))))))))
          | exact (le_or_gt c (3428/4591)).elim (fun h => Or.inl ⟨6, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩) (fun h => (le_or_gt (32354/34263) c).elim (fun h2 => Or.inl ⟨6, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩) (fun h2 => Or.inr (by unfold ExceptionWindow; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h, h2⟩))))))))))
          | exact (le_or_gt c (3532/4539)).elim (fun h => Or.inl ⟨6, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩) (fun h => (le_or_gt (110566/121257) c).elim (fun h2 => Or.inl ⟨6, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩) (fun h2 => Or.inr (by unfold ExceptionWindow; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h, h2⟩)))))))))))
          | exact (le_or_gt c (1228/1445)).elim (fun h => Or.inl ⟨5, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩) (fun h => (le_or_gt (6914/4779) c).elim (fun h2 => Or.inl ⟨6, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩) (fun h2 => Or.inr (by unfold ExceptionWindow; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h, h2⟩))))))))))))
          | exact (le_or_gt c (4604/3875)).elim (fun h => Or.inl ⟨5, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩) (fun h => (le_or_gt (13990/9477) c).elim (fun h2 => Or.inl ⟨6, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩) (fun h2 => Or.inr (by unfold ExceptionWindow; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h, h2⟩)))))))))))))
          | exact (le_or_gt c (104/81)).elim (fun h => Or.inl ⟨4, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩) (fun h => (le_or_gt (2) c).elim (fun h2 => Or.inl ⟨6, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩) (fun h2 => Or.inr (by unfold ExceptionWindow; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h, h2⟩))))))))))))))
          | exact (le_or_gt c (857/601)).elim (fun h => Or.inl ⟨6, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩) (fun h => (le_or_gt (13990/9477) c).elim (fun h2 => Or.inl ⟨6, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩) (fun h2 => Or.inr (by unfold ExceptionWindow; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h, h2⟩)))))))))))))))
          | exact (le_or_gt c (307/179)).elim (fun h => Or.inl ⟨5, by norm_num, by norm_num, Or.inr (Or.inl (by unfold valCDEA valDEAC; norm_num; linarith))⟩) (fun h => (le_or_gt (2) c).elim (fun h2 => Or.inl ⟨6, by norm_num, by norm_num, Or.inl (by unfold valCDEA valACDE; norm_num; linarith)⟩) (fun h2 => Or.inr (by unfold ExceptionWindow; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl, h, h2⟩))))))))))))))))

-- Sharpness: on each exception window CDEA strictly exceeds every
-- partner value in `[4, min r k]`.
set_option maxHeartbeats 1600000 in
theorem cdea_exception_strict {c : ℝ} {s a d : ℕ}
    (hexc : ExceptionWindow c s a d) :
    ∀ t : ℕ, 4 ≤ t → t ≤ min (s + a) (s + d) →
      valACDE c (s + a) (s + d) t < valCDEA c s a d ∧
      valDEAC c (s + a) (s + d) t < valCDEA c s a d ∧
      valEACD c (s + a) (s + d) t < valCDEA c s a d := by
  unfold ExceptionWindow at hexc
  rcases hexc with (⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ |
    ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ |
    ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ |
    ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ |
    ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ |
    ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩ |
    ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩) <;>
    intro t ht1 ht2 <;> norm_num at ht2 <;> interval_cases t <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [valCDEA, valACDE, valDEAC, valEACD] <;> linarith

end CollatzConjecture.CdeaDeltaNegFour
