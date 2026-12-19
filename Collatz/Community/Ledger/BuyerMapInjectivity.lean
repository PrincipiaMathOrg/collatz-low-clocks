import Mathlib.Tactic

namespace CollatzConjecture.BuyerMapInjectivity

/-- Two points of an interval of length `L ≤ N` that are congruent
modulo `N` are equal.  This is the spacing fact behind buyer-map
injectivity: distinct gate words give distinct `z₀` in an interval
of length `< 2^(p-i)`, so a collision modulo `3^(q+7)` is impossible
once `2^(p-i) ≤ 3^(q+7)`. -/
theorem eq_of_modEq_of_mem_Ico {s L N a b : ℕ} (hL : L ≤ N)
    (ha : s ≤ a) (ha' : a < s + L) (hb : s ≤ b) (hb' : b < s + L)
    (h : a ≡ b [MOD N]) : a = b := by
  rcases le_total a b with hab | hba
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hab).mp h
    have hlt : b - a < N := by omega
    have : b - a = 0 := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · simp [hk0] at hk; omega
      · have : N ≤ b - a := by
          rw [hk]; exact Nat.le_mul_of_pos_right N hk0
        omega
    omega
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hba).mp h.symm
    have hlt : a - b < N := by omega
    have : a - b = 0 := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · simp [hk0] at hk; omega
      · have : N ≤ a - b := by
          rw [hk]; exact Nat.le_mul_of_pos_right N hk0
        omega
    omega

/-- Scaling by `3^i`: congruence of the offsets `3^i * z` modulo
`3^(i+n)` is exactly congruence of `z` modulo `3^n`.  With
`n = q + 7` this is `Aoff ≡ Aoff' [MOD 3^(i+q+7)] ↔
z₀ ≡ z₀' [MOD 3^(q+7)]` for `Aoff = 3^i * z₀`. -/
theorem scaled_modEq_iff (i n z z' : ℕ) :
    3 ^ i * z ≡ 3 ^ i * z' [MOD 3 ^ (i + n)] ↔ z ≡ z' [MOD 3 ^ n] := by
  have hdvd : ∀ d : ℕ, 3 ^ (i + n) ∣ 3 ^ i * d ↔ 3 ^ n ∣ d := by
    intro d
    rw [pow_add]
    exact Nat.mul_dvd_mul_iff_left (by positivity)
  constructor
  · intro h
    rcases le_total z z' with hzz | hzz
    · have hle : 3 ^ i * z ≤ 3 ^ i * z' := Nat.mul_le_mul_left _ hzz
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp h
      have hsub : 3 ^ i * z' - 3 ^ i * z = 3 ^ i * (z' - z) := by
        rw [Nat.mul_sub]
      rw [hsub] at hk
      exact (Nat.modEq_iff_dvd' hzz).mpr ((hdvd (z' - z)).mp ⟨k, hk⟩)
    · have hle : 3 ^ i * z' ≤ 3 ^ i * z := Nat.mul_le_mul_left _ hzz
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp h.symm
      have hsub : 3 ^ i * z - 3 ^ i * z' = 3 ^ i * (z - z') := by
        rw [Nat.mul_sub]
      rw [hsub] at hk
      exact ((Nat.modEq_iff_dvd' hzz).mpr ((hdvd (z - z')).mp ⟨k, hk⟩)).symm
  · intro h
    rcases le_total z z' with hzz | hzz
    · have hle : 3 ^ i * z ≤ 3 ^ i * z' := Nat.mul_le_mul_left _ hzz
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hzz).mp h
      refine (Nat.modEq_iff_dvd' hle).mpr ?_
      rw [← Nat.mul_sub]
      exact (hdvd (z' - z)).mpr ⟨k, hk⟩
    · have hle : 3 ^ i * z' ≤ 3 ^ i * z := Nat.mul_le_mul_left _ hzz
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hzz).mp h.symm
      refine ((Nat.modEq_iff_dvd' hle).mpr ?_).symm
      rw [← Nat.mul_sub]
      exact (hdvd (z - z')).mpr ⟨k, hk⟩

/-- Buyer-map injectivity: if `2^(p-i) ≤ 3^(q+7)`, two buyer
parameters in a common interval of length `2^(p-i)` with the same
buyer class (congruent modulo `3^(q+7)`) are equal.  Hence distinct
gate words, which give distinct `z₀` in such an interval, cannot
collide in buyer class. -/
theorem buyer_injective {p i q s z z' : ℕ}
    (hbound : 2 ^ (p - i) ≤ 3 ^ (q + 7))
    (hz : s ≤ z) (hz' : z < s + 2 ^ (p - i))
    (hz2 : s ≤ z') (hz2' : z' < s + 2 ^ (p - i))
    (h : z ≡ z' [MOD 3 ^ (q + 7)]) : z = z' :=
  eq_of_modEq_of_mem_Ico hbound hz hz' hz2 hz2' h

/-- Fiber bound: a set of points in an interval of length `L`, all
in one residue class modulo `N > 0`, has at most `L / N + 1`
elements.  With `L = 2^(p-i)` and `N = 3^(q+7)` this is the fiber
bound `≤ 1 + 2^(p-i) / 3^(q+7)` (integer division form). -/
theorem fiber_card_le {s L N : ℕ} (hN : 0 < N) (S : Finset ℕ)
    (hS : ∀ x ∈ S, s ≤ x ∧ x < s + L)
    (hcong : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [MOD N]) :
    S.card ≤ L / N + 1 := by
  refine le_trans (Finset.card_le_card_of_injOn (s := S)
    (t := Finset.range (L / N + 1)) (f := fun x => (x - s) / N) ?_ ?_) (by simp)
  · intro x hx
    simp only [Finset.mem_range]
    have hxL : x - s < L := by
      have := hS x hx; omega
    have : (x - s) / N ≤ L / N :=
      Nat.div_le_div_right (le_of_lt hxL)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le this)
  · intro x hx y hy hxy
    simp only at hxy
    set a := (x - s) / N with ha
    have hx1 : N * a ≤ x - s := by have h := Nat.div_mul_le_self (x - s) N; rw [← ha, mul_comm] at h; exact h
    have hx2 : x - s < N * (a + 1) := by
      have hdm := Nat.div_add_mod (x - s) N
      have hmod := Nat.mod_lt (x - s) hN
      rw [← ha] at hdm
      nlinarith [hdm, hmod]
    have hy1 : N * a ≤ y - s := by
      have h := Nat.div_mul_le_self (y - s) N; rw [← hxy, mul_comm] at h; exact h
    have hy2 : y - s < N * (a + 1) := by
      have hdm := Nat.div_add_mod (y - s) N
      have hmod := Nat.mod_lt (y - s) hN
      rw [← hxy] at hdm
      nlinarith [hdm, hmod]
    have hxs := hS x hx
    have hys := hS y hy
    apply eq_of_modEq_of_mem_Ico (L := N) (s := s + N * a) le_rfl
    · omega
    · have : N * (a + 1) = N * a + N := by ring
      omega
    · omega
    · have : N * (a + 1) = N * a + N := by ring
      omega
    · exact hcong x hx y hy

/-- A gate word is legal for at most one prefix `a < 3^e`: two such
prefixes determined by the same congruence modulo `3^e` coincide. -/
theorem prefix_unique {e a a' : ℕ} (ha : a < 3 ^ e) (ha' : a' < 3 ^ e)
    (h : a ≡ a' [MOD 3 ^ e]) : a = a' :=
  eq_of_modEq_of_mem_Ico le_rfl (Nat.zero_le a) (by simpa using ha)
    (Nat.zero_le a') (by simpa using ha') h

#print axioms eq_of_modEq_of_mem_Ico
#print axioms scaled_modEq_iff
#print axioms buyer_injective
#print axioms fiber_card_le
#print axioms prefix_unique

end CollatzConjecture.BuyerMapInjectivity
