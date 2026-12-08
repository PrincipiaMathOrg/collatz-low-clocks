import Mathlib
set_option maxRecDepth 4096

/-!
A last-low-trough estimate relating complete Syracuse runs to shortcut minima.
The actual dynamics, published run-growth theorem and low-height table chain
are explicit hypotheses. This file does not prove those external inputs.
-/
namespace CollatzConjecture.Uniform169
open Finset
noncomputable section

def H : ℝ := 50000000000
def mu : ℝ := 13 / 9
def theta : ℝ := 8 / 5
def osc : ℝ := 11 / 10

theorem trough_cover {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 0) (j : ℕ) :
    ∃ r, a r ≤ j ∧ j < a (r + 1) := by
  let s := (range (j + 1)).filter (fun r => a r ≤ j)
  have hz : 0 ∈ s := by simp [s, ha0]
  have hs : s.Nonempty := ⟨0, hz⟩
  let r := s.max' hs
  have hr : r ∈ s := Finset.max'_mem s hs
  have har : a r ≤ j := (Finset.mem_filter.mp hr).2
  refine ⟨r, har, ?_⟩
  by_contra h
  have hn : a (r + 1) ≤ j := le_of_not_gt h
  have hn' : r + 1 ≤ j := le_trans (ha.id_le (r + 1)) hn
  have hm : r + 1 ∈ s := by
    simp only [s, mem_filter, mem_range]
    exact ⟨by omega, hn⟩
  have hx : r + 1 ≤ r := Finset.le_max' s (r + 1) hm
  omega

theorem lastLowEnvelope
    {h : ℕ → ℝ} {a : ℕ → ℕ} {t j : ℕ}
    (ha : StrictMono a) (ha0 : a 0 = 0)
    (hnonneg : ∀ i, 0 ≤ h i)
    (hinterior : ∀ r i, a r < i → i ≤ a (r + 1) → h i ≤ theta * h (a r))
    (hgrowth : ∀ b r, b ≤ r →
      (∀ k, b ≤ k → k ≤ r → H ≤ h (a k)) →
      h (a r) ≤ osc * mu ^ (r - b) * h (a b))
    (ht : 0 < t) (hprefix : ∀ i, i < t → h i < H) (hj : t ≤ j) :
    h j ≤ 2 * H * mu ^ (j - t) := by
  have hH : 0 ≤ H := by norm_num [H]
  have hm : 1 ≤ mu := by norm_num [mu]
  have hm0 : 0 ≤ mu := le_trans zero_le_one hm
  have htheta : 0 ≤ theta := by norm_num [theta]
  have hosc : 0 ≤ osc := by norm_num [osc]
  have hpow : 1 ≤ mu ^ (j - t) := by
    simpa using (pow_le_pow_right₀ hm (Nat.zero_le (j - t)))
  obtain ⟨r, harj, hjnext⟩ := trough_cover ha ha0 j
  by_cases hlow : h (a r) < H
  · have hh : h j ≤ theta * h (a r) := by
      rcases eq_or_lt_of_le harj with he | hl
      · rw [← he]
        have := hnonneg (a r)
        norm_num [theta] at *
        linarith
      · exact hinterior r j hl (le_of_lt hjnext)
    calc
      h j ≤ theta * h (a r) := hh
      _ ≤ theta * H := by gcongr
      _ ≤ 2 * H * mu ^ (j - t) := by norm_num [theta, H] at *; nlinarith
  · have hhr : H ≤ h (a r) := le_of_not_gt hlow
    let s := (range (r + 1)).filter (fun k => h (a k) < H)
    have hz : 0 ∈ s := by
      simp only [s, mem_filter, mem_range]
      exact ⟨by omega, by simpa [ha0] using hprefix 0 ht⟩
    have hs : s.Nonempty := ⟨0, hz⟩
    let c := s.max' hs
    have hc : c ∈ s := Finset.max'_mem s hs
    have hcr : c ≤ r := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hc).1)
    have hclow : h (a c) < H := (mem_filter.mp hc).2
    have hclt : c < r := by
      by_contra h
      have he : c = r := by omega
      rw [he] at hclow
      linarith
    let b := c + 1
    have hbr : b ≤ r := by dsimp [b]; omega
    have hhigh : ∀ k, b ≤ k → k ≤ r → H ≤ h (a k) := by
      intro k hbk hkr
      by_contra hn
      have hl : h (a k) < H := lt_of_not_ge hn
      have hk : k ∈ s := by
        simp only [s, mem_filter, mem_range]
        exact ⟨by omega, hl⟩
      have hkc : k ≤ c := Finset.le_max' s k hk
      dsimp [b] at hbk
      omega
    have htb : t ≤ a b := by
      by_contra hn
      have hp := hprefix (a b) (lt_of_not_ge hn)
      have hh := hhigh b le_rfl hbr
      linarith
    have hcross : h (a b) ≤ theta * H := by
      have hsuc : a c < a b := ha (by dsimp [b]; omega)
      have hcstep := hinterior c (a b) hsuc (by simp [b])
      calc
        h (a b) ≤ theta * h (a c) := hcstep
        _ ≤ theta * H := by gcongr
    let k := r - b
    have hgap : k + a b ≤ a r := by
      simpa [k, Nat.sub_add_cancel hbr] using ha.add_le_nat (r - b) b
    have hrun : h (a r) ≤ osc * mu ^ k * (theta * H) := by
      calc
        h (a r) ≤ osc * mu ^ k * h (a b) := hgrowth b r hbr hhigh
        _ ≤ osc * mu ^ k * (theta * H) := by gcongr
    rcases eq_or_lt_of_le harj with he | hl
    · have hk : k ≤ j - t := by omega
      calc
        h j = h (a r) := by rw [he]
        _ ≤ osc * mu ^ k * (theta * H) := hrun
        _ = (osc * theta) * H * mu ^ k := by ring
        _ ≤ 2 * H * mu ^ k := by gcongr; norm_num [osc, theta]
        _ ≤ 2 * H * mu ^ (j - t) := by gcongr
    · have hk : k + 1 ≤ j - t := by omega
      calc
        h j ≤ theta * h (a r) := hinterior r j hl (le_of_lt hjnext)
        _ ≤ theta * (osc * mu ^ k * (theta * H)) := by gcongr
        _ = (osc * theta ^ 2) * H * mu ^ k := by ring
        _ ≤ (2 * mu) * H * mu ^ k := by
          have hcst : osc * theta ^ 2 ≤ 2 * mu := by norm_num [osc, theta, mu]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcst hH) (pow_nonneg hm0 k)
        _ = 2 * H * mu ^ (k + 1) := by rw [pow_succ]; ring
        _ ≤ 2 * H * mu ^ (j - t) := by gcongr

def profile (t j : ℕ) : ℝ := if j < t then H else 2 * H * mu ^ (j - t)

theorem sum_profile (t n : ℕ) :
    ∑ j ∈ range (t + n), profile t j = (t : ℝ) * H + 2 * H * ∑ k ∈ range n, mu ^ k := by
  rw [sum_range_add]
  have hp : ∑ j ∈ range t, profile t j = (t : ℝ) * H := by
    calc
      ∑ j ∈ range t, profile t j = ∑ _j ∈ range t, H := by
        apply sum_congr rfl
        intro j hj
        simp [profile, mem_range.mp hj]
      _ = (t : ℝ) * H := by simp
  rw [hp, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  simp [profile]

theorem q43_budget : (∑ j ∈ range 169, profile 114 j) < (205632218873398596256 : ℝ) := by
  rw [show 169 = 114 + 55 by rfl, sum_profile, geom_sum_eq (by norm_num [mu] : mu ≠ 1)]
  norm_num [H, mu]

theorem q41_budget : (∑ j ∈ range 169, profile 116 j) < (77692117359936589403 : ℝ) := by
  rw [show 169 = 116 + 53 by rfl, sum_profile, geom_sum_eq (by norm_num [mu] : mu ≠ 1)]
  norm_num [H, mu]

theorem q45_budget : (∑ j ∈ range 169, profile 111 j) < (31150961018190238869556 : ℝ) := by
  rw [show 169 = 111 + 58 by rfl, sum_profile, geom_sum_eq (by norm_num [mu] : mu ≠ 1)]
  norm_num [H, mu]

theorem population_le_profile {h : ℕ → ℝ} {odd : ℕ → ℕ} {t : ℕ}
    (hodd : ∀ j, j < 169 → (odd j : ℝ) ≤ h j)
    (hprefix : ∀ j, j < t → h j < H)
    (henvelope : ∀ j, t ≤ j → h j ≤ 2 * H * mu ^ (j - t)) :
    ((∑ j ∈ range 169, odd j : ℕ) : ℝ) ≤ ∑ j ∈ range 169, profile t j := by
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro j hj
  have hb := hodd j (mem_range.mp hj)
  by_cases hlt : j < t
  · simpa [profile, hlt] using le_trans hb (le_of_lt (hprefix j hlt))
  · simpa [profile, hlt] using le_trans hb (henvelope j (Nat.le_of_not_gt hlt))

/-- Conditional exclusion for every positive q43 multiplier. The source
    dynamics and table/growth interfaces are explicit, not new axioms. -/
theorem no_q43_multiplier
    {h : ℕ → ℝ} {a odd : ℕ → ℕ} {d : ℕ}
    (ha : StrictMono a) (ha0 : a 0 = 0)
    (hnonneg : ∀ i, 0 ≤ h i)
    (hinterior : ∀ r i, a r < i → i ≤ a (r + 1) → h i ≤ theta * h (a r))
    (hgrowth : ∀ b r, b ≤ r →
      (∀ k, b ≤ k → k ≤ r → H ≤ h (a k)) →
      h (a r) ≤ osc * mu ^ (r - b) * h (a b))
    (hprefix : ∀ j, j < 114 → h j < H)
    (hodd : ∀ j, j < 169 → (odd j : ℝ) ≤ h j)
    (hd : 1 ≤ d) (hcount : ∑ j ∈ range 169, odd j = d * 205632218873398596256) : False := by
  have henv : ∀ j, 114 ≤ j → h j ≤ 2 * H * mu ^ (j - 114) := by
    intro j hj
    exact lastLowEnvelope ha ha0 hnonneg hinterior hgrowth (by omega) hprefix hj
  have hprof : ((∑ j ∈ range 169, odd j : ℕ) : ℝ) ≤ ∑ j ∈ range 169, profile 114 j :=
    population_le_profile (h := h) (odd := odd) (t := 114) hodd hprefix henv
  have hsmall : ((∑ j ∈ range 169, odd j : ℕ) : ℝ) < (205632218873398596256 : ℝ) :=
    lt_of_le_of_lt hprof q43_budget
  have hnat : 205632218873398596256 ≤ ∑ j ∈ range 169, odd j := by rw [hcount]; omega
  have hlarge : (205632218873398596256 : ℝ) ≤ ((∑ j ∈ range 169, odd j : ℕ) : ℝ) := by exact_mod_cast hnat
  exact (not_lt_of_ge hlarge) hsmall

#print axioms trough_cover
#print axioms lastLowEnvelope
#print axioms sum_profile
#print axioms q43_budget
#print axioms q41_budget
#print axioms q45_budget
#print axioms population_le_profile
#print axioms no_q43_multiplier

end
end CollatzConjecture.Uniform169
