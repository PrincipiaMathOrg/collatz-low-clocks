import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory Set ENNReal

namespace IntegralitySuppressionCore

/-- Word constant for odd-step positions `l`, built left-to-right:
`K [i₁,…,iₒ] = Σ_j 3^(o-j) 2^(i_j)`. -/
def wordK (l : List ℕ) : ℕ :=
  l.foldl (fun acc i => 3 * acc + 2 ^ i) 0

theorem wordK_append_singleton (l : List ℕ) (m : ℕ) :
    wordK (l ++ [m]) = 3 * wordK l + 2 ^ m := by
  simp [wordK, List.foldl_append]

theorem wordK_cons (i : ℕ) (l : List ℕ) :
    wordK (i :: l) = l.foldl (fun acc j => 3 * acc + 2 ^ j) (2 ^ i) := by
  simp [wordK]

private theorem foldl_mod_three (acc : ℕ) (l : List ℕ) (hl : l ≠ []) :
    (l.foldl (fun a j => 3 * a + 2 ^ j) acc) % 3 = 2 ^ (l.getLast hl) % 3 := by
  induction l generalizing acc with
  | nil => exact absurd rfl hl
  | cons i l ih =>
      by_cases hl' : l = []
      · subst hl'; simp
      · have h := ih (acc := 3 * acc + 2 ^ i) hl'
        simpa [List.getLast_cons hl'] using h

/-- Mod 3, only the last odd-step position survives. -/
theorem wordK_mod_three (l : List ℕ) (hl : l ≠ []) :
    wordK l % 3 = 2 ^ (l.getLast hl) % 3 := by
  unfold wordK
  exact foldl_mod_three 0 l hl

theorem wordK_mod_three_ne_zero (l : List ℕ) (hl : l ≠ []) :
    wordK l % 3 ≠ 0 := by
  rw [wordK_mod_three l hl]
  have h : (2 : ℕ) ^ (l.getLast hl) % 3 = 1 ∨ (2 : ℕ) ^ (l.getLast hl) % 3 = 2 := by
    have hlt : (2 : ℕ) ^ (l.getLast hl) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hne : (2 : ℕ) ^ (l.getLast hl) % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ (2 : ℕ) ^ (l.getLast hl) := Nat.dvd_of_mod_eq_zero h0
      have : 3 ∣ 2 := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three this)
      norm_num at this
    omega
  rcases h with h | h <;> simp [h]

/-- Dead class mod 6, finite form: among the three same-parity residues
mod 6, `2^r` in `ZMod 9` hits each unit residue exactly once. Hence for
`a` prime to 3, exactly one same-parity class mod 6 is dead
(`2^m = a` in `ZMod 9`) and the other two are allowed. -/
theorem dead_class_mod_six :
    ∀ (a : ZMod 9) (p : Fin 2),
      ((p = 0 ∧ (a = 1 ∨ a = 4 ∨ a = 7)) ∨ (p = 1 ∧ (a = 2 ∨ a = 8 ∨ a = 5))) →
      ∃! r : Fin 3, (2 : ZMod 9) ^ (p.val + 2 * r.val) = a := by
  intro a p ha
  rcases ha with ⟨rfl, rfl|rfl|rfl⟩ | ⟨rfl, rfl|rfl|rfl⟩ <;>
    first
      | exact ⟨0, by decide, by intro r hr; fin_cases r <;> first | rfl | exact absurd hr (by decide)⟩
      | exact ⟨1, by decide, by intro r hr; fin_cases r <;> first | rfl | exact absurd hr (by decide)⟩
      | exact ⟨2, by decide, by intro r hr; fin_cases r <;> first | rfl | exact absurd hr (by decide)⟩

/-- Symmetric pair sum of a convex function is monotone in the radius. -/
theorem convex_pair_mono {f : ℝ → ℝ} {c d₁ d₂ : ℝ}
    (hf : ConvexOn ℝ (Set.Icc (c - d₂) (c + d₂)) f)
    (hd₁ : 0 ≤ d₁) (hd : d₁ ≤ d₂) :
    f (c - d₁) + f (c + d₁) ≤ f (c - d₂) + f (c + d₂) := by
  rcases eq_or_lt_of_le (le_trans hd₁ hd) with hd₂ | hd₂
  · have : d₁ = 0 ∧ d₂ = 0 := by constructor <;> linarith
    simp [this.1, this.2]
  · -- weights for c-d₁ and c+d₁ as combinations of c-d₂, c+d₂
    set α : ℝ := (d₂ - d₁) / (2 * d₂) with hα
    set β : ℝ := (d₂ + d₁) / (2 * d₂) with hβ
    have hα0 : 0 ≤ α := by positivity
    have hβ0 : 0 ≤ β := by positivity
    have hαβ : α + β = 1 := by rw [hα, hβ]; field_simp; ring
    have hmem₁ : c - d₂ ∈ Set.Icc (c - d₂) (c + d₂) := by constructor <;> linarith
    have hmem₂ : c + d₂ ∈ Set.Icc (c - d₂) (c + d₂) := by constructor <;> linarith
    have e1 : α • (c + d₂) + β • (c - d₂) = c - d₁ := by
      simp only [smul_eq_mul]; rw [hα, hβ]; field_simp; ring
    have e2 : β • (c + d₂) + α • (c - d₂) = c + d₁ := by
      simp only [smul_eq_mul]; rw [hα, hβ]; field_simp; ring
    have h1 := hf.2 hmem₂ hmem₁ hα0 hβ0 hαβ
    have h2 := hf.2 hmem₂ hmem₁ hβ0 hα0 (by rw [add_comm]; exact hαβ)
    rw [e1] at h1
    rw [e2] at h2
    simp only [smul_eq_mul] at h1 h2
    have : α * f (c + d₂) + β * f (c - d₂) + (β * f (c + d₂) + α * f (c - d₂))
        = f (c - d₂) + f (c + d₂) := by
      linear_combination (f (c + d₂) + f (c - d₂)) * hαβ
    linarith [h1, h2, this]


/-- Midpoint Hermite–Hadamard on an interval, via Jensen. -/
theorem convex_midpoint_le_average {f : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hf : ConvexOn ℝ (Set.Icc u v) f) (hfc : ContinuousOn f (Set.Icc u v)) :
    f ((u + v) / 2) ≤ (v - u)⁻¹ * ∫ x in u..v, f x := by
  have h0 : (volume (Set.Icc u v)) ≠ 0 := by
    rw [Real.volume_Icc, ENNReal.ofReal_ne_zero_iff]; exact sub_pos.mpr huv
  have ht : (volume (Set.Icc u v)) ≠ ∞ := by simp [Real.volume_Icc]
  have hfs : ∀ᵐ x ∂volume.restrict (Set.Icc u v), id x ∈ Set.Icc u v := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hx
  have hfi : IntegrableOn id (Set.Icc u v) volume :=
    continuous_id.integrableOn_Icc
  have hgi : IntegrableOn (f ∘ id) (Set.Icc u v) volume := by
    simpa using hfc.integrableOn_Icc
  have h := hf.map_set_average_le hfc isClosed_Icc h0 ht hfs hfi hgi
  -- compute both averages
  have hvol : (volume (Set.Icc u v)).toReal = v - u := by
    simp [Real.volume_Icc, sub_nonneg.mpr huv.le]
  have hid : (⨍ x in Set.Icc u v, id x ∂volume) = (u + v) / 2 := by
    rw [average_eq]; simp only [Measure.real, Measure.restrict_apply_univ]; rw [hvol]
    have hint : ∫ x in Set.Icc u v, id x ∂volume = (v ^ 2 - u ^ 2) / 2 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv.le]
      simp [integral_id]
    rw [hint]
    have hne : (v - u) ≠ 0 := sub_ne_zero.mpr huv.ne'
    simp only [smul_eq_mul]; field_simp [hne]; ring
  have hfavg : (⨍ x in Set.Icc u v, f (id x) ∂volume)
      = (v - u)⁻¹ * ∫ x in u..v, f x := by
    rw [average_eq]; simp only [Measure.real, Measure.restrict_apply_univ]; rw [hvol, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le huv.le]
    simp [smul_eq_mul]
  rwa [hid, hfavg] at h

/-- Pair lemma from n-8f4f830739: for `f(x)=x^n`, `c ≥ 3`,
`f(c-1)+f(c+1) ≤ (1/3) ∫_{c-3}^{c+3} f`. -/
theorem pow_pair_le_integral (n : ℕ) {c : ℝ} (hc : 3 ≤ c) :
    (c - 1) ^ n + (c + 1) ^ n ≤ (1 / 3) * ∫ x in (c - 3)..(c + 3), x ^ n := by
  set f : ℝ → ℝ := fun x => x ^ n with hfdef
  have hconv : ConvexOn ℝ (Set.Ici 0) f := convexOn_pow n
  have hsub : Set.Icc (c - 3) (c + 3) ⊆ Set.Ici 0 := by
    intro x hx; simp only [Set.mem_Ici]; linarith [hx.1]
  have hconv' : ConvexOn ℝ (Set.Icc (c - 3) (c + 3)) f :=
    hconv.subset hsub (convex_Icc _ _)
  have hpair : f (c - 1) + f (c + 1) ≤ f (c - 3 / 2) + f (c + 3 / 2) := by
    have h := convex_pair_mono (f := f) (c := c) (d₁ := 1) (d₂ := 3 / 2)
      (hconv.subset (by intro x hx; simp only [Set.mem_Ici]; linarith [hx.1])
        (convex_Icc _ _)) (by norm_num) (by norm_num)
    convert h using 2
  have hleft : f (c - 3 / 2) ≤ (1 / 3) * ∫ x in (c - 3)..c, f x := by
    have h := convex_midpoint_le_average (f := f) (u := c - 3) (v := c)
      (by linarith)
      (hconv.subset (by intro x hx; simp only [Set.mem_Ici]; linarith [hx.1])
        (convex_Icc _ _))
      ((continuous_pow n).continuousOn)
    have e1 : (c - 3 + c) / 2 = c - 3 / 2 := by ring
    have e2 : (c - (c - 3) : ℝ)⁻¹ = 1 / 3 := by norm_num
    rwa [e1, e2] at h
  have hright : f (c + 3 / 2) ≤ (1 / 3) * ∫ x in c..(c + 3), f x := by
    have h := convex_midpoint_le_average (f := f) (u := c) (v := c + 3)
      (by linarith)
      (hconv.subset (by intro x hx; simp only [Set.mem_Ici]; linarith [hx.1])
        (convex_Icc _ _))
      ((continuous_pow n).continuousOn)
    have e1 : (c + (c + 3)) / 2 = c + 3 / 2 := by ring
    have e2 : (c + 3 - c : ℝ)⁻¹ = 1 / 3 := by norm_num
    rwa [e1, e2] at h
  have hsplit : (∫ x in (c - 3)..c, f x) + (∫ x in c..(c + 3), f x)
      = ∫ x in (c - 3)..(c + 3), f x :=
    intervalIntegral.integral_add_adjacent_intervals
      ((continuous_pow n).intervalIntegrable _ _)
      ((continuous_pow n).intervalIntegrable _ _)
  simp only [hfdef] at hpair hleft hright ⊢
  linarith [hpair, hleft, hright, hsplit]


/-- `N(t,o;a)` from n-8f4f830739: sublists of `range t` (hence strictly
increasing odd-step positions) of length `o` with `wordK l = a` in
`ZMod (3^o)`. -/
def wordCount (t o : ℕ) (a : ℤ) : ℕ :=
  ((List.range t).sublists.filter
    (fun l => l.length = o ∧ (wordK l : ZMod (3 ^ o)) = (a : ZMod (3 ^ o)))).length

/-- If `3 ∣ a` and `o ≥ 1`, no word is counted. -/
theorem wordCount_eq_zero_of_three_dvd {t o : ℕ} {a : ℤ}
    (ho : 1 ≤ o) (ha : 3 ∣ a) : wordCount t o a = 0 := by
  unfold wordCount
  rw [List.length_eq_zero_iff]
  rw [List.filter_eq_nil_iff]
  intro l _ hl
  simp only [decide_eq_true_eq] at hl
  obtain ⟨hlen, hcong⟩ := hl
  have hlne : l ≠ [] := by
    intro h; subst h; simp at hlen; omega
  have hdvd : 3 ∣ 3 ^ o := dvd_pow_self 3 (by omega)
  have hmap := congrArg (ZMod.castHom hdvd (ZMod 3)) hcong
  simp only [map_natCast, map_intCast] at hmap
  have ha0 : (a : ZMod 3) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast ha
  rw [ha0] at hmap
  have h3 : (wordK l : ZMod 3) = 0 := hmap
  have h3' : (3 : ℤ) ∣ (wordK l : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (wordK l : ℤ) 3).mp (by exact_mod_cast h3)
  have h3'' : 3 ∣ wordK l := by exact_mod_cast h3'
  exact wordK_mod_three_ne_zero l hlne (Nat.mod_eq_zero_of_dvd h3'')

/-- Last-position recursion, congruence form: if `a = 2^m + 3a'`, then
`wordK (l ++ [m]) = a` mod `3^(o+1)` iff `wordK l = a'` mod `3^o`.
This is the pointwise input to the counting recursion
`N(t,o+1;a) = Σ_{m ∈ S, m < t} N(m,o;a_m)`; the partition of counted
sublists by last element and the pair-tiling sum are not formalized here. -/
theorem wordK_append_congr_iff {l : List ℕ} {m o : ℕ} {a a' : ℤ}
    (ha : a = 2 ^ m + 3 * a') :
    ((wordK (l ++ [m]) : ℤ) ≡ a [ZMOD 3 ^ (o + 1)]) ↔
      ((wordK l : ℤ) ≡ a' [ZMOD 3 ^ o]) := by
  rw [wordK_append_singleton, ha]
  constructor <;> intro h
  · have h2 : (3 : ℤ) * (wordK l) + 2 ^ m ≡ 2 ^ m + 3 * a' [ZMOD 3 ^ (o + 1)] := by
      exact_mod_cast h
    have h3 : (3 : ℤ) * ((wordK l : ℤ) - a') ≡ 0 [ZMOD 3 ^ (o + 1)] := by
      have := Int.ModEq.sub h2 (Int.ModEq.refl (2 ^ m + 3 * a'))
      convert this using 1 <;> ring
    rw [Int.modEq_zero_iff_dvd] at h3
    have h4 : (3 : ℤ) ^ o ∣ (wordK l : ℤ) - a' := by
      have h5 : (3 : ℤ) * 3 ^ o ∣ 3 * ((wordK l : ℤ) - a') := by
        convert h3 using 2; ring
      exact (Int.mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp h5
    rw [Int.modEq_iff_dvd]
    simpa [neg_sub] using dvd_neg.mpr h4
  · have h2 : (3 : ℤ) ^ o ∣ (wordK l : ℤ) - a' := by
      rw [Int.modEq_iff_dvd] at h
      simpa [neg_sub] using dvd_neg.mpr h
    have h3 : (3 : ℤ) ^ (o + 1) ∣ 3 * ((wordK l : ℤ) - a') := by
      obtain ⟨k, hk⟩ := h2
      exact ⟨k, by rw [hk]; ring⟩
    rw [← Int.modEq_zero_iff_dvd] at h3
    have h4 : (3 : ℤ) * (wordK l) + 2 ^ m ≡ 2 ^ m + 3 * a' [ZMOD 3 ^ (o + 1)] := by
      have := Int.ModEq.add h3 (Int.ModEq.refl (2 ^ m + 3 * a'))
      convert this using 1 <;> ring
    exact_mod_cast h4

#print axioms wordK_mod_three_ne_zero
#print axioms dead_class_mod_six
#print axioms pow_pair_le_integral
#print axioms wordCount_eq_zero_of_three_dvd
#print axioms wordK_append_congr_iff

end IntegralitySuppressionCore
