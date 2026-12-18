import Mathlib
import Collatz.Community.Ledger.BulkSum

/-!
# Bernoulli word mass and the bulk Hellinger cap

Bulk ratio assembly, mass step: the total Bernoulli(`p`) mass of all
Bool words of a fixed length is `1`.  Hence any family of words of one
length has `mu` mass at most `1`, and an injective-on-first-component
bulk family (equal length, `ones q.2 + 1 = ones q.1`, first components
of one length `H`) has total Hellinger weight at most
`sqrt ((1 - b) / b)` by the landed `sum_sqrt_mu_bulk`, in particular
strictly below `1` when `1 / 2 < b`.  Whether the concrete bulk family
in the assembly is injective in this sense, and any sharper ratio
estimate, remains paper-only.
-/

namespace TiltWeight

/-- All Bool words of length `n`, as a finset. -/
def allWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 =>
      (allWords n).image (List.cons false) ∪
        (allWords n).image (List.cons true)

theorem mem_allWords {n : ℕ} {w : List Bool} :
    w ∈ allWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
      simp [allWords]
  | succ n ih =>
      simp only [allWords, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;>
          simp [ih.mp hu]
      · intro h
        cases w with
        | nil => simp at h
        | cons a u =>
            have hu : u.length = n := by simpa using h
            cases a
            · exact Or.inl ⟨u, ih.mpr hu, rfl⟩
            · exact Or.inr ⟨u, ih.mpr hu, rfl⟩

/-- Total Bernoulli mass of all words of length `n` is `1`. -/
theorem sum_mu_allWords (p : ℝ) (n : ℕ) :
    (∑ w ∈ allWords n, mu p w) = 1 := by
  induction n with
  | zero => simp [allWords, mu_nil]
  | succ n ih =>
      have hdisj : Disjoint ((allWords n).image (List.cons false))
          ((allWords n).image (List.cons true)) := by
        rw [Finset.disjoint_left]
        intro w hw hw'
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hw'
        simp at hv
      rw [allWords, Finset.sum_union hdisj]
      have hsum : ∀ a : Bool,
          (∑ w ∈ (allWords n).image (List.cons a), mu p w) =
            (if a then p else 1 - p) * ∑ u ∈ allWords n, mu p u := by
        intro a
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro u _
          rw [mu_cons]
        · intro x _ y _ hxy
          exact List.cons.inj hxy |>.2
      rw [hsum false, hsum true, ih]
      simp

/-- Any family of words of one length has `mu` mass at most `1`. -/
theorem sum_mu_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {H : ℕ} (T : Finset (List Bool))
    (hT : ∀ w ∈ T, w.length = H) :
    (∑ w ∈ T, mu p w) ≤ 1 := by
  have hsub : T ⊆ allWords H := by
    intro w hw
    exact mem_allWords.mpr (hT w hw)
  calc (∑ w ∈ T, mu p w)
      ≤ ∑ w ∈ allWords H, mu p w :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun w _ _ => mu_nonneg hp0 hp1 w)
    _ = 1 := sum_mu_allWords p H

/-- First-component mass of a pair family with distinct first
components, all of length `H`, is at most `1`. -/
theorem sum_mu_fst_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {H : ℕ} (S : Finset (List Bool × List Bool))
    (hlen : ∀ q ∈ S, q.1.length = H)
    (hinj : ∀ q ∈ S, ∀ q' ∈ S, q.1 = q'.1 → q = q') :
    (∑ q ∈ S, mu p q.1) ≤ 1 := by
  have himg : (∑ w ∈ S.image Prod.fst, mu p w) =
      ∑ q ∈ S, mu p q.1 := by
    rw [Finset.sum_image]
    intro q hq q' hq' h
    exact hinj q hq q' hq' h
  rw [← himg]
  apply sum_mu_le_one hp0 hp1
  intro w hw
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw
  exact hlen q hq

/-- Bulk Hellinger cap: an injective bulk family of first-component
length `H` has total Hellinger weight at most `sqrt ((1 - b) / b)`. -/
theorem sum_sqrt_mu_bulk_le {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {H : ℕ} (S : Finset (List Bool × List Bool))
    (hS : ∀ q ∈ S, q.1.length = q.2.length ∧ ones q.2 + 1 = ones q.1)
    (hlen : ∀ q ∈ S, q.1.length = H)
    (hinj : ∀ q ∈ S, ∀ q' ∈ S, q.1 = q'.1 → q = q') :
    (∑ q ∈ S, Real.sqrt (mu b q.1 * mu b q.2)) ≤
      Real.sqrt ((1 - b) / b) := by
  rw [sum_sqrt_mu_bulk hb0 hb1 S hS]
  have hmass := sum_mu_fst_le_one hb0.le hb1.le S hlen hinj
  have hsqrt : (0:ℝ) ≤ Real.sqrt ((1 - b) / b) := Real.sqrt_nonneg _
  calc Real.sqrt ((1 - b) / b) * ∑ q ∈ S, mu b q.1
      ≤ Real.sqrt ((1 - b) / b) * 1 :=
        mul_le_mul_of_nonneg_left hmass hsqrt
    _ = Real.sqrt ((1 - b) / b) := by ring

/-- For `1 / 2 < b` the bulk cap is strictly below `1`. -/
theorem sum_sqrt_mu_bulk_lt_one {b : ℝ} (hb : 1 / 2 < b) (hb1 : b < 1)
    {H : ℕ} (S : Finset (List Bool × List Bool))
    (hS : ∀ q ∈ S, q.1.length = q.2.length ∧ ones q.2 + 1 = ones q.1)
    (hlen : ∀ q ∈ S, q.1.length = H)
    (hinj : ∀ q ∈ S, ∀ q' ∈ S, q.1 = q'.1 → q = q') :
    (∑ q ∈ S, Real.sqrt (mu b q.1 * mu b q.2)) < 1 := by
  have hb0 : 0 < b := by linarith
  refine lt_of_le_of_lt
    (sum_sqrt_mu_bulk_le hb0 hb1 S hS hlen hinj) ?_
  have hlt : (1 - b) / b < 1 := by
    rw [div_lt_one hb0]
    linarith
  calc Real.sqrt ((1 - b) / b)
      < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt (by positivity) hlt
    _ = 1 := Real.sqrt_one

end TiltWeight
