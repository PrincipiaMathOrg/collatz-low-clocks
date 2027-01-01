import Mathlib

/-!
# Two-level cycles: sign changes of `E` happen only at cut dates (part 29, §2)

Along the travel order, `e : ℕ → ℤ` (the values `E_{T^t j}`) has period `K`. At every date `t`
outside a set `cut` (the dates whose step starts at rank `-2` or `-1`), signs persist and zeros pull
back (`TwoLevelSignCore.sign_pos_persist`, `sign_neg_persist`, `zero_pullback` for `|f| ≤ 2`).
If `K > 0` and `e` takes both signs, then some cut date leaves a negative value for a nonnegative one and some
cut date leaves a positive value for a nonpositive one (`changes_at_cuts`). With
`TwoLevelSignCore.wrap_neg_two_forced` / `wrap_neg_one_forced` this gives the forced values
`E_{-2} = -1`, `E_{-1} = 1` of n-87a4d9ef0f (checked in n-6e854c492b).
-/

namespace CollatzConjecture.TwoLevelCuts

open Finset

theorem exit_at_cut {e : ℕ → ℤ} {cut : ℕ → Prop}
    (hstay : ∀ t, ¬ cut t → e t < 0 → e (t + 1) < 0)
    {t0 t1 : ℕ} (h01 : t0 < t1) (h0 : e t0 < 0) (h1 : 0 ≤ e t1) :
    ∃ c, t0 ≤ c ∧ c < t1 ∧ cut c ∧ e c < 0 ∧ 0 ≤ e (c + 1) := by
  classical
  set A := (Ico t0 t1).filter (fun u => e u < 0) with hA
  have hne : A.Nonempty := ⟨t0, by simp [hA, h01, h0]⟩
  set s := A.max' hne with hs
  have hsA : s ∈ A := A.max'_mem hne
  simp only [hA, mem_filter, mem_Ico] at hsA
  have hnext : 0 ≤ e (s + 1) := by
    by_contra hc
    rw [not_le] at hc
    rcases Nat.lt_or_ge (s + 1) t1 with hlt | hge
    · have key : ∀ u ∈ A, u ≤ s := fun u hu => A.le_max' u hu
      have hmem : s + 1 ∈ A := by
        simp only [hA, mem_filter, mem_Ico]; exact ⟨⟨by omega, hlt⟩, hc⟩
      have := key _ hmem
      omega
    · have : s + 1 = t1 := by omega
      rw [this] at hc
      linarith
  refine ⟨s, hsA.1.1, hsA.1.2, ?_, hsA.2, hnext⟩
  by_contra hcut
  have := hstay s hcut hsA.2
  linarith

theorem changes_at_cuts {K : ℕ} (hK : 0 < K) {e : ℕ → ℤ} {cut : ℕ → Prop}
    (hper : ∀ t, e (t + K) = e t)
    (hneg_stay : ∀ t, ¬ cut t → e t < 0 → e (t + 1) < 0)
    (hpos_stay : ∀ t, ¬ cut t → 0 < e t → 0 < e (t + 1))
    {a b : ℕ} (ha : e a < 0) (hb : 0 < e b) :
    (∃ c, cut c ∧ e c < 0 ∧ 0 ≤ e (c + 1)) ∧ (∃ c, cut c ∧ 0 < e c ∧ e (c + 1) ≤ 0) := by
  have hperm : ∀ m t, e (t + m * K) = e t := by
    intro m; induction m with
    | zero => intro t; simp
    | succ m ih => intro t; rw [show t + (m + 1) * K = (t + m * K) + K by ring, hper, ih]
  constructor
  · have hb' : 0 ≤ e (b + (a + 1) * K) := by rw [hperm]; exact hb.le
    have hlt : a < b + (a + 1) * K := by nlinarith
    obtain ⟨c, -, -, hc, h1, h2⟩ := exit_at_cut hneg_stay hlt ha hb'
    exact ⟨c, hc, h1, h2⟩
  · have hneg' : ∀ t, ¬ cut t → (-e) t < 0 → (-e) (t + 1) < 0 := by
      intro t ht h; simp only [Pi.neg_apply, neg_lt_zero] at h ⊢; exact hpos_stay t ht h
    have ha' : 0 ≤ (-e) (a + (b + 1) * K) := by
      simp only [Pi.neg_apply]; rw [hperm]; linarith
    have hlt : b < a + (b + 1) * K := by nlinarith
    obtain ⟨c, -, -, hc, h1, h2⟩ := exit_at_cut (e := -e) hneg' hlt (by simpa using hb) ha'
    simp only [Pi.neg_apply] at h1 h2
    exact ⟨c, hc, by linarith, by linarith⟩

end CollatzConjecture.TwoLevelCuts
