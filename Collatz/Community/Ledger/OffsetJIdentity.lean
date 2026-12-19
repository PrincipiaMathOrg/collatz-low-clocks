import Mathlib
import Collatz.Community.Ledger.OffsetExtension
import Collatz.Community.Ledger.OffsetDecomposition
import Collatz.Community.Ledger.EndpointAgreement

/-!
# Offset-deadline J decomposition: the partition identity
(delegate lean-908b42f16ef1, note n-7329de4b28, theta = 0)

With the definitions of `OffsetDecomposition` (`Ha`, `Hb` the two
deadlines, `n0 = min Ha Hb`), the jointly surviving residues split by
their first merge time `t ≤ n0` and b-arm ones `o'` at the merge, or
are unmerged at `n0`:

  `J = ∑_{t ≤ n0} ∑_{o' ≤ n0} F_{t,o'} * Eoff (Ha-t) (Hb-t) t o' m + R`

(`J_decomposition`).  Terms with `o' > t` vanish since
`ones _ t ≤ t`, so the inner range may be read as `o' ≤ t`.
`rset_eq_unmerged` identifies `R` with the jointly surviving residues
unmerged at `n0`, as in the goal statement.  Together with the landed
`OffsetExtension.Eoff_eq_Estd_of_le` (case `d1 ≤ d2`) and
`OffsetExtension.Eoff_eq_pow_mul_Estd` (case `d1 > d2`,
`3 ^ m ≥ 2 ^ (d1 - d2)`, merged prefix surviving), this is the finite
core of n-7329de4b28 at `theta = 0`.  The analytic phase factor
`kappa_H` and its limit are not part of this formalization.
-/

namespace CollatzConjecture.OffsetDecomposition

open Finset CollatzConjecture.OffsetExtension AgreementRunValuation

/-- Residues in `Jset` with a first merge at some `t ≤ min Ha Hb`. -/
def Mset (Ha Hb m : ℕ) (beta : ℤ) : Finset ℕ :=
  (Jset Ha Hb m beta).filter
    (fun a => ∃ t ∈ Finset.Iic (min Ha Hb), FirstMerge m beta a t)

/-- First merge time `≤ min Ha Hb`, or `0` if there is none. -/
def firstTime (Ha Hb m : ℕ) (beta : ℤ) (a : ℕ) : ℕ :=
  if h : ∃ t ∈ Finset.Iic (min Ha Hb), FirstMerge m beta a t then
    Nat.find h
  else 0

theorem firstTime_spec {Ha Hb m : ℕ} {beta : ℤ} {a : ℕ}
    (h : ∃ t ∈ Finset.Iic (min Ha Hb), FirstMerge m beta a t) :
    firstTime Ha Hb m beta a ∈ Finset.Iic (min Ha Hb) ∧
      FirstMerge m beta a (firstTime Ha Hb m beta a) := by
  unfold firstTime
  rw [dif_pos h]
  exact Nat.find_spec h

theorem firstTime_le {Ha Hb m : ℕ} {beta : ℤ} {a t : ℕ}
    (h : ∃ t ∈ Finset.Iic (min Ha Hb), FirstMerge m beta a t)
    (ht : t ∈ Finset.Iic (min Ha Hb)) (hfirst : FirstMerge m beta a t) :
    firstTime Ha Hb m beta a ≤ t := by
  unfold firstTime
  rw [dif_pos h]
  exact Nat.find_min' h ⟨ht, hfirst⟩

/-- A first merge time is unique. -/
theorem firstMerge_unique {m : ℕ} {beta : ℤ} {a s t : ℕ}
    (hs : FirstMerge m beta a s) (ht : FirstMerge m beta a t) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · exact absurd hs.1 (ht.2 s h)
  · exact h
  · exact absurd ht.1 (hs.2 t h)

/-- `R` is exactly the jointly surviving residues unmerged at
`n0 = min Ha Hb`. -/
theorem rset_eq_unmerged (Ha Hb m : ℕ) (beta : ℤ) :
    Rset Ha Hb m beta =
      (Jset Ha Hb m beta).filter
        (fun a => ¬ MergeAt m beta a (min Ha Hb)) := by
  ext a
  simp only [Rset, Finset.mem_filter]
  constructor
  · rintro ⟨haJ, hno⟩
    refine ⟨haJ, fun hmerge => ?_⟩
    -- Least merge time is a first merge `≤ n0`.
    have hex : ∃ t, MergeAt m beta a t := ⟨min Ha Hb, hmerge⟩
    set t := Nat.find hex with ht
    have htmerge : MergeAt m beta a t := Nat.find_spec hex
    have htle : t ≤ min Ha Hb := Nat.find_min' hex hmerge
    have htfirst : FirstMerge m beta a t :=
      ⟨htmerge, fun s hs hms => Nat.find_min hex hs hms⟩
    exact hno t (Finset.mem_Iic.mpr htle) htfirst
  · rintro ⟨haJ, hunmerged⟩
    refine ⟨haJ, fun t ht htfirst => hunmerged ?_⟩
    exact mergeAt_persists htfirst.1 (Finset.mem_Iic.mp ht)

/-- **The J decomposition.**  Jointly surviving residues split by
first merge `(t, o')` with `t ≤ min Ha Hb`, each surviving first-merge
prefix contributing `Eoff (Ha - t) (Hb - t) t o' m` lifts, plus the
unmerged remainder `R`. -/
theorem J_decomposition (Ha Hb m : ℕ) (beta : ℤ) :
    (Jset Ha Hb m beta).card =
      (∑ t ∈ Finset.Iic (min Ha Hb), ∑ o' ∈ Finset.Iic (min Ha Hb),
        (Fset m beta t o').card * Eoff (Ha - t) (Hb - t) t o' m) +
      (Rset Ha Hb m beta).card := by
  set n0 := min Ha Hb with hn0
  -- Split `Jset` into merged-by-`n0` and the remainder `Rset`.
  have hsplit : (Mset Ha Hb m beta).card + (Rset Ha Hb m beta).card =
      (Jset Ha Hb m beta).card := by
    have hR : Rset Ha Hb m beta =
        (Jset Ha Hb m beta).filter
          (fun a => ¬ ∃ t ∈ Finset.Iic n0, FirstMerge m beta a t) := by
      ext a
      simp only [Rset, hn0, Finset.mem_filter, not_exists, not_and]
    rw [hR]
    show ((Jset Ha Hb m beta).filter
        (fun a => ∃ t ∈ Finset.Iic (min Ha Hb), FirstMerge m beta a t)).card +
      ((Jset Ha Hb m beta).filter
        (fun a => ¬ ∃ t ∈ Finset.Iic n0, FirstMerge m beta a t)).card =
      (Jset Ha Hb m beta).card
    exact Finset.card_filter_add_card_filter_not _
  rw [← hsplit]
  congr 1
  -- Classify merged residues by `(first merge time, b-arm ones, prefix)`.
  set f : ℕ → ℕ × ℕ × ℕ := fun a =>
    (firstTime Ha Hb m beta a,
      ones (bArm m beta a) (firstTime Ha Hb m beta a),
      a % 2 ^ firstTime Ha Hb m beta a) with hf
  have hfiber : (Mset Ha Hb m beta).card =
      ∑ y ∈ Finset.Iic n0 ×ˢ Finset.Iic n0 ×ˢ Finset.range (2 ^ n0),
        ((Mset Ha Hb m beta).filter (fun a => f a = y)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro a ha
    obtain ⟨haJ, hex⟩ := Finset.mem_filter.mp
      (show a ∈ (Jset Ha Hb m beta).filter
        (fun a => ∃ t ∈ Finset.Iic (min Ha Hb), FirstMerge m beta a t) from ha)
    obtain ⟨htmem, -⟩ := firstTime_spec hex
    have ht : firstTime Ha Hb m beta a ≤ n0 := Finset.mem_Iic.mp htmem
    show (firstTime Ha Hb m beta a,
        ones (bArm m beta a) (firstTime Ha Hb m beta a),
        a % 2 ^ firstTime Ha Hb m beta a) ∈
      Finset.Iic n0 ×ˢ Finset.Iic n0 ×ˢ Finset.range (2 ^ n0)
    refine Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr ht,
      Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr (le_trans (ones_le _ _) ht),
        Finset.mem_range.mpr ?_⟩⟩
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by norm_num) ht)
  rw [hfiber, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro o' ho'
  have ht' : t ≤ n0 := Finset.mem_Iic.mp ht
  -- Inner sum over prefixes `r`: fiber is `Eoff` if `r ∈ Fset`, else `0`.
  have hinner : ∀ r ∈ Finset.range (2 ^ n0),
      ((Mset Ha Hb m beta).filter (fun a => f a = (t, o', r))).card =
        if r ∈ Fset m beta t o' then Eoff (Ha - t) (Hb - t) t o' m else 0 := by
    intro r _
    by_cases hr : r ∈ Fset m beta t o'
    · rw [if_pos hr]
      have hset : (Mset Ha Hb m beta).filter (fun a => f a = (t, o', r)) =
          (Jset Ha Hb m beta).filter (fun a => a % 2 ^ t = r) := by
        ext a
        simp only [Mset, Finset.mem_filter]
        constructor
        · rintro ⟨⟨haJ, -⟩, hfa⟩
          refine ⟨haJ, ?_⟩
          have h3 : a % 2 ^ firstTime Ha Hb m beta a = r := by
            have := congrArg Prod.snd (congrArg Prod.snd hfa)
            simpa [hf] using this
          have h1 : firstTime Ha Hb m beta a = t := by
            have := congrArg Prod.fst hfa
            simpa [hf] using this
          rw [h1] at h3
          exact h3
        · rintro ⟨haJ, hamod⟩
          -- `a` first-merges at `t`, so its first time is `t`.
          have hdecomp : (a : ℤ) = r + (2 : ℤ) ^ t * (a / 2 ^ t : ℕ) := by
            have h := Nat.div_add_mod a (2 ^ t)
            rw [hamod] at h
            have h' : (a : ℤ) = (2 : ℤ) ^ t * (a / 2 ^ t : ℕ) + r := by
              exact_mod_cast h.symm
            rw [h']; push_cast; ring
          have hr' := hr
          simp only [Fset, Finset.mem_filter, Finset.mem_range] at hr'
          have hfirst_a : FirstMerge m beta a t :=
            (firstMerge_congr_add _ hdecomp).mpr hr'.2.1
          have hex : ∃ t' ∈ Finset.Iic n0, FirstMerge m beta a t' :=
            ⟨t, Finset.mem_Iic.mpr ht', hfirst_a⟩
          have htime : firstTime Ha Hb m beta a = t := by
            apply firstMerge_unique (firstTime_spec hex).2 hfirst_a
          have hones : ones (bArm m beta a) t = o' := by
            have hpar : ParityAgree t (bArm m beta a) (bArm m beta r) := by
              apply (parityAgree_iff_modEq t _ _).mpr
              have hb : bArm m beta a = bArm m beta r +
                  (2 : ℤ) ^ t * ((3 : ℤ) ^ m * (a / 2 ^ t : ℕ)) := by
                unfold bArm
                rw [hdecomp]; push_cast; ring
              rw [hb]
              apply modEq_of_dvd_sub
              exact ⟨(3 : ℤ) ^ m * (a / 2 ^ t : ℕ), by ring⟩
            rw [ones_eq_of_parityAgree hpar, hr'.2.2.1]
          refine ⟨⟨haJ, hex⟩, ?_⟩
          simp only [hf, htime, hones, hamod]
      rw [hset]
      exact fiber_card ht' hr
    · rw [if_neg hr]
      rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
      intro a ha hfa
      simp only [Mset, Finset.mem_filter] at ha
      obtain ⟨haJ, hex⟩ := ha
      have h1 : firstTime Ha Hb m beta a = t := by
        have := congrArg Prod.fst hfa
        simpa [hf] using this
      have h2 : ones (bArm m beta a) t = o' := by
        have := congrArg Prod.fst (congrArg Prod.snd hfa)
        simpa [hf, h1] using this
      have h3 : a % 2 ^ t = r := by
        have := congrArg Prod.snd (congrArg Prod.snd hfa)
        simpa [hf, h1] using this
      have hfirst_a : FirstMerge m beta a t := by
        have := (firstTime_spec hex).2
        rwa [h1] at this
      -- Then `r` is a surviving first-merge prefix, contradiction.
      apply hr
      have hdecomp : (a : ℤ) = r + (2 : ℤ) ^ t * (a / 2 ^ t : ℕ) := by
        have h := Nat.div_add_mod a (2 ^ t)
        rw [h3] at h
        have h' : (a : ℤ) = (2 : ℤ) ^ t * (a / 2 ^ t : ℕ) + r := by
          exact_mod_cast h.symm
        rw [h']; push_cast; ring
      have hpar_a : ParityAgree t (a : ℤ) r := by
        apply (parityAgree_iff_modEq t a r).mpr
        rw [hdecomp]
        apply modEq_of_dvd_sub
        exact ⟨(a / 2 ^ t : ℕ), by push_cast; ring⟩
      have hpar_b : ParityAgree t (bArm m beta a) (bArm m beta r) := by
        apply (parityAgree_iff_modEq t _ _).mpr
        have hb : bArm m beta a = bArm m beta r +
            (2 : ℤ) ^ t * ((3 : ℤ) ^ m * (a / 2 ^ t : ℕ)) := by
          unfold bArm
          rw [hdecomp]; push_cast; ring
        rw [hb]
        apply modEq_of_dvd_sub
        exact ⟨(3 : ℤ) ^ m * (a / 2 ^ t : ℕ), by ring⟩
      simp only [Jset, Finset.mem_filter, Finset.mem_range] at haJ
      obtain ⟨-, hsurv_a, hsurv_b⟩ := haJ
      have htHa : t ≤ Ha := le_trans ht' (min_le_left _ _)
      have htHb : t ≤ Hb := le_trans ht' (min_le_right _ _)
      simp only [Fset, Finset.mem_filter, Finset.mem_range]
      refine ⟨h3 ▸ Nat.mod_lt a (by positivity), ?_, ?_, ?_, ?_⟩
      · exact (firstMerge_congr_add _ hdecomp).mp hfirst_a
      · rw [← ones_eq_of_parityAgree hpar_b, h2]
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        have hones : ones r j = ones a j :=
          (ones_eq_of_parityAgree
            (parityAgree_mono hpar_a (le_trans hj.2 (le_refl t)))).symm
        rw [hones]
        exact hsurv_a j (by simp only [Finset.mem_Icc]; omega)
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        have hones : ones (bArm m beta r) j = ones (bArm m beta a) j :=
          (ones_eq_of_parityAgree
            (parityAgree_mono hpar_b (le_trans hj.2 (le_refl t)))).symm
        rw [hones]
        exact hsurv_b j (by simp only [Finset.mem_Icc]; omega)
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have hfilter : (Finset.range (2 ^ n0)).filter (fun r => r ∈ Fset m beta t o') =
      Fset m beta t o' := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right]
    intro r hr
    simp only [Fset, Finset.mem_filter, Finset.mem_range] at hr
    exact Finset.mem_range.mpr
      (lt_of_lt_of_le hr.1 (Nat.pow_le_pow_right (by norm_num) ht'))
  rw [hfilter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

#print axioms J_decomposition
#print axioms rset_eq_unmerged

end CollatzConjecture.OffsetDecomposition
