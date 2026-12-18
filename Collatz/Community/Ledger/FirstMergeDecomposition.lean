import Mathlib
import Collatz.Community.Ledger.OffsetExtension
import Collatz.Community.Ledger.OffsetDecomposition
import Collatz.Community.Ledger.OffsetJIdentity
import Collatz.Community.Ledger.EndpointAgreement

/-!
# First-merge decomposition `J_H = ∑ F_{t,o'} E_{H-t}(t,o') + R_H`
(delegate lean-6fdf79f9626f, note n-42ecd3a96d)

Goal form of the landed offset-deadline decomposition
(lean-908b42f16ef1): both deadlines equal `H`, so
`Eoff (H-t) (H-t) t o' m = Estd (H-t) t o'`
(`OffsetExtension.Eoff_eq_Estd_of_le`) and `J_decomposition` gives

  `J_H = ∑_{t ≤ H} ∑_{o' ≤ H} F_{t,o'} * E_{H-t}(t,o') + R_H`

(`firstMerge_J_decomposition`; terms with `o' > t` vanish, see
`firstMerge_J_decomposition_of_le` for the `o' ≤ t` form).

Statement hygiene / definition alignment with the goal text:

* Survival and extension prefixes are the nonempty prefixes
  `1 ≤ j`: at `j = 0` the strict inequality is `1 < 1`.  This is
  forced by the `t = 0, m = beta = 0` term, where `F_{0,0} = 1`,
  `R_H = 0` and `J_H = W_H`, so `E_H(0,0)` must be `W_H`, i.e. the
  `j = 0` prefix is not imposed on `E` either.  This matches the
  landed `Survives` / `Eset` conventions.
* `J_H` in the goal counts `a ∈ A_H` with `3^m a + beta mod 2^H ∈ A_H`
  (`JHset` below, via the representative `bRep`); the landed `Jset`
  counts integer survival of `3^m a + beta` itself.  They are equal
  (`JHset_eq_Jset`) because the parity word of length `H`, hence
  survival, depends only on the residue mod `2^H`.
* `R_H` (`RHset`) is the jointly surviving residues with no first
  merge at any `t ≤ H`, equivalently unmerged at `H`
  (`RHset_eq_unmerged`).
* `F_{t,o'}` is the card of the landed `Fset` (surviving first-merge
  prefixes represented by residues `r < 2^t`).  The word-pair /
  cylinder form is aligned in `firstMergePairs`:
  `card_firstMergePairs` says residues and word pairs `(w, w')` are
  in bijection, and `mem_firstMergePairs` records that such a pair
  has one-counts `o'+m` and `o'`, both words survive in `pc` form,
  the cylinder constant condition `c_w - c_w' = beta * 3^o'`
  (with `cOf x t = 2^t * T^[t] x - 3^(ones x t) * x`, so
  `T^[t] x = (3^(ones x t) * x + cOf x t) / 2^t`), containment
  `3^m * (w-cylinder) + beta ⊆ w'-cylinder` at the level of parity
  words, and no merge at any proper prefix.  Conversely
  `mem_Fset_iff` characterizes `Fset` by exactly these cylinder
  conditions.  `mergeAt_iff_cOf` is the merge equivalence:
  merge at `t` iff one-counts differ by `m` and
  `cOf r t - cOf (bArm m beta r) t = beta * 3^(ones (bArm m beta r) t)`;
  `mergeAt_cylinder` is the affine form on a cylinder
  `a = r + 2^t z`: both arms' endpoints are `x + 3^(o'+m) z` and
  `y + 3^(o'+m) z`, and merge iff `x = y`.

The analytic limit `lim J_H / W_H` and summability are not part of
this formalization and are not claimed.
-/

namespace CollatzConjecture.FirstMergeDecomposition

open Finset CollatzConjecture.OffsetExtension
  CollatzConjecture.OffsetDecomposition AgreementRunValuation

/-- `A_H`: surviving residues `a < 2 ^ H`. -/
def Aset (H : ℕ) : Finset ℕ :=
  (range (2 ^ H)).filter (fun a => Survives a H)

/-- The representative of `3 ^ m * a + beta` modulo `2 ^ H`, in
`[0, 2 ^ H)`. -/
def bRep (H m : ℕ) (beta : ℤ) (a : ℕ) : ℕ :=
  ((bArm m beta a) % (2 : ℤ) ^ H).toNat

/-- `J_H` in goal form: `a ∈ A_H` with `3 ^ m * a + beta mod 2 ^ H ∈ A_H`. -/
def JHset (H m : ℕ) (beta : ℤ) : Finset ℕ :=
  (Aset H).filter (fun a => bRep H m beta a ∈ Aset H)

/-- `R_H` in goal form: jointly surviving, no first merge at `t ≤ H`. -/
def RHset (H m : ℕ) (beta : ℤ) : Finset ℕ :=
  (JHset H m beta).filter
    (fun a => ∀ t ∈ Finset.Iic H, ¬ FirstMerge m beta a t)

/-- Cylinder constant: `2 ^ t * T^[t] x = 3^(ones x t) * x + cOf x t`. -/
def cOf (x : ℤ) (t : ℕ) : ℤ :=
  (2 : ℤ) ^ t * shortcutStep^[t] x - (3 : ℤ) ^ ones x t * x

theorem affine_form (x : ℤ) (t : ℕ) :
    (2 : ℤ) ^ t * shortcutStep^[t] x =
      (3 : ℤ) ^ ones x t * x + cOf x t := by
  unfold cOf; ring

/-- Survival depends only on the residue mod `2 ^ H`. -/
theorem survives_emod (x : ℤ) (H : ℕ) :
    Survives (x % (2 : ℤ) ^ H) H ↔ Survives x H := by
  have hpar : ParityAgree H x (x % (2 : ℤ) ^ H) :=
    (parityAgree_iff_modEq H x _).mpr (Int.mod_modEq x _).symm
  unfold Survives
  constructor <;> intro h j hj
  · have hjH : j ≤ H := (Finset.mem_Icc.mp hj).2
    have hones : ones x j = ones (x % (2 : ℤ) ^ H) j :=
      ones_eq_of_parityAgree (parityAgree_mono hpar hjH)
    rw [hones]; exact h j hj
  · have hjH : j ≤ H := (Finset.mem_Icc.mp hj).2
    have hones : ones x j = ones (x % (2 : ℤ) ^ H) j :=
      ones_eq_of_parityAgree (parityAgree_mono hpar hjH)
    rw [← hones]; exact h j hj

theorem bRep_lt (H m : ℕ) (beta : ℤ) (a : ℕ) : bRep H m beta a < 2 ^ H := by
  unfold bRep
  have hnonneg : 0 ≤ bArm m beta a % (2 : ℤ) ^ H :=
    Int.emod_nonneg _ (by positivity)
  have hlt : bArm m beta a % (2 : ℤ) ^ H < (2 : ℤ) ^ H :=
    Int.emod_lt_of_pos _ (by positivity)
  have hcast : ((bArm m beta a % (2 : ℤ) ^ H).toNat : ℤ) =
      bArm m beta a % (2 : ℤ) ^ H := Int.toNat_of_nonneg hnonneg
  have : ((bArm m beta a % (2 : ℤ) ^ H).toNat : ℤ) < ((2 ^ H : ℕ) : ℤ) := by
    rw [hcast]; exact_mod_cast hlt
  exact_mod_cast this

theorem bRep_cast (H m : ℕ) (beta : ℤ) (a : ℕ) :
    (bRep H m beta a : ℤ) = bArm m beta a % (2 : ℤ) ^ H :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

/-- Goal-form `J_H` equals the landed `Jset H H`. -/
theorem JHset_eq_Jset (H m : ℕ) (beta : ℤ) :
    JHset H m beta = Jset H H m beta := by
  ext a
  simp only [JHset, Aset, Jset, Finset.mem_filter, Finset.mem_range,
    max_self]
  constructor
  · rintro ⟨⟨ha, hsurv_a⟩, -, hsurv_rep⟩
    refine ⟨ha, hsurv_a, ?_⟩
    have h : Survives (bArm m beta a % (2 : ℤ) ^ H) H := by
      rw [← bRep_cast H m beta a]; exact hsurv_rep
    exact (survives_emod _ H).mp h
  · rintro ⟨ha, hsurv_a, hsurv_b⟩
    refine ⟨⟨ha, hsurv_a⟩, bRep_lt H m beta a, ?_⟩
    rw [bRep_cast H m beta a]
    exact (survives_emod _ H).mpr hsurv_b

/-- Goal-form `R_H` equals the landed `Rset H H`. -/
theorem RHset_eq_Rset (H m : ℕ) (beta : ℤ) :
    RHset H m beta = Rset H H m beta := by
  unfold RHset Rset
  rw [JHset_eq_Jset, min_self]

/-- `R_H` is exactly the jointly surviving residues unmerged at `H`. -/
theorem RHset_eq_unmerged (H m : ℕ) (beta : ℤ) :
    RHset H m beta =
      (JHset H m beta).filter (fun a => ¬ MergeAt m beta a H) := by
  rw [RHset_eq_Rset, JHset_eq_Jset, rset_eq_unmerged, min_self]

/-- **First-merge decomposition, goal form.**
`J_H = ∑_{t ≤ H} ∑_{o' ≤ H} F_{t,o'} * E_{H-t}(t,o') + R_H`,
with `E_L(t,o) = Estd L t o` (nonempty-prefix convention). -/
theorem firstMerge_J_decomposition (H m : ℕ) (beta : ℤ) :
    (JHset H m beta).card =
      (∑ t ∈ Finset.Iic H, ∑ o' ∈ Finset.Iic H,
        (Fset m beta t o').card * Estd (H - t) t o') +
      (RHset H m beta).card := by
  rw [JHset_eq_Jset, RHset_eq_Rset, J_decomposition H H m beta, min_self]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro o' _
  rw [Eoff_eq_Estd_of_le (le_refl (H - t))]

theorem Fset_eq_empty_of_lt {m t o' : ℕ} {beta : ℤ} (h : t < o') :
    Fset m beta t o' = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro r hr
  simp only [Fset, Finset.mem_filter, Finset.mem_range] at hr
  have hle := ones_le (bArm m beta r) t
  omega

/-- The decomposition with inner sum over `o' ≤ t` (other terms
vanish since `ones _ t ≤ t`). -/
theorem firstMerge_J_decomposition_of_le (H m : ℕ) (beta : ℤ) :
    (JHset H m beta).card =
      (∑ t ∈ Finset.Iic H, ∑ o' ∈ Finset.Iic t,
        (Fset m beta t o').card * Estd (H - t) t o') +
      (RHset H m beta).card := by
  rw [firstMerge_J_decomposition]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have htH : t ≤ H := Finset.mem_Iic.mp ht
  apply Eq.symm
  apply Finset.sum_subset
  · intro o' ho'
    exact Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp ho') htH)
  · intro o' ho'H ho't
    have hlt : t < o' := by
      simp only [Finset.mem_Iic, not_le] at ho't
      exact ho't
    rw [Fset_eq_empty_of_lt hlt]
    simp

/-- Merge equivalence in cylinder-constant form: merge at `t` iff
one-counts differ by `m` and `c_w - c_w' = beta * 3^o'`. -/
theorem mergeAt_iff_cOf (m : ℕ) (beta : ℤ) (r t : ℕ) :
    MergeAt m beta r t ↔
      ones r t = m + ones (bArm m beta r) t ∧
        cOf r t - cOf (bArm m beta r) t =
          beta * (3 : ℤ) ^ ones (bArm m beta r) t := by
  unfold MergeAt cOf bArm
  constructor
  · rintro ⟨hones, hval⟩
    refine ⟨hones, ?_⟩
    rw [hval, hones, pow_add]
    ring
  · rintro ⟨hones, hc⟩
    refine ⟨hones, ?_⟩
    have hdiff : (2 : ℤ) ^ t *
        (shortcutStep^[t] (r : ℤ) -
          shortcutStep^[t] ((3 : ℤ) ^ m * r + beta)) = 0 := by
      rw [hones, pow_add] at hc
      linear_combination hc
    have h2 : (2 : ℤ) ^ t ≠ 0 := by positivity
    have := (mul_eq_zero.mp hdiff).resolve_left h2
    exact sub_eq_zero.mp this

/-- Affine form on a cylinder: for `a = r + 2^t z` with
`ones r t = o' + m` and `ones (bArm m beta r) t = o'`, both arms'
endpoints shift by `3^(o'+m) z`, and merge at `t` iff the base
endpoints agree. -/
theorem mergeAt_cylinder {m t o' r a : ℕ} {beta : ℤ} {z : ℤ}
    (ha : (a : ℤ) = r + (2 : ℤ) ^ t * z)
    (hones_r : ones r t = o' + m)
    (hones_b : ones (bArm m beta r) t = o') :
    shortcutStep^[t] (a : ℤ) =
        shortcutStep^[t] (r : ℤ) + (3 : ℤ) ^ (o' + m) * z ∧
      shortcutStep^[t] (bArm m beta a) =
        shortcutStep^[t] (bArm m beta r) + (3 : ℤ) ^ (o' + m) * z ∧
      (MergeAt m beta a t ↔
        shortcutStep^[t] (r : ℤ) = shortcutStep^[t] (bArm m beta r)) := by
  have hb : bArm m beta a =
      bArm m beta r + (2 : ℤ) ^ t * ((3 : ℤ) ^ m * z) := by
    unfold bArm; rw [ha]; ring
  have hones_a : ones a t = o' + m := by
    have hmod : (a : ℤ) ≡ r [ZMOD (2 : ℤ) ^ t] := by
      apply modEq_of_dvd_sub
      exact ⟨z, by rw [ha]; ring⟩
    rw [ones_eq_of_modEq hmod, hones_r]
  have hones_ba : ones (bArm m beta a) t = o' := by
    have hmod : bArm m beta a ≡ bArm m beta r [ZMOD (2 : ℤ) ^ t] := by
      apply modEq_of_dvd_sub
      exact ⟨(3 : ℤ) ^ m * z, by rw [hb]; ring⟩
    rw [ones_eq_of_modEq hmod, hones_b]
  have hTa : shortcutStep^[t] (a : ℤ) =
      shortcutStep^[t] (r : ℤ) + (3 : ℤ) ^ (o' + m) * z := by
    rw [ha, iterate_add_pow, hones_r]
  have hTb : shortcutStep^[t] (bArm m beta a) =
      shortcutStep^[t] (bArm m beta r) + (3 : ℤ) ^ (o' + m) * z := by
    rw [hb, iterate_add_pow, hones_b, ← mul_assoc, ← pow_add,
      add_comm o' m]
  refine ⟨hTa, hTb, ?_⟩
  unfold MergeAt
  rw [hones_a, hones_ba, hTa, hTb]
  constructor
  · rintro ⟨-, hval⟩
    exact add_right_cancel_iff.mp hval
  · intro hval
    exact ⟨by omega, by rw [hval]⟩

/-- `pc` of a parity word is the ones count. -/
theorem pc_word (x : ℤ) {L j : ℕ} (hj : j ≤ L) :
    pc (word x L) j = ones x j := by
  unfold pc ones
  apply Finset.sum_congr rfl
  intro i hi
  have hiL : i < L := lt_of_lt_of_le (Finset.mem_range.mp hi) hj
  by_cases hev : Even (shortcutStep^[i] x)
  · rw [if_pos hev]
    simp [mem_word, hev]
  · rw [if_neg hev]
    simp [mem_word, hiL, hev]

theorem parityAgree_of_word_eq {x y : ℤ} {t : ℕ}
    (h : word x t = word y t) : ParityAgree t x y := by
  intro i hi
  have hmem : i ∈ word x t ↔ i ∈ word y t := by rw [h]
  simp only [mem_word, hi, true_and] at hmem
  constructor
  · intro hev
    by_contra hnev
    exact hmem.mpr hnev hev
  · intro hev
    by_contra hnev
    exact hmem.mp hnev hev

theorem word_eq_of_parityAgree {x y : ℤ} {t : ℕ}
    (h : ParityAgree t x y) : word x t = word y t := by
  ext i
  simp only [mem_word]
  constructor
  · rintro ⟨hi, hnev⟩
    exact ⟨hi, fun hev => hnev ((h i hi).mpr hev)⟩
  · rintro ⟨hi, hnev⟩
    exact ⟨hi, fun hev => hnev ((h i hi).mp hev)⟩

/-- Cylinder characterization of `Fset`: surviving first-merge
prefixes are exactly the residues with one-counts `o'+m` / `o'`,
both arms surviving, cylinder condition `c_w - c_w' = beta * 3^o'`,
and no merge at a proper prefix. -/
theorem mem_Fset_iff {m t o' r : ℕ} {beta : ℤ} :
    r ∈ Fset m beta t o' ↔
      r < 2 ^ t ∧ ones r t = o' + m ∧ ones (bArm m beta r) t = o' ∧
        Survives r t ∧ Survives (bArm m beta r) t ∧
        cOf r t - cOf (bArm m beta r) t = beta * (3 : ℤ) ^ o' ∧
        ∀ s, s < t → ¬ MergeAt m beta r s := by
  simp only [Fset, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hr, hfirst, hones_b, hsurv_r, hsurv_b⟩
    have hmerge := (mergeAt_iff_cOf m beta r t).mp hfirst.1
    refine ⟨hr, by rw [hmerge.1, hones_b]; omega, hones_b, hsurv_r,
      hsurv_b, by rw [← hones_b]; exact hmerge.2, hfirst.2⟩
  · rintro ⟨hr, hones_r, hones_b, hsurv_r, hsurv_b, hc, hno⟩
    have hmerge : MergeAt m beta r t := by
      rw [mergeAt_iff_cOf]
      refine ⟨by rw [hones_r, hones_b]; omega, by rw [hones_b]; exact hc⟩
    exact ⟨hr, ⟨hmerge, hno⟩, hones_b, hsurv_r, hsurv_b⟩

/-- First-merge word pairs `(w, w')` at time `t` with b-arm ones `o'`. -/
def firstMergePairs (m : ℕ) (beta : ℤ) (t o' : ℕ) :
    Finset (Finset ℕ × Finset ℕ) :=
  (Fset m beta t o').image
    (fun r : ℕ => (word (r : ℤ) t, word (bArm m beta r) t))

/-- Residues and word pairs are in bijection: `F_{t,o'}` counts
first-merge word pairs. -/
theorem card_firstMergePairs (m : ℕ) (beta : ℤ) (t o' : ℕ) :
    (firstMergePairs m beta t o').card = (Fset m beta t o').card := by
  unfold firstMergePairs
  rw [Finset.card_image_of_injOn]
  intro r hr s hs hrs
  have hr' : r ∈ Fset m beta t o' := hr
  have hs' : s ∈ Fset m beta t o' := hs
  simp only [Fset, Finset.mem_filter, Finset.mem_range] at hr' hs'
  have hword : word (r : ℤ) t = word (s : ℤ) t := congrArg Prod.fst hrs
  exact eq_of_word_eq hr'.1 hs'.1 hword

/-- Properties of a first-merge word pair: one-counts, survival in
`pc` form, cylinder condition, containment, and no proper-prefix
merge (for the representing residue and every lift in the cylinder). -/
theorem mem_firstMergePairs {m t o' : ℕ} {beta : ℤ}
    {W W' : Finset ℕ} (h : (W, W') ∈ firstMergePairs m beta t o') :
    pc W t = o' + m ∧ pc W' t = o' ∧
      (∀ j ∈ Finset.Icc 1 t, 2 ^ j < 3 ^ pc W j) ∧
      (∀ j ∈ Finset.Icc 1 t, 2 ^ j < 3 ^ pc W' j) ∧
      (∀ a : ℕ, word (a : ℤ) t = W → word (bArm m beta a) t = W') ∧
      ∃ r ∈ Fset m beta t o', W = word (r : ℤ) t ∧ W' = word (bArm m beta r) t ∧
        cOf r t - cOf (bArm m beta r) t = beta * (3 : ℤ) ^ o' ∧
        ∀ s, s < t → ¬ MergeAt m beta r s := by
  simp only [firstMergePairs, Finset.mem_image] at h
  obtain ⟨r, hrF, hrpair⟩ := h
  have hW : W = word (r : ℤ) t := congrArg Prod.fst hrpair.symm
  have hW' : W' = word (bArm m beta r) t := congrArg Prod.snd hrpair.symm
  have hmem := mem_Fset_iff.mp hrF
  obtain ⟨-, hones_r, hones_b, hsurv_r, hsurv_b, hc, hno⟩ := hmem
  refine ⟨?_, ?_, ?_, ?_, ?_, r, hrF, hW, hW', hc, hno⟩
  · rw [hW, pc_word _ (le_refl t), hones_r]
  · rw [hW', pc_word _ (le_refl t), hones_b]
  · intro j hj
    rw [hW, pc_word _ (Finset.mem_Icc.mp hj).2]
    exact hsurv_r j hj
  · intro j hj
    rw [hW', pc_word _ (Finset.mem_Icc.mp hj).2]
    exact hsurv_b j hj
  · intro a ha
    rw [hW] at ha
    have hpar : ParityAgree t (a : ℤ) r := parityAgree_of_word_eq ha
    have hmod : (a : ℤ) ≡ r [ZMOD (2 : ℤ) ^ t] :=
      (parityAgree_iff_modEq t _ _).mp hpar
    have hmod_b : bArm m beta a ≡ bArm m beta r [ZMOD (2 : ℤ) ^ t] := by
      unfold bArm
      exact (hmod.mul_left _).add_right _
    rw [hW']
    exact word_eq_of_parityAgree
      ((parityAgree_iff_modEq t _ _).mpr hmod_b)

#print axioms firstMerge_J_decomposition
#print axioms firstMerge_J_decomposition_of_le
#print axioms JHset_eq_Jset
#print axioms RHset_eq_unmerged
#print axioms mergeAt_iff_cOf
#print axioms mergeAt_cylinder
#print axioms mem_Fset_iff
#print axioms card_firstMergePairs
#print axioms mem_firstMergePairs

end CollatzConjecture.FirstMergeDecomposition
