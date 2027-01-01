import Mathlib
import Collatz.Community.Ledger.OffsetExtension
import Collatz.Community.Ledger.EndpointAgreement

/-!
# Offset-deadline J decomposition: definitions and the fiber count
(delegate lean-908b42f16ef1, note n-7329de4b28, theta = 0)

Parameters in finite form: a-arm deadline `Ha`, b-arm deadline `Hb`
(so `Ha = H + d1`, `Hb = H + d2` when those are nonnegative), slope
`3 ^ m` with `m ≥ 0`, and `beta : ℤ`.  Residues `a` range over
`[0, 2 ^ max Ha Hb)`; the b-arm starts at `3 ^ m * a + beta`.  An arm's
word is the parity sequence of the shortcut step
`AgreementRunValuation.shortcutStep`; `ones x t` is the number of odd
letters among the first `t`, and survival to deadline `H` is
`2 ^ j < 3 ^ ones x j` at every nonempty prefix `1 ≤ j ≤ H` (at
`j = 0` the strict inequality is `1 < 1`, so it is not imposed; this
matches the landed `OffsetExtension` convention).

`MergeAt m beta a t`: the arms have merged at time `t`, i.e.
`ones a t = m + ones (bArm) t` and the pointwise values agree,
`T^[t] a = T^[t] (bArm)`.  Given the ones condition this is equivalent
to equality of the two affine endpoint functions (both then have
coefficient `3 ^ ones a t`), i.e. to the identical-merge condition of
n-42ecd3a96d sec. 1.  `Fset m beta t o'` is the set of surviving
first-merge prefixes at time `t` with b-arm ones `o'`, represented by
the residue `r < 2 ^ t` (the parity word of length `t` determines
`r`, and conversely, by the landed `parityAgree_iff_modEq`); its card
is `F_{t,o'}`.  `Rset` is the set of jointly surviving residues with
no first merge at any `t ≤ min Ha Hb`; since merge persists
(`mergeAt_persists`), this is the set of residues unmerged at
`n0 = min Ha Hb`, and its card is `R_H`.

Main result here (`fiber_card`): for `t ≤ min Ha Hb` and a surviving
first-merge prefix `r ∈ Fset m beta t o'`, the jointly surviving
lifts `a` of `r` number exactly
`Eoff (Ha - t) (Hb - t) t o' m` (the landed `OffsetExtension.Eoff`):
after the merge both arms take the same extension letters, and the
extension word ranges over exactly `EoffSet`.  The partition
`J = ∑_{t ≤ n0, o'} F_{t,o'} * Eoff + R` is assembled from this in a
companion file.  The `Eoff = Estd` / `Eoff = 2 ^ (d1 - d2) * Estd`
cases are the landed `OffsetExtension` theorems.  Nothing about the
analytic phase factor `kappa_H` is claimed here.
-/

namespace CollatzConjecture.OffsetDecomposition

open Finset CollatzConjecture.OffsetExtension AgreementRunValuation

/-- Odd letters among the first `t` shortcut parities of `x`. -/
def ones (x : ℤ) (t : ℕ) : ℕ :=
  ∑ i ∈ range t, if Even (shortcutStep^[i] x) then 0 else 1

/-- Survival to deadline `H`: `2 ^ j < 3 ^ ones x j` at every
nonempty prefix `j ≤ H`. -/
def Survives (x : ℤ) (H : ℕ) : Prop :=
  ∀ j ∈ Finset.Icc 1 H, 2 ^ j < 3 ^ ones x j

instance (x : ℤ) (H : ℕ) : Decidable (Survives x H) := by
  unfold Survives; infer_instance

/-- The b-arm starting value. -/
def bArm (m : ℕ) (beta : ℤ) (a : ℕ) : ℤ := (3 : ℤ) ^ m * a + beta

/-- Jointly surviving residues `a < 2 ^ max Ha Hb`.  Its card is `J_H`. -/
def Jset (Ha Hb m : ℕ) (beta : ℤ) : Finset ℕ :=
  (range (2 ^ max Ha Hb)).filter
    (fun a => Survives a Ha ∧ Survives (bArm m beta a) Hb)

/-- The arms have merged at time `t`. -/
def MergeAt (m : ℕ) (beta : ℤ) (a t : ℕ) : Prop :=
  ones a t = m + ones (bArm m beta a) t ∧
    shortcutStep^[t] (a : ℤ) = shortcutStep^[t] (bArm m beta a)

/-- First merge at time `t`. -/
def FirstMerge (m : ℕ) (beta : ℤ) (a t : ℕ) : Prop :=
  MergeAt m beta a t ∧ ∀ s, s < t → ¬ MergeAt m beta a s

instance (m : ℕ) (beta : ℤ) (a t : ℕ) : Decidable (MergeAt m beta a t) := by
  unfold MergeAt; infer_instance

instance (m : ℕ) (beta : ℤ) (a t : ℕ) : Decidable (FirstMerge m beta a t) := by
  unfold FirstMerge; infer_instance

/-- Surviving first-merge prefixes at time `t` with b-arm ones `o'`,
represented by residues `r < 2 ^ t`.  Its card is `F_{t,o'}`. -/
def Fset (m : ℕ) (beta : ℤ) (t o' : ℕ) : Finset ℕ :=
  (range (2 ^ t)).filter (fun r =>
    FirstMerge m beta r t ∧ ones (bArm m beta r) t = o' ∧
      Survives r t ∧ Survives (bArm m beta r) t)

/-- Jointly surviving residues with no first merge at any
`t ≤ min Ha Hb` (equivalently unmerged at `min Ha Hb`, by
`mergeAt_persists`).  Its card is `R_H`. -/
def Rset (Ha Hb m : ℕ) (beta : ℤ) : Finset ℕ :=
  (Jset Ha Hb m beta).filter
    (fun a => ∀ t ∈ Finset.Iic (min Ha Hb), ¬ FirstMerge m beta a t)

/-- The parity word of `x` of length `L`, as its set of one-positions. -/
def word (x : ℤ) (L : ℕ) : Finset ℕ :=
  (range L).filter (fun i => ¬ Even (shortcutStep^[i] x))

/-- Extension letters of `a` after time `t`, of length `L`. -/
def extWord (a : ℕ) (t L : ℕ) : Finset ℕ :=
  (range L).filter (fun j => ¬ Even (shortcutStep^[t + j] (a : ℤ)))

theorem ones_zero (x : ℤ) : ones x 0 = 0 := by simp [ones]

theorem ones_succ' (x : ℤ) (t : ℕ) :
    ones x (t + 1) = (if Even x then 0 else 1) + ones (shortcutStep x) t := by
  simp only [ones, Finset.sum_range_succ', Function.iterate_succ_apply,
    Function.iterate_zero_apply]
  exact add_comm _ _

theorem ones_add (x : ℤ) (t j : ℕ) :
    ones x (t + j) = ones x t +
      ∑ i ∈ range j, (if Even (shortcutStep^[t + i] x) then 0 else 1) := by
  simp only [ones, Finset.sum_range_add]

theorem ones_le (x : ℤ) (t : ℕ) : ones x t ≤ t := by
  calc ones x t ≤ ∑ _i ∈ range t, 1 := by
        apply Finset.sum_le_sum
        intro i _
        split <;> omega
    _ = t := by simp

theorem ones_eq_of_parityAgree {x y : ℤ} {t : ℕ}
    (h : ParityAgree t x y) : ones x t = ones y t := by
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < t := Finset.mem_range.mp hi
  by_cases hx : Even (shortcutStep^[i] x)
  · rw [if_pos hx, if_pos ((h i hi').mp hx)]
  · rw [if_neg hx, if_neg (fun hy => hx ((h i hi').mpr hy))]

theorem parityAgree_mono {x y : ℤ} {s t : ℕ} (h : ParityAgree t x y)
    (hst : s ≤ t) : ParityAgree s x y :=
  fun j hj => h j (lt_of_lt_of_le hj hst)

theorem ones_eq_of_modEq {x y : ℤ} {t : ℕ}
    (h : x ≡ y [ZMOD (2 : ℤ) ^ t]) : ones x t = ones y t :=
  ones_eq_of_parityAgree ((parityAgree_iff_modEq t x y).mpr h)

/-- Residues below `2 ^ L` congruent mod `2 ^ L` are equal. -/
theorem nat_eq_of_int_modEq {a b L : ℕ} (ha : a < 2 ^ L) (hb : b < 2 ^ L)
    (h : (a : ℤ) ≡ b [ZMOD (2 : ℤ) ^ L]) : a = b := by
  have hdvd : (2 : ℤ) ^ L ∣ (a : ℤ) - b := dvd_sub_of_modEq h
  have hlt : ((a : ℤ) - b).natAbs < ((2 : ℤ) ^ L).natAbs := by
    rw [Int.natAbs_pow]
    show ((a : ℤ) - b).natAbs < 2 ^ L
    omega
  have h0 : (a : ℤ) - b = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt
  omega

/-- Congruence mod `2 ^ t` determines the residue `a % 2 ^ t`. -/
theorem nat_mod_eq_of_int_modEq {a r t : ℕ} (hr : r < 2 ^ t)
    (h : (a : ℤ) ≡ r [ZMOD (2 : ℤ) ^ t]) : a % 2 ^ t = r := by
  apply nat_eq_of_int_modEq (Nat.mod_lt _ (by positivity)) hr
  obtain ⟨k, hk⟩ := dvd_sub_of_modEq h
  apply modEq_of_dvd_sub
  refine ⟨k - (a / 2 ^ t : ℕ), ?_⟩
  have hdiv : (a : ℤ) = (2 : ℤ) ^ t * (a / 2 ^ t : ℕ) + (a % 2 ^ t : ℕ) := by
    have h' := Nat.div_add_mod a (2 ^ t)
    have h'' : (a : ℤ) = (2 : ℤ) ^ t * (a / 2 ^ t : ℕ) + (a % 2 ^ t : ℕ) := by
      exact_mod_cast h'.symm
    exact h''
  linear_combination hk - hdiv

/-- Affine endpoint formula: shifting the starting value by `2 ^ t * z`
shifts `T^[t]` by `3 ^ ones x t * z`. -/
theorem iterate_add_pow : ∀ (t : ℕ) (x z : ℤ),
    shortcutStep^[t] (x + (2 : ℤ) ^ t * z) =
      shortcutStep^[t] x + (3 : ℤ) ^ ones x t * z := by
  intro t
  induction t with
  | zero => intro x z; simp [ones]
  | succ t ih =>
      intro x z
      have heven : Even ((2 : ℤ) ^ (t + 1) * z) :=
        ⟨(2 : ℤ) ^ t * z, by rw [pow_succ]; ring⟩
      have hpar : Even (x + (2 : ℤ) ^ (t + 1) * z) ↔ Even x := by
        constructor
        · intro h
          obtain ⟨k, hk⟩ := h
          obtain ⟨l, hl⟩ := heven
          exact ⟨k - l, by omega⟩
        · intro h
          exact h.add heven
      have hstep : shortcutStep (x + (2 : ℤ) ^ (t + 1) * z) =
          shortcutStep x + (2 : ℤ) ^ t * (if Even x then z else 3 * z) := by
        by_cases hx : Even x
        · rw [if_pos hx]
          have hx' := hx
          have hx2 : Even (x + (2 : ℤ) ^ (t + 1) * z) := hpar.mpr hx
          obtain ⟨k, hk⟩ := hx
          have h1 : shortcutStep (x + (2 : ℤ) ^ (t + 1) * z) = k + (2 : ℤ) ^ t * z := by
            unfold shortcutStep
            rw [if_pos hx2]
            have : x + (2 : ℤ) ^ (t + 1) * z = 2 * (k + (2 : ℤ) ^ t * z) := by
              rw [pow_succ]; linear_combination hk
            rw [this]
            exact Int.mul_ediv_cancel_left _ (by norm_num)
          have h2 : shortcutStep x = k := by
            unfold shortcutStep
            rw [if_pos hx']
            have : x = 2 * k := by omega
            rw [this]
            exact Int.mul_ediv_cancel_left _ (by norm_num)
          rw [h1, h2]
        · rw [if_neg hx]
          obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hx
          have h1 : shortcutStep (x + (2 : ℤ) ^ (t + 1) * z) =
              (3 * k + 2) + (2 : ℤ) ^ t * (3 * z) := by
            unfold shortcutStep
            rw [if_neg (fun h => hx (hpar.mp h))]
            have : 3 * (x + (2 : ℤ) ^ (t + 1) * z) + 1 =
                2 * ((3 * k + 2) + (2 : ℤ) ^ t * (3 * z)) := by
              rw [pow_succ]; linear_combination 3 * hk
            rw [this]
            exact Int.mul_ediv_cancel_left _ (by norm_num)
          have h2 : shortcutStep x = 3 * k + 2 := by
            unfold shortcutStep
            rw [if_neg hx]
            have : 3 * x + 1 = 2 * (3 * k + 2) := by omega
            rw [this]
            exact Int.mul_ediv_cancel_left _ (by norm_num)
          rw [h1, h2]
      rw [Function.iterate_succ_apply, hstep, ih, ones_succ']
      by_cases hx : Even x
      · rw [if_pos hx, if_pos hx]
        simp
      · rw [if_neg hx, if_neg hx]
        rw [show (1 : ℕ) + ones (shortcutStep x) t =
            ones (shortcutStep x) t + 1 from by omega, pow_succ,
          Function.iterate_succ_apply]
        ring

/-- Merge at time `s ≤ t` depends only on the residue mod `2 ^ t`. -/
theorem mergeAt_congr_add {m : ℕ} {beta : ℤ} {a r s t : ℕ} (hst : s ≤ t)
    (z : ℤ) (h : (a : ℤ) = r + (2 : ℤ) ^ t * z) :
    MergeAt m beta a s ↔ MergeAt m beta r s := by
  obtain ⟨k, rfl⟩ : ∃ k, t = s + k := ⟨t - s, by omega⟩
  have ha : (a : ℤ) = r + (2 : ℤ) ^ s * ((2 : ℤ) ^ k * z) := by
    rw [h, pow_add]; ring
  have hb : bArm m beta a = bArm m beta r +
      (2 : ℤ) ^ s * ((3 : ℤ) ^ m * ((2 : ℤ) ^ k * z)) := by
    unfold bArm
    rw [ha]; ring
  have hones_a : ones a s = ones r s := by
    apply ones_eq_of_modEq
    rw [ha]
    apply modEq_of_dvd_sub
    exact ⟨(2 : ℤ) ^ k * z, by ring⟩
  have hones_b : ones (bArm m beta a) s = ones (bArm m beta r) s := by
    apply ones_eq_of_modEq
    rw [hb]
    apply modEq_of_dvd_sub
    exact ⟨(3 : ℤ) ^ m * ((2 : ℤ) ^ k * z), by ring⟩
  have hTa : shortcutStep^[s] (a : ℤ) =
      shortcutStep^[s] (r : ℤ) + (3 : ℤ) ^ ones r s * ((2 : ℤ) ^ k * z) := by
    rw [ha, iterate_add_pow]
  have hTb : shortcutStep^[s] (bArm m beta a) =
      shortcutStep^[s] (bArm m beta r) +
        (3 : ℤ) ^ ones (bArm m beta r) s * ((3 : ℤ) ^ m * ((2 : ℤ) ^ k * z)) := by
    rw [hb, iterate_add_pow]
  unfold MergeAt
  rw [hones_a, hones_b, hTa, hTb]
  constructor
  · rintro ⟨hones, hval⟩
    refine ⟨hones, ?_⟩
    have hadd : (3 : ℤ) ^ ones r s * ((2 : ℤ) ^ k * z) =
        (3 : ℤ) ^ ones (bArm m beta r) s * ((3 : ℤ) ^ m * ((2 : ℤ) ^ k * z)) := by
      rw [hones, pow_add]; ring
    rw [hadd] at hval
    exact add_right_cancel_iff.mp hval
  · rintro ⟨hones, hval⟩
    refine ⟨hones, ?_⟩
    have hadd : (3 : ℤ) ^ ones r s * ((2 : ℤ) ^ k * z) =
        (3 : ℤ) ^ ones (bArm m beta r) s * ((3 : ℤ) ^ m * ((2 : ℤ) ^ k * z)) := by
      rw [hones, pow_add]; ring
    rw [hadd, hval]

/-- First merge at time `t` depends only on the residue mod `2 ^ t`. -/
theorem firstMerge_congr_add {m : ℕ} {beta : ℤ} {a r t : ℕ}
    (z : ℤ) (h : (a : ℤ) = r + (2 : ℤ) ^ t * z) :
    FirstMerge m beta a t ↔ FirstMerge m beta r t := by
  unfold FirstMerge
  rw [mergeAt_congr_add (le_refl t) z h]
  constructor
  · rintro ⟨hm, hmin⟩
    refine ⟨hm, fun s hs hms => hmin s hs ?_⟩
    exact (mergeAt_congr_add (le_of_lt hs) z h).mpr hms
  · rintro ⟨hm, hmin⟩
    refine ⟨hm, fun s hs hms => hmin s hs ?_⟩
    exact (mergeAt_congr_add (le_of_lt hs) z h).mp hms

/-- Merge persists: merged at `t` implies merged at every later time. -/
theorem mergeAt_persists {m : ℕ} {beta : ℤ} {a t : ℕ}
    (h : MergeAt m beta a t) {u : ℕ} (htu : t ≤ u) : MergeAt m beta a u := by
  obtain ⟨k, rfl⟩ : ∃ k, u = t + k := ⟨u - t, by omega⟩
  obtain ⟨hones, hval⟩ := h
  have hbits : ∀ j, (if Even (shortcutStep^[t + j] (a : ℤ)) then 0 else 1) =
      if Even (shortcutStep^[t + j] (bArm m beta a)) then 0 else 1 := by
    intro j
    have : shortcutStep^[t + j] (a : ℤ) =
        shortcutStep^[t + j] (bArm m beta a) := by
      rw [add_comm t j, Function.iterate_add_apply, Function.iterate_add_apply, hval]
    rw [this]
  constructor
  · rw [ones_add, ones_add, hones]
    have hsum : (∑ i ∈ range k,
          (if Even (shortcutStep^[t + i] (a : ℤ)) then 0 else 1)) =
        ∑ i ∈ range k,
          (if Even (shortcutStep^[t + i] (bArm m beta a)) then 0 else 1) :=
      Finset.sum_congr rfl (fun i _ => hbits i)
    omega
  · rw [add_comm t k, Function.iterate_add_apply, Function.iterate_add_apply, hval]

theorem mem_word {x : ℤ} {L i : ℕ} :
    i ∈ word x L ↔ i < L ∧ ¬ Even (shortcutStep^[i] x) := by
  simp [word]

/-- The parity word of length `L` determines the residue mod `2 ^ L`. -/
theorem eq_of_word_eq {a b L : ℕ} (ha : a < 2 ^ L) (hb : b < 2 ^ L)
    (h : word a L = word b L) : a = b := by
  have hpar : ParityAgree L a b := by
    intro i hi
    have hmem : i ∈ word (a : ℤ) L ↔ i ∈ word (b : ℤ) L := by rw [h]
    simp only [mem_word, hi, true_and] at hmem
    constructor
    · intro hev
      by_contra hnev
      exact hmem.mpr hnev hev
    · intro hev
      by_contra hnev
      exact hmem.mp hnev hev
  have hmod : (a : ℤ) ≡ b [ZMOD (2 : ℤ) ^ L] :=
    (parityAgree_iff_modEq L a b).mp hpar
  exact nat_eq_of_int_modEq ha hb hmod

/-- Every word of length `L` is the parity word of a unique residue
`a < 2 ^ L` (existence here; uniqueness is `eq_of_word_eq`). -/
theorem exists_word_eq {L : ℕ} {W : Finset ℕ} (hW : W ⊆ range L) :
    ∃ a : ℕ, a < 2 ^ L ∧ word a L = W := by
  have hinj : Set.InjOn (fun a : ℕ => word a L) (range (2 ^ L)) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    exact eq_of_word_eq ha hb hab
  have himage : (range (2 ^ L)).image (fun a : ℕ => word a L) =
      (range L).powerset := by
    apply Finset.eq_of_subset_of_card_le
    · intro W' hW'
      simp only [Finset.mem_image, Finset.mem_range] at hW'
      obtain ⟨a, _, rfl⟩ := hW'
      simp only [Finset.mem_powerset]
      intro i hi
      exact Finset.mem_range.mpr (mem_word.mp hi).1
    · rw [Finset.card_powerset, Finset.card_range,
        Finset.card_image_of_injOn hinj, Finset.card_range]
  have hWmem : W ∈ (range (2 ^ L)).image (fun a : ℕ => word a L) := by
    rw [himage]
    exact Finset.mem_powerset.mpr hW
  simp only [Finset.mem_image, Finset.mem_range] at hWmem
  obtain ⟨a, ha, haw⟩ := hWmem
  exact ⟨a, ha, haw⟩

theorem pc_extWord {a t L j : ℕ} (hj : j ≤ L) :
    pc (extWord a t L) j =
      ∑ i ∈ range j, (if Even (shortcutStep^[t + i] (a : ℤ)) then 0 else 1) := by
  unfold pc extWord
  apply Finset.sum_congr rfl
  intro i hi
  have hiL : i < L := lt_of_lt_of_le (Finset.mem_range.mp hi) hj
  by_cases hev : Even (shortcutStep^[t + i] (a : ℤ))
  · rw [if_pos hev]
    simp [hev, hiL]
  · rw [if_neg hev]
    simp [hev, hiL]

theorem ones_add_extWord {a t L j : ℕ} (hj : j ≤ L) :
    ones a (t + j) = ones a t + pc (extWord a t L) j := by
  rw [ones_add, pc_extWord hj]

/-- **Fiber count.**  For `t ≤ min Ha Hb`, the jointly surviving lifts
of a surviving first-merge prefix `r ∈ Fset m beta t o'` number
exactly `Eoff (Ha - t) (Hb - t) t o' m`. -/
theorem fiber_card {Ha Hb m : ℕ} {beta : ℤ} {t o' r : ℕ}
    (ht : t ≤ min Ha Hb) (hr : r ∈ Fset m beta t o') :
    ((Jset Ha Hb m beta).filter (fun a => a % 2 ^ t = r)).card =
      Eoff (Ha - t) (Hb - t) t o' m := by
  have htHa : t ≤ Ha := le_trans ht (min_le_left _ _)
  have htHb : t ≤ Hb := le_trans ht (min_le_right _ _)
  have htN : t ≤ max Ha Hb := le_trans htHa (le_max_left _ _)
  have hmax : max (Ha - t) (Hb - t) = max Ha Hb - t := by omega
  simp only [Fset, Finset.mem_filter, Finset.mem_range] at hr
  obtain ⟨hrlt, hfirst_r, hones_b_r, hsurv_r, hsurv_b_r⟩ := hr
  have hmerge_r : MergeAt m beta r t := hfirst_r.1
  have hones_a_r : ones r t = m + o' := by
    rw [hmerge_r.1, hones_b_r]
  -- Common facts about a lift `a` of `r`.
  have lift_facts : ∀ a : ℕ, a % 2 ^ t = r →
      MergeAt m beta a t ∧ ones a t = m + o' ∧ ones (bArm m beta a) t = o' ∧
        ParityAgree t (a : ℤ) r ∧
        ParityAgree t (bArm m beta a) (bArm m beta r) := by
    intro a hmod
    have hdecomp : (a : ℤ) = r + (2 : ℤ) ^ t * (a / 2 ^ t : ℕ) := by
      have h := Nat.div_add_mod a (2 ^ t)
      rw [hmod] at h
      have h' : (a : ℤ) = (2 : ℤ) ^ t * (a / 2 ^ t : ℕ) + r := by exact_mod_cast h.symm
      rw [h']; push_cast; ring
    have hmerge_a : MergeAt m beta a t :=
      (mergeAt_congr_add (le_refl t) _ hdecomp).mpr hmerge_r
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
    refine ⟨hmerge_a, ?_, ?_, hpar_a, hpar_b⟩
    · rw [ones_eq_of_parityAgree hpar_a, hones_a_r]
    · rw [ones_eq_of_parityAgree hpar_b, hones_b_r]
  rw [Eoff]
  apply Finset.card_bij (fun a _ => extWord a t (max Ha Hb - t))
  · -- The extension word lies in `EoffSet`.
    intro a ha
    simp only [Finset.mem_filter] at ha
    obtain ⟨haJ, hamod⟩ := ha
    simp only [Jset, Finset.mem_filter, Finset.mem_range] at haJ
    obtain ⟨halt, hsurv_a, hsurv_b⟩ := haJ
    obtain ⟨hmerge_a, hones_a, hones_b, -, -⟩ := lift_facts a hamod
    have hext_b : ∀ j, j ≤ max Ha Hb - t →
        pc (extWord a t (max Ha Hb - t)) j =
        ∑ i ∈ range j,
          (if Even (shortcutStep^[t + i] (bArm m beta a)) then 0 else 1) := by
      intro j hj
      rw [pc_extWord hj]
      apply Finset.sum_congr rfl
      intro i _
      have hval : shortcutStep^[t + i] (a : ℤ) =
          shortcutStep^[t + i] (bArm m beta a) := by
        rw [add_comm t i, Function.iterate_add_apply,
          Function.iterate_add_apply, hmerge_a.2]
      rw [hval]
    rw [mem_EoffSet, hmax]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      simp only [extWord, Finset.mem_filter, Finset.mem_range] at hi
      exact Finset.mem_range.mpr hi.1
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      have hsurv := hsurv_a (t + j) (by
        simp only [Finset.mem_Icc]; omega)
      rw [ones_add_extWord (L := max Ha Hb - t) (by omega), hones_a] at hsurv
      have hexp : o' + m + pc (extWord a t (max Ha Hb - t)) j =
          m + o' + pc (extWord a t (max Ha Hb - t)) j := by omega
      rw [hexp]
      exact hsurv
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      have hsurv := hsurv_b (t + j) (by
        simp only [Finset.mem_Icc]; omega)
      have hones_bj : ones (bArm m beta a) (t + j) =
          o' + pc (extWord a t (max Ha Hb - t)) j := by
        rw [ones_add, hext_b j (by omega), hones_b]
      rw [hones_bj] at hsurv
      exact hsurv
  · -- Injectivity on the fiber.
    intro a₁ ha₁ a₂ ha₂ hext
    simp only [Finset.mem_filter] at ha₁ ha₂
    obtain ⟨ha₁J, ha₁mod⟩ := ha₁
    obtain ⟨ha₂J, ha₂mod⟩ := ha₂
    simp only [Jset, Finset.mem_filter, Finset.mem_range] at ha₁J ha₂J
    have hpar : ParityAgree (max Ha Hb) (a₁ : ℤ) a₂ := by
      intro i hi
      by_cases hit : i < t
      · have hp₁ := (lift_facts a₁ ha₁mod).2.2.2.1 i hit
        have hp₂ := (lift_facts a₂ ha₂mod).2.2.2.1 i hit
        exact hp₁.trans hp₂.symm
      · have hi' : i = t + (i - t) := by omega
        have hmem : (i - t) ∈ extWord a₁ t (max Ha Hb - t) ↔
            (i - t) ∈ extWord a₂ t (max Ha Hb - t) := by rw [hext]
        simp only [extWord, Finset.mem_filter, Finset.mem_range] at hmem
        have hlt : i - t < max Ha Hb - t := by omega
        simp only [hlt, true_and] at hmem
        rw [show t + (i - t) = i from by omega] at hmem
        constructor
        · intro hev
          by_contra hnev
          exact hmem.mpr hnev hev
        · intro hev
          by_contra hnev
          exact hmem.mp hnev hev
    have hmod : (a₁ : ℤ) ≡ a₂ [ZMOD (2 : ℤ) ^ max Ha Hb] :=
      (parityAgree_iff_modEq _ _ _).mp hpar
    exact nat_eq_of_int_modEq ha₁J.1 ha₂J.1 hmod
  · -- Surjectivity onto `EoffSet`.
    intro R hR
    rw [mem_EoffSet, hmax] at hR
    obtain ⟨hRsub, hcond_a, hcond_b⟩ := hR
    -- The full word: prefix word of `r`, then `R`.
    set W := (range (max Ha Hb)).filter (fun i =>
      (i < t ∧ ¬ Even (shortcutStep^[i] (r : ℤ))) ∨ (t ≤ i ∧ i - t ∈ R)) with hW
    obtain ⟨a, halt, haword⟩ := exists_word_eq (L := max Ha Hb)
      (W := W) (by intro i hi; simp only [hW, Finset.mem_filter] at hi; exact hi.1)
    have hbits_prefix : ∀ i < t,
        (¬ Even (shortcutStep^[i] (a : ℤ))) ↔ ¬ Even (shortcutStep^[i] (r : ℤ)) := by
      intro i hi
      have hmem : i ∈ word (a : ℤ) (max Ha Hb) ↔ i ∈ W := by rw [haword]
      simp only [mem_word, hW, Finset.mem_filter, Finset.mem_range] at hmem
      have hiN : i < max Ha Hb := lt_of_lt_of_le hi htN
      simp only [hiN, true_and, hi, show ¬ t ≤ i from by omega, false_and,
        or_false] at hmem
      exact hmem
    have hpar_a : ParityAgree t (a : ℤ) r := by
      intro i hi
      constructor
      · intro hev
        by_contra hnev
        exact (hbits_prefix i hi).mpr hnev hev
      · intro hev
        by_contra hnev
        exact (hbits_prefix i hi).mp hnev hev
    have hamod : a % 2 ^ t = r := by
      have hmod : (a : ℤ) ≡ r [ZMOD (2 : ℤ) ^ t] :=
        (parityAgree_iff_modEq t a r).mp hpar_a
      exact nat_mod_eq_of_int_modEq hrlt hmod
    obtain ⟨hmerge_a, hones_a, hones_b, -, hpar_b⟩ := lift_facts a hamod
    have hext : extWord a t (max Ha Hb - t) = R := by
      ext j
      by_cases hj : j < max Ha Hb - t
      · have hmem : (t + j) ∈ word (a : ℤ) (max Ha Hb) ↔ (t + j) ∈ W := by
          rw [haword]
        simp only [mem_word, hW, Finset.mem_filter, Finset.mem_range] at hmem
        have htj : t + j < max Ha Hb := by omega
        simp only [htj, true_and, show ¬ t + j < t from by omega, false_and,
          show t ≤ t + j from by omega, true_and,
          show t + j - t = j from by omega, false_or] at hmem
        simp only [extWord, Finset.mem_filter, Finset.mem_range, hj, true_and]
        exact hmem
      · have hjR : j ∉ R := by
          intro hjR
          have := hRsub hjR
          simp only [Finset.mem_range] at this
          omega
        simp only [extWord, Finset.mem_filter, Finset.mem_range, hj,
          false_and, hjR]
    refine ⟨a, ?_, hext⟩
    simp only [Finset.mem_filter]
    refine ⟨?_, hamod⟩
    simp only [Jset, Finset.mem_filter, Finset.mem_range]
    refine ⟨halt, ?_, ?_⟩
    · -- a-arm survival.
      intro j hj
      simp only [Finset.mem_Icc] at hj
      by_cases hjt : j ≤ t
      · have hones : ones a j = ones r j :=
          ones_eq_of_parityAgree (parityAgree_mono hpar_a hjt)
        rw [hones]
        exact hsurv_r j (by simp only [Finset.mem_Icc]; omega)
      · have hj' : j = t + (j - t) := by omega
        have hones : ones a j = o' + m + pc R (j - t) := by
          conv_lhs => rw [hj']
          rw [ones_add_extWord (L := max Ha Hb - t) (by omega), hext, hones_a]
          omega
        rw [hones]
        have hcond := hcond_a (j - t) (by
          simp only [Finset.mem_Icc]; omega)
        rwa [show t + (j - t) = j from by omega] at hcond
    · -- b-arm survival.
      intro j hj
      simp only [Finset.mem_Icc] at hj
      by_cases hjt : j ≤ t
      · have hones : ones (bArm m beta a) j = ones (bArm m beta r) j :=
          ones_eq_of_parityAgree (parityAgree_mono hpar_b hjt)
        rw [hones]
        exact hsurv_b_r j (by simp only [Finset.mem_Icc]; omega)
      · have hj' : j = t + (j - t) := by omega
        have hones : ones (bArm m beta a) j = o' + pc R (j - t) := by
          conv_lhs => rw [hj']
          rw [ones_add]
          have hpc : pc R (j - t) =
              ∑ i ∈ range (j - t),
                (if Even (shortcutStep^[t + i] (bArm m beta a)) then 0 else 1) := by
            rw [← hext, pc_extWord (by omega)]
            apply Finset.sum_congr rfl
            intro i _
            have hval : shortcutStep^[t + i] (a : ℤ) =
                shortcutStep^[t + i] (bArm m beta a) := by
              rw [add_comm t i, Function.iterate_add_apply,
                Function.iterate_add_apply, hmerge_a.2]
            rw [hval]
          rw [← hpc, hones_b]
        rw [hones]
        have hcond := hcond_b (j - t) (by
          simp only [Finset.mem_Icc]; omega)
        rwa [show t + (j - t) = j from by omega] at hcond

#print axioms fiber_card
#print axioms mergeAt_persists

end CollatzConjecture.OffsetDecomposition
