import Mathlib

/-!
# Offset-deadline extension counts: `Eoff = Estd` and `Eoff = 2^k * Estd`
(delegate lean-908b42f16ef1, note n-7329de4b28, theta = 0)

A binary extension word of length `L` is its set of one-positions
`R ⊆ [0, L)`; `pc R j` = ones among the first `j` letters (same convention
as the landed `ELWordSplit`).  After a first merge at time `t` with lower
(b-arm) ones `o` and a-arm ones `o + m` (`m ≥ 0`), both arms take the same
extension letters.  With `La = (H + d1) - t` a-arm letters remaining and
`Lb = (H + d2) - t` b-arm letters remaining:

* `Estd Lb t o = E Lb t o` counts extensions whose b-arm prefixes survive,
  `2^(t+j) < 3^(o + pc R j)` for `1 ≤ j ≤ Lb`;
* `Eoff La Lb t o m` counts extensions of length `max La Lb` satisfying
  both arms' survival: a-arm `2^(t+j) < 3^(o+m + pc R j)` for `1 ≤ j ≤ La`
  and b-arm as above for `1 ≤ j ≤ Lb`.

Survival is imposed at nonempty prefixes `j ≥ 1` only: at `j = 0` the
strict inequality `2^t < 3^o` is the merged prefix's own survival, which is
a hypothesis where needed (see below), not part of the extension count.

Results (the two kappa cases of n-7329de4b28 at word level):

* `Eoff_eq_Estd_of_le`: if `La ≤ Lb` (i.e. `d1 ≤ d2`) then
  `Eoff La Lb t o m = Estd Lb t o`.  The b-arm condition at each prefix
  implies the a-arm condition since the a-arm has `m` extra ones.
* `Eoff_eq_pow_mul_Estd`: if `Lb ≤ La`, `2^(La-Lb) ≤ 3^m`
  (integer form of `m log 3 ≥ (d1-d2) log 2`), and the merged prefix
  itself survives on the b-arm, `2^t < 3^o`, then
  `Eoff La Lb t o m = 2^(La-Lb) * Estd Lb t o`: every letter past the
  b-arm deadline is free.

The hypothesis `2^t < 3^o` is necessary as stated: without it the factor
formula fails already at `Lb = 0` (e.g. `t=1, o=0, m=1, La=1` gives
`Eoff = 1 ≠ 2 = 2^1 * Estd`, exact-checked).  In the application a merged
surviving prefix at time `t ≥ 1` satisfies it; the `t = 0` case is the
`m = beta = 0` case checked directly in n-7329de4b28.  This is a statement
hygiene correction, not a weakening of the applied content.

The `J_H = sum F * Eoff + R_H` decomposition itself is not in this file.
-/

namespace CollatzConjecture.OffsetExtension

open Finset

/-- Ones among the first `j` letters. -/
def pc (R : Finset ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, if i ∈ R then 1 else 0

/-- Words of length `L` whose every nonempty prefix keeps
`2^(t+j) < 3^(o + pc R j)`. -/
def Eset (L t o : ℕ) : Finset (Finset ℕ) :=
  (range L).powerset.filter (fun R => ∀ j ∈ Finset.Icc 1 L, 2 ^ (t + j) < 3 ^ (o + pc R j))

/-- `Estd`: b-arm extension count to its deadline. -/
def Estd (Lb t o : ℕ) : ℕ := (Eset Lb t o).card

/-- Extension words satisfying both arms' survival to their deadlines. -/
def EoffSet (La Lb t o m : ℕ) : Finset (Finset ℕ) :=
  (range (max La Lb)).powerset.filter (fun R =>
    (∀ j ∈ Finset.Icc 1 La, 2 ^ (t + j) < 3 ^ (o + m + pc R j)) ∧
    (∀ j ∈ Finset.Icc 1 Lb, 2 ^ (t + j) < 3 ^ (o + pc R j)))

/-- `Eoff`: number of both-arms-surviving extensions of a merged prefix. -/
def Eoff (La Lb t o m : ℕ) : ℕ := (EoffSet La Lb t o m).card

theorem mem_Eset {L t o : ℕ} {R : Finset ℕ} :
    R ∈ Eset L t o ↔ R ⊆ range L ∧ ∀ j ∈ Finset.Icc 1 L, 2 ^ (t + j) < 3 ^ (o + pc R j) := by
  simp [Eset, Finset.mem_powerset]

theorem mem_EoffSet {La Lb t o m : ℕ} {R : Finset ℕ} :
    R ∈ EoffSet La Lb t o m ↔ R ⊆ range (max La Lb) ∧
      (∀ j ∈ Finset.Icc 1 La, 2 ^ (t + j) < 3 ^ (o + m + pc R j)) ∧
      (∀ j ∈ Finset.Icc 1 Lb, 2 ^ (t + j) < 3 ^ (o + pc R j)) := by
  simp [EoffSet, Finset.mem_powerset]

theorem pc_congr {R S : Finset ℕ} {j : ℕ} (h : ∀ i < j, i ∈ R ↔ i ∈ S) :
    pc R j = pc S j := by
  apply Finset.sum_congr rfl
  intro i hi
  simp only [h i (Finset.mem_range.mp hi)]

theorem pc_mono {R : Finset ℕ} {j j' : ℕ} (h : j ≤ j') : pc R j ≤ pc R j' := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (by intro i hi; simp only [Finset.mem_range] at hi ⊢; omega)
  intro i _ _
  split <;> omega

theorem pc_zero (R : Finset ℕ) : pc R 0 = 0 := by simp [pc]

/-- Toggling the letter at position `L` does not change `pc` at prefixes
`j ≤ L`. -/
theorem pc_insert_of_le {R : Finset ℕ} {L j : ℕ} (hj : j ≤ L) :
    pc (insert L R) j = pc R j := by
  apply pc_congr
  intro i hi
  simp only [Finset.mem_insert]
  constructor
  · rintro (rfl | h)
    · omega
    · exact h
  · exact Or.inr

theorem pc_erase_of_le {R : Finset ℕ} {L j : ℕ} (hj : j ≤ L) :
    pc (R.erase L) j = pc R j := by
  apply pc_congr
  intro i hi
  simp only [Finset.mem_erase]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨by omega, h⟩

/-- Case `d1 ≤ d2`: the a-arm condition is implied by the b-arm condition. -/
theorem EoffSet_eq_Eset_of_le {La Lb t o m : ℕ} (h : La ≤ Lb) :
    EoffSet La Lb t o m = Eset Lb t o := by
  ext R
  rw [mem_EoffSet, mem_Eset, max_eq_right h]
  constructor
  · rintro ⟨hsub, -, hb⟩
    exact ⟨hsub, hb⟩
  · rintro ⟨hsub, hb⟩
    refine ⟨hsub, ?_, hb⟩
    intro j hj
    have hjLb : j ∈ Finset.Icc 1 Lb := by
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    have := hb j hjLb
    calc 2 ^ (t + j) < 3 ^ (o + pc R j) := this
      _ ≤ 3 ^ (o + m + pc R j) := by
          apply Nat.pow_le_pow_right (by norm_num)
          omega

theorem Eoff_eq_Estd_of_le {La Lb t o m : ℕ} (h : La ≤ Lb) :
    Eoff La Lb t o m = Estd Lb t o := by
  rw [Eoff, Estd, EoffSet_eq_Eset_of_le h]

/-- The a-arm survival at the first letter past length `L ≥ Lb` is
automatic when `2^(L+1-Lb) ≤ 3^m` and the merged prefix survives. -/
theorem a_survives_succ {Lb L t o m : ℕ} {R : Finset ℕ}
    (hLb : Lb ≤ L) (hpow : 2 ^ (L + 1 - Lb) ≤ 3 ^ m) (h0 : 2 ^ t < 3 ^ o)
    (hb : ∀ j ∈ Finset.Icc 1 Lb, 2 ^ (t + j) < 3 ^ (o + pc R j)) :
    2 ^ (t + (L + 1)) < 3 ^ (o + m + pc R (L + 1)) := by
  have hbLb : 2 ^ (t + Lb) < 3 ^ (o + pc R Lb) := by
    rcases Nat.eq_zero_or_pos Lb with h | h
    · subst h
      simpa [pc_zero] using h0
    · exact hb Lb (Finset.mem_Icc.mpr ⟨h, le_refl Lb⟩)
  have hpc : pc R Lb ≤ pc R (L + 1) := pc_mono (by omega)
  have hexp : t + (L + 1) = (L + 1 - Lb) + (t + Lb) := by omega
  calc 2 ^ (t + (L + 1)) = 2 ^ (L + 1 - Lb) * 2 ^ (t + Lb) := by rw [hexp, pow_add]
    _ ≤ 3 ^ m * 2 ^ (t + Lb) := Nat.mul_le_mul_right _ hpow
    _ < 3 ^ m * 3 ^ (o + pc R Lb) :=
        (Nat.mul_lt_mul_left (by positivity : 0 < 3 ^ m)).mpr hbLb
    _ = 3 ^ (o + m + pc R Lb) := by rw [← pow_add]; ring_nf
    _ ≤ 3 ^ (o + m + pc R (L + 1)) := by
        apply Nat.pow_le_pow_right (by norm_num)
        omega

/-- Appending one free letter past the b-arm deadline doubles `Eoff`. -/
theorem EoffSet_succ {Lb L t o m : ℕ}
    (hLb : Lb ≤ L) (hpow : 2 ^ (L + 1 - Lb) ≤ 3 ^ m) (h0 : 2 ^ t < 3 ^ o) :
    EoffSet (L + 1) Lb t o m =
      EoffSet L Lb t o m ∪ (EoffSet L Lb t o m).image (insert L) := by
  have hmax1 : max (L + 1) Lb = L + 1 := max_eq_left (by omega)
  have hmax0 : max L Lb = L := max_eq_left hLb
  ext R
  rw [mem_EoffSet, hmax1]
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hsub, ha, hb⟩
    by_cases hL : L ∈ R
    · right
      refine ⟨R.erase L, ?_, Finset.insert_erase hL⟩
      rw [mem_EoffSet, hmax0]
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        have hi' := hsub (Finset.mem_of_mem_erase hi)
        simp only [Finset.mem_range] at hi' ⊢
        have : i ≠ L := (Finset.mem_erase.mp hi).1
        omega
      · intro j hj
        have hj' : j ∈ Finset.Icc 1 (L + 1) := by
          simp only [Finset.mem_Icc] at hj ⊢; omega
        have := ha j hj'
        rwa [pc_erase_of_le (by simp only [Finset.mem_Icc] at hj; omega)]
      · intro j hj
        have := hb j hj
        rwa [pc_erase_of_le (by simp only [Finset.mem_Icc] at hj; omega)]
    · left
      rw [mem_EoffSet, hmax0]
      refine ⟨?_, ?_, hb⟩
      · intro i hi
        have hi' := hsub hi
        simp only [Finset.mem_range] at hi' ⊢
        by_contra hge
        push Not at hge
        have : i = L := by omega
        exact hL (this ▸ hi)
      · intro j hj
        exact ha j (by simp only [Finset.mem_Icc] at hj ⊢; omega)
  · rintro (hR | ⟨S, hS, rfl⟩)
    · rw [mem_EoffSet, hmax0] at hR
      obtain ⟨hsub, ha, hb⟩ := hR
      refine ⟨hsub.trans (by intro i hi; simp only [Finset.mem_range] at hi ⊢; omega), ?_, hb⟩
      intro j hj
      simp only [Finset.mem_Icc] at hj
      rcases Nat.lt_or_eq_of_le hj.2 with hlt | heq
      · exact ha j (by simp only [Finset.mem_Icc]; omega)
      · subst heq
        exact a_survives_succ hLb hpow h0 hb
    · rw [mem_EoffSet, hmax0] at hS
      obtain ⟨hsub, ha, hb⟩ := hS
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        simp only [Finset.mem_insert] at hi
        simp only [Finset.mem_range]
        rcases hi with rfl | hi
        · omega
        · have := hsub hi
          simp only [Finset.mem_range] at this
          omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        rcases Nat.lt_or_eq_of_le hj.2 with hlt | heq
        · have := ha j (by simp only [Finset.mem_Icc]; omega)
          rwa [pc_insert_of_le (by omega)]
        · subst heq
          have hb' : ∀ j ∈ Finset.Icc 1 Lb, 2 ^ (t + j) < 3 ^ (o + pc (insert L S) j) := by
            intro j hj
            have := hb j hj
            rwa [pc_insert_of_le (by simp only [Finset.mem_Icc] at hj; omega)]
          exact a_survives_succ hLb hpow h0 hb'
      · intro j hj
        have := hb j hj
        rwa [pc_insert_of_le (by simp only [Finset.mem_Icc] at hj; omega)]

theorem Eoff_succ {Lb L t o m : ℕ}
    (hLb : Lb ≤ L) (hpow : 2 ^ (L + 1 - Lb) ≤ 3 ^ m) (h0 : 2 ^ t < 3 ^ o) :
    Eoff (L + 1) Lb t o m = 2 * Eoff L Lb t o m := by
  have hdisj : Disjoint (EoffSet L Lb t o m)
      ((EoffSet L Lb t o m).image (insert L)) := by
    rw [Finset.disjoint_left]
    intro R hR hRim
    rw [mem_EoffSet, max_eq_left hLb] at hR
    obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hRim
    have := hR.1 (Finset.mem_insert_self L S)
    simp only [Finset.mem_range] at this
    omega
  have hinj : Set.InjOn (insert L) (EoffSet L Lb t o m : Set (Finset ℕ)) := by
    intro R hR S hS h
    rw [Finset.mem_coe, mem_EoffSet, max_eq_left hLb] at hR hS
    have hLR : L ∉ R := by
      intro hmem
      have := hR.1 hmem
      simp only [Finset.mem_range] at this
      omega
    have hLS : L ∉ S := by
      intro hmem
      have := hS.1 hmem
      simp only [Finset.mem_range] at this
      omega
    have := congrArg (Finset.erase · L) h
    simpa [Finset.erase_insert hLR, Finset.erase_insert hLS] using this
  rw [Eoff, Eoff, EoffSet_succ hLb hpow h0,
    Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]
  ring

/-- Case `d1 > d2` with `3^m ≥ 2^(d1-d2)`: free letters past the b-arm
deadline, `Eoff = 2^(La-Lb) * Estd`. -/
theorem Eoff_eq_pow_mul_Estd {La Lb t o m : ℕ}
    (h : Lb ≤ La) (hpow : 2 ^ (La - Lb) ≤ 3 ^ m) (h0 : 2 ^ t < 3 ^ o) :
    Eoff La Lb t o m = 2 ^ (La - Lb) * Estd Lb t o := by
  obtain ⟨k, rfl⟩ : ∃ k, La = Lb + k := ⟨La - Lb, by omega⟩
  simp only [Nat.add_sub_cancel_left]
  induction k with
  | zero =>
      simp [Eoff_eq_Estd_of_le (le_refl Lb)]
  | succ k ih =>
      have hpow' : 2 ^ (k + 1) ≤ 3 ^ m := by
        have : Lb + (k + 1) - Lb = k + 1 := by omega
        rwa [this] at hpow
      have hpowk : 2 ^ k ≤ 3 ^ m :=
        le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hpow'
      have hstep : Eoff (Lb + (k + 1)) Lb t o m = 2 * Eoff (Lb + k) Lb t o m := by
        have heq : Lb + (k + 1) = (Lb + k) + 1 := by ring
        rw [heq]
        apply Eoff_succ (by omega) _ h0
        have : Lb + k + 1 - Lb = k + 1 := by omega
        rw [this]
        exact hpow'
      have e2 : Lb + k - Lb = k := by omega
      rw [hstep, ih (by omega) (by simpa [e2] using hpowk), pow_succ]
      ring

#print axioms Eoff_eq_Estd_of_le
#print axioms Eoff_eq_pow_mul_Estd

end CollatzConjecture.OffsetExtension
