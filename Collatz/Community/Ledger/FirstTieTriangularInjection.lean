import Mathlib

/- First-tie prefix replacement for triangular bijections.
Staged slice of lean-6f5101681368, building on the mechanism
layer in FirstTieBinomialCore.lean. For mutually inverse
prefix-preserving bijections on length-J binary strings
(represented as finsets of positions), replacing the prefix
through the first tie by the image prefix is injective on
tying weight-s strings, lands in weight s + d, and hence at
most Nat.choose J (s + d) such strings tie. Recovery scans
the image for the first tie against the inverse image.
NOT established here: the parity-equivalence instantiation
V = 3^d (U + 1) - 1, i.e. constructing the triangular pair
from the Collatz parity encoding. Collatz is not proved;
neither open step is discharged. -/

namespace CollatzConjecture.FirstTieTriangularInjection

/-- Prefix of a binary string: positions `< i`. -/
def pref {J : ℕ} (A : Finset (Fin J)) (i : ℕ) :
    Finset (Fin J) :=
  A.filter fun k => k.val < i

/-- Suffix of a binary string: positions `≥ i`. -/
def suff {J : ℕ} (A : Finset (Fin J)) (i : ℕ) :
    Finset (Fin J) :=
  A.filter fun k => i ≤ k.val

/-- Prefix weight: number of ones in the first `i` positions. -/
def wt {J : ℕ} (A : Finset (Fin J)) (i : ℕ) : ℕ :=
  (pref A i).card

/-- A mutually inverse pair of prefix-preserving bijections
on length-`J` binary strings (triangular bijections). -/
structure TriangularPair (J : ℕ) where
  toFun : Finset (Fin J) → Finset (Fin J)
  invFun : Finset (Fin J) → Finset (Fin J)
  left_inv : ∀ A, invFun (toFun A) = A
  right_inv : ∀ A, toFun (invFun A) = A
  pref_toFun : ∀ A B i, pref A i = pref B i →
    pref (toFun A) i = pref (toFun B) i
  pref_invFun : ∀ A B i, pref A i = pref B i →
    pref (invFun A) i = pref (invFun B) i

/-- Tie at prefix `i`: `d + wt A i = wt (toFun A) i`. -/
@[reducible]
def tie {J : ℕ} (T : TriangularPair J) (d : ℕ)
    (A : Finset (Fin J)) (i : ℕ) : Prop :=
  d + wt A i = wt (T.toFun A) i

/-- Scan tie of an image `Y` at prefix `i`, against its
inverse image. -/
def scanTie {J : ℕ} (T : TriangularPair J) (d : ℕ)
    (Y : Finset (Fin J)) (i : ℕ) : Prop :=
  d + wt (T.invFun Y) i = wt Y i

/-- Replacement at a specified index: image prefix through
`i`, original suffix from `i`. -/
def replaceAt {J : ℕ} (T : TriangularPair J)
    (A : Finset (Fin J)) (i : ℕ) : Finset (Fin J) :=
  pref (T.toFun A) i ∪ suff A i

/-- First tying index, or `0` if there is no tie at or
before `J`. -/
noncomputable def firstTieIndex {J : ℕ}
    (T : TriangularPair J) (d : ℕ) (A : Finset (Fin J)) : ℕ :=
  if h : ∃ i, i ≤ J ∧ tie T d A i then Nat.find h else 0

/-- First-tie prefix replacement map. -/
noncomputable def replacement {J : ℕ} (T : TriangularPair J)
    (d : ℕ) (A : Finset (Fin J)) : Finset (Fin J) :=
  replaceAt T A (firstTieIndex T d A)

theorem pref_pref_of_le {J : ℕ} (A : Finset (Fin J))
    {t i : ℕ} (hti : t ≤ i) :
    pref (pref A i) t = pref A t := by
  ext k
  simp only [pref, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hk, -⟩, hkt⟩
    exact ⟨hk, hkt⟩
  · rintro ⟨hk, hkt⟩
    exact ⟨⟨hk, lt_of_lt_of_le hkt hti⟩, hkt⟩

theorem pref_union_suff {J : ℕ} (A : Finset (Fin J)) (i : ℕ) :
    pref A i ∪ suff A i = A := by
  ext k
  simp only [pref, suff, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hk, -⟩ | ⟨hk, -⟩) <;> exact hk
  · intro hk
    by_cases h : k.val < i
    · exact Or.inl ⟨hk, h⟩
    · exact Or.inr ⟨hk, le_of_not_gt h⟩

theorem pref_replaceAt {J : ℕ} (T : TriangularPair J)
    (A : Finset (Fin J)) (i : ℕ) :
    pref (replaceAt T A i) i = pref (T.toFun A) i := by
  ext k
  simp only [replaceAt, pref, suff, Finset.mem_filter,
    Finset.mem_union]
  constructor
  · rintro ⟨⟨hk, -⟩ | ⟨-, hik⟩, hki⟩
    · exact ⟨hk, hki⟩
    · exact absurd hki (not_lt.mpr hik)
  · rintro ⟨hk, hki⟩
    exact ⟨Or.inl ⟨hk, hki⟩, hki⟩

theorem suff_replaceAt {J : ℕ} (T : TriangularPair J)
    (A : Finset (Fin J)) (i : ℕ) :
    suff (replaceAt T A i) i = suff A i := by
  ext k
  simp only [replaceAt, pref, suff, Finset.mem_filter,
    Finset.mem_union]
  constructor
  · rintro ⟨⟨-, hki⟩ | ⟨hk, -⟩, hik⟩
    · exact absurd hki (not_lt.mpr hik)
    · exact ⟨hk, hik⟩
  · rintro ⟨hk, hik⟩
    exact ⟨Or.inr ⟨hk, hik⟩, hik⟩

theorem pref_replaceAt_of_le {J : ℕ} (T : TriangularPair J)
    (A : Finset (Fin J)) {t i : ℕ} (hti : t ≤ i) :
    pref (replaceAt T A i) t = pref (T.toFun A) t := by
  have h1 := pref_pref_of_le (replaceAt T A i) hti
  rw [pref_replaceAt] at h1
  have h2 := pref_pref_of_le (T.toFun A) hti
  rw [← h1, h2]

theorem pref_invFun_replaceAt {J : ℕ} (T : TriangularPair J)
    (A : Finset (Fin J)) (i : ℕ) :
    pref (T.invFun (replaceAt T A i)) i = pref A i := by
  have h := T.pref_invFun (replaceAt T A i) (T.toFun A) i
    (pref_replaceAt T A i)
  rwa [T.left_inv] at h

theorem pref_invFun_replaceAt_of_le {J : ℕ}
    (T : TriangularPair J) (A : Finset (Fin J))
    {t i : ℕ} (hti : t ≤ i) :
    pref (T.invFun (replaceAt T A i)) t = pref A t := by
  have h1 := pref_pref_of_le (T.invFun (replaceAt T A i)) hti
  rw [pref_invFun_replaceAt] at h1
  have h2 := pref_pref_of_le A hti
  rw [← h1, h2]

/-- Weight change: replacement at a tying index raises the
weight by exactly `d`. -/
theorem card_replaceAt_of_tie {J : ℕ} (T : TriangularPair J)
    {d : ℕ} {A : Finset (Fin J)} {i : ℕ}
    (htie : tie T d A i) :
    (replaceAt T A i).card = A.card + d := by
  have hdisj : Disjoint (pref (T.toFun A) i) (suff A i) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [pref, suff, Finset.mem_filter] at hk1 hk2
    exact absurd hk1.2 (not_lt.mpr hk2.2)
  have hdisjA : Disjoint (pref A i) (suff A i) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [pref, suff, Finset.mem_filter] at hk1 hk2
    exact absurd hk1.2 (not_lt.mpr hk2.2)
  have hsum : (pref A i).card + (suff A i).card = A.card := by
    rw [← Finset.card_union_of_disjoint hdisjA,
      pref_union_suff]
  have htie' : (pref (T.toFun A) i).card =
      d + (pref A i).card := htie.symm
  unfold replaceAt
  rw [Finset.card_union_of_disjoint hdisj]
  omega

/-- Scanning the replacement image recovers the tie
predicate at every index up to the replacement index. -/
theorem scanTie_replaceAt_iff_of_le {J : ℕ}
    (T : TriangularPair J) (d : ℕ) (A : Finset (Fin J))
    {t i : ℕ} (hti : t ≤ i) :
    scanTie T d (replaceAt T A i) t ↔ tie T d A t := by
  unfold scanTie tie wt
  rw [pref_invFun_replaceAt_of_le T A hti,
    pref_replaceAt_of_le T A hti]

theorem firstTieIndex_spec {J : ℕ} (T : TriangularPair J)
    {d : ℕ} {A : Finset (Fin J)}
    (h : ∃ i, i ≤ J ∧ tie T d A i) :
    firstTieIndex T d A ≤ J ∧ tie T d A (firstTieIndex T d A) := by
  unfold firstTieIndex
  rw [dif_pos h]
  exact Nat.find_spec h

theorem firstTieIndex_min {J : ℕ} (T : TriangularPair J)
    {d : ℕ} {A : Finset (Fin J)}
    (h : ∃ i, i ≤ J ∧ tie T d A i)
    {t : ℕ} (ht : t < firstTieIndex T d A) :
    ¬ tie T d A t := by
  intro htie
  unfold firstTieIndex at ht
  rw [dif_pos h] at ht
  have htJ : t ≤ J :=
    le_trans ht.le (Nat.find_spec h).1
  exact absurd ht (not_lt.mpr (Nat.find_min' h ⟨htJ, htie⟩))

/-- Recovery: the original string is the inverse-image
prefix through the first tie, followed by the image suffix. -/
theorem recover {J : ℕ} (T : TriangularPair J) (d : ℕ)
    (A : Finset (Fin J)) :
    pref (T.invFun (replacement T d A)) (firstTieIndex T d A) ∪
      suff (replacement T d A) (firstTieIndex T d A) = A := by
  unfold replacement
  rw [pref_invFun_replaceAt, suff_replaceAt, pref_union_suff]

/-- The first-tie replacement map is injective on tying
weight-`s` strings. -/
theorem replacement_injOn {J s d : ℕ} (T : TriangularPair J) :
    Set.InjOn (replacement T d)
      {A : Finset (Fin J) | A.card = s ∧
        ∃ i, i ≤ J ∧ tie T d A i} := by
  intro A hA B hB hY
  obtain ⟨-, hAex⟩ := hA
  obtain ⟨-, hBex⟩ := hB
  set i := firstTieIndex T d A with hi
  set j := firstTieIndex T d B with hj
  have hAi := firstTieIndex_spec T hAex
  have hBj := firstTieIndex_spec T hBex
  -- Scan facts for the common image, from the A side.
  have hscan_i : scanTie T d (replacement T d A) i :=
    (scanTie_replaceAt_iff_of_le T d A (le_refl i)).mpr hAi.2
  have hno_i : ∀ t < i, ¬ scanTie T d (replacement T d A) t := by
    intro t ht hscan
    exact firstTieIndex_min T hAex ht
      ((scanTie_replaceAt_iff_of_le T d A ht.le).mp hscan)
  -- Scan facts for the common image, from the B side.
  have hscan_j : scanTie T d (replacement T d A) j := by
    rw [hY]
    exact (scanTie_replaceAt_iff_of_le T d B (le_refl j)).mpr hBj.2
  have hno_j : ∀ t < j, ¬ scanTie T d (replacement T d A) t := by
    intro t ht hscan
    apply firstTieIndex_min T hBex ht
    apply (scanTie_replaceAt_iff_of_le T d B ht.le).mp
    have hscan' := hscan
    rw [hY] at hscan'
    exact hscan'
  have hij : i = j := by
    apply le_antisymm
    · by_contra h
      exact hno_i j (lt_of_not_ge h) hscan_j
    · by_contra h
      exact hno_j i (lt_of_not_ge h) hscan_i
  have hrecA := recover T d A
  have hrecB := recover T d B
  rw [← hrecA, ← hrecB, hY, ← hi, ← hj, hij]

/-- Replacement of a tying weight-`s` string has weight
exactly `s + d`. -/
theorem card_replacement {J s d : ℕ} (T : TriangularPair J)
    {A : Finset (Fin J)} (hcard : A.card = s)
    (h : ∃ i, i ≤ J ∧ tie T d A i) :
    (replacement T d A).card = s + d := by
  unfold replacement
  rw [card_replaceAt_of_tie T (firstTieIndex_spec T h).2, hcard]

/-- Binomial bound: at most `Nat.choose J (s + d)` tying
weight-`s` strings. -/
theorem tying_card_le_choose {J s d : ℕ} (T : TriangularPair J)
    (𝒜 : Finset (Finset (Fin J)))
    (h𝒜 : ∀ A ∈ 𝒜, A.card = s ∧ ∃ i, i ≤ J ∧ tie T d A i) :
    𝒜.card ≤ Nat.choose J (s + d) := by
  have hle : 𝒜.card ≤
      (Finset.powersetCard (s + d)
        (Finset.univ : Finset (Fin J))).card := by
    apply Finset.card_le_card_of_injOn (replacement T d)
    · intro A hA
      obtain ⟨hcard, hex⟩ := h𝒜 A hA
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, card_replacement T hcard hex⟩
    · intro A hA B hB h
      exact replacement_injOn T (h𝒜 A hA) (h𝒜 B hB) h
  rwa [Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at hle

end CollatzConjecture.FirstTieTriangularInjection

#print axioms CollatzConjecture.FirstTieTriangularInjection.replacement_injOn
#print axioms CollatzConjecture.FirstTieTriangularInjection.tying_card_le_choose
