import Collatz.Community.Ledger.SegmentReplacementCore

/- Segment replacement, triangular injectivity slice
   (lean-6f7d1ee658ad, Lemma D of n-4b1ba8f822).
   Two-sided triangularity implies injectivity of the
   least-endpoint splice map on normalized words, for
   every start j1.  The weight-class count
   T.card = Nat.choose J (s + k) and the parity-word
   instantiation remain explicit inputs / open. -/

namespace SegmentTriangularInjectivity

open SegmentReplacement

/-- Agreement of two words on the prefix `[0, i)`. -/
def PrefixEq (W W' : ℕ → Bool) (i : ℕ) : Prop :=
  ∀ p, p < i → W p = W' p

/-- A word map is triangular when prefix agreement of
    inputs gives prefix agreement of outputs, at every
    prefix length. -/
def Triangular (phi : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∀ V V' i, PrefixEq V V' i → PrefixEq (phi V) (phi V') i

theorem prefixEq_succ {W W' : ℕ → Bool} {i : ℕ}
    (h : PrefixEq W W' i) (hi : W i = W' i) :
    PrefixEq W W' (i + 1) := by
  intro p hp
  rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
  · exact h p hlt
  · exact hi

/-- Recovery scan: equal splices force agreement of both
    the original words and their triangular images on
    every prefix up to the earlier splice endpoint.
    Below `j1` the splice shows `V`; from `j1` on it
    shows `phi V`, and triangularity of the inverse
    turns each new image bit into the next `V` bit. -/
theorem agree_of_splice_eq
    {phi psi : (ℕ → Bool) → (ℕ → Bool)}
    (hphi : Triangular phi) (hpsi : Triangular psi)
    (hinv : ∀ V, psi (phi V) = V)
    {V V' : ℕ → Bool} {j1 j2 j2' : ℕ}
    (hW : splice V (phi V) j1 j2
      = splice V' (phi V') j1 j2') :
    ∀ i, i ≤ min j2 j2' →
      PrefixEq V V' i ∧ PrefixEq (phi V) (phi V') i := by
  intro i
  induction i with
  | zero =>
      intro _
      exact ⟨fun p hp => absurd hp (Nat.not_lt_zero p),
        fun p hp => absurd hp (Nat.not_lt_zero p)⟩
  | succ i ih =>
      intro hi
      have himin : i < min j2 j2' := hi
      have hi2 : i < j2 := lt_of_lt_of_le himin (min_le_left _ _)
      have hi2' : i < j2' := lt_of_lt_of_le himin (min_le_right _ _)
      obtain ⟨hV, hU⟩ := ih (le_of_lt himin)
      by_cases hi1 : i < j1
      · have hbit : V i = V' i := by
          have h := congrFun hW i
          simp only [splice, if_pos hi1] at h
          exact h
        have hV' : PrefixEq V V' (i + 1) := prefixEq_succ hV hbit
        exact ⟨hV', hphi V V' (i + 1) hV'⟩
      · have hbit : phi V i = phi V' i := by
          have h := congrFun hW i
          simp only [splice, if_neg hi1, if_pos hi2, if_pos hi2'] at h
          exact h
        have hU' : PrefixEq (phi V) (phi V') (i + 1) :=
          prefixEq_succ hU hbit
        have hV' : PrefixEq V V' (i + 1) := by
          have h := hpsi (phi V) (phi V') (i + 1) hU'
          rwa [hinv V, hinv V'] at h
        exact ⟨hV', hU'⟩

/-- Equal splices force equal least endpoints: the
    segment-weight difference at the earlier endpoint
    is recovered from the splice, so it cannot be the
    first hitting time for one word and not the other. -/
theorem least_end_eq_of_splice_eq
    {phi psi : (ℕ → Bool) → (ℕ → Bool)}
    (hphi : Triangular phi) (hpsi : Triangular psi)
    (hinv : ∀ V, psi (phi V) = V)
    {V V' : ℕ → Bool} {j1 j2 j2' k : ℕ}
    (hj2 : j1 < j2) (hj2' : j1 < j2')
    (hseg : wt (phi V) j1 j2 = wt V j1 j2 + k)
    (hseg' : wt (phi V') j1 j2' = wt V' j1 j2' + k)
    (hleast : ∀ j, j1 < j → j < j2 →
      wt (phi V) j1 j ≠ wt V j1 j + k)
    (hleast' : ∀ j, j1 < j → j < j2' →
      wt (phi V') j1 j ≠ wt V' j1 j + k)
    (hW : splice V (phi V) j1 j2
      = splice V' (phi V') j1 j2') :
    j2 = j2' := by
  rcases lt_trichotomy j2 j2' with h | h | h
  · exfalso
    obtain ⟨hV, hU⟩ := agree_of_splice_eq hphi hpsi hinv hW j2
      (le_min le_rfl (le_of_lt h))
    have hwtV : wt V j1 j2 = wt V' j1 j2 := by
      apply wt_congr
      intro p hp
      simp only [Finset.mem_Ico] at hp
      exact hV p hp.2
    have hwtU : wt (phi V) j1 j2 = wt (phi V') j1 j2 := by
      apply wt_congr
      intro p hp
      simp only [Finset.mem_Ico] at hp
      exact hU p hp.2
    exact hleast' j2 hj2 h (by omega)
  · exact h
  · exfalso
    obtain ⟨hV, hU⟩ := agree_of_splice_eq hphi hpsi hinv hW j2'
      (le_min (le_of_lt h) le_rfl)
    have hwtV : wt V j1 j2' = wt V' j1 j2' := by
      apply wt_congr
      intro p hp
      simp only [Finset.mem_Ico] at hp
      exact hV p hp.2
    have hwtU : wt (phi V) j1 j2' = wt (phi V') j1 j2' := by
      apply wt_congr
      intro p hp
      simp only [Finset.mem_Ico] at hp
      exact hU p hp.2
    exact hleast j2' hj2' h (by omega)

/-- Least segment endpoint at which the image segment
    weight exceeds the original segment weight by `k`
    (`J` if there is none). -/
noncomputable def leastEnd (phi : (ℕ → Bool) → (ℕ → Bool))
    (V : ℕ → Bool) (j1 J k : ℕ) : ℕ :=
  @dite ℕ (∃ j2, j1 < j2 ∧ j2 ≤ J ∧
      wt (phi V) j1 j2 = wt V j1 j2 + k)
    (Classical.propDecidable _) (fun h => Nat.find h) (fun _ => J)

theorem leastEnd_spec
    {phi : (ℕ → Bool) → (ℕ → Bool)} {V : ℕ → Bool}
    {j1 J k : ℕ}
    (hex : ∃ j2, j1 < j2 ∧ j2 ≤ J ∧
      wt (phi V) j1 j2 = wt V j1 j2 + k) :
    j1 < leastEnd phi V j1 J k ∧ leastEnd phi V j1 J k ≤ J ∧
      wt (phi V) j1 (leastEnd phi V j1 J k)
        = wt V j1 (leastEnd phi V j1 J k) + k ∧
      ∀ j, j1 < j → j < leastEnd phi V j1 J k →
        wt (phi V) j1 j ≠ wt V j1 j + k := by
  unfold leastEnd
  rw [dif_pos hex]
  refine ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2.1,
    (Nat.find_spec hex).2.2, ?_⟩
  intro j hj1 hj2 hseg
  exact Nat.find_min hex hj2
    ⟨hj1, le_trans (le_of_lt hj2) (Nat.find_spec hex).2.1, hseg⟩

/-- The least-endpoint splice map. -/
noncomputable def spliceMap (phi : (ℕ → Bool) → (ℕ → Bool))
    (j1 J k : ℕ) (V : ℕ → Bool) : ℕ → Bool :=
  splice V (phi V) j1 (leastEnd phi V j1 J k)

/-- Domain: weight-`s` words on `[0, J)`, normalized to
    `false` from `J` on, for which some segment endpoint
    in `(j1, J]` has weight difference `k`. -/
def Domain (phi : (ℕ → Bool) → (ℕ → Bool))
    (j1 J s k : ℕ) : Set (ℕ → Bool) :=
  {V | wt V 0 J = s ∧
    (∃ j2, j1 < j2 ∧ j2 ≤ J ∧
      wt (phi V) j1 j2 = wt V j1 j2 + k) ∧
    ∀ p, J ≤ p → V p = false}

/-- Triangular injectivity: the least-endpoint splice
    map is injective on its domain, for every `j1`. -/
theorem spliceMap_injOn
    {phi psi : (ℕ → Bool) → (ℕ → Bool)}
    (hphi : Triangular phi) (hpsi : Triangular psi)
    (hinv : ∀ V, psi (phi V) = V)
    {j1 J s k : ℕ} :
    Set.InjOn (spliceMap phi j1 J k) (Domain phi j1 J s k) := by
  intro V hV V' hV' hW
  obtain ⟨_, hex, hnorm⟩ := hV
  obtain ⟨_, hex', hnorm'⟩ := hV'
  obtain ⟨hj2, hj2J, hseg, hleast⟩ := leastEnd_spec hex
  obtain ⟨hj2', hj2'J, hseg', hleast'⟩ := leastEnd_spec hex'
  have hend : leastEnd phi V j1 J k
      = leastEnd phi V' j1 J k :=
    least_end_eq_of_splice_eq hphi hpsi hinv hj2 hj2'
      hseg hseg' hleast hleast' hW
  obtain ⟨hpre, _⟩ := agree_of_splice_eq hphi hpsi hinv hW
    (leastEnd phi V j1 J k) (le_min le_rfl (le_of_eq hend))
  funext p
  by_cases hpJ : p < J
  · by_cases hp2 : p < leastEnd phi V j1 J k
    · exact hpre p hp2
    · have h1 : spliceMap phi j1 J k V p = V p := by
        simp only [spliceMap, splice,
          if_neg (fun h => hp2 (lt_trans h hj2)),
          if_neg hp2]
      have hp2' : ¬ p < leastEnd phi V' j1 J k := by
        rw [← hend]; exact hp2
      have h2 : spliceMap phi j1 J k V' p = V' p := by
        simp only [spliceMap, splice,
          if_neg (fun h => hp2' (lt_trans h hj2')),
          if_neg hp2']
      have h := congrFun hW p
      rw [h1, h2] at h
      exact h
  · rw [hnorm p (le_of_not_gt hpJ), hnorm' p (le_of_not_gt hpJ)]

/-- Counting package: injectivity plus splice weight
    bounds any finite subset of the domain by
    `Nat.choose J (s + k)`, given the weight-class
    finset `T` with that card (explicit input). -/
theorem card_le_choose
    {phi psi : (ℕ → Bool) → (ℕ → Bool)}
    (hphi : Triangular phi) (hpsi : Triangular psi)
    (hinv : ∀ V, psi (phi V) = V)
    {j1 J s k : ℕ} {A T : Finset (ℕ → Bool)}
    (hA : ∀ V ∈ A, V ∈ Domain phi j1 J s k)
    (hT : ∀ W ∈ T, wt W 0 J = s + k)
    (hcard : T.card = Nat.choose J (s + k))
    (hTmem : ∀ W, wt W 0 J = s + k →
      (∀ p, J ≤ p → W p = false) → W ∈ T) :
    A.card ≤ Nat.choose J (s + k) := by
  apply binomial_bound_of_splice_injective (f := spliceMap phi j1 J k) hT hcard
  · intro V hVA
    obtain ⟨hwt, hex, hnorm⟩ := hA V hVA
    obtain ⟨hj2, hj2J, hseg, _⟩ := leastEnd_spec hex
    apply hTmem
    · exact splice_weight (le_of_lt hj2) hj2J hwt hseg
    · intro p hp
      simp only [spliceMap, splice,
        if_neg (fun h => absurd (lt_of_lt_of_le h hj2J)
          (not_lt.mpr hp))]
      split <;> exact hnorm p hp
  · exact Set.InjOn.mono
      (fun V hVA => hA V hVA)
      (spliceMap_injOn hphi hpsi hinv)

end SegmentTriangularInjectivity
