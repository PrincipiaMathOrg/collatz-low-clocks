import Collatz.Community.Ledger.SegmentTriangularInjectivity

/-!
# Segment replacement bound (Lemma D of n-4b1ba8f822)

Part lean-6f7d1ee658ad. For a bijection `φ` of length-`J` binary strings that is
triangular in both directions (the first `i` bits of `φ V` depend only on the first
`i` bits of `V`, and likewise for `φ⁻¹`), for every start `j1 < J`, every `k ≥ 1`
and every `s`, the number of weight-`s` strings `V` for which some `j2` with
`j1 < j2 ≤ J` has `wt_[j1,j2)(φ V) = wt_[j1,j2)(V) + k` is at most
`Nat.choose J (s + k)`.

The proof reduces to the landed least-endpoint splice injectivity
`SegmentTriangularInjectivity.spliceMap_injOn` (@jackrichardson) and the splice
weight computation `SegmentReplacement.splice_weight` (@tcejvan19), by extending
length-`J` strings to `ℕ → Bool` words; the weight-class count is done here by
mapping each spliced word to its set of true positions in `Fin J`.
-/

namespace SegmentReplacementBound

open SegmentReplacement SegmentTriangularInjectivity

/-- Extension of a length-`J` string by `false` from position `J` on. -/
def ext {J : ℕ} (W : Fin J → Bool) : ℕ → Bool :=
  fun p => if h : p < J then W ⟨p, h⟩ else false

/-- Restriction of a word to its first `J` positions. -/
def res {J : ℕ} (V : ℕ → Bool) : Fin J → Bool :=
  fun i => V i.val

/-- Number of true bits of the length-`J` string `W` at positions `a ≤ p < b`. -/
def segWt {J : ℕ} (W : Fin J → Bool) (a b : ℕ) : ℕ :=
  wt (ext W) a b

/-- A string map acting on the first `J` positions of a word, identity beyond. -/
def lift {J : ℕ} (f : (Fin J → Bool) → (Fin J → Bool)) :
    (ℕ → Bool) → (ℕ → Bool) :=
  fun V p => if h : p < J then f (res V) ⟨p, h⟩ else V p

theorem res_ext {J : ℕ} (W : Fin J → Bool) : res (ext W) = W := by
  funext i
  simp [res, ext, i.isLt]

theorem res_lift {J : ℕ} (f : (Fin J → Bool) → (Fin J → Bool)) (V : ℕ → Bool) :
    res (lift f V) = f (res V) := by
  funext i
  simp [res, lift, i.isLt]

theorem lift_ext {J : ℕ} (f : (Fin J → Bool) → (Fin J → Bool)) (W : Fin J → Bool) :
    lift f (ext W) = ext (f W) := by
  funext p
  by_cases h : p < J
  · simp [lift, ext, h, res_ext]
  · simp [lift, ext, h]

theorem lift_symm_lift {J : ℕ} (φ : (Fin J → Bool) ≃ (Fin J → Bool)) (V : ℕ → Bool) :
    lift φ.symm (lift φ V) = V := by
  funext p
  by_cases h : p < J
  · have h1 : lift φ.symm (lift φ V) p = φ.symm (res (lift φ V)) ⟨p, h⟩ := by
      simp [lift, h]
    rw [h1, res_lift, Equiv.symm_apply_apply]
    rfl
  · simp [lift, h]

theorem triangular_lift {J : ℕ} {f : (Fin J → Bool) → (Fin J → Bool)}
    (hf : ∀ i, i ≤ J → ∀ V V' : Fin J → Bool,
      (∀ p : Fin J, p.val < i → V p = V' p) →
      ∀ p : Fin J, p.val < i → f V p = f V' p) :
    Triangular (lift f) := by
  intro V V' i hpre p hp
  by_cases hpJ : p < J
  · simp only [lift, dif_pos hpJ]
    exact hf (min i J) (min_le_right _ _) (res V) (res V')
      (fun q hq => hpre q.val (lt_of_lt_of_le hq (min_le_left _ _)))
      ⟨p, hpJ⟩ (lt_min hp hpJ)
  · simp only [lift, dif_neg hpJ]
    exact hpre p hp

theorem card_true_eq_wt {J : ℕ} (W : ℕ → Bool) :
    (Finset.univ.filter (fun i : Fin J => W i.val = true)).card = wt W 0 J := by
  rw [Finset.card_filter, wt, ← Finset.range_eq_Ico]
  exact Fin.sum_univ_eq_sum_range (fun p => if W p = true then 1 else 0) J

open Classical in
/-- **Lemma D (segment replacement).** For a bijection `φ` of length-`J` binary
strings, triangular in both directions, and every `j1 < J`, `k ≥ 1`, `s`: at most
`Nat.choose J (s + k)` weight-`s` strings `V` have some `j2 ∈ (j1, J]` with
`wt_[j1,j2)(φ V) = wt_[j1,j2)(V) + k`. -/
theorem segment_replacement_bound {J : ℕ} (φ : (Fin J → Bool) ≃ (Fin J → Bool))
    (hφ : ∀ i, i ≤ J → ∀ V V' : Fin J → Bool,
      (∀ p : Fin J, p.val < i → V p = V' p) →
      ∀ p : Fin J, p.val < i → φ V p = φ V' p)
    (hψ : ∀ i, i ≤ J → ∀ U U' : Fin J → Bool,
      (∀ p : Fin J, p.val < i → U p = U' p) →
      ∀ p : Fin J, p.val < i → φ.symm U p = φ.symm U' p)
    {j1 k s : ℕ} (_hj1 : j1 < J) (_hk : 1 ≤ k) :
    (Finset.univ.filter (fun V : Fin J → Bool =>
      segWt V 0 J = s ∧
        ∃ j2, j1 < j2 ∧ j2 ≤ J ∧ segWt (φ V) j1 j2 = segWt V j1 j2 + k)).card
      ≤ Nat.choose J (s + k) := by
  set Φ := lift (J := J) φ with hΦ
  have hT : Triangular Φ := triangular_lift hφ
  have hT' : Triangular (lift (J := J) φ.symm) := triangular_lift hψ
  have hinv : ∀ V, lift φ.symm (Φ V) = V := lift_symm_lift φ
  -- membership in the domain of the landed splice map
  have hdom : ∀ V : Fin J → Bool, (segWt V 0 J = s ∧
      ∃ j2, j1 < j2 ∧ j2 ≤ J ∧ segWt (φ V) j1 j2 = segWt V j1 j2 + k) →
      ext V ∈ Domain Φ j1 J s k := by
    intro V ⟨hs, j2, h1, h2, h3⟩
    refine ⟨hs, ⟨j2, h1, h2, ?_⟩, ?_⟩
    · rw [hΦ, lift_ext]; exact h3
    · intro p hp
      simp [ext, not_lt.mpr hp]
  let g : (Fin J → Bool) → Finset (Fin J) := fun V =>
    Finset.univ.filter (fun i : Fin J => spliceMap Φ j1 J k (ext V) i.val = true)
  -- spliced words vanish from position `J` on
  have hnorm : ∀ V : Fin J → Bool, ext V ∈ Domain Φ j1 J s k →
      ∀ p, J ≤ p → spliceMap Φ j1 J k (ext V) p = false := by
    intro V hV p hp
    obtain ⟨_, hex, hn⟩ := hV
    obtain ⟨hj2, hj2J, _, _⟩ := leastEnd_spec hex
    simp only [spliceMap, splice,
      if_neg (fun h => absurd (lt_of_lt_of_le (lt_trans h hj2) hj2J) (not_lt.mpr hp)),
      if_neg (fun h => absurd (lt_of_lt_of_le h hj2J) (not_lt.mpr hp))]
    exact hn p hp
  have hmaps : ∀ V ∈ Finset.univ.filter (fun V : Fin J → Bool =>
      segWt V 0 J = s ∧
        ∃ j2, j1 < j2 ∧ j2 ≤ J ∧ segWt (φ V) j1 j2 = segWt V j1 j2 + k),
      g V ∈ Finset.powersetCard (s + k) (Finset.univ : Finset (Fin J)) := by
    intro V hV
    rw [Finset.mem_filter] at hV
    have hD := hdom V hV.2
    obtain ⟨hwt, hex, _⟩ := hD
    obtain ⟨hj2, hj2J, hseg, _⟩ := leastEnd_spec hex
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    show (Finset.univ.filter
      (fun i : Fin J => spliceMap Φ j1 J k (ext V) i.val = true)).card = s + k
    rw [card_true_eq_wt]
    exact splice_weight (le_of_lt hj2) hj2J hwt hseg
  have hinj : Set.InjOn g (Finset.univ.filter (fun V : Fin J → Bool =>
      segWt V 0 J = s ∧
        ∃ j2, j1 < j2 ∧ j2 ≤ J ∧ segWt (φ V) j1 j2 = segWt V j1 j2 + k)) := by
    intro V hV V' hV' hg
    rw [Finset.mem_coe, Finset.mem_filter] at hV hV'
    have hD := hdom V hV.2
    have hD' := hdom V' hV'.2
    have hfun : spliceMap Φ j1 J k (ext V) = spliceMap Φ j1 J k (ext V') := by
      funext p
      by_cases hp : p < J
      · have hi := Finset.ext_iff.mp hg ⟨p, hp⟩
        simp only [g, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Bool.eq_iff_iff.mpr hi
      · rw [hnorm V hD p (not_lt.mp hp), hnorm V' hD' p (not_lt.mp hp)]
    have he : ext V = ext V' := spliceMap_injOn hT hT' hinv hD hD' hfun
    rw [← res_ext V, ← res_ext V', he]
  have h := Finset.card_le_card_of_injOn g hmaps hinj
  rwa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h

end SegmentReplacementBound
