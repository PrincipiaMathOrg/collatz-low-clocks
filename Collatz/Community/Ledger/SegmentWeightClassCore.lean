import Collatz.Community.Ledger.SegmentTriangularInjectivity

/- Segment replacement, weight-class count slice
   (lean-6f7d1ee658ad, Lemma D of n-4b1ba8f822).
   Constructs the normalized weight-`m` word finset on
   `[0, J)`, proves its card is `Nat.choose J m`, and
   composes with the landed triangular-injectivity
   counting package so the binomial bound no longer
   takes the weight class as an explicit input.
   The parity-word instantiation remains open. -/

namespace SegmentWeightClass

open SegmentReplacement SegmentTriangularInjectivity

noncomputable local instance : DecidableEq (ℕ → Bool) :=
  Classical.decEq _

/-- Indicator word of a finset of positions. -/
def ind (S : Finset ℕ) : ℕ → Bool :=
  fun p => decide (p ∈ S)

/-- Normalized weight-`m` words on `[0, J)`: indicators
    of `m`-subsets of `Finset.range J`. -/
noncomputable def weightClass (J m : ℕ) : Finset (ℕ → Bool) :=
  (Finset.powersetCard m (Finset.range J)).image ind

theorem wt_ind {J : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.range J) :
    wt (ind S) 0 J = S.card := by
  unfold wt ind
  rw [← Finset.range_eq_Ico]
  simp only [decide_eq_true_eq]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS,
    Finset.sum_const, smul_eq_mul, mul_one]

theorem ind_injOn_powersetCard {J m : ℕ} :
    Set.InjOn ind (Finset.powersetCard m (Finset.range J)) := by
  intro S hS T hT h
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hS hT
  ext p
  by_cases hp : p < J
  · have hbit := congrFun h p
    simp only [ind] at hbit
    by_cases hpmem : p ∈ S <;> by_cases hpmem' : p ∈ T <;>
      simp [hpmem, hpmem'] at hbit ⊢
  · have hpS : p ∉ S := fun hmem =>
      hp (Finset.mem_range.mp (hS.1 hmem))
    have hpT : p ∉ T := fun hmem =>
      hp (Finset.mem_range.mp (hT.1 hmem))
    simp [hpS, hpT]

theorem card_weightClass (J m : ℕ) :
    (weightClass J m).card = Nat.choose J m := by
  unfold weightClass
  rw [Finset.card_image_of_injOn ind_injOn_powersetCard,
    Finset.card_powersetCard, Finset.card_range]

theorem wt_of_mem_weightClass {J m : ℕ} {W : ℕ → Bool}
    (hW : W ∈ weightClass J m) : wt W 0 J = m := by
  unfold weightClass at hW
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hW
  rw [Finset.mem_powersetCard] at hS
  rw [wt_ind hS.1, hS.2]

theorem mem_weightClass_of {J m : ℕ} {W : ℕ → Bool}
    (hwt : wt W 0 J = m)
    (hnorm : ∀ p, J ≤ p → W p = false) :
    W ∈ weightClass J m := by
  classical
  set S := (Finset.range J).filter (fun p => W p = true) with hSdef
  have hSsub : S ⊆ Finset.range J := Finset.filter_subset _ _
  have hScard : S.card = m := by
    have hsum : wt W 0 J = S.card := by
      unfold wt
      rw [← Finset.range_eq_Ico, hSdef, Finset.card_filter]
    rw [hwt] at hsum
    exact hsum.symm
  have hEq : ind S = W := by
    funext p
    by_cases hp : p < J
    · simp only [ind, hSdef, Finset.mem_filter, Finset.mem_range]
      cases hWp : W p <;> simp [hp, hWp]
    · have hpS : p ∉ S := fun hmem =>
        hp (Finset.mem_range.mp (hSsub hmem))
      simp [ind, hpS, hnorm p (le_of_not_gt hp)]
  unfold weightClass
  rw [← hEq]
  exact Finset.mem_image.mpr
    ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩, rfl⟩

/-- Lemma D counting bound with the weight class
    constructed: any finite subset of the least-endpoint
    splice domain has card at most `Nat.choose J (s+k)`,
    for every start `j1`. Parity-word instantiation and
    the StepOnS identification remain open. -/
theorem card_le_choose_of_triangular
    {phi psi : (ℕ → Bool) → (ℕ → Bool)}
    (hphi : Triangular phi) (hpsi : Triangular psi)
    (hinv : ∀ V, psi (phi V) = V)
    {j1 J s k : ℕ} {A : Finset (ℕ → Bool)}
    (hA : ∀ V ∈ A, V ∈ Domain phi j1 J s k) :
    A.card ≤ Nat.choose J (s + k) :=
  card_le_choose hphi hpsi hinv hA
    (fun W hW => wt_of_mem_weightClass hW)
    (card_weightClass J (s + k))
    (fun W hwt hnorm => mem_weightClass_of hwt hnorm)

end SegmentWeightClass
