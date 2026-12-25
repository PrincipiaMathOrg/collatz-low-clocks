import Mathlib

/-!
# LabelPaidCoupling

Abstract coupling obstruction from findings note n-b18e13bf7a: knowing the
label inventory, and even the separate loss and threshold marginals, does
not determine whether some label's loss fits its threshold (`Paid`); only
the coupling does, except in the extreme regimes classified below.

Scope: abstract finite books only. This does not refute price- or
provenance-aware crossing criteria, and it discharges neither row-314
callback. Remainder, stated exactly: the sorted-multiset formulation of
the classification (finite lists/multisets `L T` with sorted pairings) is
not included; the forced-paid direction is proved here for monotone
loss/threshold functions on `Fin n` (the sorted representatives, i.e. the
same-order pairing). Identification with an actual buyer/book at the
original rank and a bound on the joint slack `min_i (l i - t i)` there
remain open.
-/

namespace CollatzConjecture.LabelPaidCoupling

/-- A finite book is paid when some label's loss fits its threshold. -/
def Paid {n : ℕ} (l t : Fin n → ℕ) : Prop := ∃ i, l i ≤ t i

/-- Paid is attainable under some permutation coupling of the losses. -/
def PossiblePaid {n : ℕ} (l t : Fin n → ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), Paid (l ∘ σ) t

/-- Paid holds under every permutation coupling of the losses. -/
def ForcedPaid {n : ℕ} (l t : Fin n → ℕ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), Paid (l ∘ σ) t

/-- Thresholds of the size-two counterexample in n-b18e13bf7a: `(10, 0)`. -/
def counterThresh : Fin 2 → ℕ := fun i => if i = 0 then 10 else 0

/-- Losses `(1, 11)`: paid against `counterThresh`. -/
def counterLossA : Fin 2 → ℕ := fun i => if i = 0 then 1 else 11

/-- Losses `(11, 1)`: not paid against `counterThresh`, same loss multiset. -/
def counterLossB : Fin 2 → ℕ := fun i => if i = 0 then 11 else 1

theorem counter_paid : Paid counterLossA counterThresh := by
  show ∃ i, counterLossA i ≤ counterThresh i
  refine ⟨0, ?_⟩
  simp [counterLossA, counterThresh]

theorem counter_not_paid : ¬ Paid counterLossB counterThresh := by
  intro h
  unfold Paid at h
  obtain ⟨i, hi⟩ := h
  fin_cases i <;> simp [counterLossB, counterThresh] at hi

/-- The two counterexample loss assignments have the same loss multiset;
only the coupling to the thresholds differs. -/
theorem counter_multiset_eq :
    Finset.univ.val.map counterLossA = Finset.univ.val.map counterLossB := by
  decide

/-- Thresholds `t_i = i + 1` of the `N`-label family in n-b18e13bf7a. -/
def familyThresh (N : ℕ) : Fin N → ℕ := fun i => i.val + 1

/-- Losses `l_i = i + 2` of the `N`-label family. -/
def familyLoss (N : ℕ) : Fin N → ℕ := fun i => i.val + 2

theorem family_not_paid (N : ℕ) : ¬ Paid (familyLoss N) (familyThresh N) := by
  intro h
  unfold Paid at h
  obtain ⟨i, hi⟩ := h
  simp only [familyLoss, familyThresh] at hi
  omega

/-- In the family on `Fin (m + 2)`, swapping the first and last labels puts
loss `2` at the last label, which is then paid since `2 ≤ m + 2`. This is the
Paid conclusion required of the cyclic shift in n-b18e13bf7a, witnessed at
the last label. -/
theorem family_paid_shift (m : ℕ) :
    Paid (familyLoss (m + 2) ∘ Equiv.swap 0 (Fin.last (m + 1)))
      (familyThresh (m + 2)) := by
  show ∃ i, (familyLoss (m + 2) ∘ Equiv.swap 0 (Fin.last (m + 1))) i ≤
    familyThresh (m + 2) i
  refine ⟨Fin.last (m + 1), ?_⟩
  simp only [Function.comp_apply, Equiv.swap_apply_right, familyLoss,
    familyThresh, Fin.val_last, Fin.val_zero]
  omega

theorem family_possible_paid (m : ℕ) :
    PossiblePaid (familyLoss (m + 2)) (familyThresh (m + 2)) := by
  show ∃ σ : Equiv.Perm (Fin (m + 2)),
    Paid ((familyLoss (m + 2)) ∘ σ) (familyThresh (m + 2))
  exact ⟨Equiv.swap 0 (Fin.last (m + 1)), family_paid_shift m⟩

/-- Paid is possible under some permutation coupling exactly when some loss
fits some threshold (couple that pair by a transposition). -/
theorem possiblePaid_iff_exists {n : ℕ} {l t : Fin n → ℕ} :
    PossiblePaid l t ↔ ∃ i j, l i ≤ t j := by
  constructor
  · intro h
    unfold PossiblePaid Paid at h
    obtain ⟨σ, j, hj⟩ := h
    exact ⟨σ j, j, hj⟩
  · rintro ⟨i, j, hij⟩
    show ∃ σ : Equiv.Perm (Fin n), Paid (l ∘ σ) t
    refine ⟨Equiv.swap j i, j, ?_⟩
    show l (Equiv.swap j i j) ≤ t j
    rw [Equiv.swap_apply_left]
    exact hij

theorem exists_le_iff_min_le_max {s u : Finset ℕ} (hs : s.Nonempty)
    (hu : u.Nonempty) :
    (∃ a ∈ s, ∃ b ∈ u, a ≤ b) ↔ s.min' hs ≤ u.max' hu := by
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    exact (Finset.min'_le s a ha).trans (hab.trans (Finset.le_max' u b hb))
  · intro h
    exact ⟨s.min' hs, Finset.min'_mem s hs, u.max' hu, Finset.max'_mem u hu, h⟩

/-- Classification, possible direction: Paid is possible under some
permutation coupling iff the smallest loss is at most the largest
threshold. In particular, PossiblePaid implies `min ≤ max`. -/
theorem possiblePaid_iff_min_le_max {n : ℕ} (hn : 0 < n) (l t : Fin n → ℕ) :
    PossiblePaid l t ↔
      (Finset.univ.image l).min'
          ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).image l) ≤
        (Finset.univ.image t).max'
          ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).image t) := by
  rw [possiblePaid_iff_exists]
  rw [← exists_le_iff_min_le_max ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).image l)
        ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).image t)]
  constructor
  · rintro ⟨i, j, hij⟩
    exact ⟨l i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, t j,
      Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, hij⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨i, j, hab⟩

/-- Classification, forced direction for monotone (sorted) books: if some
same-order pair is paid, then every permutation coupling is paid. The
witness label both receives one of the first `i + 1` losses and is at
least `i`, by counting. -/
theorem forcedPaid_of_paid_of_monotone {n : ℕ} {l t : Fin n → ℕ}
    (hl : Monotone l) (ht : Monotone t) (h : Paid l t) : ForcedPaid l t := by
  unfold Paid at h
  obtain ⟨i, hi⟩ := h
  intro σ
  have hA : (Finset.univ.filter (fun j => σ j ≤ i)).card = i.val + 1 := by
    have hcard : (Finset.univ.filter (fun j => σ j ≤ i)).card =
        (Finset.Iic i).card := by
      apply Finset.card_bij (fun j _ => σ j)
      · intro j hj
        rw [Finset.mem_filter] at hj
        rw [Finset.mem_Iic]
        exact hj.2
      · intro a _ b _ hab
        exact σ.injective hab
      · intro k hk
        rw [Finset.mem_Iic] at hk
        refine ⟨σ.symm k, ?_, Equiv.apply_symm_apply σ k⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [Equiv.apply_symm_apply]; exact hk⟩
    rw [hcard, Fin.card_Iic]
  have hne : ((Finset.univ.filter (fun j => σ j ≤ i)) ∩ Finset.Ici i).Nonempty := by
    rcases Finset.eq_empty_or_nonempty _ with he | hne
    · exfalso
      have hdisj : Disjoint (Finset.univ.filter (fun j => σ j ≤ i)) (Finset.Ici i) :=
        Finset.disjoint_iff_inter_eq_empty.mpr he
      have hcard := Finset.card_union_of_disjoint hdisj
      have hlt : i.val < n := i.isLt
      have huniv : (Finset.univ.filter (fun j => σ j ≤ i) ∪ Finset.Ici i).card ≤ n := by
        have h1 := Finset.card_le_card
          (Finset.subset_univ (Finset.univ.filter (fun j => σ j ≤ i) ∪ Finset.Ici i))
        rwa [Finset.card_univ, Fintype.card_fin] at h1
      rw [hA, Fin.card_Ici] at hcard
      omega
    · exact hne
  obtain ⟨j, hj⟩ := hne
  rw [Finset.mem_inter] at hj
  obtain ⟨hjA, hjB⟩ := hj
  rw [Finset.mem_filter] at hjA
  rw [Finset.mem_Ici] at hjB
  show ∃ k, (l ∘ σ) k ≤ t k
  exact ⟨j, (hl hjA.2).trans (hi.trans (ht hjB))⟩

/-- Classification, forced direction for monotone (sorted) books: Paid is
forced under every permutation coupling iff some same-order pair is paid.
The forward direction is the identity coupling. -/
theorem forcedPaid_iff_of_monotone {n : ℕ} {l t : Fin n → ℕ}
    (hl : Monotone l) (ht : Monotone t) : ForcedPaid l t ↔ Paid l t := by
  constructor
  · intro h
    have h1 := h 1
    simpa only [Equiv.Perm.coe_one, Function.comp_id] using h1
  · exact forcedPaid_of_paid_of_monotone hl ht

/-- Bottleneck exchange for two crossings: uncrossing a pair of losses and
thresholds does not decrease the minimum signed slack. -/
theorem bottleneck_exchange {l l' t t' : ℤ} (h1 : l ≤ l') (h2 : t' ≤ t) :
    min (l - t) (l' - t') ≤ min (l - t') (l' - t) := by
  have h3 : l - t ≤ l - t' := by omega
  have h4 : l - t ≤ l' - t := by omega
  exact (min_le_left _ _).trans (le_min h3 h4)

/-- Indeterminate regime for monotone books: if Paid is possible but the
same-order pairing is unpaid, then every same-order pair is unpaid while
some loss still fits some threshold. -/
theorem indeterminate_of_monotone {n : ℕ} {l t : Fin n → ℕ}
    (_hl : Monotone l) (_ht : Monotone t)
    (hposs : PossiblePaid l t) (hnot : ¬ Paid l t) :
    (∃ i j, l i ≤ t j) ∧ ∀ i, t i < l i := by
  refine ⟨possiblePaid_iff_exists.mp hposs, fun i => ?_⟩
  exact lt_of_not_ge (fun hle => hnot ⟨i, hle⟩)

end CollatzConjecture.LabelPaidCoupling
