import Mathlib

/-!
# Finite disjoint residue families: cardinality, pair count, shift average

Abstract finite counting for the a068 Path/S-cover Below finite-K pricing
(source note n-91aa1d2d14, thinking finisher T8).  No Collatz definitions,
no census instantiation: periods, residues, disjointness and divisibility
are explicit hypotheses throughout.

* A pairwise disjoint family of residue classes with periods `≤ M` has
  at most `M` classes (instantiated at `M = 3^409`), and at most
  `min K M` of them meet `[0, K)`.
* For one class of period `d ∣ M`, the pair count
  `#{(s,t) : s < M, t < K, (s+t) % d = a}` is exactly `K * (M/d)`:
  each of the `K` slices `t` hits exactly `M/d` shifts.  This is the
  correct exact form of the shift average; the meeting count itself
  overcounts when `K > d`, so we prove `meeting ≤ pair` instead.
* Summing, the total meeting count over all shifts is at most
  `K * M * δ` with `δ = ∑ 1/dᵢ`, and Markov: the proportion of shifts
  whose meeting count exceeds `ε * K` is at most `δ / ε`.
-/

namespace DisjointResidueFamily

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Exactly `q` numbers below `d * q` lie in a given residue class mod `d`. -/
theorem card_filter_mod_range (d q r : ℕ) (hr : r < d) :
    ((range (d * q)).filter fun s => s % d = r).card = q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : range (d * (q + 1)) = range (d * q) ∪ Ico (d * q) (d * q + d) := by
      rw [Nat.mul_succ, range_eq_Ico, range_eq_Ico,
        ← Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _)]
    have hsecond : ((Ico (d * q) (d * q + d)).filter fun s => s % d = r) = {d * q + r} := by
      ext x
      simp only [mem_filter, mem_Ico, mem_singleton]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hxmod⟩
        have h1 : x % d = (x - d * q) % d := by
          conv_lhs => rw [show x = (x - d * q) + d * q by omega]
          exact Nat.add_mul_mod_self_left _ _ _
        have h2 : (x - d * q) % d = x - d * q := Nat.mod_eq_of_lt (by omega)
        omega
      · intro hx
        subst hx
        refine ⟨⟨Nat.le_add_right _ _, by omega⟩, ?_⟩
        rw [Nat.add_comm (d * q) r, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    rw [hsplit, filter_union, card_union_of_disjoint, ih, hsecond, card_singleton]
    apply disjoint_of_subset_left (filter_subset _ _)
    apply disjoint_of_subset_right (filter_subset _ _)
    rw [range_eq_Ico]
    exact Ico_disjoint_Ico_consecutive _ _ _

/-- Shifting the residue condition: `(u+v) % d = a` iff `u` is the
complementary residue. -/
theorem add_mod_eq_iff {d a u v : ℕ} (ha : a < d) (hu : u < d) (hv : v < d) :
    (u + v) % d = a ↔ u = (a + d - v) % d := by
  have hw : (a + d - v) % d = if v ≤ a then a - v else a + d - v := by
    split_ifs with h
    · have : a + d - v = d + (a - v) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hmod : (u + v) % d = if u + v < d then u + v else u + v - d := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hw, hmod]
  split_ifs <;> omega

/-- Exactly `M/d` shifts `s < M` put `s + t` in the class `a mod d`,
when `d ∣ M`. -/
theorem card_filter_add_mod_range {d M t a : ℕ} (hd : 0 < d) (ha : a < d)
    (hdvd : d ∣ M) :
    ((range M).filter fun s => (s + t) % d = a).card = M / d := by
  obtain ⟨q, rfl⟩ := hdvd
  set r := (a + d - t % d) % d with hr_def
  have hr : r < d := Nat.mod_lt _ hd
  have hfilter : (range (d * q)).filter (fun s => (s + t) % d = a)
      = (range (d * q)).filter (fun s => s % d = r) := by
    apply filter_congr
    intro s _
    rw [Nat.add_mod]
    exact add_mod_eq_iff ha (Nat.mod_lt _ hd) (Nat.mod_lt _ hd)
  rw [hfilter, card_filter_mod_range d q r hr, Nat.mul_div_cancel_left q hd]

/-- Pair count for one residue class: `#{(s,t) : s < M, t < K, (s+t) % d = a}`
is exactly `K * (M/d)`. -/
theorem pair_count_eq {d M K a : ℕ} (hd : 0 < d) (ha : a < d) (hdvd : d ∣ M) :
    (((range M) ×ˢ (range K)).filter fun p => (p.1 + p.2) % d = a).card
      = K * (M / d) := by
  rw [card_filter, sum_product_right]
  have hinner : ∀ t ∈ range K,
      (∑ s ∈ range M, if (s + t) % d = a then 1 else 0) = M / d := by
    intro t _
    rw [← card_filter]
    exact card_filter_add_mod_range hd ha hdvd
  rw [sum_congr rfl hinner, sum_const, card_range, smul_eq_mul, mul_comm]

/-- A pairwise disjoint family of residue classes with periods `≤ M`
has at most `M` classes: the residues themselves are distinct points
of `[0, M)`. -/
theorem card_le_of_disjoint (I : Finset ι) (d a : ι → ℕ) (M : ℕ)
    (ha : ∀ i ∈ I, a i < d i) (hd : ∀ i ∈ I, d i ≤ M)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint {n : ℕ | n % d i = a i} {n : ℕ | n % d j = a j}) :
    I.card ≤ M := by
  have hmaps : ∀ i ∈ I, a i ∈ range M := by
    intro i hi
    exact mem_range.mpr (lt_of_lt_of_le (ha i hi) (hd i hi))
  have hinj : Set.InjOn a I := by
    intro i hi j hj hij
    by_contra hne
    have hmem_i : a i ∈ {n : ℕ | n % d i = a i} := Nat.mod_eq_of_lt (ha i hi)
    have hmem_j : a i ∈ {n : ℕ | n % d j = a j} := by
      show a i % d j = a j
      rw [hij]
      exact Nat.mod_eq_of_lt (ha j hj)
    exact Set.disjoint_left.mp (hdisj i hi j hj hne) hmem_i hmem_j
  calc I.card ≤ (range M).card := card_le_card_of_injOn a hmaps hinj
    _ = M := card_range M

/-- Instantiation at `M = 3^409`: at most `3^409` pairwise disjoint
classes of period at most `3^409`. -/
theorem card_le_pow409 (I : Finset ι) (d a : ι → ℕ)
    (ha : ∀ i ∈ I, a i < d i) (hd : ∀ i ∈ I, d i ≤ 3 ^ 409)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint {n : ℕ | n % d i = a i} {n : ℕ | n % d j = a j}) :
    I.card ≤ 3 ^ 409 :=
  card_le_of_disjoint I d a (3 ^ 409) ha hd hdisj

/-- At most `K` pairwise disjoint classes meet `[0, K)`: chosen meeting
points are distinct. -/
theorem meeting_card_le (I : Finset ι) (d a : ι → ℕ) (K : ℕ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint {n : ℕ | n % d i = a i} {n : ℕ | n % d j = a j}) :
    (I.filter fun i => ∃ x, x < K ∧ x % d i = a i).card ≤ K := by
  classical
  set J := I.filter (fun i => ∃ x, x < K ∧ x % d i = a i) with hJ
  have hex : ∀ i ∈ J, ∃ x, x < K ∧ x % d i = a i :=
    fun i hi => (mem_filter.mp hi).2
  choose f hf using hex
  set g : ι → ℕ := fun i => if hi : i ∈ J then f i hi else 0 with hg
  have hmaps : ∀ i ∈ J, g i ∈ range K := by
    intro i hi
    rw [hg]
    simp only [dif_pos hi]
    exact mem_range.mpr (hf i hi).1
  have hinj : Set.InjOn g J := by
    intro i hi j hj hij
    by_contra hne
    have hiI : i ∈ I := (mem_filter.mp hi).1
    have hjI : j ∈ I := (mem_filter.mp hj).1
    have hgi : g i = f i hi := dif_pos hi
    have hgj : g j = f j hj := dif_pos hj
    have hmem_i : g i ∈ {n : ℕ | n % d i = a i} := by
      rw [hgi]; exact (hf i hi).2
    have hmem_j : g i ∈ {n : ℕ | n % d j = a j} := by
      rw [hij, hgj]; exact (hf j hj).2
    exact Set.disjoint_left.mp (hdisj i hiI j hjI hne) hmem_i hmem_j
  calc J.card ≤ (range K).card := card_le_card_of_injOn g hmaps hinj
    _ = K := card_range K

/-- At most `min K M` classes meet `[0, K)`. -/
theorem meeting_card_le_min (I : Finset ι) (d a : ι → ℕ) (K M : ℕ)
    (ha : ∀ i ∈ I, a i < d i) (hd : ∀ i ∈ I, d i ≤ M)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint {n : ℕ | n % d i = a i} {n : ℕ | n % d j = a j}) :
    (I.filter fun i => ∃ x, x < K ∧ x % d i = a i).card ≤ min K M := by
  classical
  apply le_min (meeting_card_le I d a K hdisj)
  exact le_trans (card_le_card (filter_subset _ _))
    (card_le_of_disjoint I d a M ha hd hdisj)

/-- Total meeting count over all shifts `s < M` is at most `K * M * δ`,
where `δ = ∑ i, 1 / d i`: meeting is dominated by the exact pair count.
No disjointness is needed for this bound. -/
theorem sum_meeting_le (I : Finset ι) (d a : ι → ℕ) (M K : ℕ)
    (hd : ∀ i ∈ I, 0 < d i) (ha : ∀ i ∈ I, a i < d i)
    (hdvd : ∀ i ∈ I, d i ∣ M) :
    (∑ s ∈ range M,
      (I.filter fun i => ∃ t, t < K ∧ (s + t) % d i = a i).card : ℝ)
      ≤ K * M * ∑ i ∈ I, (1 / (d i : ℝ)) := by
  classical
  have hpoint : ∀ i ∈ I, ∀ s ∈ range M,
      (if ∃ t, t < K ∧ (s + t) % d i = a i then 1 else 0)
        ≤ ∑ t ∈ range K, if (s + t) % d i = a i then 1 else 0 := by
    intro i _ s _
    by_cases h : ∃ t, t < K ∧ (s + t) % d i = a i
    · obtain ⟨t, htK, htmod⟩ := h
      rw [if_pos ⟨t, htK, htmod⟩]
      calc (1 : ℕ) = if (s + t) % d i = a i then 1 else 0 :=
            (if_pos htmod).symm
        _ ≤ ∑ t ∈ range K, if (s + t) % d i = a i then 1 else 0 :=
            single_le_sum (f := fun t => if (s + t) % d i = a i then 1 else 0)
              (fun t _ => by split_ifs <;> norm_num)
              (mem_range.mpr htK)
    · rw [if_neg h]
      exact Finset.sum_nonneg (fun t _ => by split_ifs <;> norm_num)
  have hper : ∀ i ∈ I,
      (∑ s ∈ range M,
        if ∃ t, t < K ∧ (s + t) % d i = a i then 1 else 0)
        ≤ K * (M / d i) := by
    intro i hi
    calc (∑ s ∈ range M,
          if ∃ t, t < K ∧ (s + t) % d i = a i then 1 else 0)
        ≤ ∑ s ∈ range M, ∑ t ∈ range K,
            if (s + t) % d i = a i then 1 else 0 :=
          sum_le_sum (hpoint i hi)
      _ = (((range M) ×ˢ (range K)).filter
            fun p => (p.1 + p.2) % d i = a i).card := by
          rw [card_filter, sum_product]
      _ = K * (M / d i) :=
          pair_count_eq (hd i hi) (ha i hi) (hdvd i hi)
  have hsum_nat : (∑ s ∈ range M,
        (I.filter fun i => ∃ t, t < K ∧ (s + t) % d i = a i).card)
      = ∑ i ∈ I, ∑ s ∈ range M,
          if ∃ t, t < K ∧ (s + t) % d i = a i then 1 else 0 := by
    simp_rw [card_filter]
    exact sum_comm
  calc (∑ s ∈ range M,
        (I.filter fun i => ∃ t, t < K ∧ (s + t) % d i = a i).card : ℝ)
      = ((∑ i ∈ I, ∑ s ∈ range M,
          if ∃ t, t < K ∧ (s + t) % d i = a i then 1 else 0 : ℕ) : ℝ) := by
        rw [← Nat.cast_sum, hsum_nat]
    _ ≤ ((∑ i ∈ I, K * (M / d i) : ℕ) : ℝ) := by
        exact_mod_cast sum_le_sum hper
    _ = K * M * ∑ i ∈ I, (1 / (d i : ℝ)) := by
        rw [Nat.cast_sum, Finset.mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [Nat.cast_mul, Nat.cast_div (hdvd i hi)
          (by exact_mod_cast (hd i hi).ne')]
        field_simp

/-- Markov corollary: the proportion of shifts `s < M` whose meeting
count exceeds `ε * K` is at most `δ / ε`, where `δ = ∑ i, 1 / d i`. -/
theorem markov_meeting (I : Finset ι) (d a : ι → ℕ) (M K : ℕ) (ε : ℝ)
    (hM : 0 < M) (hK : 0 < K) (hε : 0 < ε)
    (hd : ∀ i ∈ I, 0 < d i) (ha : ∀ i ∈ I, a i < d i)
    (hdvd : ∀ i ∈ I, d i ∣ M) :
    ((range M).filter fun s =>
      ε * K < (I.filter fun i =>
        ∃ t, t < K ∧ (s + t) % d i = a i).card).card / (M : ℝ)
      ≤ (∑ i ∈ I, (1 / (d i : ℝ))) / ε := by
  classical
  set B := (range M).filter (fun s =>
    ε * K < (I.filter fun i =>
      ∃ t, t < K ∧ (s + t) % d i = a i).card) with hB
  have hBbound : (B.card : ℝ) * (ε * K)
      ≤ ∑ s ∈ range M,
          ((I.filter fun i => ∃ t, t < K ∧ (s + t) % d i = a i).card : ℝ) := by
    calc (B.card : ℝ) * (ε * K)
        ≤ ∑ s ∈ B,
            ((I.filter fun i =>
              ∃ t, t < K ∧ (s + t) % d i = a i).card : ℝ) := by
          rw [← nsmul_eq_mul]
          apply card_nsmul_le_sum
          intro s hs
          exact le_of_lt (mem_filter.mp hs).2
      _ ≤ ∑ s ∈ range M,
            ((I.filter fun i =>
              ∃ t, t < K ∧ (s + t) % d i = a i).card : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun s _ _ => by positivity)
  have htotal := le_trans hBbound (sum_meeting_le I d a M K hd ha hdvd)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hcancel : (B.card : ℝ) * ε ≤ M * ∑ i ∈ I, (1 / (d i : ℝ)) := by
    have h := htotal
    have h' : ((B.card : ℝ) * ε) * K
        ≤ (M * ∑ i ∈ I, (1 / (d i : ℝ))) * K := by
      have := h
      ring_nf at this ⊢
      linarith [this]
    exact le_of_mul_le_mul_right h' hK'
  rw [div_le_iff₀ hM', div_mul_eq_mul_div, le_div_iff₀ hε]
  calc (B.card : ℝ) * ε ≤ M * ∑ i ∈ I, (1 / (d i : ℝ)) := hcancel
    _ = (∑ i ∈ I, (1 / (d i : ℝ))) * M := by ring

end DisjointResidueFamily
