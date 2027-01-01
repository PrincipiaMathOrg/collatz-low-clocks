import Collatz.Community.Ledger.SparseMeetLocalization

/-! # Separating sparse parents are counted without multiplicity (n-5b68e2accf, cut form)

From `SourceRule` and `RayBounds` alone: `d` pairwise disjoint shortcut-saturated sets that avoid 1
force at least `d` distinct sparse request parents `c`, each separated from `9c-1` by one of the
sets (`card_le`, `exists_distinct`). The proof compares gate patterns: two invariant labels whose
sparse gates hold or fail together agree everywhere (`agree_of_same_gates`), so the `2^d` unions
of the sets inject into the subsets of any finite cut.

Paper form (`paper_distinct`): `d` positive integers with pairwise non-meeting shortcut orbits,
none meeting 1, give `d` distinct `c` in `TriplingMersenneSupport.S` with `¬ Meet c (9c-1)`.
This removes the division by parent multiplicity in n-efd126d9f4, Corollary 2. It is a necessary
condition on counterexamples; it proves no link and does not decide whether any exist. -/

namespace CollatzConjecture.SeparatingParentCount

open TriplingOneFamilySparseRequests OriginalWalletGraph

/-- The label of a set of indices: `n` lies in one of the chosen sets. -/
def lab {d : ℕ} (C : Fin d → ℕ → Prop) (s : Finset (Fin d)) (n : ℕ) : Prop :=
  ∃ i ∈ s, C i n

theorem lab_step {d : ℕ} {C : Fin d → ℕ → Prop}
    (hC : ∀ i n, C i n ↔ C i (shortcutStep n)) (s : Finset (Fin d)) (n : ℕ) :
    lab C s n ↔ lab C s (shortcutStep n) := by
  unfold lab
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨i, hi, (hC i n).mp h⟩
  · rintro ⟨i, hi, h⟩; exact ⟨i, hi, (hC i n).mpr h⟩

/-- XOR exchange: equal failure of the two gates means the disagreement of the
two labels is the same at both arms. -/
theorem xor_swap {a b a' b' : Prop} (h : (a ↔ b) ↔ (a' ↔ b')) :
    (¬(a ↔ a')) ↔ (¬(b ↔ b')) := by
  tauto

/-- **Agreement from equal gate patterns.** Two shortcut-invariant labels that agree at 1 and
whose gates at every positive sparse parent hold or fail together agree at every positive
integer. Proof: their disagreement is invariant and passes every sparse gate. -/
theorem agree_of_same_gates {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P P' : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hp' : ∀ n, P' n ↔ P' (shortcutStep n)) (h1 : P 1 ↔ P' 1)
    (hq : ∀ c, 0 < c → sparse fuel rays c = true → (Q P c ↔ Q P' c)) :
    ∀ n, 0 < n → (P n ↔ P' n) := by
  intro n pn
  have hD : ∀ m, (¬(P m ↔ P' m)) ↔ (¬(P (shortcutStep m) ↔ P' (shortcutStep m))) := by
    intro m; rw [← hp m, ← hp' m]
  have key := constant_of_sparse (P := fun m => ¬(P m ↔ P' m)) raw bounds hD
    (fun c pc sc => xor_swap (hq c pc sc)) n pn
  tauto

/-- **Counting, without multiplicity loss.** Let `C 0, …, C (d-1)` be pairwise disjoint
shortcut-saturated sets, none containing 1, each with a positive member. Let `E` be any finite
set containing every positive sparse parent `c` at which some `C i` separates `c` from `9c-1`.
Then `d ≤ |E|`. The labels `lab C s` for the `2^d` index sets `s` have pairwise different gate
patterns on `E`. -/
theorem card_le {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {d : ℕ} (C : Fin d → ℕ → Prop)
    (hC : ∀ i n, C i n ↔ C i (shortcutStep n))
    (disj : ∀ i j n, C i n → C j n → i = j)
    (no1 : ∀ i, ¬ C i 1)
    (ne : ∀ i, ∃ n, 0 < n ∧ C i n)
    (E : Finset ℕ)
    (hE : ∀ c, 0 < c → sparse fuel rays c = true → (∃ i, ¬ Q (C i) c) → c ∈ E) :
    d ≤ E.card := by
  classical
  let μ : Finset (Fin d) → Finset ℕ := fun s => E.filter (fun c => ¬ Q (lab C s) c)
  have inj : ∀ s t, μ s = μ t → s = t := by
    intro s t hst
    have h1 : lab C s 1 ↔ lab C t 1 := by
      unfold lab
      constructor
      · rintro ⟨i, _, h⟩; exact absurd h (no1 i)
      · rintro ⟨i, _, h⟩; exact absurd h (no1 i)
    have gates : ∀ c, 0 < c → sparse fuel rays c = true →
        (Q (lab C s) c ↔ Q (lab C t) c) := by
      intro c pc sc
      by_cases hc : c ∈ E
      · have e := congrArg (fun F => c ∈ F) hst
        simp only [μ, Finset.mem_filter, hc, true_and] at e
        have e' : (¬ Q (lab C s) c) ↔ (¬ Q (lab C t) c) := Iff.of_eq e
        tauto
      · have none : ∀ i, Q (C i) c := by
          intro i; by_contra h; exact hc (hE c pc sc ⟨i, h⟩)
        have qs : ∀ u : Finset (Fin d), Q (lab C u) c := by
          intro u; unfold lab
          constructor
          · rintro ⟨i, hi, h⟩; exact ⟨i, hi, (none i).mp h⟩
          · rintro ⟨i, hi, h⟩; exact ⟨i, hi, (none i).mpr h⟩
        exact iff_of_true (qs s) (qs t)
    have ag := agree_of_same_gates raw bounds (lab_step hC s) (lab_step hC t) h1 gates
    ext i
    obtain ⟨n, pn, hn⟩ := ne i
    have key := ag n pn
    constructor
    · intro hi
      obtain ⟨j, hj, hjn⟩ := key.mp ⟨i, hi, hn⟩
      rwa [disj i j n hn hjn]
    · intro hi
      obtain ⟨j, hj, hjn⟩ := key.mpr ⟨i, hi, hn⟩
      rwa [disj i j n hn hjn]
  have hcard : (Finset.univ : Finset (Finset (Fin d))).card ≤ E.powerset.card := by
    apply Finset.card_le_card_of_injOn μ
    · intro s _
      simp only [Finset.mem_coe, Finset.mem_powerset]
      exact Finset.filter_subset _ _
    · intro s _ t _ h; exact inj s t h
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, Finset.card_powerset] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hcard

/-- **Distinct separating sparse parents.** Under the same hypotheses there are `d` distinct
positive sparse parents, each separated from its `9c-1` by one of the sets. -/
theorem exists_distinct {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {d : ℕ} (C : Fin d → ℕ → Prop)
    (hC : ∀ i n, C i n ↔ C i (shortcutStep n))
    (disj : ∀ i j n, C i n → C j n → i = j)
    (no1 : ∀ i, ¬ C i 1)
    (ne : ∀ i, ∃ n, 0 < n ∧ C i n) :
    ∃ F : Finset ℕ, F.card = d ∧
      ∀ c ∈ F, 0 < c ∧ sparse fuel rays c = true ∧ ∃ i, ¬ Q (C i) c := by
  classical
  let G : Set ℕ := {c | 0 < c ∧ sparse fuel rays c = true ∧ ∃ i, ¬ Q (C i) c}
  by_cases hfin : G.Finite
  · have hd := card_le raw bounds C hC disj no1 ne hfin.toFinset
      (fun c pc sc hi => by
        rw [Set.Finite.mem_toFinset]
        exact ⟨pc, sc, hi⟩)
    obtain ⟨F, hF, hFc⟩ := Finset.exists_subset_card_eq hd
    refine ⟨F, hFc, fun c hc => ?_⟩
    have := hF hc
    rw [Set.Finite.mem_toFinset] at this
    exact this
  · obtain ⟨F, hF, hFc⟩ := Set.Infinite.exists_subset_card_eq hfin d
    exact ⟨F, hFc, fun c hc => hF hc⟩

/-- **Paper form.** If `x 0, …, x (d-1)` are positive integers whose shortcut orbits pairwise
never meet, and none meets the orbit of 1, then there are `d` distinct positive `c` in the sparse
set `S` whose orbit does not meet that of `9c-1`. In particular `d` nontrivial components
(cycles or divergent orbits) need `d` distinct non-meeting sparse parents, with no division by
the number of requests sharing a parent. -/
theorem paper_distinct {d : ℕ} (x : Fin d → ℕ) (pos : ∀ i, 0 < x i)
    (apart : ∀ i j, i ≠ j → ¬ Meet (x i) (x j)) (no1 : ∀ i, ¬ Meet (x i) 1) :
    ∃ F : Finset ℕ, F.card = d ∧
      ∀ c ∈ F, 0 < c ∧ TriplingMersenneSupport.S c ∧ ¬ Meet c (9*c-1) := by
  have hC : ∀ i n, Meet n (x i) ↔ Meet (shortcutStep n) (x i) := by
    intro i n
    constructor
    · intro h; exact meet_trans (meet_symm (meet_step n)) h
    · intro h; exact meet_trans (meet_step n) h
  obtain ⟨F, hF, hc⟩ := exists_distinct (fuel := Nat.size)
    OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds (fun i n => Meet n (x i)) hC
    (fun i j n hi hj => by
      by_contra hij
      exact apart i j hij (meet_trans (meet_symm hi) hj))
    (fun i h => no1 i (meet_symm h))
    (fun i => ⟨x i, pos i, meet_refl _⟩)
  refine ⟨F, hF, fun c mem => ?_⟩
  obtain ⟨pc, sc, i, hi⟩ := hc c mem
  refine ⟨pc, sc, fun hm => hi ?_⟩
  exact meet_label (hC i) hm

end CollatzConjecture.SeparatingParentCount
