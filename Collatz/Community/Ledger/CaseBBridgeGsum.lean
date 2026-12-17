import Collatz.Community.Ledger.ForwardContactContraction

/-! # CaseBBridge `Gsum` injection bound (part lean-72ecb40440cf)

Formalizes the candidate reconstruction of `Gsum` from note n-955f8052a9
(@tcejvan19): `W1(J, r)` is a finite set of head-false assigned words at layer
`r` / clock `J` (the draft hypotheses below are the explicit interfaces), and
`Gsum W1 = ∑_{w ∈ W1} hitWeight w`, where `hitWeight w = w₀ / 4^m` is the
weight of the hit state reached by `w` in the landed
`ForwardContactContraction.hitStatesFrom`.

Interfaces (the note's indispensable draft facts, supplied explicitly):
- membership: every word's reached state lies in
  `stepLayer J (layerAt J r)`, the flatMap of `hitStatesFrom` over the layer
  (`hmem`: exact W1 membership/clock indexing at layer `r`, clock `J`);
- injectivity/no multiplicity: `stateOf` is injective on `W1` (`hinj`);
- weight normalization (same `w`, `m`): `hitWeight w = (stateOf w).2` (`hpres`).

Conclusion: `Gsum W1 ≤ stepHitWeight J (layerAt J r)`, i.e. `Gsum W1 ≤
stepHitWeight` with no double counting of a hit state. Nonnegativity of the
layer weights is discharged from the landed `layerAt_valid`/`stepLayer_valid`,
not assumed. -/

namespace CollatzConjecture.CaseBBridgeGsum

open ForwardContactContraction

/-- `Gsum`: hit-weight sum over a finite word set `W1`. -/
noncomputable def Gsum {Word : Type*} (words : Finset Word) (hitWeight : Word → ℝ) : ℝ :=
  ∑ w ∈ words, hitWeight w

/-- The hit weights from a state are the second components of its hit states. -/
theorem hitWeightsFrom_eq_map_snd (J b : ℕ) (w : ℝ) :
    hitWeightsFrom J b w = (hitStatesFrom J b w).map Prod.snd := by
  unfold hitStatesFrom hitWeightsFrom
  rw [List.map_filterMap]
  congr 1
  funext m
  by_cases h : (b * 2 ^ m) % 3 = 1 <;> simp [h]

/-- `stepHitWeight` is the weight sum of the stepped layer. -/
theorem stepHitWeight_eq_sum_map_snd (J : ℕ) (L : StateLayer) :
    stepHitWeight J L = ((stepLayer J L).map Prod.snd).sum := by
  unfold stepHitWeight stepLayer
  rw [List.map_flatMap]
  congr 2
  funext p
  exact hitWeightsFrom_eq_map_snd J p.1 p.2

/-- The deduplicated weight sum of a nonnegative list is at most its list sum. -/
theorem sum_toFinset_snd_le_sum_map_snd {L : List (ℕ × ℝ)}
    (h : ∀ p ∈ L, 0 ≤ p.2) :
    ∑ p ∈ L.toFinset, p.2 ≤ (L.map Prod.snd).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hL : ∀ p ∈ L, 0 ≤ p.2 := fun p hp => h p (List.mem_cons_of_mem a hp)
    have ih' := ih hL
    by_cases ha : a ∈ L
    · have htf : (a :: L).toFinset = L.toFinset := by
        rw [List.toFinset_cons, Finset.insert_eq_self.mpr (List.mem_toFinset.mpr ha)]
      rw [htf]
      refine ih'.trans ?_
      simp only [List.map_cons, List.sum_cons]
      exact le_add_of_nonneg_left (h a (List.mem_cons_self : a ∈ a :: L))
    · have htf : (a :: L).toFinset = insert a L.toFinset := List.toFinset_cons
      rw [htf, Finset.sum_insert (fun hmem => ha (List.mem_toFinset.mp hmem))]
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add le_rfl ih'

/-- Injection bound: a weight-preserving injective assignment of words into the
stepped layer at `r` has `Gsum` at most `stepHitWeight` at that layer. -/
theorem gsum_le_stepHitWeight {Word : Type*} {J r : ℕ}
    (words : Finset Word) (hitWeight : Word → ℝ) (stateOf : Word → ℕ × ℝ)
    (hinj : Set.InjOn stateOf words)
    (hmem : ∀ w ∈ words, stateOf w ∈ stepLayer J (layerAt J r))
    (hpres : ∀ w ∈ words, hitWeight w = (stateOf w).2) :
    Gsum words hitWeight ≤ stepHitWeight J (layerAt J r) := by
  have hvalid : LayerValid (stepLayer J (layerAt J r)) :=
    stepLayer_valid J (layerAt_valid J r)
  have hwtpos : ∀ p ∈ stepLayer J (layerAt J r), 0 ≤ p.2 :=
    fun p hp => (hvalid p hp).2
  rw [stepHitWeight_eq_sum_map_snd]
  refine (Finset.sum_le_sum_of_injOn stateOf hinj ?_ ?_ ?_).trans
    (sum_toFinset_snd_le_sum_map_snd hwtpos)
  · intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
    exact List.mem_toFinset.mpr (hmem w hw)
  · intro w hw
    exact le_of_eq (hpres w hw)
  · intro p hp _
    exact hwtpos p (List.mem_toFinset.mp hp)

#print axioms gsum_le_stepHitWeight

end CollatzConjecture.CaseBBridgeGsum
