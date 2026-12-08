import Collatz.Community.Ledger.PaddedBlockWordExclusion
import Collatz.Community.Ledger.RationalCycleWordPowers

/-! Complete the single-block case of the existing mixed-word exclusion using
the rational word-power theorem. For a common prefix the finite set of three
single-block root tests suffices for all nonempty itineraries. -/
namespace CollatzConjecture.ThreeBlockRootTest

open PaddedThreeBlockCycles PaddedBlockWordExclusion CycleWordPowers

private theorem pure_word (P : List ℕ) (j : Fin 3) (cs : List (Fin 3))
    (h : ∀ z ∈ cs, z = j) : word P cs = wordPower (P ++ tail j) cs.length := by
  induction cs with
  | nil => rfl
  | cons z cs ih =>
    have hz := h z (by simp)
    subst z
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    change (P ++ tail j) ++ word P cs = (P ++ tail j) ++ wordPower (P ++ tail j) cs.length
    rw [ht]

/-- For an arbitrary common prefix and positive cycle denominator, an integral
root forces the entire itinerary to use one block, whose own root is integral.
Conversely these two finite conditions suffice. -/
theorem integral_iff_pure (P : List ℕ) (j : Fin 3) (cs : List (Fin 3))
    (hd : 0 < cycleDenominator (word P (j::cs))) :
    (cycleRoot (word P (j::cs))).den = 1 ↔
    (∀ z ∈ cs, z = j) ∧ (cycleRoot (P ++ tail j)).den = 1 := by
  have reduce (hc : ∀ z ∈ cs, z = j) :
      cycleRoot (word P (j::cs)) = cycleRoot (P ++ tail j) := by
    have h := pure_word P j (j::cs) (by simpa using hc)
    rw [h] at hd ⊢
    exact RationalCycleWordPowers.root_power_eq_base _ _ hd
  constructor
  · intro hi
    have hc : ∀ z ∈ cs, z = j := by
      intro z hz
      obtain ⟨i,hi'⟩ := List.mem_iff_get.mp hz
      by_contra hj
      have bad := PaddedBlockWordExclusion.denominator_ne_one P (j::cs) i.succ 0
        (by change cs.get i ≠ j; rw [hi']; exact hj) hd
      exact bad hi
    exact ⟨hc, (reduce hc) ▸ hi⟩
  · rintro ⟨hc,hi⟩
    rwa [reduce hc]

/-- For empty prefix the three roots are 437/13, 653/13 and 761/13.
Thus pure and mixed words of every positive block count are excluded. -/
theorem unpadded_denominator_ne_one (j : Fin 3) (cs : List (Fin 3))
    (hd : 0 < cycleDenominator (word [] (j::cs))) :
    (cycleRoot (word [] (j::cs))).den ≠ 1 := by
  intro hi
  have h := ((integral_iff_pure [] j cs hd).mp hi).2
  have hbad : ∀ z : Fin 3, (cycleRoot ([] ++ tail z)).den ≠ 1 := by
    intro z h
    have hp : 0 < cycleDenominator ([] ++ tail z) := by
      fin_cases z <;> norm_num [tail, cycleDenominator]
    have hv := (cycleRoot_den_eq_one_iff_dvd _ hp).mp h
    fin_cases z <;> norm_num [tail, cycleDenominatorNat, wordNumerator] at hv
  exact hbad j h

end CollatzConjecture.ThreeBlockRootTest
