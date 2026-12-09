import Collatz.Community.Ledger.ArcPrefixResidues
import Collatz.Community.Ledger.ComplementaryArcGraph

namespace CollatzConjecture.PrefixGraphExtraction

/-- Two proper prefix indices give a genuine three-part split. -/
theorem split_at_pair {α : Type*} (w : List α) {i j : ℕ}
    (hij : i < j) (hj : j < w.length) :
    ∃ p u v : List α, w = p ++ u ++ v ∧
      w.take i = p ∧ w.take j = p ++ u ∧ u ≠ [] ∧ v ≠ [] := by
  let p := w.take i
  let u := (w.drop i).take (j - i)
  let v := w.drop j
  have htake : w.take j = p ++ u := by
    change w.take j = w.take i ++ (w.drop i).take (j - i)
    calc
      w.take j = w.take (i + (j - i)) := by congr 1; omega
      _ = _ := by rw [List.take_add]
  have heq : w = p ++ u ++ v := by
    calc
      w = w.take j ++ w.drop j := (List.take_append_drop j w).symm
      _ = (p ++ u) ++ v := by rw [htake]
      _ = p ++ u ++ v := by simp only [List.append_assoc]
  have hulen : u.length = j - i := by
    dsimp [u]
    rw [List.length_take, List.length_drop]
    exact Nat.min_eq_left (by omega)
  have hvlen : v.length = w.length - j := by simp only [v, List.length_drop]
  have hu : u ≠ [] := by
    intro he
    have hz : u.length = 0 := by rw [he]; rfl
    omega
  have hv : v ≠ [] := by
    intro he
    have hz : v.length = 0 := by rw [he]; rfl
    omega
  exact ⟨p, u, v, heq, rfl, htake, hu, hv⟩

theorem cancel_unit_left {R : Type*} [Monoid R] {c x y : R}
    (hc : IsUnit c) (h : c * x = c * y) : x = y := by
  exact hc.mul_left_cancel h

/-- Pure graph and list extraction. The final actual-word theorem instantiates
the explicit local interface with the separately checked prefix identities. -/
theorem exists_proper_arc_mismatch_of_interface (w : List ℕ) (m : ℕ)
    (hmpos : 0 < m) (F : List ℕ → ZMod m) (c : ZMod m) (hc : IsUnit c)
    (hscaled : c * F w = (wordNumerator w : ZMod m))
    (hnot : ¬ m ∣ wordNumerator w)
    (hlarge : m - Nat.gcd m (wordNumerator w) < w.length)
    (hlocal : ∀ p u v : List ℕ, w = p ++ u ++ v →
      (F (p ++ u) - F p = 0 ∨ F (p ++ u) - F p = F w) →
      ¬ (m ∣ wordNumerator u ↔ m ∣ wordNumerator (v ++ p))) :
    ∃ p u v : List ℕ, w = p ++ u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧
      ¬ (m ∣ wordNumerator u ↔ m ∣ wordNumerator (v ++ p)) := by
  let B : Fin w.length → ZMod m := fun i => c * F (w.take i.val)
  have htau : (wordNumerator w : ZMod m) ≠ 0 := by
    intro hz
    exact hnot ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  obtain ⟨i, j, hij, hrelation⟩ :=
    ComplementaryArcGraph.exists_forward_difference hmpos htau B hlarge
  obtain ⟨p, u, v, heq, hpi, hpui, hu, hv⟩ :=
    split_at_pair w (show i.val < j.val from hij) j.isLt
  have hdelta : c * (F (p ++ u) - F p) = B j - B i := by
    dsimp [B]
    rw [hpi, hpui]
    ring
  have hor : F (p ++ u) - F p = 0 ∨ F (p ++ u) - F p = F w := by
    rcases hrelation with hz | ht
    · left
      apply cancel_unit_left hc
      simpa only [mul_zero] using hdelta.trans hz
    · right
      exact cancel_unit_left hc (hdelta.trans (ht.trans hscaled.symm))
  exact ⟨p, u, v, heq, hu, hv, hlocal p u v heq hor⟩

#print axioms split_at_pair
#print axioms cancel_unit_left
#print axioms exists_proper_arc_mismatch_of_interface

end CollatzConjecture.PrefixGraphExtraction

namespace CollatzConjecture.ProperArcThreshold

/-- A residue threshold gives a proper actual-word complementary-arc witness. -/
theorem exists_proper_arc_mismatch (w : List ℕ) (m : ℕ)
    (hmpos : 0 < m) (hd : 0 < cycleDenominator w)
    (hm : m ∣ cycleDenominatorNat w) (hnot : ¬ m ∣ wordNumerator w)
    (hlarge : m - Nat.gcd m (wordNumerator w) < w.length) :
    ∃ p u v : List ℕ, w = p ++ u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧
      ¬ (m ∣ wordNumerator u ↔ m ∣ wordNumerator (v ++ p)) := by
  have hthree := ArcPrefixResidues.modulus_coprime_three hd hm
  let F : List ℕ → ZMod m := ArcPrefixResidues.prefixResidue hthree
  let c : ZMod m := (3 : ZMod m) ^ w.length
  have hunit3 : IsUnit (3 : ZMod m) := by
    simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using
      (ZMod.unitOfCoprime 3 hthree).isUnit
  have hc : IsUnit c := hunit3.pow _
  have hcancel := ArcPrefixResidues.inverse_three_pow_cancel
    (ZMod.unitOfCoprime 3 hthree) (ZMod.coe_unitOfCoprime 3 hthree) w.length
  have hscaled : c * F w = (wordNumerator w : ZMod m) := by
    dsimp [c, F, ArcPrefixResidues.prefixResidue, ArcPrefixResidues.prefixValue]
    calc
      _ = (((((ZMod.unitOfCoprime 3 hthree)⁻¹ : (ZMod m)ˣ) : ZMod m) ^ w.length) *
          (3 : ZMod m) ^ w.length) * (wordNumerator w : ZMod m) := by ring
      _ = _ := by rw [hcancel, one_mul]
  have htau : F w ≠ 0 := by
    intro hz
    apply hnot
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [← hscaled, hz, mul_zero]
  apply PrefixGraphExtraction.exists_proper_arc_mismatch_of_interface
    w m hmpos F c hc hscaled hnot hlarge
  intro p u v hw hor
  subst w
  exact (ArcPrefixResidues.prefixResidue_collision_iff_complementary_mismatch
    hthree p u v hd hm htau).mp hor

/-- A nonvacuous example in the already certified nontrivial exponent range. -/
theorem six_letter_example :
    ∃ p u v : List ℕ, [1, 2, 1, 2, 2, 2] = p ++ u ++ v ∧
      u ≠ [] ∧ v ≠ [] ∧
      ¬ (5 ∣ wordNumerator u ↔ 5 ∣ wordNumerator (v ++ p)) := by
  exact exists_proper_arc_mismatch [1, 2, 1, 2, 2, 2] 5
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem example_arc_numerators :
    wordNumerator [1, 2] = 5 ∧ wordNumerator [1, 2, 2, 2] = 101 := by
  decide

#print axioms exists_proper_arc_mismatch
#print axioms six_letter_example
#print axioms example_arc_numerators

end CollatzConjecture.ProperArcThreshold
