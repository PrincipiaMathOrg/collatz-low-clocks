import Collatz.Community.Ledger.OddStatePacking

/-!
# Transport finite convergence into the full cycle obstruction

The lemmas here expose their finite convergence and exact arithmetic premises.
Concrete unconditional instances are supplied in CycleFrontierMillion.
-/

namespace CollatzConjecture.CyclePackingFrontier

open BinaryAlphabet PrimitiveCycleReduction CycleCounterexampleReduction

def PackingBound (B k s : ℕ) : Prop :=
  B * 2 ^ (6 * s) < (B + 2 * k) * 3 ^ (6 * k)

theorem nontrivial_phase_above {B : ℕ} (hlow : CycleHeightGap.LowConverges B)
    (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) (i : Fin w.length) : B < phaseHeight w i := by
  rw [phaseHeight_eq_cycleValue_rotate w hd hi i]
  have hdr : 0 < cycleDenominator (w.rotate i.val) := by
    rwa [cycleDenominator_list_rotate]
  have hir : (cycleRoot (w.rotate i.val)).den = 1 := by
    rw [cycleRoot_den_list_rotate w i.val hd]
    exact hi
  have hbad := not_reachesOne_rotate w i.val i.isLt hpos hd hi hne
  by_contra! hsmall
  exact hbad (hlow _ (cycleValue_pos hdr hir) hsmall)

theorem nontrivial_packing_bound {B : ℕ} (hB : 0 < B)
    (hlow : CycleHeightGap.LowConverges B)
    (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a) (hp : PrimitiveRotations w)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : PackingBound B w.length w.sum := by
  have hlower : ∀ i : Fin w.length, B + 1 ≤ phaseHeight w i := by
    intro i
    exact nontrivial_phase_above hlow w hpos hd hi hne i
  simpa only [PackingBound, Nat.add_sub_cancel] using
    OddStatePacking.primitive_packing_bound w hpos hp hd hi (B + 1) (by omega) hlower

def gapCheck (B K : ℕ) : Bool :=
  (List.range K).all fun j => decide
    ((B + 2 * (j + 1)) * 3 ^ (6 * (j + 1)) ≤
      B * 2 ^ (6 * CycleHeightGap.firstSum (j + 1)))

theorem npowBinRec_eq_pow (k a : ℕ) : npowBinRec k a = a ^ k := by
  induction k with
  | zero => simp [npowBinRec_zero]
  | succ k ih => rw [npowBinRec_succ, ih, pow_succ]

/-- Repeated squaring makes the exact arithmetic certificate inexpensive for
the kernel, without using the native evaluator. -/
def fastGapCheck (B K : ℕ) : Bool :=
  (List.range K).all fun j => decide
    ((B + 2 * (j + 1)) * npowBinRec (6 * (j + 1)) 3 ≤
      B * npowBinRec (6 * (Nat.log2 (npowBinRec (j + 1) 3) + 1)) 2)

theorem fastGapCheck_eq (B K : ℕ) : fastGapCheck B K = gapCheck B K := by
  simp only [fastGapCheck, gapCheck, CycleHeightGap.firstSum, npowBinRec_eq_pow]
  rfl

theorem gapCheck_spec (B K : ℕ) : gapCheck B K = true ↔
    ∀ k : ℕ, 0 < k → k ≤ K →
      (B + 2 * k) * 3 ^ (6 * k) ≤ B * 2 ^ (6 * CycleHeightGap.firstSum k) := by
  simp only [gapCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h k hk hK
    have he : k - 1 + 1 = k := by omega
    simpa only [he] using h (k - 1) (by omega)
  · intro h j hj
    exact h (j + 1) (by omega) (by omega)

theorem not_packingBound_of_gap {B k s : ℕ} (hd : (3 : ℕ) ^ k < 2 ^ s)
    (hg : (B + 2 * k) * 3 ^ (6 * k) ≤ B * 2 ^ (6 * CycleHeightGap.firstSum k)) :
    ¬PackingBound B k s := by
  intro hb
  have hs := CycleHeightGap.firstSum_le_of_denominator_positive hd
  have hp := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.mul_le_mul_left 6 hs)
  exact (not_lt_of_ge (hg.trans (Nat.mul_le_mul_left B hp))) hb

theorem root_eq_one_of_gapCheck {B K : ℕ} (hB : 0 < B)
    (hlow : CycleHeightGap.LowConverges B) (hc : gapCheck B K = true)
    (w : List ℕ) (hlen : w.length ≤ K) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) : cycleRoot w = 1 := by
  by_contra hne
  obtain ⟨u, hu, hul, hupos, hup, hud, hui, hur⟩ :=
    exists_primitive_representative w hpos hd hi
  have hune : cycleRoot u ≠ 1 := fun he => hne (hur.symm.trans he)
  have hb := nontrivial_packing_bound hB hlow u hupos hup hud hui hune
  have hdu : (3 : ℕ) ^ u.length < 2 ^ u.sum := by exact_mod_cast sub_pos.mp hud
  exact not_packingBound_of_gap hdu
    ((gapCheck_spec B K).mp hc u.length (List.length_pos_iff.mpr hu) (hul.trans hlen)) hb

theorem multiplier_lt_two {B k s : ℕ} (hk : 2 * k ≤ 63 * B)
    (hb : PackingBound B k s) : 2 ^ s < 2 * 3 ^ k := by
  by_contra! hge
  have hp : (2 * 3 ^ k) ^ 6 ≤ (2 ^ s) ^ 6 := by gcongr
  have hp' : 64 * 3 ^ (6 * k) ≤ 2 ^ (6 * s) := by
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm, show (2 : ℕ) ^ 6 = 64 from rfl] using hp
  have hc : B + 2 * k ≤ B * 64 := by omega
  have hf : (B * 64) * 3 ^ (6 * k) < (B * 64) * 3 ^ (6 * k) := by
    calc
      _ = B * (64 * 3 ^ (6 * k)) := by ring
      _ ≤ B * 2 ^ (6 * s) := Nat.mul_le_mul_left _ hp'
      _ < (B + 2 * k) * 3 ^ (6 * k) := hb
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  exact (lt_irrefl _) hf

#print axioms nontrivial_phase_above
#print axioms nontrivial_packing_bound
#print axioms gapCheck_spec
#print axioms npowBinRec_eq_pow
#print axioms fastGapCheck_eq
#print axioms not_packingBound_of_gap
#print axioms root_eq_one_of_gapCheck
#print axioms multiplier_lt_two

end CollatzConjecture.CyclePackingFrontier
