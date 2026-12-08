import Collatz.Community.Ledger.GeneralMatchingCost
import Collatz.Community.Ledger.BinaryAlphabetCycles

/-!
# General positive-word repetitions and rational cycle heights

Connects alphabet-free counting to list rotations, and reuses the verified
scaled-word ternary congruence and primitive-cycle realization interfaces.
The repetition threshold is logarithmic in the period; it does not supply
the linear-size match needed to close the suffix-exclusion route.
-/

namespace CollatzConjecture.MatchingBlocks

open scoped BigOperators
open CollatzConjecture.BinaryAlphabet CollatzConjecture.BinaryRounded

theorem phaseExponent_eq_getElem (w : List ℕ) (i : Fin w.length) :
    phaseExponent w i = w[i.val] := by
  have hlen : 0 < (w.rotate i.val).length := by
    rw [List.length_rotate]
    have := i.isLt
    omega
  have hhead_general (u : List ℕ) (hu : 0 < u.length) : u.headD 0 = u[0] := by
    cases u with
    | nil => simp at hu
    | cons a v => rfl
  have hhead := hhead_general (w.rotate i.val) hlen
  have hwpos : 0 < w.length := by have := i.isLt; omega
  have hmodlt : (0 + i.val) % w.length < w.length := Nat.mod_lt _ hwpos
  calc
    phaseExponent w i = (w.rotate i.val)[0] := hhead
    _ = w[(0 + i.val) % w.length] := List.getElem_rotate w i.val 0 hlen
    _ = w[i.val] := by simp [Nat.mod_eq_of_lt i.isLt]

theorem sum_phaseExponent (w : List ℕ) :
    ∑ i : Fin w.length, phaseExponent w i = w.sum := by
  calc
    _ = ∑ i : Fin w.length, w[i.val] := by
      apply Finset.sum_congr rfl
      intro i _
      exact phaseExponent_eq_getElem w i
    _ = (List.ofFn (fun i : Fin w.length => w[i.val])).sum := List.sum_ofFn.symm
    _ = w.sum := by rw [List.ofFn_getElem]

theorem phaseExponent_pos (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a) (i : Fin w.length) :
    0 < phaseExponent w i := by
  rw [phaseExponent_eq_getElem]
  exact hpos _ (List.getElem_mem i.isLt)

theorem profileWord_phaseExponent (w : List ℕ) (L : ℕ) (hL : L ≤ w.length)
    (i : Fin w.length) :
    profileWord (finRotate w.length) (phaseExponent w) L i = (w.rotate i.val).take L := by
  induction L generalizing i with
  | zero => simp [profileWord]
  | succ L ih =>
    have hlen : 0 < (w.rotate i.val).length := by simp only [List.length_rotate]; omega
    rw [profileWord, ih (by omega), rotate_finRotate]
    cases he : w.rotate i.val with
    | nil => simp [he] at hlen
    | cons b u =>
      have htail : L ≤ u.length := by
        have hh : (w.rotate i.val).length = w.length := List.length_rotate w i.val
        rw [he] at hh
        simp only [List.length_cons] at hh
        omega
      simp only [phaseExponent, he, List.headD_cons, List.take_succ_cons]
      rw [rotate_one_cons, List.take_append]
      simp [Nat.sub_eq_zero_of_le htail]

noncomputable def pastOffset {ι : Type} (σ : Equiv.Perm ι) (L : ℕ)
    (t : Fin L) : Equiv.Perm ι := σ ^ t.val * σ.symm ^ L

/-- Ternary endpoint separation works for every positive exponent alphabet. -/
theorem past_blocks_injective_of_height {ι : Type}
    (σ : Equiv.Perm ι) (a y : ι → ℕ) (d Y L : ℕ)
    (hedge : ∀ i, 2 ^ a i * y (σ i) = 3 * y i + d)
    (hy : Function.Injective y) (hbound : ∀ i, y i ≤ Y) (hbig : Y < 3 ^ L) :
    Function.Injective (fun i => fun t : Fin L => a (pastOffset σ L t i)) := by
  intro i j hc
  have hentries : ∀ t < L,
      a ((σ : ι → ι)^[t] ((σ.symm : ι → ι)^[L] i)) =
      a ((σ : ι → ι)^[t] ((σ.symm : ι → ι)^[L] j)) := by
    intro t ht
    have hh := congrFun hc ⟨t, ht⟩
    simpa only [pastOffset, Equiv.Perm.coe_mul, Equiv.Perm.coe_pow, Function.comp_apply] using hh
  have hw := profileWord_eq_of_entries (σ : ι → ι) a hentries
  have hi : ScaledWord d
      (profileWord (σ : ι → ι) a L ((σ.symm : ι → ι)^[L] i))
      (y ((σ.symm : ι → ι)^[L] i)) (y i) := by
    simpa only [perm_iterate_inverse] using
      scaledWord_profileWord (σ : ι → ι) a y d hedge L ((σ.symm : ι → ι)^[L] i)
  have hj : ScaledWord d
      (profileWord (σ : ι → ι) a L ((σ.symm : ι → ι)^[L] j))
      (y ((σ.symm : ι → ι)^[L] j)) (y j) := by
    simpa only [perm_iterate_inverse] using
      scaledWord_profileWord (σ : ι → ι) a y d hedge L ((σ.symm : ι → ι)^[L] j)
  rw [hw] at hi
  have hm : y i ≡ y j [MOD 3 ^ L] := by
    simpa only [profileWord_length] using scaledWord_end_modEq hi hj
  exact hy (hm.eq_of_lt_of_lt ((hbound i).trans_lt hbig) ((hbound j).trans_lt hbig))

theorem general_scaled_cycle_period_bound {ι : Type} [Fintype ι]
    (σ : Equiv.Perm ι) (a y : ι → ℕ) (d Y L : ℕ)
    (hbudget : ∑ i, a i ≤ 2 * Fintype.card ι)
    (hedge : ∀ i, 2 ^ a i * y (σ i) = 3 * y i + d)
    (hy : Function.Injective y) (hbound : ∀ i, y i ≤ Y) (hbig : Y < 3 ^ L) :
    Fintype.card ι ≤ 2 * (4 * L) ^ L :=
  card_bound_of_injective_blocks_of_budget a L (pastOffset σ L) hbudget
    (past_blocks_injective_of_height σ a y d Y L hedge hy hbound hbig)

theorem exists_matching_rotation_prefix_weak (w : List ℕ) (L : ℕ)
    (hbudget : w.sum ≤ 2 * w.length) (hL : L ≤ w.length)
    (hlarge : 2 * (4 * L) ^ L < w.length) (hp : PrimitiveRotations w) :
    ∃ i j : Fin w.length, w.rotate i.val ≠ w.rotate j.val ∧
      (w.rotate i.val).take L = (w.rotate j.val).take L := by
  let offset : Fin L → Equiv.Perm (Fin w.length) := fun t => (finRotate w.length) ^ t.val
  have hb : ∑ i : Fin w.length, phaseExponent w i ≤ 2 * Fintype.card (Fin w.length) := by
    simpa only [sum_phaseExponent, Fintype.card_fin] using hbudget
  obtain ⟨i, j, hne, he⟩ := exists_matching_blocks_of_budget (phaseExponent w) L offset hb
    (by simpa using hlarge)
  have hentries : ∀ t < L,
      phaseExponent w ((finRotate w.length : Fin w.length → Fin w.length)^[t] i) =
      phaseExponent w ((finRotate w.length : Fin w.length → Fin w.length)^[t] j) := by
    intro t ht
    simpa only [offset, Equiv.Perm.coe_pow] using he ⟨t, ht⟩
  have hw := profileWord_eq_of_entries (finRotate w.length) (phaseExponent w) hentries
  refine ⟨i, j, fun h => hne (hp h), ?_⟩
  simpa only [profileWord_phaseExponent w L hL] using hw

#print axioms phaseExponent_eq_getElem
#print axioms sum_phaseExponent
#print axioms profileWord_phaseExponent
#print axioms past_blocks_injective_of_height
#print axioms general_scaled_cycle_period_bound
#print axioms exists_matching_rotation_prefix_weak


/-- A primitive scaled cycle with average exponent at most two cannot have
too many phases below the ternary endpoint-separation threshold. -/
theorem scaled_cycle_period_le_of_height {ι : Type} [Fintype ι]
    (σ : Equiv.Perm ι) (a y : ι → ℕ) (d Y L : ℕ)
    (hL : 0 < L) (ha : ∀ i, 0 < a i)
    (hbudget : ∑ i, a i ≤ 2 * Fintype.card ι)
    (hedge : ∀ i, 2 ^ a i * y (σ i) = 3 * y i + d)
    (hy : Function.Injective y) (hbound : ∀ i, y i ≤ Y) (hbig : Y < 3 ^ L) :
    Fintype.card ι ≤ 8 * L * 24 ^ L :=
  card_bound_of_injective_cost_blocks_of_budget a L (pastOffset σ L) hL ha hbudget
    (past_blocks_injective_of_height σ a y d Y L hedge hy hbound hbig)

/-- Repeated complete exponent blocks in distinct rotations of an arbitrary
primitive positive word. No bound on its largest exponent is assumed. -/
theorem exists_matching_rotation_prefix (w : List ℕ) (L : ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hbudget : w.sum ≤ 2 * w.length)
    (hL : 0 < L) (hlen : L ≤ w.length)
    (hlarge : 8 * L * 24 ^ L < w.length) (hp : PrimitiveRotations w) :
    ∃ i j : Fin w.length, w.rotate i.val ≠ w.rotate j.val ∧
      (w.rotate i.val).take L = (w.rotate j.val).take L := by
  let offset : Fin L → Equiv.Perm (Fin w.length) := fun t => (finRotate w.length) ^ t.val
  have hb : ∑ i : Fin w.length, phaseExponent w i ≤ 2 * Fintype.card (Fin w.length) := by
    simpa only [sum_phaseExponent, Fintype.card_fin] using hbudget
  obtain ⟨i, j, hne, he⟩ := exists_matching_cost_blocks_of_budget (phaseExponent w) L offset
    hL (phaseExponent_pos w hpos) hb (by simpa using hlarge)
  have hentries : ∀ t < L,
      phaseExponent w ((finRotate w.length : Fin w.length → Fin w.length)^[t] i) =
      phaseExponent w ((finRotate w.length : Fin w.length → Fin w.length)^[t] j) := by
    intro t ht
    simpa only [offset, Equiv.Perm.coe_pow] using he ⟨t, ht⟩
  have hw := profileWord_eq_of_entries (finRotate w.length) (phaseExponent w) hentries
  refine ⟨i, j, fun h => hne (hp h), ?_⟩
  simpa only [profileWord_phaseExponent w L hlen] using hw

theorem primitive_general_cycle_period_le (w : List ℕ) (Y L : ℕ)
    (hd : 0 < cycleDenominator w) (hpos : ∀ a ∈ w, 0 < a)
    (hp : PrimitiveRotations w) (hbudget : w.sum ≤ 2 * w.length)
    (hL : 0 < L) (hbound : ∀ i : Fin w.length, phaseHeight w i ≤ Y)
    (hbig : Y < 3 ^ L) :
    w.length ≤ 8 * L * 24 ^ L := by
  have hb : ∑ i : Fin w.length, phaseExponent w i ≤ 2 * Fintype.card (Fin w.length) := by
    simpa only [sum_phaseExponent, Fintype.card_fin] using hbudget
  simpa only [Fintype.card_fin] using
    scaled_cycle_period_le_of_height (finRotate w.length) (phaseExponent w) (phaseHeight w)
      (cycleRoot w).den Y L hL (phaseExponent_pos w hpos) hb (phaseHeight_edge w hd)
      (phaseHeight_injective w hd hpos hp) hbound hbig

/-- In a primitive positive rational cycle, d times any upper bound on all
rotated roots is at least 3^L once the period exceeds 8*L*24^L. -/
theorem primitive_general_cycle_height_lower (w : List ℕ) (L : ℕ)
    (hd : 0 < cycleDenominator w) (hpos : ∀ a ∈ w, 0 < a)
    (hp : PrimitiveRotations w) (hbudget : w.sum ≤ 2 * w.length)
    (hL : 0 < L) (hlarge : 8 * L * 24 ^ L < w.length)
    (M : ℝ) (hM : ∀ i : Fin w.length, (phaseRoot w i : ℝ) ≤ M) :
    (3 : ℝ) ^ L ≤ ((cycleRoot w).den : ℝ) * M := by
  classical
  have hw : 0 < w.length := by omega
  let i₀ : Fin w.length := ⟨0, hw⟩
  let Y : ℕ := Finset.univ.sup (phaseHeight w)
  have hb : ∀ i, phaseHeight w i ≤ Y := fun i => Finset.le_sup (Finset.mem_univ i)
  have hlower : 3 ^ L ≤ Y := by
    by_contra! h
    have hk := primitive_general_cycle_period_le w Y L hd hpos hp hbudget hL hb h
    omega
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Fin w.length)) ⟨i₀, Finset.mem_univ i₀⟩ (phaseHeight w)
  have hscaled : ((cycleRoot w).den : ℝ) * (phaseRoot w i : ℝ) = (phaseHeight w i : ℝ) := by
    exact_mod_cast den_mul_phaseRoot w hd i
  calc
    (3 : ℝ) ^ L ≤ (Y : ℝ) := by exact_mod_cast hlower
    _ = (phaseHeight w i : ℝ) := by rw [show Y = phaseHeight w i from hmax]
    _ = ((cycleRoot w).den : ℝ) * (phaseRoot w i : ℝ) := hscaled.symm
    _ ≤ ((cycleRoot w).den : ℝ) * M := mul_le_mul_of_nonneg_left (hM i) (by positivity)

#print axioms scaled_cycle_period_le_of_height
#print axioms exists_matching_rotation_prefix
#print axioms primitive_general_cycle_period_le
#print axioms primitive_general_cycle_height_lower

end CollatzConjecture.MatchingBlocks
