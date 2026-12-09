import Collatz.Community.Ledger.CyclicReciprocalBudget
import Collatz.Community.Ledger.PrimitiveShortcutCycle
import Collatz.Community.Ledger.CycleHeightGap
import Collatz.Community.Ledger.PrimitiveCycleReduction

/-!
# Period-independent normalization of actual primitive integral cycles

The actual shortcut packets and quarter-defect estimate are imported unchanged
from PrimitiveShortcutCycle (the collaborating individual-norms author).
CyclicReciprocalBudget supplies the closed-set parity-tail estimate. Together
they give twenty possible total exponent sums at every primitive period with
no external assumption, and a unique sum under the existing finite verification
range. Repetitions are treated by the accepted primitive reduction.

These constraints do not exclude a cycle at its remaining first sum. They
support the existing Cycle Arithmetic obligation; no new proof route is added.
-/

namespace CollatzConjecture.AllPeriodCycleNormalization
open BinaryAlphabet Function

/-- A logarithmic defect below one halving determines the upper sum at
every period. No period ceiling or approximation certificate is present. -/
theorem exponent_le_firstSum {k s : ℕ}
    (h : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3<Real.log 2) :
    s ≤ CycleHeightGap.firstSum k := by
  by_cases hs : s=0
  · subst s;exact Nat.zero_le _
  have hs1 : 1 ≤ s := by omega
  have hcast : ((s-1:ℕ):ℝ)=(s:ℝ)-1 := by rw [Nat.cast_sub hs1,Nat.cast_one]
  have hp : (2:ℕ)^(s-1) ≤ 3^k := by
    by_contra! hg
    have hr : (3:ℝ)^k ≤ (2:ℝ)^(s-1) := by exact_mod_cast hg.le
    have hl := Real.log_le_log (by positivity : (0:ℝ)<3^k) hr
    rw [Real.log_pow,Real.log_pow,hcast] at hl
    nlinarith only [h,hl]
  have hl : s-1 ≤ Nat.log2 (3^k) :=
    (Nat.le_log2 (by positivity : (3:ℕ)^k≠0)).mpr hp
  unfold CycleHeightGap.firstSum
  omega

theorem exponent_eq_firstSum {k s : ℕ}
    (hd : (3:ℕ)^k<2^s)
    (h : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3<Real.log 2) :
    s=CycleHeightGap.firstSum k :=
  Nat.le_antisymm (exponent_le_firstSum h)
    (CycleHeightGap.firstSum_le_of_denominator_positive hd)

/-- Closing from a higher state gives a nonnegative suffix defect. -/
theorem suffix_defect_nonneg {v : List ℕ} {x y : ℕ}
    (hx : 0<x) (hxy : x ≤ y) (hv : AffineWord v y x) :
    0 ≤ (v.sum:ℝ)*Real.log 2-(v.length:ℝ)*Real.log 3 := by
  have hf := affineWord_formula hv
  have hm : 3^v.length*x ≤ 2^v.sum*x := by
    calc
      _ ≤ 3^v.length*y := Nat.mul_le_mul_left _ hxy
      _ ≤ 3^v.length*y+wordNumerator v := Nat.le_add_right _ _
      _=_ := hf.symm
  have hp : (3:ℕ)^v.length ≤ 2^v.sum := Nat.le_of_mul_le_mul_right hm hx
  have hl := Real.log_le_log (by positivity : (0:ℝ)<3^v.length)
    (show (3:ℝ)^v.length ≤ 2^v.sum by exact_mod_cast hp)
  rw [Real.log_pow,Real.log_pow] at hl
  linarith

/-- At a minimum-anchored return every proper prefix lies below the first
admissible halving count. The statement allows positive prefix defects. -/
theorem minimum_prefix_bound (w : List ℕ)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hmin : ∀ j<w.length,cycleValue w ≤ cycleValue (w.rotate j))
    (hgap : (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3<Real.log 2)
    (j : ℕ) (hj : j ≤ w.length) :
    (w.take j).sum ≤ CycleHeightGap.firstSum j := by
  apply exponent_le_firstSum
  by_cases hj' : j=w.length
  · subst j
    simpa using hgap
  have hjlt : j<w.length := by omega
  have hr : w.drop j++w.take j=w.rotate j := by
    rw [List.rotate_eq_drop_append_take_mod,Nat.mod_eq_of_lt hjlt]
  have hs : w.take j++w.drop j=w := List.take_append_drop j w
  have hdr : 0<cycleDenominator (w.drop j++w.take j) := by
    rw [hr,cycleDenominator_list_rotate]
    exact hd
  have hir : (cycleRoot (w.drop j++w.take j)).den=1 := by
    rw [hr,cycleRoot_den_list_rotate w j hd]
    exact hi
  have hp := affineWord_prefix_of_integral_root (w.drop j) (w.take j) hdr hir
  rw [hr,hs] at hp
  have hnonneg := suffix_defect_nonneg (cycleValue_pos hd hi) (hmin j hjlt) hp
  have hsum : (w.take j).sum+(w.drop j).sum=w.sum := by rw [←List.sum_append,hs]
  have hlen : j+(w.drop j).length=w.length := by simp [List.length_drop];omega
  have htake : (w.take j).length=j := by simp [List.length_take,Nat.min_eq_left hj]
  have hsr : ((w.take j).sum:ℝ)+(w.drop j).sum=w.sum := by exact_mod_cast hsum
  have hlr : (j:ℝ)+(w.drop j).length=w.length := by exact_mod_cast hlen
  rw [←hsr,←hlr] at hgap
  nlinarith only [hgap,hnonneg]

theorem exponent_le_firstSum_add {k s N : ℕ}
    (h : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3<((N:ℝ)+1)*Real.log 2) :
    s ≤ CycleHeightGap.firstSum k+N := by
  by_cases hs : s ≤ N
  · omega
  have hsN : N ≤ s := by omega
  have hcast : ((s-N:ℕ):ℝ)=(s:ℝ)-N := by rw [Nat.cast_sub hsN]
  have hgap : ((s-N:ℕ):ℝ)*Real.log 2-(k:ℝ)*Real.log 3<Real.log 2 := by
    rw [hcast]
    nlinarith only [h]
  have hh := exponent_le_firstSum hgap
  omega

/-- No finite-convergence premise: every primitive integral cycle has
a uniformly bounded logarithmic defect, regardless of its period. -/
theorem primitive_defect_lt_twenty_halvings (w : List ℕ)
    (ha : ∀ a∈w,0<a) (hp : PrimitiveRotations w)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) :
    (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3<20*Real.log 2 := by
  obtain ⟨S,hpos,hclosed,hinj,_,hdef⟩ :=
    PrimitiveShortcutCycle.exists_finite_cycle w ha hp hd hi
  have hb := CycleOccupation.reciprocal_sum_lt_fifty_four hpos hclosed hinj
  have hlog : (27/2:ℝ)<20*Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith

/-- At most twenty halving totals remain at any primitive odd period. This
is an unconditional all-period statement, including coprime shapes. -/
theorem primitive_twenty_sum_strip (w : List ℕ)
    (ha : ∀ a∈w,0<a) (hp : PrimitiveRotations w)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) :
    CycleHeightGap.firstSum w.length ≤ w.sum ∧
      w.sum ≤ CycleHeightGap.firstSum w.length+19 := by
  constructor
  · exact CycleHeightGap.firstSum_le_of_denominator_positive (by exact_mod_cast sub_pos.mp hd)
  · apply exponent_le_firstSum_add (N:=19)
    convert primitive_defect_lt_twenty_halvings w ha hp hd hi using 1; norm_num

/-- With the inherited physical floor the period-independent strip narrows
to less than one halving. No period, alphabet or shape ceiling is present. -/
theorem primitive_defect_lt_three_fifths (w : List ℕ)
    (ha : ∀ a∈w,0<a) (hp : PrimitiveRotations w)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hfloor : ∀ i : Fin w.length,2^69 ≤ phaseHeight w i) :
    (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3<3/5 := by
  obtain ⟨S,hpos,hclosed,hinj,hfloorS,hdef⟩ :=
    PrimitiveShortcutCycle.exists_finite_cycle w ha hp hd hi
  have hb := CycleOccupation.reciprocal_sum_lt_twelve_fifths hpos hclosed hinj (hfloorS _ hfloor)
  linarith

/-- The only verification input is strictly below B; it is not silently
changed to an inclusive cutoff. The required B is smaller than the already
used Hercher verification range 704*2^60. -/
theorem primitive_defect_lt_three_fifths_of_verified_below {B : ℕ}
    (hB : 2^69 ≤ B) (verified : ∀ n : ℕ,0<n→n<B→ReachesOne n)
    (w : List ℕ) (ha : ∀ a∈w,0<a) (hp : PrimitiveRotations w)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1) :
    (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3<3/5 := by
  apply primitive_defect_lt_three_fifths w ha hp hd hi
  intro i
  by_contra! hlow
  have hr : ReachesOne (phaseHeight w i) :=
    verified _ (phaseHeight_pos w hd i) (hlow.trans_le hB)
  rw [PrimitiveCycleReduction.phaseHeight_eq_cycleValue_rotate w hd hi i] at hr
  exact PrimitiveCycleReduction.not_reachesOne_rotate w i.val i.isLt ha hd hi hne hr

/-- The total halving count is the first admissible one at EVERY primitive
period, conditional only on the stated existing finite convergence input. -/
theorem primitive_sum_eq_firstSum_of_verified_below {B : ℕ}
    (hB : 2^69 ≤ B) (verified : ∀ n : ℕ,0<n→n<B→ReachesOne n)
    (w : List ℕ) (ha : ∀ a∈w,0<a) (hp : PrimitiveRotations w)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1) :
    w.sum=CycleHeightGap.firstSum w.length := by
  apply exponent_eq_firstSum (by exact_mod_cast sub_pos.mp hd)
  have hh := primitive_defect_lt_three_fifths_of_verified_below hB verified w ha hp hd hi hne
  linarith [Real.log_two_gt_d9]

/-- Same verification convention as HercherFloor.ninety_two_of_verified_below. -/
theorem primitive_sum_eq_firstSum_at_published_floor
    (verified : ∀ n : ℕ,0<n→n<704*2^60→ReachesOne n)
    (w : List ℕ) (ha : ∀ a∈w,0<a) (hp : PrimitiveRotations w)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1) :
    w.sum=CycleHeightGap.firstSum w.length :=
  primitive_sum_eq_firstSum_of_verified_below (by norm_num) verified w ha hp hd hi hne

/-- The remaining root-one conclusion is discharged for every primitive
word whose total exceeds the first sum, at arbitrary periods. -/
theorem root_eq_one_of_nonfirst_sum {B : ℕ}
    (hB : 2^69 ≤ B) (verified : ∀ n : ℕ,0<n→n<B→ReachesOne n)
    (w : List ℕ) (ha : ∀ a∈w,0<a) (hp : PrimitiveRotations w)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hs : w.sum≠CycleHeightGap.firstSum w.length) : cycleRoot w=1 := by
  by_contra hne
  exact hs (primitive_sum_eq_firstSum_of_verified_below hB verified w ha hp hd hi hne)

/-- The native minimum-anchored first-return search gets the same bound
at every prefix, under the same finite verification input. -/
theorem minimum_prefix_bound_of_verified_below {B : ℕ}
    (hB : 2^69 ≤ B) (verified : ∀ n : ℕ,0<n→n<B→ReachesOne n)
    (w : List ℕ) (ha : ∀ a∈w,0<a) (hp : PrimitiveRotations w)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (hmin : ∀ j<w.length,cycleValue w ≤ cycleValue (w.rotate j))
    (j : ℕ) (hj : j ≤ w.length) : (w.take j).sum ≤ CycleHeightGap.firstSum j := by
  apply minimum_prefix_bound w hd hi hmin ?_ j hj
  have hh := primitive_defect_lt_three_fifths_of_verified_below hB verified w ha hp hd hi hne
  linarith [Real.log_two_gt_d9]

/-- An arbitrary repeated integral cycle reduces to a primitive
representative in the uniform twenty-value strip, preserving its root. -/
theorem exists_primitive_in_twenty_sum_strip (w : List ℕ)
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) :
    ∃ u : List ℕ,u≠[] ∧ u.length ≤ w.length ∧ (∀ a∈u,0<a) ∧
      PrimitiveRotations u ∧ 0<cycleDenominator u ∧ (cycleRoot u).den=1 ∧
      cycleRoot u=cycleRoot w ∧ CycleHeightGap.firstSum u.length ≤ u.sum ∧
      u.sum ≤ CycleHeightGap.firstSum u.length+19 := by
  obtain ⟨u,hu,hlen,hua,hup,hud,hui,hr⟩ :=
    PrimitiveCycleReduction.exists_primitive_representative w ha hd hi
  obtain ⟨hl,hh⟩ := primitive_twenty_sum_strip u hua hup hud hui
  exact ⟨u,hu,hlen,hua,hup,hud,hui,hr,hl,hh⟩

/-- The actual primitive reduction keeps all repeated words in scope; the
unique exponent sum is required on the representative, not on its powers. -/
theorem exists_primitive_at_first_sum {B : ℕ}
    (hB : 2^69 ≤ B) (verified : ∀ n : ℕ,0<n→n<B→ReachesOne n)
    (w : List ℕ) (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1) :
    ∃ u : List ℕ,u≠[] ∧ u.length ≤ w.length ∧ (∀ a∈u,0<a) ∧
      PrimitiveRotations u ∧ 0<cycleDenominator u ∧ (cycleRoot u).den=1 ∧
      cycleRoot u=cycleRoot w ∧ u.sum=CycleHeightGap.firstSum u.length := by
  obtain ⟨u,hu,hlen,hua,hup,hud,hui,hr⟩ :=
    PrimitiveCycleReduction.exists_primitive_representative w ha hd hi
  have hun : cycleRoot u≠1 := by rwa [hr]
  exact ⟨u,hu,hlen,hua,hup,hud,hui,hr,
    primitive_sum_eq_firstSum_of_verified_below hB verified u hua hup hud hui hun⟩

end CollatzConjecture.AllPeriodCycleNormalization
