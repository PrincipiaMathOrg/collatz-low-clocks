import Collatz.Community.Ledger.BinaryAlphabetCycles
import Collatz.Community.Ledger.PeriodicStateConvergence

/-!
# Primitive representatives of actual integral cycle words

Repeated rotations give proper closed prefixes with the same realized integer
root. Length descent supplies distinct rotations and an exact primitive criterion
for the full no-cycle target. All rotated phases retain their actual orbit paths.
-/

namespace CollatzConjecture.PrimitiveCycleReduction

open BinaryAlphabet

theorem period_of_equal_rotations (w : List ℕ) (i j : ℕ)
    (hij : i < j) (hj : j < w.length) (he : w.rotate i = w.rotate j) :
    ∃ p : ℕ, 0 < p ∧ p < w.length ∧ w.rotate p = w := by
  have hd : j - i < w.length := by omega
  have hh := congrArg (fun v : List ℕ => v.rotate (w.length - i)) he
  simp only [List.rotate_rotate] at hh
  have hl : i + (w.length - i) = w.length := by omega
  have hr : j + (w.length - i) = w.length + (j - i) := by omega
  rw [hl, hr, List.rotate_length] at hh
  have hm : (w.length + (j - i)) % w.length = j - i := by
    simp [Nat.mod_eq_of_lt hd]
  have hmod := List.rotate_mod w (w.length + (j - i))
  rw [hm] at hmod
  exact ⟨j - i, by omega, hd, hmod.trans hh.symm⟩

theorem period_of_not_primitive (w : List ℕ) (hp : ¬PrimitiveRotations w) :
    ∃ p : ℕ, 0 < p ∧ p < w.length ∧ w.rotate p = w := by
  classical
  unfold PrimitiveRotations Function.Injective at hp
  push Not at hp
  obtain ⟨i, j, he, hne⟩ := hp
  have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hv with hij | hji
  · exact period_of_equal_rotations w i.val j.val hij j.isLt he
  · exact period_of_equal_rotations w j.val i.val hji i.isLt he.symm

theorem closed_prefix_of_rotation (w : List ℕ) (p : ℕ) (hp : p < w.length)
    (hrot : w.rotate p = w) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) :
    AffineWord (w.take p) (cycleValue w) (cycleValue w) := by
  have hsplit : w.take p ++ w.drop p = w := List.take_append_drop p w
  have hback : w.drop p ++ w.take p = w := by
    simpa only [List.rotate_eq_drop_append_take_mod, Nat.mod_eq_of_lt hp] using hrot
  have h := affineWord_prefix_of_integral_root (w.take p) (w.drop p)
    (by simpa only [hsplit] using hd) (by simpa only [hsplit] using hi)
  simpa only [hsplit, hback] using h

theorem shorter_integral_word (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hp : ¬PrimitiveRotations w) :
    ∃ u : List ℕ, u ≠ [] ∧ u.length < w.length ∧ (∀ a ∈ u, 0 < a) ∧
      0 < cycleDenominator u ∧ (cycleRoot u).den = 1 ∧ cycleRoot u = cycleRoot w := by
  obtain ⟨p, hp0, hpk, hrot⟩ := period_of_not_primitive w hp
  have hlen : (w.take p).length = p := by
    simp [List.length_take, Nat.min_eq_left hpk.le]
  have hne : w.take p ≠ [] := by
    intro he
    have hh := congrArg List.length he
    simp only [hlen, List.length_nil] at hh
    omega
  have hclosed := closed_prefix_of_rotation w p hpk hrot hd hi
  have hdu := cycleDenominator_pos_of_affineWord hne hclosed
  have hroot : cycleRoot (w.take p) = cycleRoot w :=
    (cycleRoot_of_affineWord hne hclosed).trans (cycleRoot_eq_cycleValue hd hi).symm
  refine ⟨w.take p, hne, by omega, ?_, hdu, ?_, hroot⟩
  · intro a ha
    exact hpos a (List.mem_of_mem_take ha)
  · rw [hroot]
    exact hi

theorem exists_primitive_representative (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) :
    ∃ u : List ℕ, u ≠ [] ∧ u.length ≤ w.length ∧ (∀ a ∈ u, 0 < a) ∧
      PrimitiveRotations u ∧ 0 < cycleDenominator u ∧ (cycleRoot u).den = 1 ∧
      cycleRoot u = cycleRoot w := by
  classical
  have hall (n : ℕ) : ∀ w : List ℕ, w.length = n →
      (∀ a ∈ w, 0 < a) → 0 < cycleDenominator w → (cycleRoot w).den = 1 →
      ∃ u : List ℕ, u ≠ [] ∧ u.length ≤ n ∧ (∀ a ∈ u, 0 < a) ∧
        PrimitiveRotations u ∧ 0 < cycleDenominator u ∧ (cycleRoot u).den = 1 ∧
        cycleRoot u = cycleRoot w := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hlen hpos hd hi
      by_cases hp : PrimitiveRotations w
      · have hw : w ≠ [] := by rintro rfl; simp [cycleDenominator] at hd
        exact ⟨w, hw, by omega, hpos, hp, hd, hi, rfl⟩
      · obtain ⟨u, hu, hult, hupos, hud, hui, hur⟩ := shorter_integral_word w hpos hd hi hp
        obtain ⟨v, hv, hvlen, hvpos, hvp, hvd, hvi, hvr⟩ :=
          ih u.length (by omega) u rfl hupos hud hui
        exact ⟨v, hv, by omega, hvpos, hvp, hvd, hvi, hvr.trans hur⟩
  exact hall w.length w rfl hpos hd hi

def PrimitiveExclusion : Prop :=
  ∀ w : List ℕ, w ≠ [] → (∀ a ∈ w, 0 < a) → PrimitiveRotations w →
    0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1

theorem integral_exclusion_of_primitive (h : PrimitiveExclusion) :
    IntegralCycleWordExclusion := by
  intro w _ hpos hd hi
  obtain ⟨u, hu, _, hupos, hup, hud, hui, hur⟩ :=
    exists_primitive_representative w hpos hd hi
  exact hur.symm.trans (h u hu hupos hup hud hui)

theorem primitive_exclusion_iff_noNontrivialCycle :
    PrimitiveExclusion ↔ NoNontrivialCycle := by
  constructor
  · intro h
    exact noNontrivialCycle_of_integralCycleWordExclusion (integral_exclusion_of_primitive h)
  · intro h w hw hpos _ hd hi
    exact (integralCycleWordExclusion_iff_noNontrivialCycle.mpr h) w hw hpos hd hi

#print axioms period_of_equal_rotations
#print axioms closed_prefix_of_rotation
#print axioms shorter_integral_word
#print axioms exists_primitive_representative
#print axioms primitive_exclusion_iff_noNontrivialCycle


theorem iterate_to_rotation (w : List ℕ) (n : ℕ) (hn : n < w.length)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) :
    collatzStep^[(w.take n).length + (w.take n).sum] (cycleValue w) =
      cycleValue (w.rotate n) := by
  have hsplit : w.take n ++ w.drop n = w := List.take_append_drop n w
  have hrot : w.drop n ++ w.take n = w.rotate n := by
    symm
    rw [List.rotate_eq_drop_append_take_mod, Nat.mod_eq_of_lt hn]
  have h := affineWord_prefix_of_integral_root (w.take n) (w.drop n)
    (by simpa only [hsplit] using hd) (by simpa only [hsplit] using hi)
  have ht := iterate_of_affineWord h (fun a ha => hpos a (List.mem_of_mem_take ha))
  simpa only [hsplit, hrot] using ht

theorem not_reachesOne_rotate (w : List ℕ) (n : ℕ) (hn : n < w.length)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1) :
    ¬ReachesOne (cycleValue (w.rotate n)) := by
  intro hreach
  have hp := iterate_to_rotation w n hn hpos hd hi
  have hb : ReachesOne (cycleValue w) := by
    apply (reachesOne_iff_iterate ((w.take n).length + (w.take n).sum) (cycleValue w)).mp
    rwa [hp]
  exact hne (PeriodicStateConvergence.cycleRoot_eq_one_of_reachesOne_cycleValue hpos hd hi hb)

theorem phaseHeight_eq_cycleValue_rotate (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (i : Fin w.length) :
    phaseHeight w i = cycleValue (w.rotate i.val) := by
  have hdr : 0 < cycleDenominator (w.rotate i.val) := by
    rwa [cycleDenominator_list_rotate]
  have hir : (cycleRoot (w.rotate i.val)).den = 1 := by
    rw [cycleRoot_den_list_rotate w i.val hd]
    exact hi
  have h := den_mul_phaseRoot w hd i
  simp only [hi, Nat.cast_one, one_mul, phaseRoot] at h
  rw [cycleRoot_eq_cycleValue hdr hir] at h
  exact_mod_cast h.symm

theorem phaseHeight_not_even (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (i : Fin w.length) :
    ¬Even (phaseHeight w i) := by
  rw [phaseHeight_eq_cycleValue_rotate w hd hi i]
  apply cycleValue_not_even
  · rwa [cycleDenominator_list_rotate]
  · rw [cycleRoot_den_list_rotate w i.val hd]
    exact hi
  · intro a ha
    exact hpos a (List.mem_rotate.mp ha)

#print axioms iterate_to_rotation
#print axioms not_reachesOne_rotate
#print axioms phaseHeight_eq_cycleValue_rotate
#print axioms phaseHeight_not_even

end CollatzConjecture.PrimitiveCycleReduction
