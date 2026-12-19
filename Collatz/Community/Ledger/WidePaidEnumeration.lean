import Mathlib
import Collatz.Community.Ledger.WidePaidProgression

/-! Enumerate every cofactor in the two CRT classes over the complete wide dyadic interval. -/
namespace CollatzConjecture.WidePaidEnumeration
open WidePaidProgression
open private count_bound from Collatz.Community.Ledger.WidePaidProgression

noncomputable def first (m : ℕ) : ℕ := Classical.choose (first_phase m)
def upper (m : ℕ) : ℕ := 2^(250*m+1)
noncomputable def term (m t : ℕ) : ℕ := first m + modulus m*t
noncomputable def count (m : ℕ) : ℕ := (upper m - 1 - first m) / modulus m + 1

theorem first_spec (m : ℕ) : firstBound m ≤ first m ∧
    first m < firstBound m + modulus m ∧ Phase m (first m) :=
  Classical.choose_spec (first_phase m)

private theorem modpos (m : ℕ) : 0 < modulus m := by unfold modulus; positivity

private theorem phase_congr {m w z : ℕ} (pw : Phase m w) (pz : Phase m z) :
    w ≡ z [MOD modulus m] := by
  have a := Nat.ModEq.cancel_left_of_coprime
    ((by decide : Nat.Coprime (2^104) 3).pow_right (1000*m-21)) (pw.1.trans pz.1.symm)
  have co : Nat.Coprime (3^(10*m+4)) (2^(1000*m+6)) := (by decide : Nat.Coprime 3 2).pow ..
  have b := Nat.ModEq.cancel_left_of_coprime co (pw.2.trans pz.2.symm)
  exact (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 2 3).pow ..)).mp ⟨a,b⟩

private theorem upper_eq (m : ℕ) : upper m = 2 * firstBound m := by
  simp [upper, firstBound, pow_succ, Nat.mul_comm]

private theorem first_lt {m : ℕ} (hm : 4 ≤ m) : first m < upper m := by
  have enough := (Nat.le_mul_of_pos_right (modulus m) (by positivity : 0 < (2:ℕ)^(200*m))).trans (count_bound hm)
  have base := (first_spec m).2.1
  rw [upper_eq]
  omega

theorem term_lt_iff {m t : ℕ} (hm : 4 ≤ m) : term m t < upper m ↔ t < count m := by
  have start := first_lt hm
  unfold term count
  rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (modpos m), Nat.mul_comm t (modulus m)]
  omega

/-- Each cofactor in the entire interval occurs, and the index runs over consecutive integers. -/
theorem member_iff {m w : ℕ} (hm : 4 ≤ m) :
    firstBound m ≤ w ∧ w < upper m ∧ Phase m w ↔
      ∃ t < count m, w = term m t := by
  have spec := first_spec m
  constructor
  · rintro ⟨lo, hi, pw⟩
    have cg := phase_congr spec.2.2 pw
    have base : first m ≤ w := by
      by_contra! small
      have divisor := (Nat.modEq_iff_dvd' small.le).mp cg.symm
      have gap := Nat.le_of_dvd (show 0 < first m - w by omega) divisor
      omega
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' base).mp cg
    have eqn : w = term m t := by unfold term; omega
    exact ⟨t, (term_lt_iff hm).mp (eqn ▸ hi), eqn⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨spec.1.trans (Nat.le_add_right ..), (term_lt_iff hm).mpr ht, phase_add spec.2.2 t⟩

/-- The count is the length of the full interval of indices. -/
theorem count_lower {m : ℕ} (hm : 4 ≤ m) : 2^(200*m) ≤ count m := by
  by_contra! small
  have room := (Nat.mul_le_mul_left (modulus m) (Nat.succ_le_of_lt small)).trans (count_bound hm)
  rw [Nat.mul_succ] at room
  have start := (first_spec m).2.1
  have extra : term m (count m) < upper m := by unfold term; rw [upper_eq]; omega
  exact (Nat.lt_irrefl _) ((term_lt_iff hm).mp extra)

theorem parent_at {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    parent m (term m t) = parent m (first m) + stride m*t :=
  parent_shift hm (first_spec m).2.2 t

theorem distinct_parents {m : ℕ} (hm : 1 ≤ m) : Function.Injective (fun t => parent m (term m t)) := by
  intro i j eqn
  change parent m (term m i) = parent m (term m j) at eqn
  rw [parent_at hm, parent_at hm] at eqn
  exact Nat.eq_of_mul_eq_mul_left (by unfold stride; positivity) (Nat.add_left_cancel eqn)

/-- Every parent in the progression grows beyond the free parameter. -/
theorem parent_gt_parameter {m : ℕ} (hm : 1 ≤ m) (t : ℕ) : m < parent m (term m t) := by
  have hl := (first_spec m).1
  have wp : 0 < term m t := by
    have pos : 0 < firstBound m := by unfold firstBound; positivity
    unfold term
    omega
  have addr := (address hm (phase_add (first_spec m).2.2 t)).1
  change 2^(1000*m)*term m t = 77+2187*index m (term m t) at addr
  have spread := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show m+12 ≤ 1000*m by omega)).trans (Nat.le_mul_of_pos_right _ wp)
  rw [pow_add, show (2:ℕ)^12=4096 by decide, addr] at spread
  have growth : m < 2^m := Nat.lt_two_pow_self
  unfold parent
  omega

/-- A common clock bound for all the actual parents with indices below the full count. -/
theorem clock_bound {m t : ℕ} (hm : 4 ≤ m) (ht : t < count m) :
    (parent m (term m t)).log2 + 1 ≤ 1250*m+1 := by
  obtain ⟨_,bound,phase⟩ := (member_iff hm).mpr ⟨t,ht,rfl⟩
  have growth := Nat.mul_lt_mul_of_pos_left bound (by positivity : 0 < (2:ℕ)^(1000*m))
  unfold upper at growth
  rw [← pow_add, (address (by omega : 1 ≤ m) phase).1] at growth
  have boundB : parent m (term m t) < 2^(1000*m+(250*m+1)) := by unfold parent; omega
  have logB := (Nat.log2_lt (by unfold parent; omega)).mpr boundB
  omega

#print axioms clock_bound
#print axioms member_iff
#print axioms count_lower
#print axioms distinct_parents
#print axioms parent_gt_parameter

end CollatzConjecture.WidePaidEnumeration
