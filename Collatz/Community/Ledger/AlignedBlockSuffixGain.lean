import Mathlib
import Collatz.Community.Ledger.TriplingFullHorizonBallotCensus
import Collatz.Ledger.ShortcutOddCountMoment
import Collatz.Community.Ledger.LiveAffineTrace
import Mathlib.Data.Nat.ModEq

/-! [lean-c] Stage1 for lean-74fca00539ef from n-b7df0be760: exact suffix histogram + arbitrary-suffix gain bound ONLY. Full aligned-family theorem, 73 instances, S membership, nonmeeting NOT established. -/
namespace CollatzConjecture.AlignedBlock
open Finset FullHorizonOccupancy LiveAffineTrace

theorem suffix_histogram (m a A D : ℕ) (odd : Odd D) :
    ((range (2^m)).filter fun i => shortcutOddCount m (A+D*i) = a).card =
      m.choose a := by
  let M := 2^m
  have pos : 0 < M := by dsimp [M]; positivity
  let e (i : ℕ) := (A+D*i) % M
  have inj (i j : ℕ) (hi : i < M) (hj : j < M) (he : e i = e j) : i = j := by
    have heq : Nat.ModEq M (A+D*i) (A+D*j) := he
    have cop : Nat.Coprime M D := odd.coprime_two_left.pow_left m
    have h := (Nat.ModEq.add_left_cancel' A heq).cancel_left_of_coprime cop
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using h
  let f : Fin M → Fin M := fun i => ⟨e i.val, Nat.mod_lt _ pos⟩
  have fi : Function.Injective f := by
    intro i j h
    exact Fin.ext (inj i.val j.val i.isLt j.isLt (congrArg Fin.val h))
  have onto := ((Finite.injective_iff_bijective).1 fi).2
  have count (i : ℕ) : shortcutOddCount m (e i) = shortcutOddCount m (A+D*i) :=
    shortcutOddCount_mod_pow m _
  rw [← binomial_odd_count]
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ pos),
      (count i).trans (mem_filter.mp hi).2⟩
  · intro i hi j hj he
    exact inj i j (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hj).1) he
  · intro j hj
    obtain ⟨hr, ha⟩ := mem_filter.mp hj
    obtain ⟨i, hi⟩ := onto ⟨j, mem_range.mp hr⟩
    have eq : e i.val = j := congrArg Fin.val hi
    refine ⟨i.val, mem_filter.mpr ⟨mem_range.mpr i.isLt, ?_⟩, eq⟩
    rw [← count, eq]
    exact ha

/-- A common upper bound on the normalized gain for an arbitrary suffix. -/
theorem gain_bound {a s : ℕ → ℚ} {n : ℕ} (h : Trace n a s) (i : ℕ) (hi : i ≤ n) :
    s 0 ≤ 2^i * s i ∧
    3 * s 0 * (a i / s i - a 0 / s 0) ≤ 2^i - 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have le := Nat.le_of_succ_le hi
    have lt : i < n := hi
    obtain ⟨floor', old⟩ := ih le
    have hp := h.pos i le
    have inc : 3 * s 0 * (a (i+1) / s (i+1) - a i / s i) ≤ (2:ℚ)^i := by
      rcases h.step i lt with ⟨ha,hs⟩ | ⟨ha,hs⟩
      · have same : a i / 2 / (s i / 2) = a i / s i := by field_simp
        rw [ha, hs, same, sub_self, mul_zero]
        positivity
      · have gain : (3*a i+1)/2 / (3*s i/2) - a i/s i = 1/(3*s i) := by
          field_simp
          <;> ring
        rw [ha, hs, gain]
        field_simp
        <;> linarith
    constructor
    · rw [pow_succ]
      rcases h.step i lt with ⟨_,hs⟩ | ⟨_,hs⟩ <;> rw [hs] <;>
        nlinarith [mul_pos (by positivity : (0:ℚ) < 2^i) hp]
    · rw [pow_succ]
      linarith

end CollatzConjecture.AlignedBlock
