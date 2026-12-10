import Collatz.Community.Ledger.OddRunHalvingLive

namespace CollatzConjecture.OddRunHalvingVisitor
open Function
open private source_positive ratio_table from Collatz.Community.Ledger.OddRunHalvingVisitor
open private gate_iff from Collatz.Community.Ledger.DelayedMixedSourceConsequences

private theorem above_cutoff {s : ℕ} (hs : 38 ≤ s) : (2:ℕ)^(s+22) ≤ 3^s := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hs
  calc
    _ = 2^60 * 2^d := by rw [show 38+d+22=60+d by omega, pow_add]
    _ ≤ 3^38 * 3^d := Nat.mul_le_mul (by decide +kernel)
      (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) d)
    _ = _ := by rw [pow_add]

private theorem factor (a b w : ℕ) : (2:ℕ)^(a+b)*w = 2^b*(2^a*w) := by
  rw [pow_add]
  ring

/-- At the designated exit, the visitor is affordable exactly up to
initial odd-run length 37. Every recognized exponent split has the same price. -/
theorem gate_at_exit_iff {s r u w t : ℕ} (wp : 0<w)
    (run : 3^s*u+1=2^(r+22)*w) (phase : 3^r*w=8571+2^104*t) :
    MixedOrbitGate.gate (2^s*u-1) (shortcutStep^[s+1] (2^s*u-1))=true ↔ s≤37 := by
  have exit : shortcutStep^[s+1] (2^s*u-1)+1=2^(r+21)*w := by
    rw [oddRunHalving_entry s r u w wp run]
    exact Nat.sub_add_cancel (Nat.mul_pos (by positivity) wp)
  have visitor_scaled : (2:ℕ)^22*(2^r*w)=3^s*u+1 := by rw [run,factor r 22 w]
  have source_scaled : (2:ℕ)^22*(2^s*u)=2^(s+22)*u := (factor s 22 u).symm
  constructor
  · intro hit
    obtain ⟨q,v,_,_,at_exit,_,_,fee⟩ := (gate_iff _ _).mp hit
    have parts := exit.symm.trans at_exit
    rw [factor r 21 w, factor q 21 v] at parts
    have same_price : (2:ℕ)^r*w=2^q*v := by
      have eq : 2097152*(2^r*w)=2097152*(2^q*v) := parts
      clear * - eq
      omega
    have fits : (2:ℕ)^r*w≤2^s*u := by
      rw [same_price]
      exact fee.trans (Nat.sub_le _ _)
    by_contra! long
    have expensive : (2:ℕ)^22*(2^s*u)<2^22*(2^r*w) := by
      rw [source_scaled,visitor_scaled]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_right u (above_cutoff (by omega)))
    exact (not_le_of_gt expensive) (Nat.mul_le_mul_left _ fits)
  · intro short
    have up := source_positive wp run
    have small : (2:ℕ)^r*w < 2^s*u := by
      have scaled : (2:ℕ)^22*(2^r*w)<2^22*(2^s*u) := by
        rw [visitor_scaled,source_scaled]
        calc
          _ < (3^s+2)*u := by rw [add_mul]; clear * - up; omega
          _ ≤ _ := Nat.mul_le_mul_right _ (ratio_table ⟨s,by omega⟩)
      by_contra! large
      exact (not_le_of_gt scaled) (Nat.mul_le_mul_left _ large)
    have positive : 1<2^r*w := by
      by_cases zero : r=0
      · subst r
        have shape : w=8571+2^104*t := by simpa only [pow_zero,one_mul] using phase
        rw [pow_zero,one_mul,shape]
        exact (by decide : 1<(8571:ℕ)).trans_le (Nat.le_add_right _ _)
      · exact (Nat.one_lt_two_pow zero).trans_le (Nat.le_mul_of_pos_right _ wp)
    exact (gate_iff _ _).mpr ⟨r,w,t,wp,exit,phase,positive,by clear * - small; omega⟩

#print axioms gate_at_exit_iff
end CollatzConjecture.OddRunHalvingVisitor
