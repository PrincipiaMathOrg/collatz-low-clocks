import Collatz.Community.Ledger.OriginalRowZeroChartComposition

/-! All three labels of the two-contact primitive family avoid the seven previously
translated parent charts. The outer label is distinguished modulo 7776, and the
middle and inner labels are distinguished modulo 512. -/
namespace CollatzConjecture.OriginalPrimitiveThreeOutside

open OriginalRowZeroDistinctDefects (Branch chart)
open OriginalPrimitiveTwoContacts (B C D)
open private line from Collatz.Community.Ledger.OriginalRowZeroChartComposition

private theorem old (j : Branch) (w : ℕ) :
    (chart j).B w % 7776 ≠ 6346 ∧ (chart j).B w % 512 ≠ 26 := by
  have check : 124416 ∣ (chart j).bp ∧
      (chart j).b % 7776 ≠ 6346 ∧ (chart j).b % 512 ≠ 26 := by
    cases j <;> decide +kernel
  have full := (line (chart j).b (chart j).bp w).of_dvd check.1
  have mixed : (chart j).B w % 7776 = (chart j).b % 7776 :=
    full.of_dvd (by decide : 7776 ∣ 124416)
  have binary : (chart j).B w % 512 = (chart j).b % 512 :=
    full.of_dvd (by decide : 512 ∣ 124416)
  simpa only [mixed,binary] using check.2

theorem residues (v : ℕ) : B v % 7776 = 6346 ∧ C v % 512 = 26 ∧ D v % 512 = 26 := by
  change (632988715690+(2^45*3^16)*v)%7776 = 6346 ∧
    (592757608474+(2^56*3^9)*v)%512 = 26 ∧ (555083485210+(2^67*9)*v)%512 = 26
  norm_num
  omega

private theorem different {x y m r : ℕ} (div : m ∣ 124416)
    (label : x%m = r) (absent : y%m ≠ r) : ¬ x ≡ y [MOD 124416] := by
  intro h
  have at_m : x%m = y%m := h.of_dvd div
  exact absent (at_m.symm.trans label)

/-- One common modulus separates every label of every new chain from every old
parent label, for independent parameters on the two rays. -/
theorem separated (v : ℕ) (j : Branch) (w : ℕ) :
    (¬ B v ≡ (chart j).B w [MOD 124416]) ∧
    (¬ C v ≡ (chart j).B w [MOD 124416]) ∧
    (¬ D v ≡ (chart j).B w [MOD 124416]) := by
  obtain ⟨b,c,d⟩ := residues v
  obtain ⟨mixed,binary⟩ := old j w
  exact ⟨different (by decide) b mixed, different (by decide) c binary,
    different (by decide) d binary⟩

/-- The larger parent, middle parent and terminal child all lie outside every
one of the seven old parent charts. -/
theorem outside (v : ℕ) (j : Branch) (w : ℕ) :
    B v ≠ (chart j).B w ∧ C v ≠ (chart j).B w ∧ D v ≠ (chart j).B w := by
  obtain ⟨b,c,d⟩ := separated v j w
  exact ⟨fun eqn => b (congrArg (·%124416) eqn),
    fun eqn => c (congrArg (·%124416) eqn), fun eqn => d (congrArg (·%124416) eqn)⟩

#print axioms outside
end CollatzConjecture.OriginalPrimitiveThreeOutside
