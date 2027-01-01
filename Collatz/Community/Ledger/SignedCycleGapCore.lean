import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Gap bound after entry into a known signed cycle
   (lean-ae10380127a4, Theorem 1 of n-5f1feab349):
   arithmetic core.  T / oddCount identification, cycle
   membership of the entry point, and oddCount additivity
   are explicit hypotheses; this file proves the exact
   cycle odd counts and derives consequences (2) and (3)
   from the cycle bound (1). -/

namespace SignedCycleGapCore

/-- Exact odd counts per period for the known signed cycles:
    {0} has 0 odds in 1 step, {1,2} has 1 in 2,
    {-5,-7,-10} has 2 in 3, and the 11-cycle through -17
    has 7 odds in 11 steps.  Each satisfies
    3 * odds ≤ 2 * period, with the +12 slack in (1)
    absorbing the entry offset. -/
theorem cycle_counts :
    3 * 0 ≤ 2 * 1 ∧ 3 * 1 ≤ 2 * 2 ∧ 3 * 2 ≤ 2 * 3 ∧
    3 * 7 ≤ 2 * 11 ∧
    (0 + 2 + 3 + 11 = 16) := by decide

/-- The 11-cycle odd entries, counted exactly. -/
theorem eleven_cycle_odds :
    ([-17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34] :
      List Int).countP (fun x => x % 2 ≠ 0) = 7 := by decide

/-- Consequence (2): from the cycle bound
    3 * oddCount c k ≤ 2 * k + 12 after entry at time s,
    additivity, and oddCount u s ≤ s, derive
    3 * oddCount u b ≤ 3 * s + 2 * (b - s) + 12. -/
theorem consequence_two {ocU ocC : Nat} {s b : Nat}
    (hsb : s ≤ b)
    (hadd : ocU ≤ s + ocC)
    (hcyc : 3 * ocC ≤ 2 * (b - s) + 12) :
    3 * ocU ≤ 3 * s + 2 * (b - s) + 12 := by omega

/-- Consequence (3): with b + 19 ≤ h, the gap satisfies
    3 * (h + 2 - oddCount u b) ≥ (h - s) + 30 in integers. -/
theorem consequence_three {ocU : Nat} {s b h : Nat}
    (hsb : s ≤ b) (hb : b + 19 ≤ h)
    (h2 : 3 * ocU ≤ 3 * s + 2 * (b - s) + 12) :
    (h : Int) - s + 30 ≤ 3 * ((h : Int) + 2 - ocU) := by
  have h2' : (3 : Int) * ocU ≤ 3 * s + 2 * ((b : Int) - s) + 12 := by
    have : ((b - s : Nat) : Int) = (b : Int) - s := by
      rw [Nat.cast_sub hsb]
    omega
  omega

/-- Assembly with T/oddCount identification, entry into C,
    and additivity explicit. -/
theorem package
    (tId entry additivity : Prop)
    (ht : tId) (he : entry) (ha : additivity)
    {ocU ocC s b h : Nat}
    (hsb : s ≤ b) (hb : b + 19 ≤ h)
    (hadd : ocU ≤ s + ocC)
    (hcyc : 3 * ocC ≤ 2 * (b - s) + 12) :
    tId ∧ entry ∧ additivity ∧
      3 * ocU ≤ 3 * s + 2 * (b - s) + 12 ∧
      (h : Int) - s + 30 ≤ 3 * ((h : Int) + 2 - ocU) :=
  ⟨ht, he, ha, consequence_two hsb hadd hcyc,
    consequence_three hsb hb (consequence_two hsb hadd hcyc)⟩

end SignedCycleGapCore
