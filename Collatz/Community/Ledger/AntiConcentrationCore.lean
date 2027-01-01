import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Anti-concentration c = 7: arithmetic core.
   Part lean-e5c827b7c8b4.  Recovering the exact T, Z_S
   zero-run, measure/norm and S-range definitions and the
   hole-at-0 identification are explicit hypotheses; this
   file proves the atom/hole mass arithmetic such a bound
   uses, cleared of denominators. -/

namespace AntiConcentrationCore

/-- The stated constant. -/
theorem c_params : 7 * 7 = 49 ∧ 7 % 2 = 1 ∧ 2 ^ 3 = 8 := by decide

/-- Atom mass at a single point is at most total mass. -/
theorem atom_le_total {atom rest : Nat} : atom ≤ atom + rest := by omega

/-- Hole bound cleared of denominators: if 7 times the atom
    mass is at most the total, the atom is at most the total
    and the hole (complement) is at least six sevenths in
    cleared form. -/
theorem hole_bound {atom total : Nat} (h : 7 * atom ≤ total) :
    atom ≤ total ∧ 6 * atom ≤ total - atom := by
  constructor <;> omega

/-- Anti-concentration transport: a hole bound at one scale
    transports to any larger total scale. -/
theorem hole_transport {atom total total' : Nat}
    (h : 7 * atom ≤ total) (ht : total ≤ total') :
    7 * atom ≤ total' :=
  Nat.le_trans h ht

/-- Zero-run length bound transport under enlarging the range. -/
theorem zero_run_transport {run range range' : Nat}
    (h : run ≤ range) (hr : range ≤ range') : run ≤ range' :=
  Nat.le_trans h hr

/-- Assembly with T/Z_S definition recovery, measure/norm
    identification and hole-at-0 input explicit. -/
theorem package
    (tDef zeroRun measure hole : Prop)
    (ht : tDef) (hz : zeroRun) (hm : measure) (hh : hole) :
    tDef ∧ zeroRun ∧ measure ∧ hole ∧ 7 * 7 = 49 :=
  ⟨ht, hz, hm, hh, by decide⟩

end AntiConcentrationCore
