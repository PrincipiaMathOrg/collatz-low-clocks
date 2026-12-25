import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Physical Shield / selected DAG support: arithmetic core.
   Part lean-223522f03c12.  The 11731 gates, 4186 leaves,
   Used inclusion and shape classification identification
   are explicit hypotheses; this file proves the exact
   divisibility-residue arithmetic for the lower/upper
   hard-cylinder conditions. -/

namespace PhysicalShieldDagCore

/-- Exact counts. -/
theorem counts : 11731 + 4186 = 15917 ∧ 32 + 43 = 75 ∧
    2 ^ 18 = 262144 ∧ 2 ^ 27 = 134217728 := by decide

/-- Lower condition base residue: q = 205328 makes
    112 + 729q divisible by 2^18, exactly. -/
theorem lower_base : 112 + 729 * 205328 = 571 * 262144 := by decide

/-- Upper condition base residue: q = 93447124 makes
    940 + 6561q divisible by 2^27, exactly. -/
theorem upper_base : 940 + 6561 * 93447124 = 4568 * 134217728 := by
  decide

/-- Lower divisibility transports along the period:
    adding 2^18 to q preserves 2^18 ∣ 112 + 729q. -/
theorem lower_period {q : Nat} (h : 2 ^ 18 ∣ 112 + 729 * q) :
    2 ^ 18 ∣ 112 + 729 * (q + 2 ^ 18) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 729, by omega⟩

/-- Upper divisibility transports along the period:
    adding 2^27 to q preserves 2^27 ∣ 940 + 6561q. -/
theorem upper_period {q : Nat} (h : 2 ^ 27 ∣ 940 + 6561 * q) :
    2 ^ 27 ∣ 940 + 6561 * (q + 2 ^ 27) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 6561, by omega⟩

/-- Parent form: B = 82 + 576q is 82 mod 576. -/
theorem parent_mod (q : Nat) : (82 + 576 * q) % 576 = 82 := by
  omega

/-- Assembly with gates, leaves, Used inclusion and shape
    classification explicit. -/
theorem package
    (gates leaves used shapes : Prop)
    (hg : gates) (hl : leaves) (hu : used) (hs : shapes) :
    gates ∧ leaves ∧ used ∧ shapes ∧ 11731 + 4186 = 15917 :=
  ⟨hg, hl, hu, hs, by decide⟩

end PhysicalShieldDagCore
