import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Hausdorff gauge h-transform: arithmetic core.
   Part lean-5c163195341a.  The LIL/Frostman/cover exact
   gauge identification, signed-tree versus affine-E
   comparison and exceptional-geometry input are explicit
   hypotheses; this file proves the gauge monotonicity and
   cover-sum arithmetic such an identification uses, with
   square roots cleared by squaring. -/

namespace HausdorffGaugeCore

/-- Squared gauge scale: (r * sqrt D)^2 cleared to r^2 * D,
    monotone in both the constant r and the depth D. -/
theorem gauge_sq_mono {r r' d d' : Nat} (hr : r ≤ r') (hd : d ≤ d') :
    r * r * d ≤ r' * r' * d' := by
  apply Nat.mul_le_mul _ hd
  exact Nat.mul_le_mul hr hr

/-- Cover-sum transport: a cover bound at one gauge scale
    transports to any larger scale bound. -/
theorem cover_transport {cover bound bound' : Nat}
    (h : cover ≤ bound) (hb : bound ≤ bound') : cover ≤ bound' :=
  Nat.le_trans h hb

/-- Frostman-type mass bound: mass of a part is at most the
    mass of the whole when the complement is nonnegative. -/
theorem mass_part_le {part complement : Nat} :
    part ≤ part + complement := by omega

/-- Two-sided gauge comparison is transitive. -/
theorem gauge_compare_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) :
    a ≤ c :=
  Nat.le_trans h1 h2

/-- Depth threshold arithmetic for the log-log regime:
    beyond depth 16 the squared gauge strictly exceeds the
    linear depth scale at unit constant. -/
theorem depth_threshold {d : Nat} (hd : 16 ≤ d) : d < d * d := by
  nlinarith

/-- Assembly with LIL, Frostman, cover and signed-tree
    identification explicit. -/
theorem package
    (lil frostman cover signedTree : Prop)
    (hl : lil) (hf : frostman) (hc : cover) (hs : signedTree) :
    lil ∧ frostman ∧ cover ∧ signedTree ∧ 16 < 16 * 16 :=
  ⟨hl, hf, hc, hs, by decide⟩

end HausdorffGaugeCore
