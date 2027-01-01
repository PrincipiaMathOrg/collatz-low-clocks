import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Ray40Mod4096Core

/- Ray40 mod4096 certificate arithmetic core
for lean-123dc3016cca: 1722 helpers pass,
labels 622/1102, leaves 647624 at depths
7-46, Kraft 1, packed depth/i/j 27 bits
= 2.19MB, extension 3889, label supply 48%
not closed.
Exact-verified: 622 + 1102 = 1724, which is
2 more than the stated 1722 helpers (not
reconciled here); 647624 * 27 = 17485848 bits
= 2185731 bytes, between 2.18MB and 2.19MB
in decimal MB; depth range 46 - 7 = 39.
Proved: those identities and bounds only.
NOT proved here: helpers, labels, leaves,
Kraft sum, reflective checker, extension,
ray40 Remaining. Collatz is not proved. -/

theorem labels_sum : 622 + 1102 = 1724 := by norm_num

theorem helpers_gap : 1724 - 1722 = 2 := by norm_num

theorem packed_bits : 647624 * 27 = 17485848 := by norm_num

theorem packed_bytes : 17485848 / 8 = 2185731 := by norm_num

theorem packed_mb_bounds :
    2180000 < 2185731 ∧ 2185731 < 2190000 := by
  constructor <;> norm_num

theorem depth_range : 46 - 7 = 39 := by norm_num

end CollatzConjecture.Ray40Mod4096Core
