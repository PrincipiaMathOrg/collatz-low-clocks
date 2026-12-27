import Collatz.Community.Ledger.WholeH1SixClockCore

/- Two inverse terminal tables (lean-673e4519e41b), staged core.
   Owner arithmetic and exact arm clocks: c = 28306, owner 15922;
   c = 256978, owner 1156402 with 2*owner = 9*c + 2 exactly.
   Both ordinary arms of each owner reach 1 at the stated clocks.
   NOT established here: 4865-node inverse-table completeness
   (roots (87,0),(1987,0) and (1958,1) are all), selected physical
   owners, or the exact first positive Protected scales.
   Collatz is not proved. -/

set_option maxHeartbeats 0
set_option maxRecDepth 16384

namespace CollatzConjecture.InverseTerminalOwnerCore

open CollatzConjecture.WholeH1SixClockCore

theorem owner_one_radius : 2 * 15922 ≤ 9 * 28306 + 2 := by norm_num

theorem owner_two_radius : 2 * 1156402 = 9 * 256978 + 2 := by norm_num

theorem owner_one_lt : 15922 < 28306 := by norm_num

theorem owner_one_arm : T^[95] 15922 = 1 := by decide

theorem owner_one_upper : T^[68] (9 * 15922 - 1) = 1 := by decide

theorem owner_two_arm : T^[163] 1156402 = 1 := by decide

theorem owner_two_upper : T^[90] (9 * 1156402 - 1) = 1 := by decide

theorem terminal_one_arm : T^[99] 28306 = 1 := by decide

theorem terminal_two_arm : T^[91] 256978 = 1 := by decide

end CollatzConjecture.InverseTerminalOwnerCore
