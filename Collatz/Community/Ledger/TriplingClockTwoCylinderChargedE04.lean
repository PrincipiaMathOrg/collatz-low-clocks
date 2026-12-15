import Mathlib
import Collatz.Community.Ledger.TriplingClockTwoCylinderChargedWords

/-! # Chunks of the repaired clock-three tree, part E04

Each chunk is checked by kernel evaluation against `TriplingClockTwoCylinderCharged.banned`.  Unchanged chunks are the
landed `TriplingClockThreeTree.p_i`; a chunk containing a repaired leaf is written out as an
explicit tree `q_i` whose words are the named lists below. -/

namespace CollatzConjecture.TriplingClockTwoCylinderCharged
open TriplingChargedClassRank
open TriplingLowClockTree (NCover)

set_option maxRecDepth 100000

def wde04_0 : List ℕ := [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,2,0,0,3,3,3,5,1,1,1,3]

def wde04_1 : List ℕ := [2,2,0,0,0,0,3,0,3,3,4,1,2,1,2,1,1,2,2,1,1,3,0,3,3,0,3,0,4,2,1,2,1,2,1,2,2,1,2,1,1,1,2,1,1,1,1,3,3]

def wde04_2 : List ℕ := [2,0,4,2,1,1,3,0,3,3,0,3,0,5,2,2,1,2,0,0,3,5]

def wde04_3 : List ℕ := [2,0,4,2,1,1,3,0,3,3,0,3,0,5,0,3,0,0,4,2,2,1,1,1,2,1,2,2,2,2,1,2,0,0,3,3,3,5,1,1,1,3]

def wde04_4 : List ℕ := [2,2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,0,3,5]

def wde04_5 : List ℕ := [2,2,2,0,0,0,4,2,2,2,1,1,3,0,3,3,3,3,0,3,0,3,3,0,3,5,1,2,1,1,1]

def wde04_6 : List ℕ := [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,0,0,3,5]

def wde04_7 : List ℕ := [2,0,4,2,1,1,2,1,2,2,2,1,1,1,1,1]

def wde04_8 : List ℕ := [2,0,4,2,1,1,2,1,2,2,2,1,1,1,2,2,0,0,0,0,3,0,0,0,3,3,3,5,1,1,1,3,3,3]

def wde04_9 : List ℕ := [2,2,0,0,0,0,3,0,3,3,4,1,2,1,2,1,1,2,2,1,1,2,1,2,1,1,1,2,1,2,0,0,0,0,0,0,3,0,3,3,0,3,3,0,3,0,0,3,3,5,1,1,2,1,1,1,1]

def wde04_10 : List ℕ := [2,2,0,0,0,0,3,0,3,3,4,1,2,1,2,1,1,2,2,1,1,2,1,2,1,1,1,1,3]

def wde04_11 : List ℕ := [2,2,2,2,2,2,2,1,1,3,0,3,3,3,3,3]

def wde04_12 : List ℕ := [2,2,2,2,2,2,1,1,3,0,3,3,3,3]

def wde04_13 : List ℕ := [2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,0,0,3,5]

def wde04_14 : List ℕ := [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,2,1,2,0,0,3,3,3,3,5,1,1,1,1]

def wde04_15 : List ℕ := [2,2,2,2,2,2,1,2,1,1,3]

def wde04_16 : List ℕ := []

def wde04_17 : List ℕ := [2,2,0,0,0,0,3,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,2,2,2,1,2,0,0,3,3,3,0,4,2,1,1,3,0,3,3,0,0,0,3,0,0,3,3,5,1,1,2,1,1,1,2,1,2,1]

def wde04_18 : List ℕ := [0,0,0,3,0,3,0,3,0,3,0,3,0,3,5,1,2,1,2,2,1,2,1,2,1,2,1,1]

def wde04_19 : List ℕ := [2,0,4,2,1,1,2,1,2,1,1,1,2,1,1]

def wde04_20 : List ℕ := [2,0,4,2,1,1,2,1,2,1,1,1,2,0,0,3,0,0,3,3,0,3,3,0,3,0,4,2,1,2,1,2,1,2,2,1,1,1,2,2,1,1,3,0,0,0,3,0,0,0,3,3,3,5,1,1,1,3,3]

def wde04_21 : List ℕ := [2,0,4,2,1,1,2,1,2,1,1,1,1]

def wde04_22 : List ℕ := [2,0,0,3,0,0,4,2,2,1,1,2,2,1,1,1,2,1,1,1,1,3,3]

def wde04_23 : List ℕ := [2,0,0,3,0,0,4,2,2,1,1,2,2,1,1,1,2,1,1,2,1,2,1,2,0,0,3,0,0,3,0,0,0,3,3,3,5,1,1,1,3,3]

def wde04_24 : List ℕ := [2,0,4,2,1,1,2,1,2,1,1,1,2,2,1,1]

def wde04_25 : List ℕ := [2,0,4,2,1,1,2,1,2,1,1,1]

def wde04_26 : List ℕ := [2,0,4,2,1,1,3,0,3,3,0,3,0,3,3,0,3,0,0,3,3,3,5,1,1]

def wde04_27 : List ℕ := [2,0,4,2,1,1,2,1,2,1,4,3,0,0,3,0,3,3,0,3,0,3,0,3,3,0,3,0,5,2,2,1,2,2,2,2,1,1,1,2,2,2,2,1,2,0,0,3,3,3,5,1,1,1,3,3]

def wde04_28 : List ℕ := [2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,0,3,3,0,3,0,4,2,1,2,1,2,1,2,2,2,2,1,2,0,0,3,3,3,5,1,1,1,3]

def wde04_29 : List ℕ := [2,0,4,2,1,1,2,1,2,1,1,1,2,0,0,3,0,0,3,3,0,3,0,0,3,3,3,0,3,3,3,0,4,2,1,1,2,2,2,1,1,1,2,2,2,2,1,2,0,0,3,3,3,5,1,1,1,3,3]

def wde04_30 : List ℕ := [2,0,4,2,1,1,3,0,0,0,0,0,3,0,0,0,3,3,3,5,1,1,1,2,2,1,1,3,0,3,3,3,3]

def wde04_31 : List ℕ := [2,0,4,2,1,1,2,1,2,2,1,1,1,1,3]

def wde04_32 : List ℕ := [2,0,4,2,1,1,2,1,2,2,1,1,1,2,2,2,2,1,2,0,0,3,3,3,5,1]

def wde04_33 : List ℕ := [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,2,1,1,2,2,1,1,3,0,3,3,4,1,2,1,2,1,1,1,2,0,0,3,3,0,3,0,0,0,3,0,3,3,0,0,3,3,3,5,1,1,1,3]

def wde04_34 : List ℕ := [2,2,0,0,0,0,3,0,3,3,4,1,2,1,2,1,1,2,2,1,1,3,0,3,0,0,3,3,0,0,3,3,3,5,1,1]

def wde04_35 : List ℕ := [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,2,1,1,2,2,1,1,3,0,3,3,4,1,2,1,2,1,1]

def wde04_36 : List ℕ := [0,0,3,3,3,0,3,3,0,0,0,0,3,0,3,3,0,3,0,3,0,5,2,2,1,2,0,0,3,5,1,2,2,1,2,2,1,2,2,1,2,1,2,1,1,2,2,1,1]

def wde04_37 : List ℕ := [3,0,3,0,0,0,3,0,3,3,0,0,3,3,3,5,1,1,1,3]

def wde04_38 : List ℕ := [2,2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,3,0,3,3,0,3,3,0,3,3,3]

def wde04_39 : List ℕ := [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,2,1,1,2,5,1,2,2,0,0,0,0,0,0,3,0,0,3,3,3,5,1,1,1,3,3,3]

def wde04_40 : List ℕ := [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,2,1,1,2,5,1,2,1,1]

def wde04_41 : List ℕ := [2,2,2,2,2,2,2,2,1,2,1,2,1,1,1,1]

def wde04_42 : List ℕ := [2,0,4,2,1,1,2,1,2,2,1,1,1,2,2,2,1,1,3,0,3,0,0,3,0,3,0,3,3,0,3,3,0,3,3,0,4,2,1,1,1,2,2,2,2,1,2,0,0,3,3,3,5,1,1,1]

def wde04_43 : List ℕ := [2,2,0,0,0,0,3,0,3,3,4,1,2,1,2,1,1,2,2,1,1,2,1,2,2,2,1,2,2,1,1,3,0,0,0,0,0,3,0,0,3,3,3,5,1,1,1,3,3,3]

def wde04_44 : List ℕ := [2,0,4,2,1,1,2,1,2,2,1,1,1,2,2,1,2,0,0,3,5,1]

def wde04_45 : List ℕ := [2,0,4,2,1,1,2,1,2,2,1,1,1,2,2,1,2,1,1]

def wde04_46 : List ℕ := [2,0,4,2,1,1,2,1,2,2,1,1,1,2,2,1,1,3]

def wde04_47 : List ℕ := [2,0,4,2,1,1,2,1,2,2,1,1,1,2,1,1]

def wde04_48 : List ℕ := [2,0,4,2,1,1,2,1,2,2,1,1,1,2,1,2,1,1]

def wde04_49 : List ℕ := [2,2,2,2,2,2,2,2,1,2,1,1,2,1,1,3]

def wde04_50 : List ℕ := [2,0,0,0,0,3,3,3,0,4,2,1,1,3,0,3,3,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,2,1,2,2,1,1,1]

def wde04_51 : List ℕ := [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,2,1,1,2,1,1,3,4,3,0,0,3,0,3,3,0,0,3,3,3,5,1,1,1,3]

def wde04_52 : List ℕ := [2,2,0,0,0,0,3,0,3,3,4,1,2,1,2,1,1,2,2,1,1,2,1,2,2,2,1,2,1,1,1,1,3,3]

def wde04_53 : List ℕ := [2,0,4,2,1,1,2,1,2,2,1,1,1,2,1,2,2,1,1]

def wde04_54 : List ℕ := [2,2,2,2,2,2,2,2,1,2,1,1,2,5]

def wde04_55 : List ℕ := [2,2,2,2,2,2,2,2,1,2,1,1,2,2,1,1,1,1]

def wde04_56 : List ℕ := [2,2,2,2,2,2,2,2,1,1,3,0,3,3,3,3,3,3]

def wde04_57 : List ℕ := [2,0,0,3,0,0,4,2,2,1,1,2,2,1,1,1,2,2,2,2,1,2,0,0,3,3,3,5,1,1,1,3]

def wde04_58 : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,1,1,3,0,3,3,3,3,3,3,3,3,3]

def wde04_59 : List ℕ := [2,2,0,0,0,0,3,0,3,3,4,1,2,1,2,1,1,2,2,1,1,2,1,2,1,1,2,1,1,3,0,3,0,3,0,0,0,0,0,3,0,0,3,0,0,3,5,1,2,5,1,1]

def wde04_60 : List ℕ := [2,2,2,2,2,2,2,1,2,1,1,1]

def wde04_61 : List ℕ := [2,0,0,0,0,3,3,0,3,3,3,0,0,0,3,0,3,0,5,2,2,1,2,1,1,2,1,1,1,2,1,1]

def wde04_62 : List ℕ := [2,2,2,2,2,2,2,1,2,1,1,1,1]

def wde04_63 : List ℕ := [2,0,0,3,0,0,4,2,2,1,1,2,2,1,1,1,2,2,1,1,2,1,1]

def wde04_64 : List ℕ := [0,0,3,0,3,0,0,0,0,3,3,3,0,3,3,3,5,1,1]

def wde04_65 : List ℕ := [0,0,0,0,3,0,0,3,3,3,5,1,1,1,3,3]

def wde04_66 : List ℕ := [2,0,0,3,0,0,4,2,2,1,1,2,2,1,1,1,2,2,1,1,2,1,1,3,0,0,0,3,0,3,3,0,4,2,1,1,1,2,1,1,2,1,1,3,0,3,0,3,0,0,0,0,3,3,3,0,3,3,3,5,1,1]

def wde04_67 : List ℕ := [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,1,1,1,1,1,3,3]

def wde04_68 : List ℕ := [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,1,3,0,3,3,0,4,2,1,1,1,2,1,2,1,1,2,1,1,3,0,0,0,3,3,5,1]

def wde04_69 : List ℕ := [2,0,4,2,1,1,2,1,2,2,2,1,1,1,1,2,1,1]

def wde04_70 : List ℕ := [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,1,1,2,1,1,1,1,3]

def wde04_71 : List ℕ := [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,3,3,0,3,0,4,2,1,2,1,2,1,2,2,2,2,1,2,0,0,3,3,3,5,1,1,1,3]

def wde04_72 : List ℕ := [2,0,4,2,1,1,2,1,2,2,2,1,1,1,2,1,1,3]

def wde04_73 : List ℕ := [2,2,0,0,0,0,3,0,3,3,4,1,2,1,2,1,1,2,2,1,1,3,0,3,0,0,3,3,3,0,3,3,0,4,2,1,1,1,2,2,1,1,1,1,1,1,3,3]

def wde04_74 : List ℕ := [2,2,2,0,0,0,4,2,2,2,1,1,3,0,3,3,3,3,0,3,0,3,0,0,3,3,3,5,1,1,1,3,3]

def wde04_75 : List ℕ := [2,2,2,2,2,2,2,1,2,2,1,1]

def wde04_76 : List ℕ := [0,4,3,0,0,3,0,3,3,0,0,0,3,3,0,0,3,3,3,3,3,5,1,1,1,1]

def wde04_77 : List ℕ := [0,4,2,1,1,3,0,3,3,0,3,0,5,2,2,1,2,0,0,3,5,1,2,2,0,0,0,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,1]

def wde04_78 : List ℕ := [2,2,2,2,2,2,2,1,2,2,1,1,2,2,1,2,0,0,3,3,3,0,4,2,1,1,3,0,3,3,0,3,0,5,2,2,1,2,0,0,3,5,1,2,2,0,0,0,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,1]

def wde04_79 : List ℕ := [2,0,4,2,1,1,2,1,2,2,2,1,1,2,2,1,2,1,2,0,0,3,0,0,3,0,3,0,0,0,3,3,3,5,1,1,1,3,3,3]

def wde04_80 : List ℕ := [2,0,4,2,1,1,2,1,2,2,2,1,1,2,2,1,1,2,0,0,0,0,3,0,3,0,0,0,3,3,3,5,1,1,1,3,3,3]

def wde04_81 : List ℕ := [2,2,2,2,2,2,2,1,2,2,1,1,2,1,1,3]

def wde04_82 : List ℕ := [2,2,0,0,0,0,3,0,3,0,0,3,5,1,2,5,1]

def wde04_83 : List ℕ := [2,2,0,0,0,0,3,0,3,3,4,1,2,1,2,1,1,2,2,1,1,3,0,3,0,0,3,3,3,0,3,5,1,3]

def wde04_84 : List ℕ := [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,3,0,0,3,3,0,3,3,3,3,3,3]

def wde04_85 : List ℕ := [2,0,4,2,1,1,2,1,2,2,2,1,1,1,1]

def wde04_86 : List ℕ := [3,0,0,0,3,0,3,3,0,3,0,0,3,3,3,0,3,3,0,4,2,1,1,1,2,2,1,1,1,1,1,1,3,3]

def wde04_87 : List ℕ := [2,0,0,3,0,0,0,0,0,3,3,0,0,3,3,3,5,1,1,1]

def wde04_88 : List ℕ := [2,2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,3,0,3,0,0,3,3,0,3,3,3,3,3,3]

def wde04_89 : List ℕ := [2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,0,3,0,0,3,3,0,3,3,3,3,3,3]

def wde04_90 : List ℕ := [2,2,2,2,2,1,2,1,1,3]

def wde04_91 : List ℕ := [2,0,0,3,0,0,4,2,2,1,1,2,2,1,1,1,1,1,1,3,0,0,3,0,3,3,0,3,3,0,4,2,1,1,1,2,2,2,2,2,1,2,0,0,3,3,3,3,5,1,1,1]

def wde04_92 : List ℕ := [2,0,4,2,1,1,3,0,3,3,0,3,0,3,3,3,3,3,3,3]

def wde04_93 : List ℕ := [2,2,2,2,2,1,2,1,2,1,1,3]

def wde04_94 : List ℕ := [2,0,4,2,1,1,2,1,1,2,2,2,1,1,1,1]

def wde04_95 : List ℕ := [2,2,2,2,2,1,2,1,2,2,1,1,1]

def wde04_96 : List ℕ := [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,1,1,2,1,1,3,0,0,4,2,2,1,1,3,0,3,3,3,0,0,0,3,3,3,5,1,1,1,3]

def wde04_97 : List ℕ := [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,1,1,3,0,3,0,4,2,1,2,1,2,1,1,2,1,1,3,0,0,0,3,3,3,0,0,0,3,3,3,5,1,1,1,3]

def wde04_98 : List ℕ := [2,0,0,3,0,0,4,2,2,1,1,2,2,1,1,1,1,1,2,1,1,1,1]

def wde04_99 : List ℕ := [2,0,4,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1]

def wde04_100 : List ℕ := [2,0,4,2,1,1,2,1,1,2,1,2,2,1,1,2,1,2,1]

def wde04_101 : List ℕ := [2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,0,3,0,4,2,1,2,1,2,2,2,2,1,1,2,2,1,1,1,1,1,2,1,1]

def wde04_102 : List ℕ := [2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,0,3,0,4,2,1,2,1,2,2,2,2,1,1,2,2,1,1,1,1,1,1,3]

def wde04_103 : List ℕ := [2,0,4,2,1,1,2,1,1,2,1,2,2,1,1,2,2,1,1]

def wde04_104 : List ℕ := [2,0,4,2,1,1,2,1,1,2,1,2,2,1,1,2,2,1,2,1,1]

def wde04_105 : List ℕ := [2,0,4,2,1,1,2,1,1,2,1,2,2,1,1,2,2,1,2,1,2,0,0,0,0,0,0,3,0,3,3,3,0,3,3,3,3,0,0,0,3,0,3,0,5,2,2,1,2,1,1,2,1,1,1,1,3]

def wde04_106 : List ℕ := [2,0,4,2,1,1,2,1,1,2,1,2,2,1,1,1]

def wde04_107 : List ℕ := [2,2,2,2,2,1,2,2,1,2,1,2,2,1,1,1]

def wde04_108 : List ℕ := [2,0,4,2,1,1,2,1,1,2,1,2,2,2,2,1,1,1,1]

def wde04_109 : List ℕ := [2,2,2,2,2,1,2,2,1,2,1,2,2,1,2,0,0,3,3,0,0,3,0,3,0,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,1,3]

def wde04_110 : List ℕ := [2,0,0,3,0,0,4,2,2,1,1,2,2,1,1,1,1,1,2,1,1,2,2,1,1,3]

def wde04_111 : List ℕ := [2,2,2,2,2,1,2,2,1,2,1,2,1,1,3]

def wde04_112 : List ℕ := [2,2,2,2,2,1,2,2,1,2,1,2,1,2,0,0,3,0,0,3,0,3,0,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,1,3]

def wde04_113 : List ℕ := [2,2,2,2,2,1,2,2,1,2,1,1,1]

def wde04_114 : List ℕ := [2,2,2,2,2,1,2,2,1,2,1,1,2,0,0,0,0,3,0,3,0,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,1,3]

def wde04_115 : List ℕ := [2,0,4,2,1,1,2,1,1,2,1,2,1,1,3]

def wde04_116 : List ℕ := [2,2,2,2,2,1,2,2,1,1,1,2,1]

def wde04_117 : List ℕ := [2,0,4,2,1,1,2,1,1,2,1,2,1,2,1,1]

def wde04_118 : List ℕ := [2,2,2,2,2,1,2,2,1,1,1,1]

def wde04_119 : List ℕ := [2,0,4,2,1,1,2,1,1,2,1,1,3]

def wde04_120 : List ℕ := [2,2,2,2,2,1,1,3,0,3,3,3]

def wde04_121 : List ℕ := [2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,0,3,0,4,2,1,2,1,2,2,2,2,1,2,0,0,3,3,3,5,1,1,1,3,3]

def wde04_122 : List ℕ := [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,3,0,4,2,1,2,1,2,2,2,2,1,2,0,0,3,3,3,5,1,1,1,3,3]

def wde04_123 : List ℕ := [2,0,4,2,1,1,3,0,3,3,0,3,0,3,3,3,0,0,0,4,2,2,2,1,1,2,1,2,2,1,1,1,1,2,1,2,0,0,3,3,3,0,3,3,3,3,0,4,2,1,1,2,1,1,2,1,1,1,1,1,2,0,0,3,3,0,3,3,0,3,5]

def wde04_124 : List ℕ := [0,0,0,0,4,2,2,2,2,1,2,2,1,1,2,2,1,1,2,1,1,2,1,1,1,1,1,1,3,3]

def wde04_125 : List ℕ := [2,2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,3,0,3,0,4,2,1,2,1,2,2,2,2,1,2,0,0,3,3,3,5,1,1,1,3,3]

def wde04_126 : List ℕ := [2,2,2,2,2,1,2,0,0,3,3,3,3,3,0,0,3,3,3,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,1,1,1,1,1,1,3,3]

def wde04_127 : List ℕ := [2,0,4,2,1,1,2,1,1,3,0,0,0,3,0,0,0,3,0,3,3,3,0,0,3,3,3,5,1,1,1]

def wde04_128 : List ℕ := [2,0,0,0,0,3,0,0,3,3,5,1,1]

def wde04_129 : List ℕ := [2,2,2,2,2,1,2,2,1,1,1]

def wde04_130 : List ℕ := [2,2,0,0,0,0,0,0,3,3,3,0,3,5,1,2,1,1,3,0,3,0,3,0,3,3,4,1,2,1,2,1,2,1,2,2,1,2,0,0,3,5,1,3]

def wde04_131 : List ℕ := [2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,0,3,3,3,0,3,3,3]

def wde04_132 : List ℕ := [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,2,1,1,2,1,1,2,1,1,3,0,0,0,3,0,3,0,3,0,0,0,3,3,3,0,3,3,3,3,0,4,2,1,1,2,1,1,2,1,1,1,1,1,1]

def wde04_133 : List ℕ := [2,0,0,3,0,0,4,2,2,1,1,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,0,0,3,3,3,5,1,1,1,3,3]

def wde04_134 : List ℕ := [2,0,0,3,0,0,4,2,2,1,1,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,0,0,3,3,3,5,1,1,1,3,3]

def wde04_135 : List ℕ := [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,0,0,3,3,3,5,1,1,1,3,3]

def wde04_136 : List ℕ := [2,0,0,3,3,3,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,1,1,1,1,1,1,3,3]

def wde04_137 : List ℕ := [2,0,4,2,1,1,2,1,2,2,1,2,2,1,2,2,1,2,0,0,3,3,0,0,3,0,0,0,3,3,0,3,0,3,3,0,3,3,3,0,3,3,5,1,1,2,2,2,2,2,1,2,0,0,3,3,3,3,3,0,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,1]

def wde04_138 : List ℕ := [2,0,0,3,3,5]

def wde04_139 : List ℕ := [2,0,0,3,0,0,4,2,2,1,1,3,0,3,3,3,0,3,0,3,3,4,1,2,1,2,1,2,2,1,1,2,1,1,1,1,1,1,3]

def wde04_140 : List ℕ := [0,3,3,3,0,0,4,2,2,1,2,2,1,2,1,1,1,2,1,1,1,1]

def wde04_141 : List ℕ := [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,0,0,3,0,0,3,0,3,0,3,3,0,3,3,3,5,1,1,1,3,3]

def wde04_142 : List ℕ := [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,0,0,3,3,3,5,1,1,1,3]

def wde04_143 : List ℕ := [2,0,0,3,0,0,4,2,2,1,1,2,2,1,1,1,2,2,1,1,1,2,1,2,1,2,1,1,3]

def wde04_144 : List ℕ := [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,1,1,2,1,2,1,2,1,2,1,2,0,0,3,0,0,3,0,3,3,0,0,3,0,0,3,3,3,5,1,1,1,3,3]

def wde04_145 : List ℕ := [2,0,4,2,1,1,2,1,2,2,2,1,1,1,2,1,2,1,2,1,1]

def wde04_146 : List ℕ := [2,0,4,2,1,1,2,1,2,2,2,1,1,1,2,1,2,1,1]

def wde04_147 : List ℕ := [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,0,0,3,3,3,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,1,1,1,1,1,1,3,3]

def wde04_148 : List ℕ := [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,0,0,3,3,5]

def wde04_149 : List ℕ := [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,3,3,3,0,3,3,3]

def wde04_150 : List ℕ := [2,0,0,3,0,0,4,2,2,1,1,2,2,1,1,1,2,2,1,1,1,2,1,2,1,1,2,1,1]

def wde04_151 : List ℕ := [2,0,4,2,1,1,2,1,2,2,2,1,1,1,2,1,2,2,2,1,1,1,1]

def wde04_152 : List ℕ := [2,2,2,2,2,2,2,1,2,2,2,1,2,1,2,1,1,2,1,1,3]

def wde04_153 : List ℕ := [2,0,0,3,0,3,0,0,3,0,3,0,3,3,0,3,3,3,0,0,0,3,0,3,0,5,2,2,1,2,1,1,2,1,1,1,2,1,1]

def wde04_154 : List ℕ := [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,1,1,2,1,2,1,2,2,1,1,1,1,3]

def wde04_155 : List ℕ := [2,0,0,3,0,0,4,2,2,1,1,2,2,1,1,1,2,2,1,1,1,2,1,2,1,1,1]

def wde04_156 : List ℕ := [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,0,0,3,3,3,0,4,2,1,1,2,2,1,1,2,1,2,2,1,2,1,1,1,1,3]

def wde04_157 : List ℕ := [2,0,0,3,0,0,4,2,2,1,1,2,2,1,1,1,2,2,1,1,1,1,1,1]

def wde04_158 : List ℕ := [2,0,4,2,1,1,2,1,2,2,2,1,2,1,1,1,1,3]

def wde04_159 : List ℕ := [2,2,2,2,2,2,2,1,2,1,1,2,2,1,1,1]

def wde04_160 : List ℕ := [2,2,2,2,2,2,2,1,2,1,1,2,5]

def wde04_161 : List ℕ := [2,2,2,2,2,2,2,1,2,1,1,2,2,1,2,1,1,3]

def wde04_162 : List ℕ := [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,1,1,1,2,1,2,1,1,1]

def wde04_163 : List ℕ := [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,1,1,1,1]

def wde04_164 : List ℕ := [2,0,0,3,0,3,0,0,0,0,3,3,3,0,3,3,3,3,0,4,2,1,1,2,1,1,2,1,1,1,1,1,2,1,2,2,1,1]

def wde04_165 : List ℕ := [2,0,0,0,0,3,0,0,3,3,3,5,1,1,1,3,3]

def wde04_166 : List ℕ := [2,0,4,2,1,1,2,1,2,1,1,1,2,0,0,3,0,0,3,3,0,3,0,0,3,3,3,0,3,3,4,1,2,1,2,2,1,1,1,1,1,1,3,3]

def wde04_167 : List ℕ := [2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,0,3,3,3,0,0,4,2,2,1,2,2,1,2,1,1,1,2,1,1,2,1,2,1,1,3]

def wde04_168 : List ℕ := [2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,0,3,3,3,0,3,3,3]

def wde04_169 : List ℕ := [2,2,2,2,2,2,1,2,1,1,1,2,0,0,0,0,0,0,3,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,2,2,2,1,2,0,0,3,3,5,1]

def wde04_170 : List ℕ := [2,2,2,2,2,2,1,2,1,1,1,1]

def q63 : NCover := (.three (.two (.two (.two (.two (.two (.word wde04_0) (.two (.word wde04_0) (.two (.word wde04_0) (.two (.word wde04_0) (.two (.word wde04_1) (.word wde04_0)))))) (.word wde04_0)) (.three (.three (.three (.word wde04_2) (.word wde04_3) (.word wde04_2)) (.word wde04_2) (.word wde04_2)) (.two (.word wde04_4) (.word wde04_0)) (.three (.three (.word wde04_5) (.word wde04_2) (.word wde04_2)) (.word wde04_2) (.word wde04_2)))) (.two (.two (.three (.three (.three (.word wde04_2) (.word wde04_2) (.word wde04_5)) (.word wde04_2) (.word wde04_2)) (.word wde04_6) (.three (.word wde04_2) (.word wde04_2) (.three (.word wde04_3) (.word wde04_2) (.word wde04_2)))) (.two (.two (.two (.three (.three (.word wde04_2) (.word wde04_2) (.three (.word wde04_3) (.word wde04_2) (.word wde04_2))) (.word wde04_6) (.three (.word wde04_2) (.three (.word wde04_2) (.word wde04_5) (.word wde04_2)) (.word wde04_2))) (.word wde04_7)) (.two (.word wde04_8) (.three (.three (.word wde04_2) (.word wde04_9) (.word wde04_2)) (.word wde04_9) (.word wde04_9)))) (.word wde04_10))) (.word wde04_11))) (.two (.word wde04_12) (.two (.three (.word wde04_13) (.two (.word wde04_14) (.fork wde04_15 wde04_16 wde04_17)) (.three (.word wde04_2) (.word wde04_2) (.two (.fork wde04_15 wde04_16 wde04_18) (.word wde04_14)))) (.two (.two (.two (.word wde04_19) (.word wde04_20)) (.three (.three (.word wde04_2) (.three (.word wde04_2) (.word wde04_2) (.word wde04_5)) (.word wde04_2)) (.three (.word wde04_2) (.word wde04_2) (.three (.word wde04_2) (.word wde04_3) (.word wde04_2))) (.word wde04_13))) (.word wde04_21))))) (.two (.two (.two (.two (.word wde04_22) (.fork wde04_15 wde04_16 wde04_17)) (.two (.word wde04_21) (.two (.two (.two (.word wde04_23) (.word wde04_24)) (.three (.fork wde04_25 wde04_16 wde04_26) (.three (.word wde04_27) (.word wde04_28) (.word wde04_29)) (.three (.fork wde04_25 wde04_16 wde04_26) (.word wde04_30) (.fork wde04_25 wde04_16 wde04_26)))) (.two (.word wde04_19) (.word wde04_20))))) (.word wde04_12)) (.two (.two (.two (.two (.word wde04_31) (.two (.two (.two (.two (.two (.two (.two (.word wde04_32) (.three (.word wde04_33) (.three (.word wde04_33) (.word wde04_33) (.three (.word wde04_33) (.word wde04_33) (.word wde04_34))) (.word wde04_33))) (.three (.fork wde04_35 wde04_36 wde04_37) (.three (.three (.word wde04_38) (.word wde04_34) (.fork wde04_35 wde04_36 wde04_37)) (.fork wde04_35 wde04_36 wde04_37) (.fork wde04_35 wde04_36 wde04_37)) (.fork wde04_35 wde04_36 wde04_37))) (.three (.word wde04_39) (.three (.word wde04_39) (.word wde04_39) (.three (.word wde04_34) (.word wde04_39) (.word wde04_39))) (.word wde04_39))) (.three (.word wde04_39) (.three (.three (.word wde04_34) (.word wde04_39) (.word wde04_39)) (.word wde04_39) (.word wde04_39)) (.word wde04_39))) (.three (.two (.two (.word wde04_40) (.two (.two (.word wde04_40) (.two (.two (.word wde04_40) (.two (.word wde04_40) (.two (.word wde04_40) (.two (.word wde04_40) (.two (.word wde04_40) (.two (.word wde04_40) (.two (.two (.two (.two (.two (.two (.two (.two (.word wde04_40) (.two (.word wde04_40) (.two (.word wde04_40) (.two (.word wde04_40) (.two (.two (.two (.two (.word wde04_40) (.two (.word wde04_40) (.two (.word wde04_40) (.two (.word wde04_40) (.two (.word wde04_40) (.two (.two (.word wde04_40) (.two (.word wde04_40) (.two (.word wde04_40) (.two (.word wde04_40) (.two (.two (.word wde04_40) (.word wde04_41)) (.word wde04_40)))))) (.word wde04_40))))))) (.word wde04_40)) (.word wde04_40)) (.word wde04_40)))))) (.word wde04_40)) (.word wde04_40)) (.word wde04_40)) (.word wde04_40)) (.word wde04_40)) (.word wde04_40)) (.word wde04_40)))))))) (.word wde04_40))) (.word wde04_40))) (.word wde04_42)) (.word wde04_43) (.word wde04_43))) (.two (.two (.word wde04_44) (.two (.word wde04_45) (.word wde04_44))) (.word wde04_46))) (.two (.word wde04_47) (.two (.two (.word wde04_48) (.fork wde04_49 wde04_16 wde04_50)) (.two (.three (.two (.word wde04_51) (.three (.word wde04_30) (.word wde04_52) (.word wde04_52))) (.word wde04_52) (.word wde04_52)) (.two (.word wde04_53) (.two (.word wde04_54) (.two (.word wde04_55) (.word wde04_54))))))))) (.word wde04_56)) (.two (.two (.two (.two (.word wde04_57) (.two (.two (.three (.word wde04_1) (.word wde04_1) (.three (.word wde04_30) (.word wde04_1) (.word wde04_1))) (.word wde04_57)) (.word wde04_57))) (.two (.word wde04_58) (.word wde04_57))) (.three (.word wde04_0) (.three (.word wde04_0) (.word wde04_0) (.three (.word wde04_34) (.word wde04_0) (.word wde04_0))) (.word wde04_0))) (.three (.word wde04_0) (.three (.three (.word wde04_34) (.word wde04_0) (.word wde04_0)) (.word wde04_0) (.word wde04_0)) (.word wde04_0)))) (.two (.word wde04_11) (.two (.two (.two (.three (.three (.word wde04_59) (.word wde04_59) (.word wde04_30)) (.word wde04_59) (.word wde04_59)) (.two (.fork wde04_60 wde04_16 wde04_61) (.word wde04_62))) (.two (.two (.fork wde04_63 wde04_64 wde04_65) (.word wde04_66)) (.three (.word wde04_67) (.three (.three (.word wde04_67) (.word wde04_67) (.word wde04_34)) (.word wde04_67) (.word wde04_67)) (.word wde04_67)))) (.two (.three (.word wde04_10) (.word wde04_10) (.three (.word wde04_10) (.word wde04_30) (.word wde04_10))) (.two (.two (.word wde04_7) (.two (.two (.three (.three (.word wde04_68) (.three (.word wde04_68) (.word wde04_34) (.word wde04_68)) (.word wde04_68)) (.word wde04_68) (.word wde04_68)) (.word wde04_69)) (.three (.word wde04_70) (.three (.three (.word wde04_70) (.word wde04_34) (.word wde04_70)) (.word wde04_70) (.word wde04_70)) (.word wde04_70)))) (.two (.two (.three (.three (.word wde04_9) (.word wde04_71) (.word wde04_9)) (.three (.word wde04_30) (.word wde04_9) (.word wde04_9)) (.word wde04_9)) (.word wde04_72)) (.word wde04_8)))))))) (.two (.two (.two (.word wde04_11) (.two (.two (.two (.three (.word wde04_10) (.word wde04_73) (.three (.three (.word wde04_74) (.word wde04_73) (.word wde04_73)) (.word wde04_10) (.word wde04_73))) (.two (.two (.two (.three (.two (.fork wde04_75 wde04_76 wde04_77) (.three (.three (.word wde04_73) (.word wde04_73) (.word wde04_74)) (.word wde04_10) (.word wde04_73))) (.word wde04_73) (.word wde04_10)) (.two (.word wde04_78) (.word wde04_79))) (.three (.word wde04_73) (.two (.word wde04_80) (.fork wde04_81 wde04_16 wde04_82)) (.word wde04_10))) (.three (.word wde04_10) (.three (.word wde04_73) (.word wde04_10) (.three (.word wde04_74) (.word wde04_73) (.word wde04_73))) (.word wde04_73)))) (.two (.two (.three (.word wde04_73) (.word wde04_9) (.three (.three (.word wde04_73) (.word wde04_74) (.word wde04_73)) (.word wde04_73) (.word wde04_9))) (.word wde04_8)) (.two (.three (.three (.word wde04_73) (.word wde04_83) (.word wde04_73)) (.three (.three (.three (.word wde04_73) (.word wde04_73) (.three (.word wde04_73) (.word wde04_84) (.word wde04_73))) (.word wde04_73) (.word wde04_73)) (.fork wde04_85 wde04_16 wde04_86) (.word wde04_73)) (.word wde04_73)) (.word wde04_7)))) (.three (.three (.word wde04_73) (.three (.word wde04_73) (.word wde04_73) (.word wde04_74)) (.three (.word wde04_73) (.word wde04_73) (.three (.word wde04_73) (.word wde04_73) (.three (.word wde04_73) (.word wde04_73) (.word wde04_84))))) (.three (.word wde04_73) (.word wde04_83) (.word wde04_73)) (.word wde04_73)))) (.two (.two (.word wde04_0) (.two (.word wde04_0) (.two (.two (.two (.word wde04_0) (.two (.word wde04_0) (.three (.word wde04_73) (.word wde04_1) (.three (.word wde04_73) (.word wde04_1) (.three (.three (.word wde04_73) (.word wde04_73) (.three (.word wde04_73) (.three (.word wde04_87) (.word wde04_73) (.word wde04_73)) (.word wde04_73))) (.word wde04_73) (.word wde04_73)))))) (.word wde04_0)) (.word wde04_0)))) (.three (.two (.two (.three (.three (.word wde04_73) (.word wde04_74) (.word wde04_73)) (.word wde04_73) (.three (.word wde04_73) (.word wde04_73) (.three (.three (.word wde04_73) (.word wde04_88) (.word wde04_73)) (.word wde04_73) (.word wde04_73)))) (.word wde04_31)) (.word wde04_0)) (.word wde04_73) (.three (.word wde04_83) (.word wde04_73) (.word wde04_73))))) (.two (.two (.two (.two (.three (.three (.word wde04_73) (.word wde04_73) (.word wde04_83)) (.three (.three (.word wde04_73) (.word wde04_74) (.word wde04_73)) (.word wde04_73) (.three (.word wde04_73) (.word wde04_73) (.three (.word wde04_73) (.three (.word wde04_89) (.word wde04_73) (.word wde04_73)) (.word wde04_73)))) (.word wde04_73)) (.two (.word wde04_20) (.word wde04_19))) (.word wde04_21)) (.three (.word wde04_73) (.three (.word wde04_83) (.word wde04_73) (.word wde04_73)) (.two (.word wde04_14) (.fork wde04_15 wde04_16 wde04_17)))) (.word wde04_12))))

def q66 : NCover := (.two (.two (.two (.two (.word wde04_90) (.two (.two (.three (.word wde04_91) (.word wde04_91) (.three (.word wde04_91) (.word wde04_91) (.three (.word wde04_91) (.word wde04_92) (.word wde04_91)))) (.word wde04_93)) (.two (.two (.two (.word wde04_94) (.word wde04_95)) (.word wde04_96)) (.three (.word wde04_91) (.word wde04_91) (.two (.three (.word wde04_91) (.word wde04_91) (.three (.word wde04_91) (.word wde04_91) (.word wde04_92))) (.two (.word wde04_97) (.three (.word wde04_91) (.three (.word wde04_92) (.word wde04_91) (.word wde04_91)) (.word wde04_91)))))))) (.two (.two (.two (.two (.three (.three (.word wde04_98) (.word wde04_98) (.three (.word wde04_92) (.word wde04_98) (.word wde04_98))) (.word wde04_98) (.word wde04_98)) (.two (.two (.two (.word wde04_99) (.two (.word wde04_100) (.three (.word wde04_101) (.three (.three (.word wde04_101) (.word wde04_101) (.word wde04_92)) (.word wde04_101) (.word wde04_101)) (.word wde04_101)))) (.two (.three (.word wde04_102) (.three (.three (.word wde04_102) (.word wde04_102) (.word wde04_92)) (.word wde04_102) (.word wde04_102)) (.word wde04_102)) (.two (.word wde04_103) (.two (.three (.word wde04_102) (.three (.three (.word wde04_92) (.word wde04_102) (.word wde04_102)) (.word wde04_102) (.word wde04_102)) (.word wde04_102)) (.two (.word wde04_104) (.word wde04_105)))))) (.word wde04_106))) (.two (.two (.two (.two (.two (.word wde04_107) (.word wde04_108)) (.word wde04_109)) (.three (.three (.word wde04_110) (.word wde04_110) (.three (.word wde04_92) (.word wde04_110) (.word wde04_110))) (.word wde04_110) (.word wde04_110))) (.two (.word wde04_111) (.word wde04_112))) (.two (.word wde04_113) (.word wde04_114)))) (.two (.word wde04_115) (.two (.two (.word wde04_116) (.word wde04_117)) (.word wde04_118)))) (.word wde04_119))) (.word wde04_120)) (.two (.two (.word wde04_12) (.two (.two (.word wde04_21) (.two (.two (.word wde04_20) (.word wde04_19)) (.three (.word wde04_121) (.word wde04_121) (.three (.word wde04_121) (.word wde04_121) (.three (.word wde04_121) (.word wde04_121) (.word wde04_92)))))) (.three (.three (.word wde04_121) (.three (.word wde04_121) (.word wde04_92) (.word wde04_121)) (.word wde04_121)) (.word wde04_121) (.word wde04_121)))) (.two (.two (.word wde04_11) (.two (.three (.word wde04_122) (.three (.word wde04_123) (.word wde04_122) (.word wde04_122)) (.word wde04_122)) (.two (.two (.two (.word wde04_8) (.three (.word wde04_122) (.word wde04_122) (.three (.word wde04_122) (.word wde04_122) (.word wde04_123)))) (.two (.word wde04_7) (.three (.word wde04_122) (.three (.word wde04_123) (.word wde04_122) (.word wde04_122)) (.word wde04_122)))) (.two (.two (.three (.word wde04_122) (.word wde04_122) (.three (.word wde04_122) (.word wde04_123) (.word wde04_122))) (.two (.two (.three (.three (.word wde04_123) (.word wde04_122) (.word wde04_122)) (.word wde04_122) (.word wde04_122)) (.two (.word wde04_79) (.word wde04_78))) (.three (.word wde04_122) (.three (.word wde04_122) (.word wde04_123) (.word wde04_122)) (.word wde04_122)))) (.three (.word wde04_122) (.word wde04_122) (.three (.word wde04_122) (.word wde04_123) (.word wde04_122))))))) (.two (.two (.two (.word wde04_0) (.two (.two (.word wde04_0) (.two (.word wde04_0) (.two (.word wde04_0) (.two (.two (.word wde04_0) (.two (.word wde04_0) (.fork wde04_16 wde04_16 wde04_124))) (.word wde04_0))))) (.word wde04_0))) (.word wde04_0)) (.two (.word wde04_0) (.two (.word wde04_31) (.three (.word wde04_125) (.three (.word wde04_125) (.word wde04_125) (.three (.word wde04_125) (.word wde04_125) (.word wde04_92))) (.word wde04_125))))))))

def q69 : NCover := (.two (.two (.word wde04_120) (.two (.two (.word wde04_90) (.word wde04_91)) (.two (.three (.three (.three (.word wde04_126) (.word wde04_126) (.three (.word wde04_126) (.word wde04_126) (.three (.word wde04_127) (.word wde04_126) (.word wde04_126)))) (.word wde04_126) (.word wde04_126)) (.two (.three (.three (.word wde04_126) (.word wde04_126) (.word wde04_128)) (.word wde04_126) (.word wde04_126)) (.two (.word wde04_115) (.two (.fork wde04_129 wde04_16 wde04_130) (.word wde04_118)))) (.three (.word wde04_126) (.word wde04_126) (.word wde04_131))) (.word wde04_119)))) (.two (.two (.two (.two (.word wde04_0) (.two (.word wde04_31) (.two (.two (.two (.two (.word wde04_44) (.two (.word wde04_44) (.word wde04_45))) (.word wde04_46)) (.two (.two (.two (.two (.two (.two (.word wde04_40) (.two (.word wde04_40) (.two (.two (.two (.two (.two (.word wde04_40) (.two (.two (.word wde04_40) (.two (.word wde04_40) (.two (.two (.two (.word wde04_40) (.two (.word wde04_40) (.two (.two (.word wde04_40) (.two (.word wde04_40) (.two (.word wde04_40) (.two (.word wde04_40) (.two (.two (.two (.two (.word wde04_40) (.two (.word wde04_40) (.two (.two (.word wde04_40) (.two (.two (.word wde04_40) (.two (.word wde04_40) (.two (.word wde04_40) (.two (.two (.two (.word wde04_41) (.word wde04_40)) (.word wde04_40)) (.word wde04_40))))) (.word wde04_40))) (.word wde04_40)))) (.word wde04_40)) (.word wde04_40)) (.word wde04_40)))))) (.word wde04_40)))) (.word wde04_40)) (.word wde04_40)))) (.word wde04_40))) (.word wde04_40)) (.word wde04_40)) (.word wde04_40)) (.word wde04_40)))) (.word wde04_40)) (.word wde04_40)) (.word wde04_40)) (.word wde04_42)) (.two (.word wde04_39) (.two (.two (.two (.word wde04_32) (.word wde04_33)) (.fork wde04_35 wde04_36 wde04_37)) (.word wde04_39))))) (.two (.two (.two (.word wde04_48) (.fork wde04_49 wde04_16 wde04_50)) (.two (.two (.word wde04_132) (.word wde04_51)) (.two (.two (.two (.word wde04_54) (.word wde04_55)) (.word wde04_54)) (.word wde04_53)))) (.word wde04_47))))) (.two (.word wde04_0) (.two (.two (.two (.two (.two (.two (.two (.word wde04_0) (.two (.word wde04_0) (.two (.word wde04_0) (.two (.word wde04_0) (.two (.two (.two (.word wde04_0) (.two (.two (.word wde04_0) (.two (.word wde04_0) (.two (.word wde04_0) (.two (.two (.word wde04_0) (.two (.word wde04_0) (.two (.two (.word wde04_0) (.two (.two (.word wde04_0) (.two (.word wde04_0) (.two (.two (.two (.word wde04_0) (.two (.word wde04_0) (.two (.word wde04_0) (.two (.word wde04_0) (.two (.word wde04_0) (.two (.word wde04_0) (.two (.two (.two (.two (.two (.word wde04_133) (.two (.word wde04_133) (.two (.two (.word wde04_133) (.two (.two (.two (.two (.word wde04_133) (.two (.two (.two (.word wde04_133) (.two (.two (.word wde04_133) (.two (.two (.two (.word wde04_133) (.two (.word wde04_133) (.two (.two (.two (.two (.two (.two (.two (.word wde04_133) (.two (.word wde04_133) (.two (.word wde04_133) (.two (.word wde04_133) (.two (.two (.two (.word wde04_133) (.two (.two (.word wde04_133) (.two (.word wde04_134) (.two (.word wde04_134) (.two (.two (.word wde04_134) (.two (.word wde04_134) (.two (.two (.word wde04_134) (.two (.two (.word wde04_135) (.two (.word wde04_135) (.two (.two (.two (.word wde04_135) (.two (.word wde04_135) (.two (.word wde04_135) (.two (.word wde04_135) (.two (.word wde04_135) (.two (.word wde04_135) (.two (.two (.two (.two (.two (.word wde04_135) (.two (.word wde04_135) (.two (.two (.word wde04_135) (.two (.two (.two (.two (.word wde04_135) (.two (.two (.two (.word wde04_135) (.two (.two (.word wde04_135) (.two (.two (.two (.word wde04_135) (.two (.word wde04_135) (.two (.two (.three (.fork wde04_16 wde04_16 wde04_124) (.three (.fork wde04_16 wde04_16 wde04_136) (.three (.word wde04_128) (.three (.three (.three (.three (.word wde04_128) (.word wde04_137) (.word wde04_128)) (.word wde04_128) (.word wde04_128)) (.word wde04_128) (.word wde04_128)) (.word wde04_128) (.word wde04_128)) (.fork wde04_16 wde04_16 wde04_138)) (.fork wde04_16 wde04_16 wde04_136)) (.three (.word wde04_139) (.fork wde04_16 wde04_16 wde04_140) (.three (.word wde04_139) (.word wde04_139) (.three (.word wde04_141) (.word wde04_139) (.word wde04_139))))) (.word wde04_135)) (.word wde04_135)))) (.word wde04_135)) (.word wde04_135))) (.word wde04_135))) (.word wde04_135)) (.word wde04_135))) (.word wde04_135)) (.word wde04_135)) (.word wde04_135))) (.word wde04_135)))) (.word wde04_135)) (.word wde04_135)) (.word wde04_135)) (.word wde04_135)))))))) (.word wde04_135)) (.word wde04_135)))) (.word wde04_135))) (.word wde04_134)))) (.word wde04_134))))) (.word wde04_133))) (.word wde04_133)) (.word wde04_133)))))) (.word wde04_133)) (.word wde04_133)) (.word wde04_133)) (.word wde04_133)) (.word wde04_133)) (.word wde04_133)))) (.word wde04_133)) (.word wde04_133))) (.word wde04_133))) (.word wde04_133)) (.word wde04_133))) (.word wde04_133)) (.word wde04_133)) (.word wde04_133))) (.word wde04_133)))) (.word wde04_133)) (.word wde04_133)) (.word wde04_142)) (.word wde04_142)))))))) (.word wde04_0)) (.word wde04_0)))) (.word wde04_0))) (.word wde04_0)))) (.word wde04_0))))) (.word wde04_0))) (.word wde04_0)) (.word wde04_0)))))) (.word wde04_0)) (.word wde04_0)) (.word wde04_0)) (.word wde04_0)) (.word wde04_0)) (.word wde04_0)))) (.two (.word wde04_11) (.two (.two (.two (.two (.two (.two (.two (.two (.word wde04_143) (.two (.word wde04_144) (.word wde04_145))) (.word wde04_146)) (.two (.two (.three (.three (.word wde04_147) (.three (.word wde04_147) (.word wde04_139) (.word wde04_147)) (.word wde04_147)) (.three (.word wde04_148) (.word wde04_147) (.word wde04_147)) (.three (.word wde04_147) (.word wde04_149) (.word wde04_147))) (.two (.word wde04_150) (.two (.two (.word wde04_151) (.fork wde04_152 wde04_16 wde04_153)) (.word wde04_154)))) (.word wde04_155))) (.word wde04_72)) (.word wde04_8)) (.two (.two (.two (.word wde04_68) (.word wde04_69)) (.word wde04_70)) (.word wde04_7))) (.two (.three (.word wde04_156) (.three (.word wde04_147) (.word wde04_149) (.word wde04_147)) (.three (.word wde04_148) (.word wde04_147) (.word wde04_147))) (.two (.three (.three (.word wde04_147) (.word wde04_148) (.word wde04_147)) (.three (.word wde04_147) (.word wde04_149) (.word wde04_147)) (.word wde04_156)) (.word wde04_157)))) (.two (.two (.two (.two (.word wde04_158) (.two (.two (.word wde04_159) (.word wde04_160)) (.two (.two (.word wde04_160) (.word wde04_161)) (.word wde04_162)))) (.three (.three (.word wde04_148) (.word wde04_147) (.word wde04_147)) (.three (.word wde04_149) (.word wde04_147) (.word wde04_147)) (.three (.word wde04_147) (.three (.word wde04_147) (.word wde04_147) (.word wde04_139)) (.word wde04_147)))) (.three (.three (.word wde04_147) (.word wde04_147) (.three (.word wde04_139) (.word wde04_147) (.word wde04_147))) (.three (.word wde04_147) (.word wde04_147) (.word wde04_149)) (.three (.word wde04_147) (.word wde04_148) (.word wde04_147)))) (.two (.two (.three (.three (.word wde04_147) (.word wde04_147) (.word wde04_148)) (.three (.word wde04_147) (.word wde04_147) (.word wde04_149)) (.three (.three (.word wde04_147) (.word wde04_147) (.word wde04_139)) (.word wde04_147) (.word wde04_147))) (.three (.three (.word wde04_147) (.word wde04_147) (.three (.word wde04_139) (.word wde04_147) (.word wde04_147))) (.three (.word wde04_148) (.word wde04_147) (.word wde04_147)) (.fork wde04_163 wde04_164 wde04_165))) (.word wde04_67)))))) (.two (.word wde04_12) (.two (.two (.two (.two (.word wde04_20) (.word wde04_19)) (.three (.three (.word wde04_166) (.word wde04_167) (.word wde04_166)) (.word wde04_166) (.three (.word wde04_166) (.word wde04_168) (.word wde04_166)))) (.word wde04_21)) (.two (.word wde04_14) (.two (.word wde04_14) (.two (.word wde04_169) (.word wde04_170))))))))

theorem w63 : gSafe banned 38 38 q63 1023 1728=true := by decide +kernel

theorem w65 : gSafe banned 38 38 TriplingClockThreeTree.p65 447 2592=true := by decide +kernel

theorem w66 : gSafe banned 38 38 q66 1311 2592=true := by decide +kernel

theorem w67 : gSafe banned 38 38 TriplingClockThreeTree.p67 2175 2592=true := by decide +kernel

theorem w69 : gSafe banned 38 38 q69 735 2592=true := by decide +kernel

theorem w70 : gSafe banned 38 38 TriplingClockThreeTree.p70 1599 2592=true := by decide +kernel

theorem w71 : gSafe banned 38 38 TriplingClockThreeTree.p71 2463 2592=true := by decide +kernel

end CollatzConjecture.TriplingClockTwoCylinderCharged
