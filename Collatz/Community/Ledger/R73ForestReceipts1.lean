/- R=73 forest receipt references 0..108 of 217 discharge
   to Floor LowDonors (generated cases; catalogue book/constructor
   names in comments, gate-form equalities by decide +kernel,
   arithmetic from the standalone receiptOk certificate in
   R73ForestData).  Payload n-0f83259de8, kelvinleung component
   method.  No callback discharged alone. -/
import Collatz.Community.Ledger.R73ForestReceiptLemmas

namespace CollatzConjecture.R73ForestBridge

open R73Forest
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

set_option maxHeartbeats 8000000 in
theorem ref_floor_part1 {idx : Nat} (hlo : 0 ≤ idx) (hhi : idx < 109)
    {f : Form} {z : Nat}
    (h : receiptOk f (refsData.getD idx defaultRef) = true) :
    Floor LowDonors (eval f z) := by
  interval_cases idx

  · -- ref 0: P ['book729_220', 0, 'b81_64', 0]
    have hget : refsData.getD 0 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 1189522, 663552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_64
      (fg := Row314FootRank.b81_64[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 1: P ['book729_76', 0, 'b243_119', 2]
    have hget : refsData.getD 1 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 675199378, 452984832⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_119
      (fg := Row314FootRank.b243_119[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 2: I ['b13824_8882', 1]
    have hget : refsData.getD 2 defaultRef = ⟨0, 28728585010, 10871635968, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_8882Path
      (r := Row314JointInterior.b13824_8882[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 3: I ['b41472_22194', 0]
    have hget : refsData.getD 3 defaultRef = ⟨0, 463603762, 301989888, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_22194Path
      (r := Row314JointInterior.b41472_22194[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 4: I ['b41472_12772', 0]
    have hget : refsData.getD 4 defaultRef = ⟨0, 1579979314, 1207959552, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_12772Path
      (r := Row314JointInterior.b41472_12772[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 5: I ['b41472_37042', 0]
    have hget : refsData.getD 5 defaultRef = ⟨0, 571723570, 301989888, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_37042Path
      (r := Row314JointInterior.b41472_37042[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 6: I ['b41472_10468', 0]
    have hget : refsData.getD 6 defaultRef = ⟨0, 1360415026, 603979776, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_10468Path
      (r := Row314JointInterior.b41472_10468[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 7: I ['b124416_106674', 4]
    have hget : refsData.getD 7 defaultRef = ⟨0, 110451958066, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_106674Path
      (r := Row314JointInterior.b124416_106674[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 8: I ['b41472_19684', 0]
    have hget : refsData.getD 8 defaultRef = ⟨0, 57001789234, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_19684Path
      (r := Row314JointInterior.b41472_19684[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 9: I ['b13824_11442', 12]
    have hget : refsData.getD 9 defaultRef = ⟨0, 13663044658, 4831838208, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_11442Path
      (r := Row314JointInterior.b13824_11442[12])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 10: P ['book729_114', 0, 'b81_73', 0]
    have hget : refsData.getD 10 defaultRef = ⟨1, 130977586, 113246208, 485650, 419904, 1263250, 663552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_114
      (g := Row314JointCheap.book729_114[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_73
      (fg := Row314FootRank.b81_73[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 11: I ['b124416_33970', 3]
    have hget : refsData.getD 11 defaultRef = ⟨0, 98417811250, 77309411328, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_33970Path
      (r := Row314JointInterior.b124416_33970[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 12: I ['b124416_60594', 0]
    have hget : refsData.getD 12 defaultRef = ⟨0, 1502115634, 603979776, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_60594Path
      (r := Row314JointInterior.b124416_60594[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 13: I ['b41472_100', 0]
    have hget : refsData.getD 13 defaultRef = ⟨0, 1209420082, 603979776, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_100Path
      (r := Row314JointInterior.b41472_100[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 14: I ['b41472_23140', 0]
    have hget : refsData.getD 14 defaultRef = ⟨0, 1881969202, 1207959552, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_23140Path
      (r := Row314JointInterior.b41472_23140[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 15: I ['b41472_18610', 0]
    have hget : refsData.getD 15 defaultRef = ⟨0, 831932722, 339738624, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_18610Path
      (r := Row314JointInterior.b41472_18610[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 16: P ['book729_600', 0, 'b81_73', 0]
    have hget : refsData.getD 16 defaultRef = ⟨1, 93228850, 113246208, 345682, 419904, 1263250, 663552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_600
      (g := Row314JointCheap.book729_600[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_73
      (fg := Row314FootRank.b81_73[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 17: I ['b4608_1202', 2]
    have hget : refsData.getD 17 defaultRef = ⟨0, 6913073458, 3057647616, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b4608_1202Path
      (r := Row314JointInterior.b4608_1202[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 18: I ['b124416_106674', 1]
    have hget : refsData.getD 18 defaultRef = ⟨0, 629058417202, 220150628352, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_106674Path
      (r := Row314JointInterior.b124416_106674[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 19: I ['b13824_8882', 3]
    have hget : refsData.getD 19 defaultRef = ⟨0, 817168637746, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_8882Path
      (r := Row314JointInterior.b13824_8882[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 20: I ['b13824_4274', 8]
    have hget : refsData.getD 20 defaultRef = ⟨0, 11157647410, 4831838208, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_4274Path
      (r := Row314JointInterior.b13824_4274[8])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 21: I ['b41472_31204', 0]
    have hget : refsData.getD 21 defaultRef = ⟨0, 1662404914, 603979776, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_31204Path
      (r := Row314JointInterior.b41472_31204[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 22: P ['book729_76', 0, 'b81_64', 0]
    have hget : refsData.getD 22 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 1189522, 663552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_64
      (fg := Row314FootRank.b81_64[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 23: P ['book729_87', 0, 'b81_73', 0]
    have hget : refsData.getD 23 defaultRef = ⟨1, 338088754, 301989888, 470098, 419904, 1263250, 663552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_87
      (g := Row314JointCheap.book729_87[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_73
      (fg := Row314FootRank.b81_73[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 24: I ['b41472_33508', 0]
    have hget : refsData.getD 24 defaultRef = ⟨0, 2183959090, 1207959552, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_33508Path
      (r := Row314JointInterior.b41472_33508[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 25: I ['b41472_30052', 0]
    have hget : refsData.getD 25 defaultRef = ⟨0, 66665465650, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_30052Path
      (r := Row314JointInterior.b41472_30052[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 26: I ['b13824_11442', 11]
    have hget : refsData.getD 26 defaultRef = ⟨0, 163956535858, 57982058496, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_11442Path
      (r := Row314JointInterior.b13824_11442[11])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 27: I ['b41472_21682', 10]
    have hget : refsData.getD 27 defaultRef = ⟨0, 3047461426, 1207959552, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_21682Path
      (r := Row314JointInterior.b41472_21682[10])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 28: I ['b4608_1202', 21]
    have hget : refsData.getD 28 defaultRef = ⟨0, 43697451826, 19327352832, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b4608_1202Path
      (r := Row314JointInterior.b4608_1202[21])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 29: I ['b13824_8882', 2]
    have hget : refsData.getD 29 defaultRef = ⟨0, 3677258870578, 1391569403904, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_8882Path
      (r := Row314JointInterior.b13824_8882[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 30: I ['b41472_26596', 5]
    have hget : refsData.getD 30 defaultRef = ⟨0, 129218978098, 48922361856, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_26596Path
      (r := Row314JointInterior.b41472_26596[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 31: I ['b13824_12978', 1]
    have hget : refsData.getD 31 defaultRef = ⟨0, 71887073842, 24461180928, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_12978Path
      (r := Row314JointInterior.b13824_12978[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 32: I ['b41472_10468', 6]
    have hget : refsData.getD 32 defaultRef = ⟨0, 87066560818, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_10468Path
      (r := Row314JointInterior.b41472_10468[6])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 33: I ['b4608_2738', 1]
    have hget : refsData.getD 33 defaultRef = ⟨0, 21152772658, 8153726976, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b4608_2738Path
      (r := Row314JointInterior.b4608_2738[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 34: I ['b41472_28338', 0]
    have hget : refsData.getD 34 defaultRef = ⟨0, 1620665650, 603979776, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_28338Path
      (r := Row314JointInterior.b41472_28338[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 35: I ['b41472_29874', 8]
    have hget : refsData.getD 35 defaultRef = ⟨0, 798515200306, 293534171136, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_29874Path
      (r := Row314JointInterior.b41472_29874[8])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 36: I ['b124416_6322', 19]
    have hget : refsData.getD 36 defaultRef = ⟨0, 16721791282, 8153726976, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_6322Path
      (r := Row314JointInterior.b124416_6322[19])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 37: I ['b41472_29874', 9]
    have hget : refsData.getD 37 defaultRef = ⟨0, 841234120498, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_29874Path
      (r := Row314JointInterior.b41472_29874[9])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 38: I ['b4608_2738', 2]
    have hget : refsData.getD 38 defaultRef = ⟨0, 601678870066, 231928233984, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b4608_2738Path
      (r := Row314JointInterior.b4608_2738[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 39: I ['b124416_31410', 10]
    have hget : refsData.getD 39 defaultRef = ⟨0, 174136494898, 77309411328, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_31410Path
      (r := Row314JointInterior.b124416_31410[10])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 40: I ['b124416_32946', 3]
    have hget : refsData.getD 40 defaultRef = ⟨0, 175090931506, 77309411328, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_32946Path
      (r := Row314JointInterior.b124416_32946[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 41: I ['b124416_103090', 0]
    have hget : refsData.getD 41 defaultRef = ⟨0, 874707590962, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_103090Path
      (r := Row314JointInterior.b124416_103090[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 42: I ['b41472_6834', 1]
    have hget : refsData.getD 42 defaultRef = ⟨0, 158860161586, 73383542784, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_6834Path
      (r := Row314JointInterior.b41472_6834[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 43: P ['book729_170', 0, 'b243_22', 0]
    have hget : refsData.getD 43 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 1287442, 1179648⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_170
      (g := Row314JointCheap.book729_170[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_22
      (fg := Row314FootRank.b243_22[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 44: P ['book729_357', 0, 'b81_73', 0]
    have hget : refsData.getD 44 defaultRef = ⟨1, 55480114, 113246208, 205714, 419904, 1263250, 663552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_357
      (g := Row314JointCheap.book729_357[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_73
      (fg := Row314FootRank.b81_73[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 45: I ['b124416_103090', 5]
    have hget : refsData.getD 45 defaultRef = ⟨0, 1312061386546, 463856467968, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_103090Path
      (r := Row314JointInterior.b124416_103090[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 46: I ['b41472_34660', 14]
    have hget : refsData.getD 46 defaultRef = ⟨0, 219230281522, 77309411328, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_34660Path
      (r := Row314JointInterior.b41472_34660[14])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 47: I ['b4608_1202', 3]
    have hget : refsData.getD 47 defaultRef = ⟨0, 21848725810, 9663676416, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b4608_1202Path
      (r := Row314JointInterior.b4608_1202[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 48: P ['book729_600', 0, 'b6561_600', 19]
    have hget : refsData.getD 48 defaultRef = ⟨1, 93228850, 113246208, 345682, 419904, 417170386, 382205952⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_600
      (g := Row314JointCheap.book729_600[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of6561_600
      (fg := Row314FootRank.b6561_600[19])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 49: I ['b41472_100', 5]
    have hget : refsData.getD 49 defaultRef = ⟨0, 77402884402, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_100Path
      (r := Row314JointInterior.b41472_100[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 50: I ['b13824_178', 5]
    have hget : refsData.getD 50 defaultRef = ⟨0, 39153226546, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_178Path
      (r := Row314JointInterior.b13824_178[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 51: I ['b124416_8370', 1]
    have hget : refsData.getD 51 defaultRef = ⟨0, 41255262514, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_8370Path
      (r := Row314JointInterior.b124416_8370[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 52: I ['b41472_19684', 2]
    have hget : refsData.getD 52 defaultRef = ⟨0, 72142889266, 48922361856, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_19684Path
      (r := Row314JointInterior.b41472_19684[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 53: I ['b41472_3762', 0]
    have hget : refsData.getD 53 defaultRef = ⟨0, 323264470834, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_3762Path
      (r := Row314JointInterior.b41472_3762[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 54: I ['b41472_2404', 0]
    have hget : refsData.getD 54 defaultRef = ⟨0, 1277989426, 1207959552, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_2404Path
      (r := Row314JointInterior.b41472_2404[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 55: I ['b4608_2738', 5]
    have hget : refsData.getD 55 defaultRef = ⟨0, 50139905842, 19327352832, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b4608_2738Path
      (r := Row314JointInterior.b4608_2738[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 56: P ['book729_90', 0, 'b729_491', 12]
    have hget : refsData.getD 56 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 44981650, 26873856⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_90
      (g := Row314JointCheap.book729_90[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_491
      (fg := Row314FootRank.b729_491[12])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 57: P ['book729_90', 0, 'b243_107', 0]
    have hget : refsData.getD 57 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 10200466, 7077888⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_90
      (g := Row314JointCheap.book729_90[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_107
      (fg := Row314FootRank.b243_107[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 58: I ['b41472_29874', 0]
    have hget : refsData.getD 58 defaultRef = ⟨0, 105154264882, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_29874Path
      (r := Row314JointInterior.b41472_29874[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 59: I ['b124416_20658', 11]
    have hget : refsData.getD 59 defaultRef = ⟨0, 167455434034, 77309411328, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_20658Path
      (r := Row314JointInterior.b124416_20658[11])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 60: P ['book729_413', 0, 'b81_28', 0]
    have hget : refsData.getD 60 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 198802, 147456⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 61: I ['b41472_40420', 0]
    have hget : refsData.getD 61 defaultRef = ⟨0, 76329142066, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_40420Path
      (r := Row314JointInterior.b41472_40420[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 62: I ['b41472_34660', 0]
    have hget : refsData.getD 62 defaultRef = ⟨0, 438460563250, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_34660Path
      (r := Row314JointInterior.b41472_34660[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 63: I ['b124416_106674', 3]
    have hget : refsData.getD 63 defaultRef = ⟨0, 35786434406194, 12524124635136, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_106674Path
      (r := Row314JointInterior.b124416_106674[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 64: I ['b41472_34660', 13]
    have hget : refsData.getD 64 defaultRef = ⟨0, 493268133682, 173946175488, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_34660Path
      (r := Row314JointInterior.b41472_34660[13])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 65: I ['b124416_49842', 19]
    have hget : refsData.getD 65 defaultRef = ⟨0, 371179480114, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_49842Path
      (r := Row314JointInterior.b124416_49842[19])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 66: P ['book729_185', 0, 'b81_28', 0]
    have hget : refsData.getD 66 defaultRef = ⟨1, 3029483314, 2415919104, 526546, 419904, 198802, 147456⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_185
      (g := Row314JointCheap.book729_185[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 67: I ['b124416_23730', 0]
    have hget : refsData.getD 67 defaultRef = ⟨0, 11506862386, 9663676416, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_23730Path
      (r := Row314JointInterior.b124416_23730[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 68: I ['b41472_13490', 3]
    have hget : refsData.getD 68 defaultRef = ⟨0, 719066147122, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_13490Path
      (r := Row314JointInterior.b41472_13490[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 69: I ['b41472_40420', 6]
    have hget : refsData.getD 69 defaultRef = ⟨0, 96604070194, 48922361856, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_40420Path
      (r := Row314JointInterior.b41472_40420[6])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 70: I ['b41472_6834', 15]
    have hget : refsData.getD 70 defaultRef = ⟨0, 669435420466, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_6834Path
      (r := Row314JointInterior.b41472_6834[15])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 71: I ['b124416_44722', 7]
    have hget : refsData.getD 71 defaultRef = ⟨0, 91204141618, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_44722Path
      (r := Row314JointInterior.b124416_44722[7])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 72: I ['b41472_17586', 8]
    have hget : refsData.getD 72 defaultRef = ⟨0, 93701016370, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_17586Path
      (r := Row314JointInterior.b41472_17586[8])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 73: I ['b41472_28338', 4]
    have hget : refsData.getD 73 defaultRef = ⟨0, 3241331506, 1207959552, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_28338Path
      (r := Row314JointInterior.b41472_28338[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 74: P ['book729_548', 0, 'b729_269', 0]
    have hget : refsData.getD 74 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 6461074, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_269
      (fg := Row314FootRank.b729_269[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 75: P ['book729_413', 0, 'b243_7', 18]
    have hget : refsData.getD 75 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 43726546, 42467328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_7
      (fg := Row314FootRank.b243_7[18])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 76: I ['b41472_23218', 9]
    have hget : refsData.getD 76 defaultRef = ⟨0, 120591431218, 77309411328, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_23218Path
      (r := Row314JointInterior.b41472_23218[9])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 77: I ['b13824_12978', 5]
    have hget : refsData.getD 77 defaultRef = ⟨0, 908794612018, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_12978Path
      (r := Row314JointInterior.b13824_12978[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 78: I ['b41472_40420', 1]
    have hget : refsData.getD 78 defaultRef = ⟨0, 144906105394, 73383542784, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_40420Path
      (r := Row314JointInterior.b41472_40420[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 79: I ['b41472_41138', 3]
    have hget : refsData.getD 79 defaultRef = ⟨0, 153996733234, 77309411328, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_41138Path
      (r := Row314JointInterior.b41472_41138[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 80: I ['b41472_15538', 16]
    have hget : refsData.getD 80 defaultRef = ⟨0, 183584291122, 77309411328, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_15538Path
      (r := Row314JointInterior.b41472_15538[16])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 81: P ['book729_212', 0, 'b81_28', 0]
    have hget : refsData.getD 81 defaultRef = ⟨1, 24366898, 18874368, 542098, 419904, 198802, 147456⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_212
      (g := Row314JointCheap.book729_212[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 82: I ['b124416_113842', 2]
    have hget : refsData.getD 82 defaultRef = ⟨0, 450715912498, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_113842Path
      (r := Row314JointInterior.b124416_113842[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 83: I ['b13824_178', 1]
    have hget : refsData.getD 83 defaultRef = ⟨0, 19576613170, 19327352832, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_178Path
      (r := Row314JointInterior.b13824_178[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 84: P ['book729_548', 0, 'b2187_844', 0]
    have hget : refsData.getD 84 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 2511367570, 1811939328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of2187_844
      (fg := Row314FootRank.b2187_844[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 85: P ['book729_220', 0, 'b81_28', 0]
    have hget : refsData.getD 85 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 198802, 147456⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 86: P ['book729_170', 0, 'b729_328', 0]
    have hget : refsData.getD 86 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 6842962, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_170
      (g := Row314JointCheap.book729_170[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_328
      (fg := Row314FootRank.b729_328[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 87: I ['b124416_115378', 1]
    have hget : refsData.getD 87 defaultRef = ⟨0, 452624785714, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_115378Path
      (r := Row314JointInterior.b124416_115378[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 88: I ['b124416_103090', 20]
    have hget : refsData.getD 88 defaultRef = ⟨0, 23063578930, 8153726976, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_103090Path
      (r := Row314JointInterior.b124416_103090[20])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 89: I ['b124416_6322', 5]
    have hget : refsData.getD 89 defaultRef = ⟨0, 267548663602, 130459631616, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_6322Path
      (r := Row314JointInterior.b124416_6322[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 90: P ['book729_76', 0, 'b81_28', 0]
    have hget : refsData.getD 90 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 198802, 147456⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 91: I ['b124416_113842', 3]
    have hget : refsData.getD 91 defaultRef = ⟨0, 901431825202, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_113842Path
      (r := Row314JointInterior.b124416_113842[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 92: I ['b41472_6834', 2]
    have hget : refsData.getD 92 defaultRef = ⟨0, 2259344521522, 1043677052928, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_6834Path
      (r := Row314JointInterior.b41472_6834[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 93: P ['book729_76', 0, 'b729_257', 17]
    have hget : refsData.getD 93 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 3191698, 2359296⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_257
      (fg := Row314FootRank.b729_257[17])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 94: I ['b41472_19684', 1]
    have hget : refsData.getD 94 defaultRef = ⟨0, 108214334002, 73383542784, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_19684Path
      (r := Row314JointInterior.b41472_19684[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 95: I ['b13824_12466', 2]
    have hget : refsData.getD 95 defaultRef = ⟨0, 23660367922, 8153726976, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_12466Path
      (r := Row314JointInterior.b13824_12466[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 96: P ['book243_123', 17, 'b81_73', 0]
    have hget : refsData.getD 96 defaultRef = ⟨1, 116486613298, 77309411328, 210898, 139968, 1263250, 663552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of243_123
      (g := Row314JointCheap.book243_123[17])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_73
      (fg := Row314FootRank.b81_73[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 97: P ['book729_212', 0, 'b243_22', 0]
    have hget : refsData.getD 97 defaultRef = ⟨1, 24366898, 18874368, 542098, 419904, 1287442, 1179648⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_212
      (g := Row314JointCheap.book729_212[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_22
      (fg := Row314FootRank.b243_22[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 98: I ['b124416_42162', 0]
    have hget : refsData.getD 98 defaultRef = ⟨0, 67806581554, 28991029248, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_42162Path
      (r := Row314JointInterior.b124416_42162[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 99: I ['b124416_32946', 1]
    have hget : refsData.getD 99 defaultRef = ⟨0, 3151636763698, 1391569403904, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_32946Path
      (r := Row314JointInterior.b124416_32946[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 100: I ['b41472_9394', 4]
    have hget : refsData.getD 100 defaultRef = ⟨0, 33752424754, 27518828544, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_9394Path
      (r := Row314JointInterior.b41472_9394[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 101: I ['b41472_41138', 2]
    have hget : refsData.getD 101 defaultRef = ⟨0, 519738974002, 260919263232, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_41138Path
      (r := Row314JointInterior.b41472_41138[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 102: P ['book729_170', 0, 'b81_28', 0]
    have hget : refsData.getD 102 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 198802, 147456⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_170
      (g := Row314JointCheap.book729_170[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 103: I ['b41472_6834', 4]
    have hget : refsData.getD 103 defaultRef = ⟨0, 334717707826, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_6834Path
      (r := Row314JointInterior.b41472_6834[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 104: I ['b41472_1714', 1]
    have hget : refsData.getD 104 defaultRef = ⟨0, 299600925490, 146767085568, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_1714Path
      (r := Row314JointInterior.b41472_1714[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 105: I ['b41472_31204', 18]
    have hget : refsData.getD 105 defaultRef = ⟨0, 359079457330, 130459631616, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_31204Path
      (r := Row314JointInterior.b41472_31204[18])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 106: I ['b41472_9394', 6]
    have hget : refsData.getD 106 defaultRef = ⟨0, 47410813234, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_9394Path
      (r := Row314JointInterior.b41472_9394[6])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 107: I ['b124416_6322', 10]
    have hget : refsData.getD 107 defaultRef = ⟨0, 634189418290, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_6322Path
      (r := Row314JointInterior.b124416_6322[10])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 108: I ['b41472_9316', 0]
    have hget : refsData.getD 108 defaultRef = ⟨0, 687942549298, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_9316Path
      (r := Row314JointInterior.b41472_9316[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2

end CollatzConjecture.R73ForestBridge
