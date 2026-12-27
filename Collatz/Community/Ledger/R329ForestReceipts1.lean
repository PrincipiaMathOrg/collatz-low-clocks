/- R329 forest receipt references 0..114 of 345 discharge
   to Floor LowDonors (generated cases; catalogue book/constructor
   names in comments, gate-form equalities by decide +kernel,
   arithmetic from the standalone receiptOk certificate in
   R329ForestData).  Payload n-a00d1bf322, kelvinleung component
   method.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329ForestReceiptLemmas

namespace CollatzConjecture.R329ForestBridge

open R329Forest
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

set_option maxHeartbeats 8000000 in
theorem ref_floor_part1 {idx : Nat} (hlo : 0 ≤ idx)
    (hhi : idx < 115) {f : Form} {z : Nat}
    (h : receiptOk f (refsData.getD idx defaultRef) = true) :
    Floor LowDonors (eval f z) := by
  interval_cases idx
  · -- ref 0: I ['b124416_106674', 4]
    have hget : refsData.getD 0 defaultRef = ⟨0, 110451958066, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_106674Path
      (r := Row314JointInterior.b124416_106674[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 1: I ['b13824_12978', 5]
    have hget : refsData.getD 1 defaultRef = ⟨0, 908794612018, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_12978Path
      (r := Row314JointInterior.b13824_12978[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 2: P ['book729_13', 0, 'b243_0', 12]
    have hget : refsData.getD 2 defaultRef = ⟨1, 614868274, 603979776, 427474, 419904, 8965522, 8957952⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_13
      (g := Row314JointCheap.book729_13[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_0
      (fg := Row314FootRank.b243_0[12])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 3: I ['b41472_40420', 0]
    have hget : refsData.getD 3 defaultRef = ⟨0, 76329142066, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_40420Path
      (r := Row314JointInterior.b41472_40420[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 4: P ['book729_220', 0, 'b81_64', 0]
    have hget : refsData.getD 4 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 1189522, 663552⟩ := by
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
  · -- ref 5: I ['b41472_12772', 0]
    have hget : refsData.getD 5 defaultRef = ⟨0, 1579979314, 1207959552, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_12772Path
      (r := Row314JointInterior.b41472_12772[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 6: I ['b41472_13490', 3]
    have hget : refsData.getD 6 defaultRef = ⟨0, 719066147122, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_13490Path
      (r := Row314JointInterior.b41472_13490[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 7: P ['book729_114', 0, 'b81_73', 0]
    have hget : refsData.getD 7 defaultRef = ⟨1, 130977586, 113246208, 485650, 419904, 1263250, 663552⟩ := by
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
  · -- ref 8: P ['book729_357', 0, 'b81_73', 0]
    have hget : refsData.getD 8 defaultRef = ⟨1, 55480114, 113246208, 205714, 419904, 1263250, 663552⟩ := by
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
  · -- ref 9: I ['b41472_35506', 9]
    have hget : refsData.getD 9 defaultRef = ⟨0, 883229340466, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_35506Path
      (r := Row314JointInterior.b41472_35506[9])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 10: I ['b41472_23218', 9]
    have hget : refsData.getD 10 defaultRef = ⟨0, 120591431218, 77309411328, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_23218Path
      (r := Row314JointInterior.b41472_23218[9])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 11: I ['b124416_20658', 11]
    have hget : refsData.getD 11 defaultRef = ⟨0, 167455434034, 77309411328, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_20658Path
      (r := Row314JointInterior.b124416_20658[11])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 12: P ['book729_87', 0, 'b81_73', 0]
    have hget : refsData.getD 12 defaultRef = ⟨1, 338088754, 301989888, 470098, 419904, 1263250, 663552⟩ := by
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
  · -- ref 13: I ['b41472_28338', 0]
    have hget : refsData.getD 13 defaultRef = ⟨0, 1620665650, 603979776, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_28338Path
      (r := Row314JointInterior.b41472_28338[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 14: I ['b41472_22194', 0]
    have hget : refsData.getD 14 defaultRef = ⟨0, 463603762, 301989888, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_22194Path
      (r := Row314JointInterior.b41472_22194[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 15: I ['b41472_28338', 4]
    have hget : refsData.getD 15 defaultRef = ⟨0, 3241331506, 1207959552, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_28338Path
      (r := Row314JointInterior.b41472_28338[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 16: I ['b124416_106674', 3]
    have hget : refsData.getD 16 defaultRef = ⟨0, 35786434406194, 12524124635136, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_106674Path
      (r := Row314JointInterior.b124416_106674[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 17: P ['book729_413', 0, 'b81_69', 0]
    have hget : refsData.getD 17 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 8750098, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_69
      (fg := Row314FootRank.b81_69[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 18: I ['b41472_33508', 0]
    have hget : refsData.getD 18 defaultRef = ⟨0, 2183959090, 1207959552, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_33508Path
      (r := Row314JointInterior.b41472_33508[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 19: I ['b124416_75954', 1]
    have hget : refsData.getD 19 defaultRef = ⟨0, 7781610034, 4831838208, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_75954Path
      (r := Row314JointInterior.b124416_75954[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 20: I ['b41472_2404', 0]
    have hget : refsData.getD 20 defaultRef = ⟨0, 1277989426, 1207959552, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_2404Path
      (r := Row314JointInterior.b41472_2404[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 21: I ['b13824_12978', 1]
    have hget : refsData.getD 21 defaultRef = ⟨0, 71887073842, 24461180928, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_12978Path
      (r := Row314JointInterior.b13824_12978[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 22: I ['b41472_40420', 6]
    have hget : refsData.getD 22 defaultRef = ⟨0, 96604070194, 48922361856, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_40420Path
      (r := Row314JointInterior.b41472_40420[6])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 23: I ['b41472_40420', 1]
    have hget : refsData.getD 23 defaultRef = ⟨0, 144906105394, 73383542784, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_40420Path
      (r := Row314JointInterior.b41472_40420[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 24: I ['b41472_13490', 1]
    have hget : refsData.getD 24 defaultRef = ⟨0, 75839007538, 32614907904, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_13490Path
      (r := Row314JointInterior.b41472_13490[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 25: I ['b41472_31204', 0]
    have hget : refsData.getD 25 defaultRef = ⟨0, 1662404914, 603979776, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_31204Path
      (r := Row314JointInterior.b41472_31204[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 26: R [9]
    have hget : refsData.getD 26 defaultRef = ⟨3, 678889313074, 463856467968, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact direct_floor h1 h2
      (fun t => Row314DirectSupport.Donors.gate9 t)
  · -- ref 27: I ['b41472_3762', 0]
    have hget : refsData.getD 27 defaultRef = ⟨0, 323264470834, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_3762Path
      (r := Row314JointInterior.b41472_3762[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 28: I ['b124416_77490', 1]
    have hget : refsData.getD 28 defaultRef = ⟨0, 405539218738, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_77490Path
      (r := Row314JointInterior.b124416_77490[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 29: I ['b13824_4274', 8]
    have hget : refsData.getD 29 defaultRef = ⟨0, 11157647410, 4831838208, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_4274Path
      (r := Row314JointInterior.b13824_4274[8])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 30: I ['b124416_86194', 2]
    have hget : refsData.getD 30 defaultRef = ⟨0, 832712347954, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_86194Path
      (r := Row314JointInterior.b124416_86194[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 31: P ['book729_90', 0, 'b81_28', 0]
    have hget : refsData.getD 31 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 198802, 147456⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_90
      (g := Row314JointCheap.book729_90[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 32: I ['b41472_23140', 0]
    have hget : refsData.getD 32 defaultRef = ⟨0, 1881969202, 1207959552, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_23140Path
      (r := Row314JointInterior.b41472_23140[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 33: P ['book729_600', 0, 'b243_102', 9]
    have hget : refsData.getD 33 defaultRef = ⟨1, 93228850, 113246208, 345682, 419904, 26812882, 18874368⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_600
      (g := Row314JointCheap.book729_600[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_102
      (fg := Row314FootRank.b243_102[9])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 34: I ['b13824_11442', 12]
    have hget : refsData.getD 34 defaultRef = ⟨0, 13663044658, 4831838208, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_11442Path
      (r := Row314JointInterior.b13824_11442[12])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 35: I ['b41472_37042', 0]
    have hget : refsData.getD 35 defaultRef = ⟨0, 571723570, 301989888, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_37042Path
      (r := Row314JointInterior.b41472_37042[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 36: I ['b4608_1202', 21]
    have hget : refsData.getD 36 defaultRef = ⟨0, 43697451826, 19327352832, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b4608_1202Path
      (r := Row314JointInterior.b4608_1202[21])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 37: I ['b41472_17586', 8]
    have hget : refsData.getD 37 defaultRef = ⟨0, 93701016370, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_17586Path
      (r := Row314JointInterior.b41472_17586[8])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 38: I ['b41472_29874', 0]
    have hget : refsData.getD 38 defaultRef = ⟨0, 105154264882, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_29874Path
      (r := Row314JointInterior.b41472_29874[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 39: I ['b41472_10468', 0]
    have hget : refsData.getD 39 defaultRef = ⟨0, 1360415026, 603979776, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_10468Path
      (r := Row314JointInterior.b41472_10468[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 40: P ['book729_76', 0, 'b729_105', 0]
    have hget : refsData.getD 40 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 172785682, 150994944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_105
      (fg := Row314FootRank.b729_105[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 41: I ['b41472_21682', 10]
    have hget : refsData.getD 41 defaultRef = ⟨0, 3047461426, 1207959552, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_21682Path
      (r := Row314JointInterior.b41472_21682[10])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 42: P ['book729_656', 0, 'b729_435', 0]
    have hget : refsData.getD 42 defaultRef = ⟨1, 25482034, 28311552, 377938, 419904, 30142162, 18874368⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_656
      (g := Row314JointCheap.book729_656[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_435
      (fg := Row314FootRank.b729_435[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 43: P ['book729_548', 0, 'b19683_13242', 5]
    have hget : refsData.getD 43 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 163672083154, 97844723712⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of19683_13242
      (fg := Row314FootRank.b19683_13242[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 44: P ['book729_653', 0, 'b81_28', 1]
    have hget : refsData.getD 44 defaultRef = ⟨1, 36643553074, 19327352832, 796114, 419904, 111826, 82944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_653
      (g := Row314JointCheap.book729_653[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 45: I ['b13824_12466', 3]
    have hget : refsData.getD 45 defaultRef = ⟨0, 897341361202, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_12466Path
      (r := Row314JointInterior.b13824_12466[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 46: I ['b41472_18610', 0]
    have hget : refsData.getD 46 defaultRef = ⟨0, 831932722, 339738624, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_18610Path
      (r := Row314JointInterior.b41472_18610[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 47: I ['b41472_26596', 5]
    have hget : refsData.getD 47 defaultRef = ⟨0, 129218978098, 48922361856, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_26596Path
      (r := Row314JointInterior.b41472_26596[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 48: I ['b124416_60594', 0]
    have hget : refsData.getD 48 defaultRef = ⟨0, 1502115634, 603979776, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_60594Path
      (r := Row314JointInterior.b124416_60594[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 49: P ['book729_656', 0, 'b243_22', 0]
    have hget : refsData.getD 49 defaultRef = ⟨1, 25482034, 28311552, 377938, 419904, 1287442, 1179648⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_656
      (g := Row314JointCheap.book729_656[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_22
      (fg := Row314FootRank.b243_22[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 50: P ['book729_76', 0, 'b81_64', 0]
    have hget : refsData.getD 50 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 1189522, 663552⟩ := by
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
  · -- ref 51: I ['b124416_6322', 5]
    have hget : refsData.getD 51 defaultRef = ⟨0, 267548663602, 130459631616, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_6322Path
      (r := Row314JointInterior.b124416_6322[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 52: I ['b41472_100', 0]
    have hget : refsData.getD 52 defaultRef = ⟨0, 1209420082, 603979776, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_100Path
      (r := Row314JointInterior.b41472_100[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 53: I ['b124416_6322', 9]
    have hget : refsData.getD 53 defaultRef = ⟨0, 951284132146, 463856467968, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_6322Path
      (r := Row314JointInterior.b124416_6322[9])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 54: P ['book729_220', 0, 'b243_212', 29]
    have hget : refsData.getD 54 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 19888210, 10616832⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_212
      (fg := Row314FootRank.b243_212[29])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 55: I ['b124416_79026', 15]
    have hget : refsData.getD 55 defaultRef = ⟨0, 2444688561970, 927712935936, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_79026Path
      (r := Row314JointInterior.b124416_79026[15])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 56: P ['book729_90', 0, 'b243_107', 0]
    have hget : refsData.getD 56 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 10200466, 7077888⟩ := by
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
  · -- ref 57: P ['book729_600', 0, 'b81_73', 0]
    have hget : refsData.getD 57 defaultRef = ⟨1, 93228850, 113246208, 345682, 419904, 1263250, 663552⟩ := by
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
  · -- ref 58: I ['b124416_37554', 0]
    have hget : refsData.getD 58 defaultRef = ⟨0, 5561070130, 2415919104, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_37554Path
      (r := Row314JointInterior.b124416_37554[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 59: F ['b243_104', 12]
    have hget : refsData.getD 59 defaultRef = ⟨2, 36658, 82944, 65170, 147456, 2588950162, 1811939328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact floor127_floor Row314FootRank.CompanionBook.of243_104
      (fg := Row314FootRank.b243_104[12])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2 h3 h4
  · -- ref 60: P ['book19683_19383', 0, 'b729_269', 0]
    have hget : refsData.getD 60 defaultRef = ⟨1, 153441063730, 77309411328, 22502098, 11337408, 6461074, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of19683_19383
      (g := Row314JointCheap.book19683_19383[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_269
      (fg := Row314FootRank.b729_269[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 61: P ['book729_170', 0, 'b81_28', 0]
    have hget : refsData.getD 61 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 198802, 147456⟩ := by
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
  · -- ref 62: P ['book729_76', 0, 'b81_28', 0]
    have hget : refsData.getD 62 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 198802, 147456⟩ := by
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
  · -- ref 63: P ['book729_220', 0, 'b243_23', 0]
    have hget : refsData.getD 63 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 2584594, 2359296⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_23
      (fg := Row314FootRank.b243_23[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 64: P ['book729_90', 0, 'b729_491', 12]
    have hget : refsData.getD 64 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 44981650, 26873856⟩ := by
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
  · -- ref 65: P ['book729_357', 0, 'b81_28', 0]
    have hget : refsData.getD 65 defaultRef = ⟨1, 55480114, 113246208, 205714, 419904, 198802, 147456⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_357
      (g := Row314JointCheap.book729_357[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 66: I ['b4608_2738', 1]
    have hget : refsData.getD 66 defaultRef = ⟨0, 21152772658, 8153726976, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b4608_2738Path
      (r := Row314JointInterior.b4608_2738[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 67: P ['book729_220', 0, 'b243_22', 0]
    have hget : refsData.getD 67 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 1287442, 1179648⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_22
      (fg := Row314FootRank.b243_22[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 68: I ['b124416_8370', 1]
    have hget : refsData.getD 68 defaultRef = ⟨0, 41255262514, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_8370Path
      (r := Row314JointInterior.b124416_8370[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 69: I ['b124416_106674', 1]
    have hget : refsData.getD 69 defaultRef = ⟨0, 629058417202, 220150628352, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_106674Path
      (r := Row314JointInterior.b124416_106674[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 70: I ['b13824_8882', 3]
    have hget : refsData.getD 70 defaultRef = ⟨0, 817168637746, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_8882Path
      (r := Row314JointInterior.b13824_8882[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 71: P ['book729_548', 0, 'b243_22', 0]
    have hget : refsData.getD 71 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 1287442, 1179648⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_22
      (fg := Row314FootRank.b243_22[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 72: P ['book729_87', 0, 'b243_157', 2]
    have hget : refsData.getD 72 defaultRef = ⟨1, 338088754, 301989888, 470098, 419904, 69940882, 42467328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_87
      (g := Row314JointCheap.book729_87[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_157
      (fg := Row314FootRank.b243_157[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 73: I ['b124416_6322', 19]
    have hget : refsData.getD 73 defaultRef = ⟨0, 16721791282, 8153726976, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_6322Path
      (r := Row314JointInterior.b124416_6322[19])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 74: I ['b124416_42162', 0]
    have hget : refsData.getD 74 defaultRef = ⟨0, 67806581554, 28991029248, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_42162Path
      (r := Row314JointInterior.b124416_42162[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 75: I ['b124416_44722', 7]
    have hget : refsData.getD 75 defaultRef = ⟨0, 91204141618, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_44722Path
      (r := Row314JointInterior.b124416_44722[7])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 76: P ['book729_548', 0, 'b81_28', 0]
    have hget : refsData.getD 76 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 198802, 147456⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 77: I ['b13824_4274', 1]
    have hget : refsData.getD 77 defaultRef = ⟨0, 56485589554, 24461180928, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_4274Path
      (r := Row314JointInterior.b13824_4274[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 78: P ['book729_220', 0, 'b2187_492', 15]
    have hget : refsData.getD 78 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 6503122, 5308416⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of2187_492
      (fg := Row314FootRank.b2187_492[15])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 79: P ['book729_170', 0, 'b243_22', 0]
    have hget : refsData.getD 79 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 1287442, 1179648⟩ := by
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
  · -- ref 80: P ['book729_220', 0, 'b81_25', 0]
    have hget : refsData.getD 80 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 6186898, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_25
      (fg := Row314FootRank.b81_25[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 81: P ['book729_548', 0, 'b729_452', 0]
    have hget : refsData.getD 81 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 15291154, 9437184⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_452
      (fg := Row314FootRank.b729_452[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 82: I ['b124416_65202', 1]
    have hget : refsData.getD 82 defaultRef = ⟨0, 658577626930, 260919263232, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_65202Path
      (r := Row314JointInterior.b124416_65202[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 83: I ['b41472_15538', 0]
    have hget : refsData.getD 83 defaultRef = ⟨0, 34422054706, 14495514624, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_15538Path
      (r := Row314JointInterior.b41472_15538[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 84: I ['b4608_1202', 2]
    have hget : refsData.getD 84 defaultRef = ⟨0, 6913073458, 3057647616, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b4608_1202Path
      (r := Row314JointInterior.b4608_1202[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 85: P ['book729_87', 0, 'b81_28', 0]
    have hget : refsData.getD 85 defaultRef = ⟨1, 338088754, 301989888, 470098, 419904, 198802, 147456⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_87
      (g := Row314JointCheap.book729_87[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 86: I ['b13824_8882', 2]
    have hget : refsData.getD 86 defaultRef = ⟨0, 3677258870578, 1391569403904, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_8882Path
      (r := Row314JointInterior.b13824_8882[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 87: P ['book729_76', 0, 'b243_201', 6]
    have hget : refsData.getD 87 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 69004882, 37748736⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_201
      (fg := Row314FootRank.b243_201[6])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 88: P ['book729_220', 3, 'b729_507', 8]
    have hget : refsData.getD 88 defaultRef = ⟨1, 786368818, 603979776, 546706, 419904, 486095698, 286654464⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[3])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_507
      (fg := Row314FootRank.b729_507[8])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 89: P ['book729_220', 3, 'b81_64', 0]
    have hget : refsData.getD 89 defaultRef = ⟨1, 786368818, 603979776, 546706, 419904, 1189522, 663552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[3])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_64
      (fg := Row314FootRank.b81_64[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 90: I ['b41472_41138', 3]
    have hget : refsData.getD 90 defaultRef = ⟨0, 153996733234, 77309411328, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_41138Path
      (r := Row314JointInterior.b41472_41138[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 91: I ['b13824_178', 5]
    have hget : refsData.getD 91 defaultRef = ⟨0, 39153226546, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_178Path
      (r := Row314JointInterior.b13824_178[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 92: I ['b41472_10468', 5]
    have hget : refsData.getD 92 defaultRef = ⟨0, 3134396224306, 1391569403904, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_10468Path
      (r := Row314JointInterior.b41472_10468[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 93: P ['book729_600', 0, 'b2187_1572', 0]
    have hget : refsData.getD 93 defaultRef = ⟨1, 93228850, 113246208, 345682, 419904, 8305383250, 4831838208⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_600
      (g := Row314JointCheap.book729_600[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of2187_1572
      (fg := Row314FootRank.b2187_1572[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 94: P ['book729_76', 0, 'b243_78', 2]
    have hget : refsData.getD 94 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 1796310226, 1358954496⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_78
      (fg := Row314FootRank.b243_78[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 95: P ['book729_48', 0, 'b81_19', 0]
    have hget : refsData.getD 95 defaultRef = ⟨1, 160966450, 150994944, 447634, 419904, 820882, 663552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_48
      (g := Row314JointCheap.book729_48[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_19
      (fg := Row314FootRank.b81_19[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 96: P ['book729_114', 0, 'b81_28', 0]
    have hget : refsData.getD 96 defaultRef = ⟨1, 130977586, 113246208, 485650, 419904, 198802, 147456⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_114
      (g := Row314JointCheap.book729_114[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 97: I ['b41472_6834', 3]
    have hget : refsData.getD 97 defaultRef = ⟨0, 9037378086706, 4174708211712, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_6834Path
      (r := Row314JointInterior.b41472_6834[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 98: P ['book729_220', 0, 'b243_239', 1]
    have hget : refsData.getD 98 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 149815954, 75497472⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_239
      (fg := Row314FootRank.b243_239[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 99: I ['b41472_9394', 6]
    have hget : refsData.getD 99 defaultRef = ⟨0, 47410813234, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_9394Path
      (r := Row314JointInterior.b41472_9394[6])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 100: I ['b124416_113842', 3]
    have hget : refsData.getD 100 defaultRef = ⟨0, 901431825202, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_113842Path
      (r := Row314JointInterior.b124416_113842[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 101: P ['book729_170', 0, 'b243_27', 0]
    have hget : refsData.getD 101 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 5246866, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_170
      (g := Row314JointCheap.book729_170[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_27
      (fg := Row314FootRank.b243_27[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 102: I ['b124416_103090', 20]
    have hget : refsData.getD 102 defaultRef = ⟨0, 23063578930, 8153726976, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_103090Path
      (r := Row314JointInterior.b124416_103090[20])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 103: I ['b124416_20146', 1]
    have hget : refsData.getD 103 defaultRef = ⟨0, 44913938482, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_20146Path
      (r := Row314JointInterior.b124416_20146[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 104: I ['b41472_18610', 3]
    have hget : refsData.getD 104 defaultRef = ⟨0, 378621828658, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_18610Path
      (r := Row314JointInterior.b41472_18610[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 105: P ['book729_67', 0, 'b81_69', 0]
    have hget : refsData.getD 105 defaultRef = ⟨1, 3957645106, 3623878656, 458578, 419904, 8750098, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_67
      (g := Row314JointCheap.book729_67[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_69
      (fg := Row314FootRank.b81_69[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 106: I ['b4608_2738', 5]
    have hget : refsData.getD 106 defaultRef = ⟨0, 50139905842, 19327352832, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b4608_2738Path
      (r := Row314JointInterior.b4608_2738[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 107: I ['b41472_1714', 14]
    have hget : refsData.getD 107 defaultRef = ⟨0, 315628964146, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_1714Path
      (r := Row314JointInterior.b41472_1714[14])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 108: P ['book729_90', 0, 'b729_437', 0]
    have hget : refsData.getD 108 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 67936402, 42467328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_90
      (g := Row314JointCheap.book729_90[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_437
      (fg := Row314FootRank.b729_437[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 109: P ['book729_548', 0, 'b243_27', 0]
    have hget : refsData.getD 109 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 5246866, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_27
      (fg := Row314FootRank.b243_27[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 110: I ['b13824_12466', 2]
    have hget : refsData.getD 110 defaultRef = ⟨0, 23660367922, 8153726976, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_12466Path
      (r := Row314JointInterior.b13824_12466[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 111: I ['b41472_10468', 12]
    have hget : refsData.getD 111 defaultRef = ⟨0, 10578587141170, 4696546738176, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_10468Path
      (r := Row314JointInterior.b41472_10468[12])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 112: I ['b41472_10468', 13]
    have hget : refsData.getD 112 defaultRef = ⟨0, 4701594288178, 2087354105856, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_10468Path
      (r := Row314JointInterior.b41472_10468[13])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 113: I ['b41472_10468', 4]
    have hget : refsData.getD 113 defaultRef = ⟨0, 2089597482802, 927712935936, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_10468Path
      (r := Row314JointInterior.b41472_10468[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 114: P ['book729_220', 0, 'b27_13', 23]
    have hget : refsData.getD 114 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 14052754, 9437184⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of27_13
      (fg := Row314FootRank.b27_13[23])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4

end CollatzConjecture.R329ForestBridge
