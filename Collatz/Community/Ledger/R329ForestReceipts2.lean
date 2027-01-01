/- R329 forest receipt references 115..229 of 345 discharge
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

/-- Local unfolding equation for `receiptOk`.  Using this private
    equation in `simp only` avoids generating `receiptOk.eq_1`, which
    already exists as a theorem of the part-1 receipts file in the
    full ledger and caused the part-2 land check to be rejected for
    a name collision (repair 2026-12-14, findings n-e91943b6c7). -/
private theorem receiptOk_unfold_part2 (f : Form) (ref : RefData) :
    receiptOk f ref =
      if ref.tag == 0 then
        (f.1 % ref.y == ref.x % ref.y) && (f.2 % ref.y == 0)
      else
        let u := (f.1 - ref.x) / ref.y
        let m := f.2 / ref.y
        (f.1 == ref.x + ref.y * u) && (f.2 == ref.y * m) &&
        (if ref.tag == 3 then true
         else ((ref.cx + ref.cs * u) % ref.fy == ref.fx % ref.fy) &&
              ((ref.cs * m) % ref.fy == 0)) := rfl

set_option maxHeartbeats 8000000 in
theorem ref_floor_part2 {idx : Nat} (hlo : 115 ≤ idx)
    (hhi : idx < 230) {f : Form} {z : Nat}
    (h : receiptOk f (refsData.getD idx defaultRef) = true) :
    Floor LowDonors (eval f z) := by
  interval_cases idx
  · -- ref 115: P ['book729_413', 0, 'b729_328', 0]
    have hget : refsData.getD 115 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 6842962, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_328
      (fg := Row314FootRank.b729_328[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 116: P ['book729_357', 0, 'b243_77', 14]
    have hget : refsData.getD 116 defaultRef = ⟨1, 55480114, 113246208, 205714, 419904, 13989970, 10616832⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_357
      (g := Row314JointCheap.book729_357[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_77
      (fg := Row314FootRank.b243_77[14])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 117: P ['book729_548', 0, 'b81_69', 0]
    have hget : refsData.getD 117 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 8750098, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_69
      (fg := Row314FootRank.b81_69[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 118: P ['book729_67', 0, 'b243_22', 0]
    have hget : refsData.getD 118 defaultRef = ⟨1, 3957645106, 3623878656, 458578, 419904, 1287442, 1179648⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_67
      (g := Row314JointCheap.book729_67[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_22
      (fg := Row314FootRank.b243_22[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 119: I ['b124416_6322', 18]
    have hget : refsData.getD 119 defaultRef = ⟨0, 1902568252978, 927712935936, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_6322Path
      (r := Row314JointInterior.b124416_6322[18])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 120: P ['book729_600', 0, 'b81_28', 0]
    have hget : refsData.getD 120 defaultRef = ⟨1, 93228850, 113246208, 345682, 419904, 198802, 147456⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_600
      (g := Row314JointCheap.book729_600[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 121: I ['b41472_28338', 2]
    have hget : refsData.getD 121 defaultRef = ⟨0, 103722607666, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_28338Path
      (r := Row314JointInterior.b41472_28338[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 122: I ['b41472_16050', 2]
    have hget : refsData.getD 122 defaultRef = ⟨0, 1107232325938, 463856467968, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_16050Path
      (r := Row314JointInterior.b41472_16050[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 123: I ['b4608_1202', 3]
    have hget : refsData.getD 123 defaultRef = ⟨0, 21848725810, 9663676416, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b4608_1202Path
      (r := Row314JointInterior.b4608_1202[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 124: I ['b41472_26596', 4]
    have hget : refsData.getD 124 defaultRef = ⟨0, 38287104562, 14495514624, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_26596Path
      (r := Row314JointInterior.b41472_26596[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 125: I ['b124416_113842', 2]
    have hget : refsData.getD 125 defaultRef = ⟨0, 450715912498, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_113842Path
      (r := Row314JointInterior.b124416_113842[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 126: I ['b41472_17074', 4]
    have hget : refsData.getD 126 defaultRef = ⟨0, 372895192882, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_17074Path
      (r := Row314JointInterior.b41472_17074[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 127: I ['b13824_8882', 1]
    have hget : refsData.getD 127 defaultRef = ⟨0, 28728585010, 10871635968, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_8882Path
      (r := Row314JointInterior.b13824_8882[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 128: P ['book729_220', 0, 'b729_488', 0]
    have hget : refsData.getD 128 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 2016919954, 1207959552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_488
      (fg := Row314FootRank.b729_488[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 129: I ['b124416_23730', 0]
    have hget : refsData.getD 129 defaultRef = ⟨0, 11506862386, 9663676416, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_23730Path
      (r := Row314JointInterior.b124416_23730[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 130: P ['book729_170', 0, 'b729_328', 0]
    have hget : refsData.getD 130 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 6842962, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_170
      (g := Row314JointCheap.book729_170[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_328
      (fg := Row314FootRank.b729_328[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 131: P ['book729_600', 0, 'b729_573', 1]
    have hget : refsData.getD 131 defaultRef = ⟨1, 93228850, 113246208, 345682, 419904, 269720722, 150994944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_600
      (g := Row314JointCheap.book729_600[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_573
      (fg := Row314FootRank.b729_573[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 132: P ['book729_357', 0, 'b81_69', 0]
    have hget : refsData.getD 132 defaultRef = ⟨1, 55480114, 113246208, 205714, 419904, 8750098, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_357
      (g := Row314JointCheap.book729_357[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_69
      (fg := Row314FootRank.b81_69[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 133: P ['book729_76', 0, 'b243_211', 0]
    have hget : refsData.getD 133 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 70558354, 37748736⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_211
      (fg := Row314FootRank.b243_211[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 134: P ['book729_76', 0, 'b19683_7263', 5]
    have hget : refsData.getD 134 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 29069074, 21233664⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of19683_7263
      (fg := Row314FootRank.b19683_7263[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 135: P ['book729_76', 0, 'b729_248', 1]
    have hget : refsData.getD 135 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 404809426, 301989888⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_248
      (fg := Row314FootRank.b729_248[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 136: I ['b41472_34660', 14]
    have hget : refsData.getD 136 defaultRef = ⟨0, 219230281522, 77309411328, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_34660Path
      (r := Row314JointInterior.b41472_34660[14])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 137: P ['book729_212', 0, 'b729_476', 0]
    have hget : refsData.getD 137 defaultRef = ⟨1, 24366898, 18874368, 542098, 419904, 62407378, 37748736⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_212
      (g := Row314JointCheap.book729_212[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_476
      (fg := Row314FootRank.b729_476[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 138: I ['b41472_19684', 0]
    have hget : refsData.getD 138 defaultRef = ⟨0, 57001789234, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_19684Path
      (r := Row314JointInterior.b41472_19684[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 139: P ['book729_656', 0, 'b243_27', 0]
    have hget : refsData.getD 139 defaultRef = ⟨1, 25482034, 28311552, 377938, 419904, 5246866, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_656
      (g := Row314JointCheap.book729_656[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_27
      (fg := Row314FootRank.b243_27[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 140: I ['b13824_178', 2]
    have hget : refsData.getD 140 defaultRef = ⟨0, 1057137117490, 1043677052928, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_178Path
      (r := Row314JointInterior.b13824_178[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 141: P ['book729_548', 0, 'b2187_844', 0]
    have hget : refsData.getD 141 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 2511367570, 1811939328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of2187_844
      (fg := Row314FootRank.b2187_844[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 142: P ['book729_357', 0, 'b243_157', 2]
    have hget : refsData.getD 142 defaultRef = ⟨1, 55480114, 113246208, 205714, 419904, 69940882, 42467328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_357
      (g := Row314JointCheap.book729_357[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_157
      (fg := Row314FootRank.b243_157[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 143: I ['b41472_34660', 0]
    have hget : refsData.getD 143 defaultRef = ⟨0, 438460563250, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_34660Path
      (r := Row314JointInterior.b41472_34660[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 144: P ['book729_76', 0, 'b243_157', 1]
    have hget : refsData.getD 144 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 8742610, 5308416⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_157
      (fg := Row314FootRank.b243_157[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 145: R [11]
    have hget : refsData.getD 145 defaultRef = ⟨3, 524270490418, 463856467968, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact direct_floor h1 h2
      (fun t => Row314DirectSupport.Donors.gate11 t)
  · -- ref 146: P ['book729_76', 0, 'b81_69', 0]
    have hget : refsData.getD 146 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 8750098, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_69
      (fg := Row314FootRank.b81_69[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 147: P ['book729_87', 0, 'b81_25', 0]
    have hget : refsData.getD 147 defaultRef = ⟨1, 338088754, 301989888, 470098, 419904, 6186898, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_87
      (g := Row314JointCheap.book729_87[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_25
      (fg := Row314FootRank.b81_25[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 148: P ['book729_413', 0, 'b243_205', 18]
    have hget : refsData.getD 148 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 52219666, 28311552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_205
      (fg := Row314FootRank.b243_205[18])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 149: P ['book729_548', 0, 'b243_7', 18]
    have hget : refsData.getD 149 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 43726546, 42467328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_7
      (fg := Row314FootRank.b243_7[18])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 150: P ['book729_114', 0, 'b2187_1453', 0]
    have hget : refsData.getD 150 defaultRef = ⟨1, 130977586, 113246208, 485650, 419904, 12063705490, 7247757312⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_114
      (g := Row314JointCheap.book729_114[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of2187_1453
      (fg := Row314FootRank.b2187_1453[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 151: P ['book729_413', 0, 'b81_28', 0]
    have hget : refsData.getD 151 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 198802, 147456⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 152: P ['book729_656', 0, 'b81_28', 0]
    have hget : refsData.getD 152 defaultRef = ⟨1, 25482034, 28311552, 377938, 419904, 198802, 147456⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_656
      (g := Row314JointCheap.book729_656[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 153: P ['book729_185', 20, 'b81_28', 1]
    have hget : refsData.getD 153 defaultRef = ⟨1, 436245663538, 347892350976, 526546, 419904, 111826, 82944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_185
      (g := Row314JointCheap.book729_185[20])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 154: I ['b124416_27314', 2]
    have hget : refsData.getD 154 defaultRef = ⟨0, 343182656818, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_27314Path
      (r := Row314JointInterior.b124416_27314[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 155: P ['book729_413', 0, 'b243_7', 18]
    have hget : refsData.getD 155 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 43726546, 42467328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_7
      (fg := Row314FootRank.b243_7[18])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 156: P ['book729_212', 0, 'b243_23', 0]
    have hget : refsData.getD 156 defaultRef = ⟨1, 24366898, 18874368, 542098, 419904, 2584594, 2359296⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_212
      (g := Row314JointCheap.book729_212[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_23
      (fg := Row314FootRank.b243_23[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 157: I ['b41472_30052', 7]
    have hget : refsData.getD 157 defaultRef = ⟨0, 84373479730, 48922361856, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_30052Path
      (r := Row314JointInterior.b41472_30052[7])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 158: P ['book729_114', 0, 'b243_23', 0]
    have hget : refsData.getD 158 defaultRef = ⟨1, 130977586, 113246208, 485650, 419904, 2584594, 2359296⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_114
      (g := Row314JointCheap.book729_114[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_23
      (fg := Row314FootRank.b243_23[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 159: P ['book729_212', 0, 'b243_189', 24]
    have hget : refsData.getD 159 defaultRef = ⟨1, 24366898, 18874368, 542098, 419904, 169950034, 95551488⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_212
      (g := Row314JointCheap.book729_212[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_189
      (fg := Row314FootRank.b243_189[24])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 160: I ['b124416_46258', 0]
    have hget : refsData.getD 160 defaultRef = ⟨0, 2417379634, 1019215872, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_46258Path
      (r := Row314JointInterior.b124416_46258[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 161: P ['book729_656', 0, 'b729_334', 0]
    have hget : refsData.getD 161 defaultRef = ⟨1, 25482034, 28311552, 377938, 419904, 220217554, 150994944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_656
      (g := Row314JointCheap.book729_656[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_334
      (fg := Row314FootRank.b729_334[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 162: P ['book729_170', 0, 'b243_0', 11]
    have hget : refsData.getD 162 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 453367954, 452984832⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_170
      (g := Row314JointCheap.book729_170[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_0
      (fg := Row314FootRank.b243_0[11])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 163: P ['book729_114', 0, 'b243_55', 0]
    have hget : refsData.getD 163 defaultRef = ⟨1, 130977586, 113246208, 485650, 419904, 11581138, 9437184⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_114
      (g := Row314JointCheap.book729_114[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_55
      (fg := Row314FootRank.b243_55[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 164: P ['book729_170', 0, 'b81_69', 0]
    have hget : refsData.getD 164 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 8750098, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_170
      (g := Row314JointCheap.book729_170[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_69
      (fg := Row314FootRank.b81_69[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 165: I ['b41472_30052', 0]
    have hget : refsData.getD 165 defaultRef = ⟨0, 66665465650, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_30052Path
      (r := Row314JointInterior.b41472_30052[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 166: I ['b124416_103602', 4]
    have hget : refsData.getD 166 defaultRef = ⟨0, 875980166194, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_103602Path
      (r := Row314JointInterior.b124416_103602[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 167: P ['book729_548', 0, 'b243_116', 6]
    have hget : refsData.getD 167 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 2542414546, 1719926784⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_116
      (fg := Row314FootRank.b243_116[6])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 168: P ['book729_656', 0, 'b729_86', 0]
    have hget : refsData.getD 168 defaultRef = ⟨1, 25482034, 28311552, 377938, 419904, 15829714, 14155776⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_656
      (g := Row314JointCheap.book729_656[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_86
      (fg := Row314FootRank.b729_86[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 169: P ['book729_170', 0, 'b729_269', 0]
    have hget : refsData.getD 169 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 6461074, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_170
      (g := Row314JointCheap.book729_170[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_269
      (fg := Row314FootRank.b729_269[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 170: I ['b124416_115378', 1]
    have hget : refsData.getD 170 defaultRef = ⟨0, 452624785714, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_115378Path
      (r := Row314JointInterior.b124416_115378[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 171: P ['book729_413', 0, 'b729_87', 5]
    have hget : refsData.getD 171 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 95094802, 84934656⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_87
      (fg := Row314FootRank.b729_87[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 172: I ['b4608_1202', 14]
    have hget : refsData.getD 172 defaultRef = ⟨0, 32773088818, 14495514624, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b4608_1202Path
      (r := Row314JointInterior.b4608_1202[14])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 173: P ['book729_656', 0, 'b2187_747', 19]
    have hget : refsData.getD 173 defaultRef = ⟨1, 25482034, 28311552, 377938, 419904, 4748050, 3538944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_656
      (g := Row314JointCheap.book729_656[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of2187_747
      (fg := Row314FootRank.b2187_747[19])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 174: P ['book729_413', 0, 'b729_480', 0]
    have hget : refsData.getD 174 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 187843474, 113246208⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_480
      (fg := Row314FootRank.b729_480[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 175: P ['book729_548', 0, 'b729_386', 9]
    have hget : refsData.getD 175 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 64965394, 42467328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_386
      (fg := Row314FootRank.b729_386[9])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 176: P ['book729_212', 0, 'b81_69', 0]
    have hget : refsData.getD 176 defaultRef = ⟨1, 24366898, 18874368, 542098, 419904, 8750098, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_212
      (g := Row314JointCheap.book729_212[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_69
      (fg := Row314FootRank.b81_69[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 177: P ['book729_600', 0, 'b243_212', 19]
    have hget : refsData.getD 177 defaultRef = ⟨1, 93228850, 113246208, 345682, 419904, 159105682, 84934656⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_600
      (g := Row314JointCheap.book729_600[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_212
      (fg := Row314FootRank.b243_212[19])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 178: I ['b124416_49842', 19]
    have hget : refsData.getD 178 defaultRef = ⟨0, 371179480114, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_49842Path
      (r := Row314JointInterior.b124416_49842[19])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 179: I ['b124416_60594', 10]
    have hget : refsData.getD 179 defaultRef = ⟨0, 5191311672370, 2087354105856, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_60594Path
      (r := Row314JointInterior.b124416_60594[10])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 180: P ['book729_76', 0, 'b243_130', 8]
    have hget : refsData.getD 180 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 65222290, 42467328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_130
      (fg := Row314FootRank.b243_130[8])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 181: P ['book729_67', 0, 'b81_64', 0]
    have hget : refsData.getD 181 defaultRef = ⟨1, 3957645106, 3623878656, 458578, 419904, 1189522, 663552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_67
      (g := Row314JointCheap.book729_67[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_64
      (fg := Row314FootRank.b81_64[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 182: P ['book729_170', 0, 'b27_13', 23]
    have hget : refsData.getD 182 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 14052754, 9437184⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_170
      (g := Row314JointCheap.book729_170[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of27_13
      (fg := Row314FootRank.b27_13[23])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 183: P ['book729_76', 0, 'b729_398', 0]
    have hget : refsData.getD 183 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 7471156114, 4831838208⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_398
      (fg := Row314FootRank.b729_398[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 184: P ['book729_548', 0, 'b729_209', 1]
    have hget : refsData.getD 184 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 54654418, 42467328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_209
      (fg := Row314FootRank.b729_209[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 185: P ['book729_357', 0, 'b243_22', 0]
    have hget : refsData.getD 185 defaultRef = ⟨1, 55480114, 113246208, 205714, 419904, 1287442, 1179648⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_357
      (g := Row314JointCheap.book729_357[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_22
      (fg := Row314FootRank.b243_22[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 186: P ['book729_48', 0, 'b81_69', 0]
    have hget : refsData.getD 186 defaultRef = ⟨1, 160966450, 150994944, 447634, 419904, 8750098, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_48
      (g := Row314JointCheap.book729_48[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_69
      (fg := Row314FootRank.b81_69[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 187: I ['b124416_103090', 4]
    have hget : refsData.getD 187 defaultRef = ⟨0, 984046039858, 347892350976, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_103090Path
      (r := Row314JointInterior.b124416_103090[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 188: P ['book729_87', 0, 'b6561_600', 9]
    have hget : refsData.getD 188 defaultRef = ⟨1, 338088754, 301989888, 470098, 419904, 164808082, 150994944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_87
      (g := Row314JointCheap.book729_87[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of6561_600
      (fg := Row314FootRank.b6561_600[9])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 189: P ['book729_76', 0, 'b729_34', 0]
    have hget : refsData.getD 189 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 1896957586, 1811939328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_34
      (fg := Row314FootRank.b729_34[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 190: P ['book729_170', 0, 'b81_25', 0]
    have hget : refsData.getD 190 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 6186898, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_170
      (g := Row314JointCheap.book729_170[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_25
      (fg := Row314FootRank.b81_25[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 191: P ['book729_413', 0, 'b729_257', 17]
    have hget : refsData.getD 191 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 3191698, 2359296⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_257
      (fg := Row314FootRank.b729_257[17])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 192: I ['b41472_19684', 2]
    have hget : refsData.getD 192 defaultRef = ⟨0, 72142889266, 48922361856, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_19684Path
      (r := Row314JointInterior.b41472_19684[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 193: P ['book729_76', 0, 'b243_212', 29]
    have hget : refsData.getD 193 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 19888210, 10616832⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_212
      (fg := Row314FootRank.b243_212[29])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 194: P ['book6561_3669', 0, 'b81_73', 0]
    have hget : refsData.getD 194 defaultRef = ⟨1, 60271778098, 38654705664, 5892562, 3779136, 1263250, 663552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of6561_3669
      (g := Row314JointCheap.book6561_3669[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_73
      (fg := Row314FootRank.b81_73[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 195: P ['book729_185', 0, 'b81_28', 1]
    have hget : refsData.getD 195 defaultRef = ⟨1, 3029483314, 2415919104, 526546, 419904, 111826, 82944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_185
      (g := Row314JointCheap.book729_185[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 196: P ['book729_656', 0, 'b729_434', 8]
    have hget : refsData.getD 196 defaultRef = ⟨1, 25482034, 28311552, 377938, 419904, 26020460242, 16307453952⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_656
      (g := Row314JointCheap.book729_656[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_434
      (fg := Row314FootRank.b729_434[8])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 197: P ['book729_413', 0, 'b243_184', 13]
    have hget : refsData.getD 197 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 74659474, 42467328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_184
      (fg := Row314FootRank.b243_184[13])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 198: P ['book729_90', 0, 'b243_22', 0]
    have hget : refsData.getD 198 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 1287442, 1179648⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_90
      (g := Row314JointCheap.book729_90[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_22
      (fg := Row314FootRank.b243_22[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 199: P ['book729_413', 0, 'b6561_3234', 0]
    have hget : refsData.getD 199 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 112713490, 75497472⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of6561_3234
      (fg := Row314FootRank.b6561_3234[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 200: P ['book729_220', 0, 'b243_27', 0]
    have hget : refsData.getD 200 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 5246866, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_27
      (fg := Row314FootRank.b243_27[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 201: P ['book729_76', 0, 'b729_416', 20]
    have hget : refsData.getD 201 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 12808904338, 8153726976⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_416
      (fg := Row314FootRank.b729_416[20])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 202: I ['b124416_51378', 1]
    have hget : refsData.getD 202 defaultRef = ⟨0, 746176709170, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_51378Path
      (r := Row314JointInterior.b124416_51378[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 203: P ['book729_76', 0, 'b243_65', 0]
    have hget : refsData.getD 203 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 35908498, 28311552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_65
      (fg := Row314FootRank.b243_65[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 204: I ['b13824_10930', 5]
    have hget : refsData.getD 204 defaultRef = ⟨0, 431490806578, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_10930Path
      (r := Row314JointInterior.b13824_10930[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 205: I ['b41472_31204', 18]
    have hget : refsData.getD 205 defaultRef = ⟨0, 359079457330, 130459631616, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_31204Path
      (r := Row314JointInterior.b41472_31204[18])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 206: I ['b124416_31410', 10]
    have hget : refsData.getD 206 defaultRef = ⟨0, 174136494898, 77309411328, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_31410Path
      (r := Row314JointInterior.b124416_31410[10])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 207: P ['book729_114', 0, 'b243_157', 2]
    have hget : refsData.getD 207 defaultRef = ⟨1, 130977586, 113246208, 485650, 419904, 69940882, 42467328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_114
      (g := Row314JointCheap.book729_114[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_157
      (fg := Row314FootRank.b243_157[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 208: I ['b13824_12978', 2]
    have hget : refsData.getD 208 defaultRef = ⟨0, 1022393940274, 347892350976, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_12978Path
      (r := Row314JointInterior.b13824_12978[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 209: P ['book729_220', 0, 'b729_153', 15]
    have hget : refsData.getD 209 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 205568722, 169869312⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_153
      (fg := Row314FootRank.b729_153[15])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 210: P ['book729_220', 0, 'b729_257', 17]
    have hget : refsData.getD 210 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 3191698, 2359296⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_257
      (fg := Row314FootRank.b729_257[17])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 211: P ['book729_87', 0, 'b81_69', 0]
    have hget : refsData.getD 211 defaultRef = ⟨1, 338088754, 301989888, 470098, 419904, 8750098, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_87
      (g := Row314JointCheap.book729_87[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_69
      (fg := Row314FootRank.b81_69[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 212: P ['book729_90', 0, 'b2187_2182', 0]
    have hget : refsData.getD 212 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 1206635410, 603979776⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_90
      (g := Row314JointCheap.book729_90[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of2187_2182
      (fg := Row314FootRank.b2187_2182[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 213: P ['book729_170', 0, 'b729_386', 9]
    have hget : refsData.getD 213 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 64965394, 42467328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_170
      (g := Row314JointCheap.book729_170[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_386
      (fg := Row314FootRank.b729_386[9])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 214: I ['b41472_35506', 5]
    have hget : refsData.getD 214 defaultRef = ⟨0, 8942697072946, 3131031158784, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_35506Path
      (r := Row314JointInterior.b41472_35506[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 215: P ['book729_67', 0, 'b81_28', 2]
    have hget : refsData.getD 215 defaultRef = ⟨1, 3957645106, 3623878656, 458578, 419904, 1374120082, 1019215872⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_67
      (g := Row314JointCheap.book729_67[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 216: I ['b41472_35506', 4]
    have hget : refsData.getD 216 defaultRef = ⟨0, 20121068422450, 7044820107264, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_35506Path
      (r := Row314JointInterior.b41472_35506[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 217: P ['book729_548', 0, 'b243_83', 0]
    have hget : refsData.getD 217 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 810787474, 603979776⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_83
      (fg := Row314FootRank.b243_83[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 218: P ['book729_220', 0, 'b729_573', 0]
    have hget : refsData.getD 218 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 33715090, 18874368⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_573
      (fg := Row314FootRank.b729_573[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 219: P ['book729_170', 0, 'b2187_747', 19]
    have hget : refsData.getD 219 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 4748050, 3538944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_170
      (g := Row314JointCheap.book729_170[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of2187_747
      (fg := Row314FootRank.b2187_747[19])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 220: I ['b41472_15538', 16]
    have hget : refsData.getD 220 defaultRef = ⟨0, 183584291122, 77309411328, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_15538Path
      (r := Row314JointInterior.b41472_15538[16])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 221: P ['book729_76', 0, 'b243_131', 0]
    have hget : refsData.getD 221 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 523176850, 339738624⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_131
      (fg := Row314FootRank.b243_131[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 222: I ['b13824_178', 1]
    have hget : refsData.getD 222 defaultRef = ⟨0, 19576613170, 19327352832, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_178Path
      (r := Row314JointInterior.b13824_178[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 223: I ['b13824_4274', 3]
    have hget : refsData.getD 223 defaultRef = ⟨0, 401675307058, 173946175488, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_4274Path
      (r := Row314JointInterior.b13824_4274[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 224: P ['book729_548', 0, 'b729_72', 0]
    have hget : refsData.getD 224 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 41487634, 37748736⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_72
      (fg := Row314FootRank.b729_72[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 225: P ['book729_656', 0, 'b243_189', 25]
    have hget : refsData.getD 225 defaultRef = ⟨1, 25482034, 28311552, 377938, 419904, 302133394, 169869312⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_656
      (g := Row314JointCheap.book729_656[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_189
      (fg := Row314FootRank.b243_189[25])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 226: I ['b41472_29874', 9]
    have hget : refsData.getD 226 defaultRef = ⟨0, 841234120498, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_29874Path
      (r := Row314JointInterior.b41472_29874[9])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 227: P ['book729_170', 0, 'b243_147', 0]
    have hget : refsData.getD 227 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 15154066, 9437184⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_170
      (g := Row314JointCheap.book729_170[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_147
      (fg := Row314FootRank.b243_147[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 228: I ['b41472_9394', 4]
    have hget : refsData.getD 228 defaultRef = ⟨0, 33752424754, 27518828544, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_9394Path
      (r := Row314JointInterior.b41472_9394[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 229: P ['book729_90', 0, 'b729_452', 0]
    have hget : refsData.getD 229 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 15291154, 9437184⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_90
      (g := Row314JointCheap.book729_90[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_452
      (fg := Row314FootRank.b729_452[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4

end CollatzConjecture.R329ForestBridge
