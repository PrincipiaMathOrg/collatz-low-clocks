/- R=73 forest receipt references 109..216 of 217 discharge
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
theorem ref_floor_part2 {idx : Nat} (hlo : 109 ≤ idx) (hhi : idx < 217)
    {f : Form} {z : Nat}
    (h : receiptOk f (refsData.getD idx defaultRef) = true) :
    Floor LowDonors (eval f z) := by
  interval_cases idx
  · -- ref 109: P ['book729_357', 0, 'b243_23', 0]
    have hget : refsData.getD 109 defaultRef = ⟨1, 55480114, 113246208, 205714, 419904, 2584594, 2359296⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_357
      (g := Row314JointCheap.book729_357[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_23
      (fg := Row314FootRank.b243_23[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 110: P ['book243_123', 15, 'b81_73', 0]
    have hget : refsData.getD 110 defaultRef = ⟨1, 232973226802, 154618822656, 210898, 139968, 1263250, 663552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of243_123
      (g := Row314JointCheap.book243_123[15])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_73
      (fg := Row314FootRank.b81_73[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 111: I ['b124416_75954', 1]
    have hget : refsData.getD 111 defaultRef = ⟨0, 7781610034, 4831838208, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_75954Path
      (r := Row314JointInterior.b124416_75954[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 112: P ['book729_548', 0, 'b81_28', 0]
    have hget : refsData.getD 112 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 198802, 147456⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 113: P ['book729_656', 0, 'b81_28', 0]
    have hget : refsData.getD 113 defaultRef = ⟨1, 25482034, 28311552, 377938, 419904, 198802, 147456⟩ := by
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
  · -- ref 114: I ['b124416_79026', 15]
    have hget : refsData.getD 114 defaultRef = ⟨0, 2444688561970, 927712935936, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_79026Path
      (r := Row314JointInterior.b124416_79026[15])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 115: P ['book729_357', 0, 'b243_157', 2]
    have hget : refsData.getD 115 defaultRef = ⟨1, 55480114, 113246208, 205714, 419904, 69940882, 42467328⟩ := by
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
  · -- ref 116: P ['book729_600', 0, 'b6561_3234', 0]
    have hget : refsData.getD 116 defaultRef = ⟨1, 93228850, 113246208, 345682, 419904, 112713490, 75497472⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_600
      (g := Row314JointCheap.book729_600[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of6561_3234
      (fg := Row314FootRank.b6561_3234[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 117: P ['book729_548', 0, 'b729_209', 1]
    have hget : refsData.getD 117 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 54654418, 42467328⟩ := by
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
  · -- ref 118: P ['book729_90', 0, 'b2187_805', 4]
    have hget : refsData.getD 118 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 522925714, 382205952⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_90
      (g := Row314JointCheap.book729_90[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of2187_805
      (fg := Row314FootRank.b2187_805[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 119: P ['book729_413', 0, 'b81_69', 0]
    have hget : refsData.getD 119 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 8750098, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_69
      (fg := Row314FootRank.b81_69[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 120: F ['b729_105', 5]
    have hget : refsData.getD 120 defaultRef = ⟨2, 36658, 82944, 65170, 147456, 2764570258, 2415919104⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact floor127_floor Row314FootRank.CompanionBook.of729_105
      (fg := Row314FootRank.b729_105[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2 h3 h4
  · -- ref 121: P ['book729_548', 0, 'b81_69', 0]
    have hget : refsData.getD 121 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 8750098, 4718592⟩ := by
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
  · -- ref 122: I ['b124416_77490', 1]
    have hget : refsData.getD 122 defaultRef = ⟨0, 405539218738, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_77490Path
      (r := Row314JointInterior.b124416_77490[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 123: I ['b41472_23218', 8]
    have hget : refsData.getD 123 defaultRef = ⟨0, 457870590514, 293534171136, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_23218Path
      (r := Row314JointInterior.b41472_23218[8])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 124: P ['book729_413', 0, 'b729_257', 17]
    have hget : refsData.getD 124 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 3191698, 2359296⟩ := by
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
  · -- ref 125: P ['book729_114', 0, 'b243_55', 0]
    have hget : refsData.getD 125 defaultRef = ⟨1, 130977586, 113246208, 485650, 419904, 11581138, 9437184⟩ := by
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
  · -- ref 126: I ['b41472_100', 2]
    have hget : refsData.getD 126 defaultRef = ⟨0, 619223083570, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_100Path
      (r := Row314JointInterior.b41472_100[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 127: I ['b124416_6322', 18]
    have hget : refsData.getD 127 defaultRef = ⟨0, 1902568252978, 927712935936, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_6322Path
      (r := Row314JointInterior.b124416_6322[18])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 128: I ['b124416_44722', 6]
    have hget : refsData.getD 128 defaultRef = ⟨0, 364816564786, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_44722Path
      (r := Row314JointInterior.b124416_44722[6])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 129: P ['book729_90', 0, 'b729_238', 0]
    have hget : refsData.getD 129 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 25041682, 18874368⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_90
      (g := Row314JointCheap.book729_90[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_238
      (fg := Row314FootRank.b729_238[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 130: I ['b13824_178', 2]
    have hget : refsData.getD 130 defaultRef = ⟨0, 1057137117490, 1043677052928, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_178Path
      (r := Row314JointInterior.b13824_178[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 131: P ['book729_67', 0, 'b243_23', 0]
    have hget : refsData.getD 131 defaultRef = ⟨1, 3957645106, 3623878656, 458578, 419904, 2584594, 2359296⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_67
      (g := Row314JointCheap.book729_67[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_23
      (fg := Row314FootRank.b243_23[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 132: I ['b41472_17074', 4]
    have hget : refsData.getD 132 defaultRef = ⟨0, 372895192882, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_17074Path
      (r := Row314JointInterior.b41472_17074[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 133: P ['book729_656', 0, 'b243_157', 0]
    have hget : refsData.getD 133 defaultRef = ⟨1, 25482034, 28311552, 377938, 419904, 248678866, 150994944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_656
      (g := Row314JointCheap.book729_656[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_157
      (fg := Row314FootRank.b243_157[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 134: I ['b124416_51378', 1]
    have hget : refsData.getD 134 defaultRef = ⟨0, 746176709170, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_51378Path
      (r := Row314JointInterior.b124416_51378[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 135: I ['b124416_27314', 2]
    have hget : refsData.getD 135 defaultRef = ⟨0, 343182656818, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_27314Path
      (r := Row314JointInterior.b124416_27314[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 136: P ['book729_656', 0, 'b243_22', 0]
    have hget : refsData.getD 136 defaultRef = ⟨1, 25482034, 28311552, 377938, 419904, 1287442, 1179648⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_656
      (g := Row314JointCheap.book729_656[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_22
      (fg := Row314FootRank.b243_22[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 137: I ['b41472_1714', 9]
    have hget : refsData.getD 137 defaultRef = ⟨0, 1420330314034, 695784701952, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_1714Path
      (r := Row314JointInterior.b41472_1714[9])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 138: P ['book729_413', 0, 'b243_205', 18]
    have hget : refsData.getD 138 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 52219666, 28311552⟩ := by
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
  · -- ref 139: P ['book729_212', 0, 'b729_476', 0]
    have hget : refsData.getD 139 defaultRef = ⟨1, 24366898, 18874368, 542098, 419904, 62407378, 37748736⟩ := by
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
  · -- ref 140: I ['b41472_16050', 2]
    have hget : refsData.getD 140 defaultRef = ⟨0, 1107232325938, 463856467968, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_16050Path
      (r := Row314JointInterior.b41472_16050[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 141: P ['book729_357', 0, 'b243_22', 0]
    have hget : refsData.getD 141 defaultRef = ⟨1, 55480114, 113246208, 205714, 419904, 1287442, 1179648⟩ := by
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
  · -- ref 142: I ['b41472_18610', 3]
    have hget : refsData.getD 142 defaultRef = ⟨0, 378621828658, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_18610Path
      (r := Row314JointInterior.b41472_18610[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 143: P ['book729_656', 0, 'b2187_747', 19]
    have hget : refsData.getD 143 defaultRef = ⟨1, 25482034, 28311552, 377938, 419904, 4748050, 3538944⟩ := by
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
  · -- ref 144: I ['b41472_10468', 4]
    have hget : refsData.getD 144 defaultRef = ⟨0, 2089597482802, 927712935936, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_10468Path
      (r := Row314JointInterior.b41472_10468[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 145: I ['b13824_4274', 7]
    have hget : refsData.getD 145 defaultRef = ⟨0, 28920622090546, 12524124635136, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_4274Path
      (r := Row314JointInterior.b13824_4274[7])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 146: I ['b41472_15538', 0]
    have hget : refsData.getD 146 defaultRef = ⟨0, 34422054706, 14495514624, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_15538Path
      (r := Row314JointInterior.b41472_15538[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 147: P ['book729_131', 3, 'b81_28', 1]
    have hget : refsData.getD 147 defaultRef = ⟨1, 17103163186, 14495514624, 495442, 419904, 111826, 82944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_131
      (g := Row314JointCheap.book729_131[3])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 148: P ['book729_76', 0, 'b243_157', 1]
    have hget : refsData.getD 148 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 8742610, 5308416⟩ := by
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
  · -- ref 149: P ['book729_220', 0, 'b729_257', 17]
    have hget : refsData.getD 149 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 3191698, 2359296⟩ := by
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
  · -- ref 150: P ['book729_212', 0, 'b243_189', 24]
    have hget : refsData.getD 150 defaultRef = ⟨1, 24366898, 18874368, 542098, 419904, 169950034, 95551488⟩ := by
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
  · -- ref 151: I ['b41472_30052', 1]
    have hget : refsData.getD 151 defaultRef = ⟨0, 899983786546, 521838526464, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_30052Path
      (r := Row314JointInterior.b41472_30052[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 152: I ['b41472_35506', 9]
    have hget : refsData.getD 152 defaultRef = ⟨0, 883229340466, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_35506Path
      (r := Row314JointInterior.b41472_35506[9])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 153: I ['b124416_86194', 2]
    have hget : refsData.getD 153 defaultRef = ⟨0, 832712347954, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_86194Path
      (r := Row314JointInterior.b124416_86194[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 154: P ['book729_656', 0, 'b243_27', 0]
    have hget : refsData.getD 154 defaultRef = ⟨1, 25482034, 28311552, 377938, 419904, 5246866, 4718592⟩ := by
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
  · -- ref 155: I ['b41472_10468', 5]
    have hget : refsData.getD 155 defaultRef = ⟨0, 3134396224306, 1391569403904, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_10468Path
      (r := Row314JointInterior.b41472_10468[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 156: P ['book729_170', 0, 'b729_386', 9]
    have hget : refsData.getD 156 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 64965394, 42467328⟩ := by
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
  · -- ref 157: P ['book729_67', 0, 'b81_64', 0]
    have hget : refsData.getD 157 defaultRef = ⟨1, 3957645106, 3623878656, 458578, 419904, 1189522, 663552⟩ := by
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
  · -- ref 158: I ['b13824_12978', 4]
    have hget : refsData.getD 158 defaultRef = ⟨0, 24537454645042, 8349416423424, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_12978Path
      (r := Row314JointInterior.b13824_12978[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 159: P ['book729_656', 0, 'b729_435', 0]
    have hget : refsData.getD 159 defaultRef = ⟨1, 25482034, 28311552, 377938, 419904, 30142162, 18874368⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_656
      (g := Row314JointCheap.book729_656[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_435
      (fg := Row314FootRank.b729_435[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 160: P ['book729_413', 0, 'b729_480', 0]
    have hget : refsData.getD 160 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 187843474, 113246208⟩ := by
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
  · -- ref 161: P ['book729_48', 0, 'b81_19', 0]
    have hget : refsData.getD 161 defaultRef = ⟨1, 160966450, 150994944, 447634, 419904, 820882, 663552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_48
      (g := Row314JointCheap.book729_48[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_19
      (fg := Row314FootRank.b81_19[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 162: I ['b41472_34660', 17]
    have hget : refsData.getD 162 defaultRef = ⟨0, 351164514610, 123834728448, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_34660Path
      (r := Row314JointInterior.b41472_34660[17])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 163: P ['book729_548', 0, 'b729_452', 0]
    have hget : refsData.getD 163 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 15291154, 9437184⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_452
      (fg := Row314FootRank.b729_452[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 164: P ['book729_413', 0, 'b243_184', 13]
    have hget : refsData.getD 164 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 74659474, 42467328⟩ := by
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
  · -- ref 165: P ['book729_76', 0, 'b729_398', 0]
    have hget : refsData.getD 165 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 7471156114, 4831838208⟩ := by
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
  · -- ref 166: I ['b124416_37554', 0]
    have hget : refsData.getD 166 defaultRef = ⟨0, 5561070130, 2415919104, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_37554Path
      (r := Row314JointInterior.b124416_37554[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 167: P ['book729_656', 0, 'b729_434', 8]
    have hget : refsData.getD 167 defaultRef = ⟨1, 25482034, 28311552, 377938, 419904, 26020460242, 16307453952⟩ := by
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
  · -- ref 168: P ['book729_90', 0, 'b729_328', 0]
    have hget : refsData.getD 168 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 6842962, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_90
      (g := Row314JointCheap.book729_90[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_328
      (fg := Row314FootRank.b729_328[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 169: F ['b243_104', 12]
    have hget : refsData.getD 169 defaultRef = ⟨2, 36658, 82944, 65170, 147456, 2588950162, 1811939328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact floor127_floor Row314FootRank.CompanionBook.of243_104
      (fg := Row314FootRank.b243_104[12])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2 h3 h4
  · -- ref 170: P ['book729_653', 0, 'b81_28', 1]
    have hget : refsData.getD 170 defaultRef = ⟨1, 36643553074, 19327352832, 796114, 419904, 111826, 82944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_653
      (g := Row314JointCheap.book729_653[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 171: I ['b13824_12466', 3]
    have hget : refsData.getD 171 defaultRef = ⟨0, 897341361202, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_12466Path
      (r := Row314JointInterior.b13824_12466[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 172: P ['book729_212', 0, 'b59049_41082', 1]
    have hget : refsData.getD 172 defaultRef = ⟨1, 24366898, 18874368, 542098, 419904, 96017554, 56623104⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_212
      (g := Row314JointCheap.book729_212[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of59049_41082
      (fg := Row314FootRank.b59049_41082[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 173: P ['book729_212', 0, 'b243_206', 0]
    have hget : refsData.getD 173 defaultRef = ⟨1, 24366898, 18874368, 542098, 419904, 17445394, 9437184⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_212
      (g := Row314JointCheap.book729_212[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_206
      (fg := Row314FootRank.b243_206[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 174: P ['book729_170', 0, 'b729_498', 2]
    have hget : refsData.getD 174 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 571919122, 339738624⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_170
      (g := Row314JointCheap.book729_170[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_498
      (fg := Row314FootRank.b729_498[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 175: P ['book729_90', 0, 'b81_28', 0]
    have hget : refsData.getD 175 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 198802, 147456⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_90
      (g := Row314JointCheap.book729_90[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 176: I ['b41472_9394', 5]
    have hget : refsData.getD 176 defaultRef = ⟨0, 1280091958066, 1043677052928, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_9394Path
      (r := Row314JointInterior.b41472_9394[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 177: P ['book729_114', 0, 'b81_28', 0]
    have hget : refsData.getD 177 defaultRef = ⟨1, 130977586, 113246208, 485650, 419904, 198802, 147456⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_114
      (g := Row314JointCheap.book729_114[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 178: I ['b4608_1202', 1]
    have hget : refsData.getD 178 defaultRef = ⟨0, 699159234610, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b4608_1202Path
      (r := Row314JointInterior.b4608_1202[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 179: I ['b41472_31204', 9]
    have hget : refsData.getD 179 defaultRef = ⟨0, 3830180926258, 1391569403904, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_31204Path
      (r := Row314JointInterior.b41472_31204[9])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 180: P ['book729_220', 3, 'b729_507', 8]
    have hget : refsData.getD 180 defaultRef = ⟨1, 786368818, 603979776, 546706, 419904, 486095698, 286654464⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[3])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_507
      (fg := Row314FootRank.b729_507[8])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 181: P ['book729_90', 0, 'b2187_2182', 0]
    have hget : refsData.getD 181 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 1206635410, 603979776⟩ := by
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
  · -- ref 182: I ['b41472_23218', 1]
    have hget : refsData.getD 182 defaultRef = ⟨0, 21977788354354, 14089640214528, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_23218Path
      (r := Row314JointInterior.b41472_23218[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 183: P ['book19683_19383', 0, 'b729_269', 0]
    have hget : refsData.getD 183 defaultRef = ⟨1, 153441063730, 77309411328, 22502098, 11337408, 6461074, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of19683_19383
      (g := Row314JointCheap.book19683_19383[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_269
      (fg := Row314FootRank.b729_269[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 184: P ['book729_600', 0, 'b81_28', 0]
    have hget : refsData.getD 184 defaultRef = ⟨1, 93228850, 113246208, 345682, 419904, 198802, 147456⟩ := by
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
  · -- ref 185: P ['book729_259', 0, 'b81_37', 0]
    have hget : refsData.getD 185 defaultRef = ⟨1, 6549442354, 4831838208, 569170, 419904, 968338, 663552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_259
      (g := Row314JointCheap.book729_259[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_37
      (fg := Row314FootRank.b81_37[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 186: P ['book729_220', 0, 'b729_153', 15]
    have hget : refsData.getD 186 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 205568722, 169869312⟩ := by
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
  · -- ref 187: P ['book729_90', 0, 'b243_22', 0]
    have hget : refsData.getD 187 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 1287442, 1179648⟩ := by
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
  · -- ref 188: R [9]
    have hget : refsData.getD 188 defaultRef = ⟨3, 678889313074, 463856467968, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact direct_floor h1 h2
      (fun t => Row314DirectSupport.Donors.gate9 t)
  · -- ref 189: P ['book729_13', 0, 'b243_122', 12]
    have hget : refsData.getD 189 defaultRef = ⟨1, 614868274, 603979776, 427474, 419904, 11967058, 7962624⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_13
      (g := Row314JointCheap.book729_13[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_122
      (fg := Row314FootRank.b243_122[12])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 190: I ['b124416_20146', 1]
    have hget : refsData.getD 190 defaultRef = ⟨0, 44913938482, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_20146Path
      (r := Row314JointInterior.b124416_20146[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 191: P ['book729_548', 0, 'b243_22', 0]
    have hget : refsData.getD 191 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 1287442, 1179648⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_22
      (fg := Row314FootRank.b243_22[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 192: P ['book729_76', 0, 'b243_23', 0]
    have hget : refsData.getD 192 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 2584594, 2359296⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_23
      (fg := Row314FootRank.b243_23[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 193: P ['book729_220', 0, 'b81_25', 0]
    have hget : refsData.getD 193 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 6186898, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_25
      (fg := Row314FootRank.b81_25[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 194: P ['book729_185', 20, 'b81_28', 1]
    have hget : refsData.getD 194 defaultRef = ⟨1, 436245663538, 347892350976, 526546, 419904, 111826, 82944⟩ := by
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
  · -- ref 195: P ['book729_114', 0, 'b243_227', 0]
    have hget : refsData.getD 195 defaultRef = ⟨1, 130977586, 113246208, 485650, 419904, 54782866, 28311552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_114
      (g := Row314JointCheap.book729_114[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_227
      (fg := Row314FootRank.b243_227[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 196: I ['b124416_49842', 6]
    have hget : refsData.getD 196 defaultRef = ⟨0, 180393227352370, 75144747810816, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_49842Path
      (r := Row314JointInterior.b124416_49842[6])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 197: I ['b41472_31204', 10]
    have hget : refsData.getD 197 defaultRef = ⟨0, 3231715119922, 1174136684544, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_31204Path
      (r := Row314JointInterior.b41472_31204[10])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 198: I ['b41472_26596', 0]
    have hget : refsData.getD 198 defaultRef = ⟨0, 816791565106, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_26596Path
      (r := Row314JointInterior.b41472_26596[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 199: P ['book729_548', 0, 'b243_7', 18]
    have hget : refsData.getD 199 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 43726546, 42467328⟩ := by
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
  · -- ref 200: P ['book729_170', 0, 'b81_25', 0]
    have hget : refsData.getD 200 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 6186898, 4718592⟩ := by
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
  · -- ref 201: R [11]
    have hget : refsData.getD 201 defaultRef = ⟨3, 524270490418, 463856467968, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact direct_floor h1 h2
      (fun t => Row314DirectSupport.Donors.gate11 t)
  · -- ref 202: P ['book729_67', 0, 'b243_22', 0]
    have hget : refsData.getD 202 defaultRef = ⟨1, 3957645106, 3623878656, 458578, 419904, 1287442, 1179648⟩ := by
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
  · -- ref 203: P ['book729_413', 0, 'b243_84', 0]
    have hget : refsData.getD 203 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 203318290, 150994944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_84
      (fg := Row314FootRank.b243_84[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 204: I ['b41472_100', 1]
    have hget : refsData.getD 204 defaultRef = ⟨0, 16719023259442, 8349416423424, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_100Path
      (r := Row314JointInterior.b41472_100[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 205: P ['book729_67', 0, 'b81_69', 0]
    have hget : refsData.getD 205 defaultRef = ⟨1, 3957645106, 3623878656, 458578, 419904, 8750098, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_67
      (g := Row314JointCheap.book729_67[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_69
      (fg := Row314FootRank.b81_69[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 206: P ['book729_87', 0, 'b81_69', 0]
    have hget : refsData.getD 206 defaultRef = ⟨1, 338088754, 301989888, 470098, 419904, 8750098, 4718592⟩ := by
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
  · -- ref 207: I ['b41472_9316', 2]
    have hget : refsData.getD 207 defaultRef = ⟨0, 62688764804914, 28179280429056, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_9316Path
      (r := Row314JointInterior.b41472_9316[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 208: P ['book729_212', 0, 'b243_206', 10]
    have hget : refsData.getD 208 defaultRef = ⟨1, 24366898, 18874368, 542098, 419904, 78504274, 42467328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_212
      (g := Row314JointCheap.book729_212[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_206
      (fg := Row314FootRank.b243_206[10])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 209: P ['book729_131', 0, 'b81_28', 1]
    have hget : refsData.getD 209 defaultRef = ⟨1, 22804217650, 19327352832, 495442, 419904, 111826, 82944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_131
      (g := Row314JointCheap.book729_131[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 210: P ['book729_357', 0, 'b81_28', 0]
    have hget : refsData.getD 210 defaultRef = ⟨1, 55480114, 113246208, 205714, 419904, 198802, 147456⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_357
      (g := Row314JointCheap.book729_357[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 211: P ['book729_170', 0, 'b81_69', 0]
    have hget : refsData.getD 211 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 8750098, 4718592⟩ := by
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
  · -- ref 212: R [5]
    have hget : refsData.getD 212 defaultRef = ⟨3, 14296163122, 9663676416, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact direct_floor h1 h2
      (fun t => Row314DirectSupport.Donors.gate5 t)
  · -- ref 213: P ['book729_548', 0, 'b19683_13242', 5]
    have hget : refsData.getD 213 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 163672083154, 97844723712⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of19683_13242
      (fg := Row314FootRank.b19683_13242[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 214: P ['book729_220', 3, 'b81_64', 0]
    have hget : refsData.getD 214 defaultRef = ⟨1, 786368818, 603979776, 546706, 419904, 1189522, 663552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[3])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_64
      (fg := Row314FootRank.b81_64[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 215: I ['b124416_103602', 4]
    have hget : refsData.getD 215 defaultRef = ⟨0, 875980166194, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_103602Path
      (r := Row314JointInterior.b124416_103602[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 216: P ['book19683_6061', 0, 'b729_459', 12]
    have hget : refsData.getD 216 defaultRef = ⟨1, 101115910450, 77309411328, 14828626, 11337408, 43802002, 26873856⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of19683_6061
      (g := Row314JointCheap.book19683_6061[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_459
      (fg := Row314FootRank.b729_459[12])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4


end CollatzConjecture.R73ForestBridge
