/- R329 forest receipt references 230..344 of 345 discharge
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
private theorem receiptOk_unfold_part3 (f : Form) (ref : RefData) :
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
theorem ref_floor_part3 {idx : Nat} (hlo : 230 ≤ idx)
    (hhi : idx < 345) {f : Form} {z : Nat}
    (h : receiptOk f (refsData.getD idx defaultRef) = true) :
    Floor LowDonors (eval f z) := by
  interval_cases idx
  · -- ref 230: P ['book729_76', 0, 'b243_101', 0]
    have hget : refsData.getD 230 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 106940818, 75497472⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_101
      (fg := Row314FootRank.b243_101[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 231: P ['book729_220', 0, 'b243_157', 1]
    have hget : refsData.getD 231 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 8742610, 5308416⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_157
      (fg := Row314FootRank.b243_157[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 232: P ['book729_212', 0, 'b243_206', 0]
    have hget : refsData.getD 232 defaultRef = ⟨1, 24366898, 18874368, 542098, 419904, 17445394, 9437184⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_212
      (g := Row314JointCheap.book729_212[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_206
      (fg := Row314FootRank.b243_206[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 233: P ['book729_357', 0, 'b2187_1587', 8]
    have hget : refsData.getD 233 defaultRef = ⟨1, 55480114, 113246208, 205714, 419904, 2226116818, 1289945088⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_357
      (g := Row314JointCheap.book729_357[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of2187_1587
      (fg := Row314FootRank.b2187_1587[8])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 234: R [5]
    have hget : refsData.getD 234 defaultRef = ⟨3, 14296163122, 9663676416, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact direct_floor h1 h2
      (fun t => Row314DirectSupport.Donors.gate5 t)
  · -- ref 235: P ['book729_170', 0, 'b243_7', 18]
    have hget : refsData.getD 235 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 43726546, 42467328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_170
      (g := Row314JointCheap.book729_170[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_7
      (fg := Row314FootRank.b243_7[18])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 236: R [12]
    have hget : refsData.getD 236 defaultRef = ⟨3, 136054711090, 77309411328, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact direct_floor h1 h2
      (fun t => Row314DirectSupport.Donors.gate12 t)
  · -- ref 237: P ['book729_656', 0, 'b2187_21', 8]
    have hget : refsData.getD 237 defaultRef = ⟨1, 25482034, 28311552, 377938, 419904, 57172114, 56623104⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_656
      (g := Row314JointCheap.book729_656[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of2187_21
      (fg := Row314FootRank.b2187_21[8])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 238: I ['b124416_46258', 4]
    have hget : refsData.getD 238 defaultRef = ⟨0, 183362722354, 77309411328, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_46258Path
      (r := Row314JointInterior.b124416_46258[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 239: P ['book729_413', 0, 'b729_86', 0]
    have hget : refsData.getD 239 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 15829714, 14155776⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_86
      (fg := Row314FootRank.b729_86[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 240: I ['b4608_1202', 1]
    have hget : refsData.getD 240 defaultRef = ⟨0, 699159234610, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b4608_1202Path
      (r := Row314JointInterior.b4608_1202[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 241: I ['b41472_34660', 15]
    have hget : refsData.getD 241 defaultRef = ⟨0, 3329559843634, 1174136684544, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_34660Path
      (r := Row314JointInterior.b41472_34660[15])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 242: I ['b41472_34660', 13]
    have hget : refsData.getD 242 defaultRef = ⟨0, 493268133682, 173946175488, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_34660Path
      (r := Row314JointInterior.b41472_34660[13])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 243: P ['book729_131', 3, 'b81_28', 1]
    have hget : refsData.getD 243 defaultRef = ⟨1, 17103163186, 14495514624, 495442, 419904, 111826, 82944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_131
      (g := Row314JointCheap.book729_131[3])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 244: P ['book729_653', 1, 'b81_28', 1]
    have hget : refsData.getD 244 defaultRef = ⟨1, 20034862681906, 10567230160896, 796114, 419904, 111826, 82944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_653
      (g := Row314JointCheap.book729_653[1])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 245: P ['book729_170', 0, 'b6561_1271', 0]
    have hget : refsData.getD 245 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 135187858, 113246208⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_170
      (g := Row314JointCheap.book729_170[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of6561_1271
      (fg := Row314FootRank.b6561_1271[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 246: P ['book729_656', 0, 'b243_184', 13]
    have hget : refsData.getD 246 defaultRef = ⟨1, 25482034, 28311552, 377938, 419904, 74659474, 42467328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_656
      (g := Row314JointCheap.book729_656[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_184
      (fg := Row314FootRank.b243_184[13])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 247: P ['book729_212', 0, 'b81_28', 0]
    have hget : refsData.getD 247 defaultRef = ⟨1, 24366898, 18874368, 542098, 419904, 198802, 147456⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_212
      (g := Row314JointCheap.book729_212[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 248: I ['b124416_33970', 3]
    have hget : refsData.getD 248 defaultRef = ⟨0, 98417811250, 77309411328, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_33970Path
      (r := Row314JointInterior.b124416_33970[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 249: P ['book729_656', 0, 'b2187_1618', 0]
    have hget : refsData.getD 249 defaultRef = ⟨1, 25482034, 28311552, 377938, 419904, 33628048786, 19327352832⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_656
      (g := Row314JointCheap.book729_656[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of2187_1618
      (fg := Row314FootRank.b2187_1618[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 250: P ['book729_212', 0, 'b59049_41082', 1]
    have hget : refsData.getD 250 defaultRef = ⟨1, 24366898, 18874368, 542098, 419904, 96017554, 56623104⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_212
      (g := Row314JointCheap.book729_212[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of59049_41082
      (fg := Row314FootRank.b59049_41082[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 251: P ['book729_220', 3, 'b2187_492', 15]
    have hget : refsData.getD 251 defaultRef = ⟨1, 786368818, 603979776, 546706, 419904, 6503122, 5308416⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[3])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of2187_492
      (fg := Row314FootRank.b2187_492[15])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 252: P ['book729_548', 0, 'b243_189', 25]
    have hget : refsData.getD 252 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 302133394, 169869312⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_189
      (fg := Row314FootRank.b243_189[25])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 253: P ['book729_90', 0, 'b729_132', 0]
    have hget : refsData.getD 253 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 89189074, 75497472⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_90
      (g := Row314JointCheap.book729_90[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_132
      (fg := Row314FootRank.b729_132[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 254: P ['book19683_6061', 0, 'b729_459', 12]
    have hget : refsData.getD 254 defaultRef = ⟨1, 101115910450, 77309411328, 14828626, 11337408, 43802002, 26873856⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of19683_6061
      (g := Row314JointCheap.book19683_6061[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_459
      (fg := Row314FootRank.b729_459[12])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 255: F ['b729_105', 5]
    have hget : refsData.getD 255 defaultRef = ⟨2, 36658, 82944, 65170, 147456, 2764570258, 2415919104⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact floor127_floor Row314FootRank.CompanionBook.of729_105
      (fg := Row314FootRank.b729_105[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2 h3 h4
  · -- ref 256: P ['book729_548', 0, 'b729_238', 0]
    have hget : refsData.getD 256 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 25041682, 18874368⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_238
      (fg := Row314FootRank.b729_238[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 257: P ['book729_76', 0, 'b243_23', 0]
    have hget : refsData.getD 257 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 2584594, 2359296⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_23
      (fg := Row314FootRank.b243_23[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 258: P ['book729_76', 0, 'b2187_492', 15]
    have hget : refsData.getD 258 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 6503122, 5308416⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of2187_492
      (fg := Row314FootRank.b2187_492[15])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 259: P ['book729_413', 0, 'b243_33', 0]
    have hget : refsData.getD 259 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 171627922, 150994944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_33
      (fg := Row314FootRank.b243_33[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 260: P ['book729_212', 0, 'b729_255', 2]
    have hget : refsData.getD 260 defaultRef = ⟨1, 24366898, 18874368, 542098, 419904, 458672914, 339738624⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_212
      (g := Row314JointCheap.book729_212[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_255
      (fg := Row314FootRank.b729_255[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 261: P ['book729_76', 0, 'b243_7', 0]
    have hget : refsData.getD 261 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 1865666962, 1811939328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_7
      (fg := Row314FootRank.b243_7[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 262: I ['b41472_1714', 9]
    have hget : refsData.getD 262 defaultRef = ⟨0, 1420330314034, 695784701952, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_1714Path
      (r := Row314JointInterior.b41472_1714[9])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 263: P ['book729_548', 0, 'b81_25', 0]
    have hget : refsData.getD 263 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 6186898, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_25
      (fg := Row314FootRank.b81_25[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 264: I ['b124416_32946', 3]
    have hget : refsData.getD 264 defaultRef = ⟨0, 175090931506, 77309411328, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_32946Path
      (r := Row314JointInterior.b124416_32946[3])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 265: P ['book729_76', 0, 'b81_25', 0]
    have hget : refsData.getD 265 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 6186898, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_25
      (fg := Row314FootRank.b81_25[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 266: P ['book729_357', 0, 'b729_314', 0]
    have hget : refsData.getD 266 defaultRef = ⟨1, 55480114, 113246208, 205714, 419904, 108037522, 75497472⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_357
      (g := Row314JointCheap.book729_357[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_314
      (fg := Row314FootRank.b729_314[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 267: I ['b124416_32946', 2]
    have hget : refsData.getD 267 defaultRef = ⟨0, 87545465650, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_32946Path
      (r := Row314JointInterior.b124416_32946[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 268: P ['book729_90', 0, 'b2187_805', 4]
    have hget : refsData.getD 268 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 522925714, 382205952⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_90
      (g := Row314JointCheap.book729_90[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of2187_805
      (fg := Row314FootRank.b2187_805[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 269: P ['book729_90', 0, 'b243_7', 2]
    have hget : refsData.getD 269 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 310944466, 301989888⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_90
      (g := Row314JointCheap.book729_90[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_7
      (fg := Row314FootRank.b243_7[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 270: P ['book729_600', 0, 'b243_77', 14]
    have hget : refsData.getD 270 defaultRef = ⟨1, 93228850, 113246208, 345682, 419904, 13989970, 10616832⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_600
      (g := Row314JointCheap.book729_600[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_77
      (fg := Row314FootRank.b243_77[14])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 271: I ['b41472_1714', 1]
    have hget : refsData.getD 271 defaultRef = ⟨0, 299600925490, 146767085568, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_1714Path
      (r := Row314JointInterior.b41472_1714[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 272: I ['b41472_1714', 4]
    have hget : refsData.getD 272 defaultRef = ⟨0, 38348918456626, 18786186952704, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_1714Path
      (r := Row314JointInterior.b41472_1714[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 273: P ['book729_220', 0, 'b243_130', 8]
    have hget : refsData.getD 273 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 65222290, 42467328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_130
      (fg := Row314FootRank.b243_130[8])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 274: P ['book729_212', 0, 'b243_22', 0]
    have hget : refsData.getD 274 defaultRef = ⟨1, 24366898, 18874368, 542098, 419904, 1287442, 1179648⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_212
      (g := Row314JointCheap.book729_212[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_22
      (fg := Row314FootRank.b243_22[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 275: I ['b41472_100', 5]
    have hget : refsData.getD 275 defaultRef = ⟨0, 77402884402, 38654705664, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_100Path
      (r := Row314JointInterior.b41472_100[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 276: F ['b729_719', 18]
    have hget : refsData.getD 276 defaultRef = ⟨2, 36658, 82944, 65170, 147456, 21597208210, 10871635968⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact floor127_floor Row314FootRank.CompanionBook.of729_719
      (fg := Row314FootRank.b729_719[18])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2 h3 h4
  · -- ref 277: I ['b41472_100', 2]
    have hget : refsData.getD 277 defaultRef = ⟨0, 619223083570, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_100Path
      (r := Row314JointInterior.b41472_100[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 278: I ['b41472_34660', 17]
    have hget : refsData.getD 278 defaultRef = ⟨0, 351164514610, 123834728448, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_34660Path
      (r := Row314JointInterior.b41472_34660[17])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 279: R [0]
    have hget : refsData.getD 279 defaultRef = ⟨3, 31129325362, 19327352832, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact direct_floor h1 h2
      (fun t => Row314DirectSupport.Donors.gate0 t)
  · -- ref 280: P ['book729_357', 0, 'b243_223', 19]
    have hget : refsData.getD 280 defaultRef = ⟨1, 55480114, 113246208, 205714, 419904, 81475282, 42467328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_357
      (g := Row314JointCheap.book729_357[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_223
      (fg := Row314FootRank.b243_223[19])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 281: P ['book729_413', 0, 'b729_638', 8]
    have hget : refsData.getD 281 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 26548498, 14155776⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_638
      (fg := Row314FootRank.b729_638[8])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 282: P ['book729_220', 0, 'b2187_375', 0]
    have hget : refsData.getD 282 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 398024722, 339738624⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of2187_375
      (fg := Row314FootRank.b2187_375[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 283: P ['book729_413', 0, 'b729_2', 7]
    have hget : refsData.getD 283 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 2726130322, 2717908992⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_2
      (fg := Row314FootRank.b729_2[7])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 284: P ['book729_76', 0, 'b729_257', 17]
    have hget : refsData.getD 284 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 3191698, 2359296⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_257
      (fg := Row314FootRank.b729_257[17])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 285: P ['book729_13', 0, 'b243_122', 12]
    have hget : refsData.getD 285 defaultRef = ⟨1, 614868274, 603979776, 427474, 419904, 11967058, 7962624⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_13
      (g := Row314JointCheap.book729_13[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_122
      (fg := Row314FootRank.b243_122[12])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 286: P ['book729_76', 0, 'b729_155', 11]
    have hget : refsData.getD 286 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 366283666, 301989888⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_155
      (fg := Row314FootRank.b729_155[11])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 287: P ['book729_170', 0, 'b729_498', 2]
    have hget : refsData.getD 287 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 571919122, 339738624⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_170
      (g := Row314JointCheap.book729_170[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_498
      (fg := Row314FootRank.b729_498[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 288: P ['book729_114', 0, 'b243_130', 7]
    have hget : refsData.getD 288 defaultRef = ⟨1, 130977586, 113246208, 485650, 419904, 8152786, 5308416⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_114
      (g := Row314JointCheap.book729_114[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_130
      (fg := Row314FootRank.b243_130[7])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 289: I ['b13824_4274', 7]
    have hget : refsData.getD 289 defaultRef = ⟨0, 28920622090546, 12524124635136, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_4274Path
      (r := Row314JointInterior.b13824_4274[7])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 290: P ['book729_220', 0, 'b729_269', 2]
    have hget : refsData.getD 290 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 103377106, 75497472⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_269
      (fg := Row314FootRank.b729_269[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 291: P ['book729_90', 0, 'b729_269', 0]
    have hget : refsData.getD 291 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 6461074, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_90
      (g := Row314JointCheap.book729_90[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_269
      (fg := Row314FootRank.b729_269[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 292: P ['book729_548', 0, 'b243_184', 13]
    have hget : refsData.getD 292 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 74659474, 42467328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_184
      (fg := Row314FootRank.b243_184[13])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 293: P ['book729_413', 0, 'b27_13', 23]
    have hget : refsData.getD 293 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 14052754, 9437184⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of27_13
      (fg := Row314FootRank.b27_13[23])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 294: I ['b13824_12978', 4]
    have hget : refsData.getD 294 defaultRef = ⟨0, 24537454645042, 8349416423424, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_12978Path
      (r := Row314JointInterior.b13824_12978[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 295: P ['book729_76', 15, 'b81_28', 0]
    have hget : refsData.getD 295 defaultRef = ⟨1, 62537266, 56623104, 463762, 419904, 198802, 147456⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[15])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 296: P ['book729_170', 0, 'b243_189', 13]
    have hget : refsData.getD 296 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 604267282, 339738624⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_170
      (g := Row314JointCheap.book729_170[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_189
      (fg := Row314FootRank.b243_189[13])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 297: P ['book729_357', 0, 'b729_452', 0]
    have hget : refsData.getD 297 defaultRef = ⟨1, 55480114, 113246208, 205714, 419904, 15291154, 9437184⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_357
      (g := Row314JointCheap.book729_357[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_452
      (fg := Row314FootRank.b729_452[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 298: P ['book729_114', 0, 'b729_383', 0]
    have hget : refsData.getD 298 defaultRef = ⟨1, 130977586, 113246208, 485650, 419904, 115183378, 75497472⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_114
      (g := Row314JointCheap.book729_114[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_383
      (fg := Row314FootRank.b729_383[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 299: P ['book729_212', 0, 'b729_110', 0]
    have hget : refsData.getD 299 defaultRef = ⟨1, 24366898, 18874368, 542098, 419904, 173821330, 150994944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_212
      (g := Row314JointCheap.book729_212[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_110
      (fg := Row314FootRank.b729_110[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 300: P ['book729_76', 0, 'b243_22', 0]
    have hget : refsData.getD 300 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 1287442, 1179648⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_22
      (fg := Row314FootRank.b243_22[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 301: I ['b124416_33970', 2]
    have hget : refsData.getD 301 defaultRef = ⟨0, 105097535794, 82556485632, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_33970Path
      (r := Row314JointInterior.b124416_33970[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 302: P ['book729_76', 0, 'b729_269', 0]
    have hget : refsData.getD 302 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 6461074, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_269
      (fg := Row314FootRank.b729_269[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 303: I ['b41472_30052', 1]
    have hget : refsData.getD 303 defaultRef = ⟨0, 899983786546, 521838526464, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_30052Path
      (r := Row314JointInterior.b41472_30052[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 304: P ['book729_212', 0, 'b243_101', 0]
    have hget : refsData.getD 304 defaultRef = ⟨1, 24366898, 18874368, 542098, 419904, 106940818, 75497472⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_212
      (g := Row314JointCheap.book729_212[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_101
      (fg := Row314FootRank.b243_101[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 305: P ['book729_114', 0, 'b243_227', 0]
    have hget : refsData.getD 305 defaultRef = ⟨1, 130977586, 113246208, 485650, 419904, 54782866, 28311552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_114
      (g := Row314JointCheap.book729_114[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_227
      (fg := Row314FootRank.b243_227[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 306: P ['book729_656', 0, 'b243_157', 0]
    have hget : refsData.getD 306 defaultRef = ⟨1, 25482034, 28311552, 377938, 419904, 248678866, 150994944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_656
      (g := Row314JointCheap.book729_656[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_157
      (fg := Row314FootRank.b243_157[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 307: I ['b124416_65202', 4]
    have hget : refsData.getD 307 defaultRef = ⟨0, 390268223794, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_65202Path
      (r := Row314JointInterior.b124416_65202[4])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 308: P ['book729_413', 0, 'b729_386', 9]
    have hget : refsData.getD 308 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 64965394, 42467328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_386
      (fg := Row314FootRank.b729_386[9])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 309: P ['book729_220', 0, 'b81_28', 0]
    have hget : refsData.getD 309 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 198802, 147456⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 310: P ['book729_413', 0, 'b243_84', 0]
    have hget : refsData.getD 310 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 203318290, 150994944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_84
      (fg := Row314FootRank.b243_84[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 311: I ['b41472_19684', 1]
    have hget : refsData.getD 311 defaultRef = ⟨0, 108214334002, 73383542784, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_19684Path
      (r := Row314JointInterior.b41472_19684[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 312: P ['book729_220', 2, 'b729_507', 8]
    have hget : refsData.getD 312 defaultRef = ⟨1, 663498802, 509607936, 546706, 419904, 486095698, 286654464⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[2])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_507
      (fg := Row314FootRank.b729_507[8])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 313: I ['b124416_44722', 6]
    have hget : refsData.getD 313 defaultRef = ⟨0, 364816564786, 154618822656, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b124416_44722Path
      (r := Row314JointInterior.b124416_44722[6])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 314: P ['book729_259', 0, 'b81_37', 0]
    have hget : refsData.getD 314 defaultRef = ⟨1, 6549442354, 4831838208, 569170, 419904, 968338, 663552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_259
      (g := Row314JointCheap.book729_259[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_37
      (fg := Row314FootRank.b81_37[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 315: P ['book729_90', 0, 'b729_504', 0]
    have hget : refsData.getD 315 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 255429010, 150994944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_90
      (g := Row314JointCheap.book729_90[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_504
      (fg := Row314FootRank.b729_504[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 316: P ['book729_76', 0, 'b729_573', 0]
    have hget : refsData.getD 316 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 33715090, 18874368⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_573
      (fg := Row314FootRank.b729_573[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 317: I ['b41472_26596', 0]
    have hget : refsData.getD 317 defaultRef = ⟨0, 816791565106, 309237645312, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b41472_26596Path
      (r := Row314JointInterior.b41472_26596[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 318: P ['book729_76', 0, 'b729_520', 8]
    have hget : refsData.getD 318 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 388114642, 226492416⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_520
      (fg := Row314FootRank.b729_520[8])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 319: P ['book729_90', 0, 'b27_13', 23]
    have hget : refsData.getD 319 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 14052754, 9437184⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_90
      (g := Row314JointCheap.book729_90[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of27_13
      (fg := Row314FootRank.b27_13[23])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 320: P ['book729_90', 0, 'b729_238', 0]
    have hget : refsData.getD 320 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 25041682, 18874368⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_90
      (g := Row314JointCheap.book729_90[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_238
      (fg := Row314FootRank.b729_238[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 321: P ['book729_220', 0, 'b729_105', 0]
    have hget : refsData.getD 321 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 172785682, 150994944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_105
      (fg := Row314FootRank.b729_105[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 322: P ['book729_170', 0, 'b729_257', 17]
    have hget : refsData.getD 322 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 3191698, 2359296⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_170
      (g := Row314JointCheap.book729_170[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_257
      (fg := Row314FootRank.b729_257[17])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 323: I ['b13824_11442', 11]
    have hget : refsData.getD 323 defaultRef = ⟨0, 163956535858, 57982058496, 0, 0, 0, 0⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    exact interior_floor Row314JointInterior.PathData.b13824_11442Path
      (r := Row314JointInterior.b13824_11442[11])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) h1 h2
  · -- ref 324: P ['book729_212', 0, 'b729_328', 0]
    have hget : refsData.getD 324 defaultRef = ⟨1, 24366898, 18874368, 542098, 419904, 6842962, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_212
      (g := Row314JointCheap.book729_212[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_328
      (fg := Row314FootRank.b729_328[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 325: P ['book729_76', 0, 'b2187_785', 0]
    have hget : refsData.getD 325 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 26266510738, 19327352832⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of2187_785
      (fg := Row314FootRank.b2187_785[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 326: P ['book729_170', 0, 'b729_86', 0]
    have hget : refsData.getD 326 defaultRef = ⟨1, 34919218, 28311552, 517906, 419904, 15829714, 14155776⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_170
      (g := Row314JointCheap.book729_170[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_86
      (fg := Row314FootRank.b729_86[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 327: P ['book729_548', 0, 'b729_269', 0]
    have hget : refsData.getD 327 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 6461074, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_269
      (fg := Row314FootRank.b729_269[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 328: P ['book729_357', 0, 'b243_23', 0]
    have hget : refsData.getD 328 defaultRef = ⟨1, 55480114, 113246208, 205714, 419904, 2584594, 2359296⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_357
      (g := Row314JointCheap.book729_357[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_23
      (fg := Row314FootRank.b243_23[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 329: P ['book729_212', 0, 'b243_206', 10]
    have hget : refsData.getD 329 defaultRef = ⟨1, 24366898, 18874368, 542098, 419904, 78504274, 42467328⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_212
      (g := Row314JointCheap.book729_212[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_206
      (fg := Row314FootRank.b243_206[10])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 330: P ['book729_548', 0, 'b243_23', 0]
    have hget : refsData.getD 330 defaultRef = ⟨1, 8266546, 4718592, 735634, 419904, 2584594, 2359296⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_548
      (g := Row314JointCheap.book729_548[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_23
      (fg := Row314FootRank.b243_23[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 331: P ['book729_220', 0, 'b243_22', 1]
    have hget : refsData.getD 331 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 82396306, 75497472⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_22
      (fg := Row314FootRank.b243_22[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 332: P ['book729_76', 0, 'b19683_11277', 6]
    have hget : refsData.getD 332 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 237506194, 150994944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of19683_11277
      (fg := Row314FootRank.b19683_11277[6])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 333: P ['book729_212', 0, 'b729_637', 5]
    have hget : refsData.getD 333 defaultRef = ⟨1, 24366898, 18874368, 542098, 419904, 4527627922, 2415919104⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_212
      (g := Row314JointCheap.book729_212[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_637
      (fg := Row314FootRank.b729_637[5])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 334: P ['book729_357', 0, 'b6561_342', 2]
    have hget : refsData.getD 334 defaultRef = ⟨1, 55480114, 113246208, 205714, 419904, 50267602, 47775744⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_357
      (g := Row314JointCheap.book729_357[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of6561_342
      (fg := Row314FootRank.b6561_342[2])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 335: P ['book729_76', 0, 'b243_136', 16]
    have hget : refsData.getD 335 defaultRef = ⟨1, 5211442, 4718592, 463762, 419904, 4771506322, 3057647616⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_136
      (fg := Row314FootRank.b243_136[16])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 336: P ['book729_67', 0, 'b729_153', 15]
    have hget : refsData.getD 336 defaultRef = ⟨1, 3957645106, 3623878656, 458578, 419904, 205568722, 169869312⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_67
      (g := Row314JointCheap.book729_67[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_153
      (fg := Row314FootRank.b729_153[15])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 337: P ['book729_67', 0, 'b243_23', 0]
    have hget : refsData.getD 337 defaultRef = ⟨1, 3957645106, 3623878656, 458578, 419904, 2584594, 2359296⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_67
      (g := Row314JointCheap.book729_67[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_23
      (fg := Row314FootRank.b243_23[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 338: P ['book729_76', 15, 'b81_64', 0]
    have hget : refsData.getD 338 defaultRef = ⟨1, 62537266, 56623104, 463762, 419904, 1189522, 663552⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_76
      (g := Row314JointCheap.book729_76[15])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_64
      (fg := Row314FootRank.b81_64[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 339: P ['book729_600', 0, 'b729_535', 0]
    have hget : refsData.getD 339 defaultRef = ⟨1, 93228850, 113246208, 345682, 419904, 523699858, 301989888⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_600
      (g := Row314JointCheap.book729_600[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_535
      (fg := Row314FootRank.b729_535[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 340: P ['book729_600', 0, 'b243_126', 0]
    have hget : refsData.getD 340 defaultRef = ⟨1, 93228850, 113246208, 345682, 419904, 114708178, 75497472⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_600
      (g := Row314JointCheap.book729_600[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of243_126
      (fg := Row314FootRank.b243_126[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 341: P ['book729_131', 0, 'b81_28', 1]
    have hget : refsData.getD 341 defaultRef = ⟨1, 22804217650, 19327352832, 495442, 419904, 111826, 82944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_131
      (g := Row314JointCheap.book729_131[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_28
      (fg := Row314FootRank.b81_28[1])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 342: P ['book729_90', 0, 'b729_328', 0]
    have hget : refsData.getD 342 defaultRef = ⟨1, 42416434, 37748736, 471826, 419904, 6842962, 4718592⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_90
      (g := Row314JointCheap.book729_90[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_328
      (fg := Row314FootRank.b729_328[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 343: P ['book729_413', 0, 'b81_37', 16]
    have hget : refsData.getD 343 defaultRef = ⟨1, 16044850, 28311552, 237970, 419904, 220350610, 150994944⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_413
      (g := Row314JointCheap.book729_413[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of81_37
      (fg := Row314FootRank.b81_37[16])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4
  · -- ref 344: P ['book729_220', 0, 'b729_565', 0]
    have hget : refsData.getD 344 defaultRef = ⟨1, 12287026, 9437184, 546706, 419904, 804191122, 452984832⟩ := by
      decide +kernel
    rw [hget] at h
    simp only [receiptOk_unfold_part3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact called_floor Row314FootCallerCheap.Paired.of729_220
      (g := Row314JointCheap.book729_220[0])
      (List.getElem_mem (by decide +kernel))
      Row314FootRank.CompanionBook.of729_565
      (fg := Row314FootRank.b729_565[0])
      (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      h1 h2 h3 h4

end CollatzConjecture.R329ForestBridge
