import Collatz.Community.Ledger.Row314NeighbourGraph
import Collatz.Community.Ledger.Row314NeighbourSources

/- Ternary rows (3,m,e) of the height-one map (n-93046c6e88) inside the
   ray-40 chart, after the landed Row314NeighbourSources slice (m=6).
   Buyers are B = 82+576u with u = rho + e*2^24*3^(m-1) mod 2^24*3^m,
   rho = 10224495779, m = 1..6, e = 1,2. On these rows Shield is empty
   (Row314TernaryCallers.classify leaves only arithmetic), so a Source
   parent is Marked; Marked restricts (Row314NeighbourGraph.restrict)
   to the listed primitive entries. The Keep elimination of those
   entries except node 2526 on the marked line is anton's pending
   Row314TernaryOwners/Row314OwnerPayments work (lean-1b0058b71426),
   not repeated here. Credit: anton (Sources/Shield/Graph/classify),
   DreamingOfClouds (independent replay matching these intersections). -/
namespace CollatzConjecture.Row314TernaryRows

open Row314TwoFamilyIndependentFootprints (Shield)
open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source)
open Row314NeighbourSources (axis)
open ThreeHeightSixGateCertificates (Avoids)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxRecDepth 10000
set_option maxHeartbeats 200000000

def rowBase (m e : ℕ) : ℕ :=
  82 + 576 * ((10224495779 + e * 2^24 * 3^(m-1)) % (2^24 * 3^m))
def rowStep (m : ℕ) : ℕ := 576 * (2^24 * 3^m)
def rowB (m e n : ℕ) : ℕ := rowBase m e + rowStep m * n
def marked (t : ℕ) : ℕ := 1923211028885266 + 3043362286338048 * t

theorem rowB_11 (n : ℕ) : rowB 1 1 n = 13794307858 + 28991029248 * n := by
  have hmod : (10224495779 + 1 * 2^24 * 3^(1-1)) % (2^24 * 3^1) = 23948451 := by decide
  unfold rowB rowBase rowStep
  rw [hmod]
  ring

theorem rowB_12 (n : ℕ) : rowB 1 2 n = 23457984274 + 28991029248 * n := by
  have hmod : (10224495779 + 2 * 2^24 * 3^(1-1)) % (2^24 * 3^1) = 40725667 := by decide
  unfold rowB rowBase rowStep
  rw [hmod]
  ring

theorem rowB_21 (n : ℕ) : rowB 2 1 n = 4130631442 + 86973087744 * n := by
  have hmod : (10224495779 + 1 * 2^24 * 3^(2-1)) % (2^24 * 3^2) = 7171235 := by decide
  unfold rowB rowBase rowStep
  rw [hmod]
  ring

theorem rowB_22 (n : ℕ) : rowB 2 2 n = 33121660690 + 86973087744 * n := by
  have hmod : (10224495779 + 2 * 2^24 * 3^(2-1)) % (2^24 * 3^2) = 57502883 := by decide
  unfold rowB rowBase rowStep
  rw [hmod]
  ring

theorem rowB_31 (n : ℕ) : rowB 3 1 n = 236058865426 + 260919263232 * n := by
  have hmod : (10224495779 + 1 * 2^24 * 3^(3-1)) % (2^24 * 3^3) = 409824419 := by decide
  unfold rowB rowBase rowStep
  rw [hmod]
  ring

theorem rowB_32 (n : ℕ) : rowB 3 2 n = 62112689938 + 260919263232 * n := by
  have hmod : (10224495779 + 2 * 2^24 * 3^(3-1)) % (2^24 * 3^3) = 107834531 := by decide
  unfold rowB rowBase rowStep
  rw [hmod]
  ring

theorem rowB_41 (n : ℕ) : rowB 4 1 n = 670924304146 + 782757789696 * n := by
  have hmod : (10224495779 + 1 * 2^24 * 3^(4-1)) % (2^24 * 3^4) = 1164799139 := by decide
  unfold rowB rowBase rowStep
  rw [hmod]
  ring

theorem rowB_42 (n : ℕ) : rowB 4 2 n = 149085777682 + 782757789696 * n := by
  have hmod : (10224495779 + 2 * 2^24 * 3^(4-1)) % (2^24 * 3^4) = 258829475 := by decide
  unfold rowB rowBase rowStep
  rw [hmod]
  ring

theorem rowB_51 (n : ℕ) : rowB 5 1 n = 1975520620306 + 2348273369088 * n := by
  have hmod : (10224495779 + 1 * 2^24 * 3^(5-1)) % (2^24 * 3^5) = 3429723299 := by decide
  unfold rowB rowBase rowStep
  rw [hmod]
  ring

theorem rowB_52 (n : ℕ) : rowB 5 2 n = 410005040914 + 2348273369088 * n := by
  have hmod : (10224495779 + 2 * 2^24 * 3^(5-1)) % (2^24 * 3^5) = 711814307 := by decide
  unfold rowB rowBase rowStep
  rw [hmod]
  ring

theorem rowB_61 (n : ℕ) : rowB 6 1 n = 1192762830610 + 7044820107264 * n := by
  have hmod : (10224495779 + 1 * 2^24 * 3^(6-1)) % (2^24 * 3^6) = 2070768803 := by decide
  unfold rowB rowBase rowStep
  rw [hmod]
  ring

theorem rowB_62 (n : ℕ) : rowB 6 2 n = 3541036199698 + 7044820107264 * n := by
  have hmod : (10224495779 + 2 * 2^24 * 3^(6-1)) % (2^24 * 3^6) = 6147632291 := by decide
  unfold rowB rowBase rowStep
  rw [hmod]
  ring


theorem rowB_chart {m e n : ℕ} (hm : 1 ≤ m ∧ m ≤ 6) (he : e = 1 ∨ e = 2) :
    rowB m e n % 9663676416 = 4130631442 := by
  obtain ⟨h1, h6⟩ := hm
  interval_cases m <;> rcases he with rfl | rfl <;>
    simp only [rowB_11, rowB_12, rowB_21, rowB_22, rowB_31, rowB_32, rowB_41, rowB_42, rowB_51, rowB_52, rowB_61, rowB_62] <;> omega

theorem rowB_broad {m e n : ℕ} (hm : 1 ≤ m ∧ m ≤ 6) (he : e = 1 ∨ e = 2) :
    rowB m e n % 294912 = 93970 := by
  rw [← Nat.mod_mod_of_dvd _ (by decide : 294912 ∣ 9663676416), rowB_chart hm he]

theorem rowB_class {m e n : ℕ} (hm : 1 ≤ m ∧ m ≤ 6) (he : e = 1 ∨ e = 2) :
    rowB m e n % 18874368 = 16019218 := by
  rw [← Nat.mod_mod_of_dvd _ (by decide : 18874368 ∣ 9663676416), rowB_chart hm he]

theorem rowB_ne_axis {m e n z : ℕ} (hm : 1 ≤ m ∧ m ≤ 6) (he : e = 1 ∨ e = 2) :
    rowB m e n ≠ axis z := by
  intro eq
  obtain ⟨h1, h6⟩ := hm
  interval_cases m <;> rcases he with rfl | rfl <;>
    simp only [rowB_11, rowB_12, rowB_21, rowB_22, rowB_31, rowB_32, rowB_41, rowB_42, rowB_51, rowB_52, rowB_61, rowB_62] at eq <;> unfold axis at eq <;> omega

theorem rowB_not_shield {m e n : ℕ} (hm : 1 ≤ m ∧ m ≤ 6) (he : e = 1 ∨ e = 2) :
    ¬ Shield (rowB m e n) := by
  intro sh
  rcases (Row314TernaryCallers.classify (rowB_class hm he)).mp sh with
    ⟨z, eq, _⟩ | ⟨t, eq⟩
  · obtain ⟨h1, h6⟩ := hm
    interval_cases m <;> rcases he with rfl | rfl <;>
      simp only [rowB_11, rowB_12, rowB_21, rowB_22, rowB_31, rowB_32, rowB_41, rowB_42, rowB_51, rowB_52, rowB_61, rowB_62] at eq <;> omega
  · obtain ⟨h1, h6⟩ := hm
    interval_cases m <;> rcases he with rfl | rfl <;>
      simp only [rowB_11, rowB_12, rowB_21, rowB_22, rowB_31, rowB_32, rowB_41, rowB_42, rowB_51, rowB_52, rowB_61, rowB_62] at eq <;> omega

theorem source_mark {h m e n : ℕ} (src : Source h)
    (hm : 1 ≤ m ∧ m ≤ 6) (he : e = 1 ∨ e = 2) (eqp : parent h = rowB m e n) :
    RayFortyClass1841.Mark Extra (parent h) := by
  rcases src.stalled with ⟨_, sh⟩ | ⟨mark, _⟩
  · exfalso; apply rowB_not_shield hm he; rw [← eqp]; exact sh
  · exact mark

theorem rowB_lt_step (m e : ℕ) (hm : 1 ≤ m) : rowBase m e < rowStep m := by
  have hmod : (10224495779 + e * 2^24 * 3^(m-1)) % (2^24 * 3^m) < 2^24 * 3^m :=
    Nat.mod_lt _ (by positivity)
  unfold rowBase rowStep
  omega

theorem rowB_mod_step (m e n : ℕ) (hm : 1 ≤ m) :
    rowB m e n % rowStep m = rowBase m e := by
  unfold rowB
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (rowB_lt_step m e hm)]

/-- A Source parent on a ternary row lies on a listed primitive entry
    progression (Row314NeighbourGraph.restrict + finite Avoids check). -/
theorem source_entry {h m e n : ℕ} (src : Source h)
    (hm : 1 ≤ m ∧ m ≤ 6) (he : e = 1 ∨ e = 2) (eqp : parent h = rowB m e n)
    {good : List (ℕ × ℕ × ℕ)}
    (hall : Row314NeighbourGraph.entries.all
      (fun p => decide (p ∈ good ∨ Avoids p.2.1 p.2.2 (rowStep m) (rowBase m e))) = true) :
    ∃ j a d v, (j, a, d) ∈ good ∧ parent h = a + d * v := by
  have mark := source_mark src hm he eqp
  have broad : Row314NeighbourGraph.Broad (parent h) := by
    rw [eqp]; exact rowB_broad hm he
  obtain ⟨j, a, d, v, mem, eq2⟩ := Row314NeighbourGraph.restrict mark broad
  rcases of_decide_eq_true (List.all_eq_true.mp hall (j, a, d) mem) with hg | hav
  · exact ⟨j, a, d, v, hg, eq2⟩
  · exfalso
    apply avoids_at hav v
    rw [← eq2, eqp]
    exact rowB_mod_step m e n hm.1


theorem source_row11 {h n : ℕ} (src : Source h)
    (eqp : parent h = rowB 1 1 n) :
    (∃ v, parent h = 4262383378 + 4353564672 * v) ∨ (∃ v, parent h = 103334899474 + 705277476864 * v) := by
  obtain ⟨j, a, d, v, hg, eq2⟩ := source_entry src ⟨by norm_num, by norm_num⟩ (Or.inl rfl) eqp
      (good := [(143, 4262383378, 4353564672), (4683, 103334899474, 705277476864)]) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hg
  rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact Or.inl ⟨v, eq2⟩ | exact ⟨v, eq2⟩ | exact Or.inr ⟨v, eq2⟩ | exact Or.inr (Or.inl ⟨v, eq2⟩) | exact Or.inr (Or.inr (Or.inl ⟨v, eq2⟩)) | exact Or.inr (Or.inr (Or.inr ⟨v, eq2⟩))


theorem source_row12 {h n : ℕ} (src : Source h)
    (eqp : parent h = rowB 1 2 n) :
    (∃ v, parent h = 70127117074 + 132239526912 * v) ∨ (∃ v, parent h = 268721938 + 1088391168 * v) ∨ (∃ v, parent h = 325902856978 + 892616806656 * v) ∨ (∃ v, parent h = 9181027090 + 99179645184 * v) := by
  obtain ⟨j, a, d, v, hg, eq2⟩ := source_entry src ⟨by norm_num, by norm_num⟩ (Or.inr rfl) eqp
      (good := [(837, 70127117074, 132239526912), (1050, 268721938, 1088391168), (4041, 325902856978, 892616806656), (4575, 9181027090, 99179645184)]) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hg
  rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact Or.inl ⟨v, eq2⟩ | exact ⟨v, eq2⟩ | exact Or.inr ⟨v, eq2⟩ | exact Or.inr (Or.inl ⟨v, eq2⟩) | exact Or.inr (Or.inr (Or.inl ⟨v, eq2⟩)) | exact Or.inr (Or.inr (Or.inr ⟨v, eq2⟩))


theorem source_row21 {h n : ℕ} (src : Source h)
    (eqp : parent h = rowB 2 1 n) :
    (∃ v, parent h = 20797714 + 136048896 * v) := by
  obtain ⟨j, a, d, v, hg, eq2⟩ := source_entry src ⟨by norm_num, by norm_num⟩ (Or.inl rfl) eqp
      (good := [(3207, 20797714, 136048896)]) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hg
  rcases hg with ⟨rfl, rfl, rfl⟩ <;> first | exact Or.inl ⟨v, eq2⟩ | exact ⟨v, eq2⟩ | exact Or.inr ⟨v, eq2⟩ | exact Or.inr (Or.inl ⟨v, eq2⟩) | exact Or.inr (Or.inr (Or.inl ⟨v, eq2⟩)) | exact Or.inr (Or.inr (Or.inr ⟨v, eq2⟩))


theorem source_row31 {h n : ℕ} (src : Source h)
    (eqp : parent h = rowB 3 1 n) :
    (∃ v, parent h = 305365544722 + 743008370688 * v) := by
  obtain ⟨j, a, d, v, hg, eq2⟩ := source_entry src ⟨by norm_num, by norm_num⟩ (Or.inl rfl) eqp
      (good := [(2526, 305365544722, 743008370688)]) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hg
  rcases hg with ⟨rfl, rfl, rfl⟩ <;> first | exact Or.inl ⟨v, eq2⟩ | exact ⟨v, eq2⟩ | exact Or.inr ⟨v, eq2⟩ | exact Or.inr (Or.inl ⟨v, eq2⟩) | exact Or.inr (Or.inr (Or.inl ⟨v, eq2⟩)) | exact Or.inr (Or.inr (Or.inr ⟨v, eq2⟩))


theorem source_row32 {h n : ℕ} (src : Source h)
    (eqp : parent h = rowB 3 2 n) :
    (∃ v, parent h = 732802834 + 967458816 * v) ∨ (∃ v, parent h = 163475218 + 214990848 * v) := by
  obtain ⟨j, a, d, v, hg, eq2⟩ := source_entry src ⟨by norm_num, by norm_num⟩ (Or.inr rfl) eqp
      (good := [(1495, 732802834, 967458816), (4319, 163475218, 214990848)]) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hg
  rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact Or.inl ⟨v, eq2⟩ | exact ⟨v, eq2⟩ | exact Or.inr ⟨v, eq2⟩ | exact Or.inr (Or.inl ⟨v, eq2⟩) | exact Or.inr (Or.inr (Or.inl ⟨v, eq2⟩)) | exact Or.inr (Or.inr (Or.inr ⟨v, eq2⟩))


theorem source_row52 {h n : ℕ} (src : Source h)
    (eqp : parent h = rowB 5 2 n) :
    (∃ v, parent h = 304148242 + 322486272 * v) := by
  obtain ⟨j, a, d, v, hg, eq2⟩ := source_entry src ⟨by norm_num, by norm_num⟩ (Or.inr rfl) eqp
      (good := [(4244, 304148242, 322486272)]) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hg
  rcases hg with ⟨rfl, rfl, rfl⟩ <;> first | exact Or.inl ⟨v, eq2⟩ | exact ⟨v, eq2⟩ | exact Or.inr ⟨v, eq2⟩ | exact Or.inr (Or.inl ⟨v, eq2⟩) | exact Or.inr (Or.inr (Or.inl ⟨v, eq2⟩)) | exact Or.inr (Or.inr (Or.inr ⟨v, eq2⟩))


theorem no_source_row22 {h n : ℕ} (src : Source h)
    (eqp : parent h = rowB 2 2 n) : False := by
  obtain ⟨j, a, d, v, hg, eq2⟩ := source_entry src ⟨by norm_num, by norm_num⟩ (Or.inr rfl) eqp
      (good := ([] : List (ℕ × ℕ × ℕ))) (by decide +kernel)
  simp at hg


theorem no_source_row41 {h n : ℕ} (src : Source h)
    (eqp : parent h = rowB 4 1 n) : False := by
  obtain ⟨j, a, d, v, hg, eq2⟩ := source_entry src ⟨by norm_num, by norm_num⟩ (Or.inl rfl) eqp
      (good := ([] : List (ℕ × ℕ × ℕ))) (by decide +kernel)
  simp at hg


theorem no_source_row42 {h n : ℕ} (src : Source h)
    (eqp : parent h = rowB 4 2 n) : False := by
  obtain ⟨j, a, d, v, hg, eq2⟩ := source_entry src ⟨by norm_num, by norm_num⟩ (Or.inr rfl) eqp
      (good := ([] : List (ℕ × ℕ × ℕ))) (by decide +kernel)
  simp at hg


theorem no_source_row51 {h n : ℕ} (src : Source h)
    (eqp : parent h = rowB 5 1 n) : False := by
  obtain ⟨j, a, d, v, hg, eq2⟩ := source_entry src ⟨by norm_num, by norm_num⟩ (Or.inl rfl) eqp
      (good := ([] : List (ℕ × ℕ × ℕ))) (by decide +kernel)
  simp at hg


theorem row331_marked (s : ℕ) : rowB 3 1 (7370 + 11664 * s) = marked s := by
  rw [rowB_31]; unfold marked; ring

theorem row331_of_marked {n t : ℕ} (eq : rowB 3 1 n = marked t) :
    n % 11664 = 7370 := by
  rw [rowB_31] at eq; unfold marked at eq; omega

theorem source_row31_param {h n : ℕ} (src : Source h)
    (eqp : parent h = rowB 3 1 n) :
    ∃ k, n = 80 + 729 * k ∧
      parent h = 305365544722 + 743008370688 * (28 + 256 * k) := by
  obtain ⟨v, eq2⟩ := source_row31 src eqp
  rw [rowB_31] at eqp
  have hv : ∃ k, v = 28 + 256 * k := ⟨v / 256, by omega⟩
  obtain ⟨k, rfl⟩ := hv
  exact ⟨k, by omega, eq2⟩

#print axioms rowB_chart
#print axioms rowB_ne_axis
#print axioms rowB_not_shield
#print axioms source_mark
#print axioms source_entry
#print axioms source_row11
#print axioms source_row31
#print axioms no_source_row41
#print axioms row331_marked
#print axioms source_row31_param
end CollatzConjecture.Row314TernaryRows
