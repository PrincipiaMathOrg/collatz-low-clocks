import Collatz.Ledger.TriplingAffineCofactorCharts
import Collatz.Ledger.TriplingLateClockSeventySevenHigh

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

private structure Clock77MiddleRow where
  depth : ℕ
  residue : ℕ
  phase : ℕ
  chart : TriplingAffineCofactorChart

private def Clock77MiddleRow.family (r : Clock77MiddleRow) : TriplingAffineCofactorFamily :=
  ⟨2187, r.residue, 2 ^ (30 + r.depth),
    if r.depth % 2 = 0 then 3 ^ r.phase else 2 ^ (r.depth + 1),
    if r.depth % 2 = 0 then 0 else 2,
    2 ^ (r.depth - 5) * 3 ^ 8, 37⟩

private def Clock77MiddleRow.Valid (r : Clock77MiddleRow) : Prop :=
  r.residue < 2187 ∧ (2 ^ r.depth * r.residue) % 2187 = 532 ∧
    r.chart.precision = 1 ∧ r.chart.index < 2 ∧ (r.residue + r.chart.index) % 2 = 1 ∧
    (r.depth % 2 = 0 → r.depth - 2 < 2 * r.phase ∧
      1048576 * triplingPositiveSmallPhaseBase 1 (2 * r.phase - 1) < 2 ^ (30 + r.depth)) ∧
    r.chart.checked r.family = true

private instance (r : Clock77MiddleRow) : Decidable r.Valid := by
  unfold Clock77MiddleRow.Valid
  infer_instance

private def clock77MiddleRows : List Clock77MiddleRow := [
  ⟨7, 1166, 0, ⟨1, 1, [⟨2288982, 12, 0, 1, false, 1, 4, true⟩, ⟨23175946, 9, 4, 0, false, 7, 4, true⟩, ⟨43998085, 2, 9, 0, false, 7, 0, true⟩], (2, 3)⟩⟩,
  ⟨8, 583, 9, ⟨1, 0, [⟨30600505, 4, 9, 0, true, 1, 4, true⟩, ⟨27200449, 7, 7, 0, true, 0, 3, true⟩, ⟨24178177, 10, 5, 0, true, 0, 3, true⟩, ⟨21491713, 13, 3, 0, true, 0, 3, true⟩, ⟨6367915, 16, 0, 0, true, 0, 3, true⟩, ⟨2014849, 8, 4, 0, true, 10, 2, true⟩, ⟨16118803, 11, 4, 0, true, 5, 8, true⟩, ⟨145069237, 11, 6, 0, false, 5, 5, true⟩], (11, 4)⟩⟩,
  ⟨9, 1385, 0, ⟨1, 0, [⟨3781974, 14, 0, 1, false, 1, 4, true⟩, ⟨6382081, 10, 3, 0, false, 4, 0, true⟩, ⟨7179841, 7, 5, 0, false, 3, 0, true⟩], (7, 5)⟩⟩,
  ⟨10, 1786, 9, ⟨1, 1, [⟨208534825, 4, 9, 0, true, 1, 4, true⟩, ⟨185364289, 7, 7, 0, true, 0, 3, true⟩, ⟨164768257, 10, 5, 0, true, 0, 3, true⟩, ⟨146460673, 13, 3, 0, true, 0, 3, true⟩, ⟨86791510, 17, 0, 0, true, 0, 4, true⟩, ⟨219691018, 12, 4, 0, false, 9, 4, true⟩], (11, 5)⟩⟩,
  ⟨11, 893, 0, ⟨1, 0, [⟨9753942, 16, 0, 1, false, 1, 4, true⟩, ⟨98758666, 13, 4, 0, false, 7, 4, true⟩], (11, 5)⟩⟩,
  ⟨12, 1540, 12, ⟨1, 1, [⟨5281814953, 4, 12, 0, true, 1, 4, true⟩, ⟨3521209969, 5, 11, 0, true, 1, 2, true⟩, ⟨3129964417, 8, 9, 0, true, 0, 3, true⟩, ⟨2782190593, 11, 7, 0, true, 0, 3, true⟩, ⟨2473058305, 14, 5, 0, true, 0, 3, true⟩, ⟨2198274049, 17, 3, 0, true, 0, 3, true⟩, ⟨651340459, 20, 0, 0, true, 0, 3, true⟩, ⟨73358542, 1, 10, 0, false, 19, 0, true⟩, ⟨1564982227, 7, 9, 0, true, 0, 6, true⟩], (4, 5)⟩⟩,
  ⟨13, 770, 0, ⟨1, 1, [⟨13625857, 10, 3, 0, false, 5, 0, true⟩, ⟨27251713, 11, 3, 0, false, 2, 3, true⟩, ⟨30658177, 8, 5, 0, false, 3, 0, true⟩, ⟨34490449, 5, 7, 0, false, 3, 0, true⟩, ⟨51735673, 4, 8, 0, false, 2, 1, true⟩, ⟨77603509, 3, 9, 0, false, 2, 1, true⟩, ⟨116405263, 2, 10, 0, false, 2, 1, true⟩], (2, 9)⟩⟩,
  ⟨14, 385, 13, ⟨1, 0, [⟨1636838281, 4, 13, 0, true, 1, 4, true⟩, ⟨818419141, 3, 13, 0, true, 3, 2, true⟩, ⟨545612761, 4, 12, 0, true, 1, 2, true⟩, ⟨272806381, 3, 12, 0, true, 3, 2, true⟩, ⟨181870921, 4, 11, 0, true, 1, 2, true⟩, ⟨161663041, 7, 9, 0, true, 0, 3, true⟩, ⟨143700481, 10, 7, 0, true, 0, 3, true⟩, ⟨646652179, 9, 9, 0, true, 9, 8, true⟩], (4, 5)⟩⟩,
  ⟨15, 1286, 0, ⟨1, 1, [⟨606950742, 20, 0, 1, false, 1, 4, true⟩, ⟨6145376266, 17, 4, 0, false, 7, 4, true⟩], (11, 5)⟩⟩,
  ⟨16, 643, 12, ⟨1, 0, [⟨911244169, 4, 12, 0, true, 1, 4, true⟩, ⟨455622085, 3, 12, 0, true, 3, 2, true⟩, ⟨303748057, 4, 11, 0, true, 1, 2, true⟩, ⟨4319972371, 11, 9, 0, true, 1, 8, true⟩], (4, 5)⟩⟩
]

private theorem clock77MiddleRows_valid :
    clock77MiddleRows.all (fun r => decide r.Valid) = true := by decide

private theorem clock77MiddleRows_find : ∀ i : Fin 10,
    (clock77MiddleRows.any fun r => decide (r.depth = i.val + 7)) = true := by decide

private theorem clock77PhaseBase_le (k : ℕ) {t : ℕ} (ht : 0 < t) :
    triplingPositiveSmallPhaseBase t k ≤ triplingPositiveSmallPhaseBase 1 k * t := by
  unfold triplingPositiveSmallPhaseBase
  rw [mul_one, add_mul, one_mul, mul_assoc]
  exact Nat.add_le_add ht le_rfl

private theorem clock77MiddleLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {l x y : ℕ} (h : shortcutStep^[l] x = y) : P x ↔ P y := by
  subst y
  induction l with
  | zero => rfl
  | succ l ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The intermediate binary depths at clock 77. For even depths, the
positive window first supplies a label of the same slope as the attached
upper endpoint. The remaining exact affine chart then pays for the join. -/
theorem triplingLateClock77_middle {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w e t : ℕ} (hshape : w = 2 ^ e * t) (ht : Odd t) (hres : w % 2187 = 532)
    (hmin : 7 ≤ e) (hmax : e ≤ 16) (hprice : 2 ^ 30 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w + 2) ↔ P (1458 * w + 259) := by
  let i : Fin 10 := ⟨e - 7, by omega⟩
  obtain ⟨r, hmem, hfound⟩ := List.any_eq_true.mp (clock77MiddleRows_find i)
  have heq : r.depth = e := (of_decide_eq_true hfound).trans (by dsimp [i]; omega)
  subst e
  obtain ⟨hrLe, hrResidue, hprec, hidxLt, hoddIdx, hwindowData, hchecked⟩ :=
    of_decide_eq_true ((List.all_eq_true.mp clock77MiddleRows_valid) r hmem)
  have hm : Nat.ModEq 2187 (2 ^ r.depth * t) (2 ^ r.depth * r.residue) := by
    change (2 ^ r.depth * t) % 2187 = (2 ^ r.depth * r.residue) % 2187
    rw [← hshape, hres, hrResidue]
  have hrmod := hm.cancel_left_of_coprime ((by decide : Nat.Coprime 2187 2).pow_right r.depth)
  change t % 2187 = r.residue % 2187 at hrmod
  rw [Nat.mod_eq_of_lt hrLe] at hrmod
  have hindex : r.chart.index = (t / 2187) % 2 ^ r.chart.precision := by
    rw [hprec]
    have hdt := Nat.mod_add_div t 2187
    have hot := Nat.odd_iff.mp ht
    omega
  have hchartPrice : r.family.price * t ≤ b := by
    change 2 ^ (30 + r.depth) * t ≤ b
    rw [pow_add, mul_assoc, ← hshape]
    exact hprice
  have hchart := triplingAgreement_of_affineCofactorChart hp hW hchecked hrmod hindex hchartPrice hbelow
  have hwpos : 0 < w := by rw [hshape]; have := ht.pos; positivity
  have hbits : 128 ∣ w := by
    rw [hshape]
    exact (Nat.pow_dvd_pow 2 hmin).trans (dvd_mul_right _ _)
  have hWb := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have hattachPrice : 2 ^ 28 * w ≤ W b :=
    (Nat.mul_le_mul_right w (by decide : (2 : ℕ) ^ 28 ≤ 2 ^ 30)).trans (hprice.trans hWb)
  have hattach := triplingLateClock77_upperAttachment hp hW.2.1 hwpos hbits hattachPrice hbelow
  have hfactor : w = 32 * (2 ^ (r.depth - 5) * t) := calc
    w = 2 ^ (5 + (r.depth - 5)) * t := by
      rw [Nat.add_sub_of_le (by omega : 5 ≤ r.depth), hshape]
    _ = _ := by rw [pow_add, mul_assoc, show (2 : ℕ) ^ 5 = 32 by decide]
  have hdiv : w / 32 = 2 ^ (r.depth - 5) * t := by
    rw [hfactor, Nat.mul_div_cancel_left _ (by decide : 0 < 32)]
  have hright : (2 ^ (r.depth - 5) * 3 ^ 8) * t + 37 = 37 + 3 ^ 8 * (w / 32) := by
    rw [hdiv]
    ring
  by_cases he : r.depth % 2 = 0
  · obtain ⟨horder, hwindowBound⟩ := hwindowData he
    have hwindowPrice : 1048576 * triplingPositiveSmallPhaseBase t (2 * r.phase - 1) < W b := calc
      _ ≤ 1048576 * (triplingPositiveSmallPhaseBase 1 (2 * r.phase - 1) * t) :=
        Nat.mul_le_mul_left _ (clock77PhaseBase_le _ ht.pos)
      _ = (1048576 * triplingPositiveSmallPhaseBase 1 (2 * r.phase - 1)) * t := by ring
      _ < 2 ^ (30 + r.depth) * t := Nat.mul_lt_mul_of_pos_right hwindowBound ht.pos
      _ ≤ W b := by
        rw [pow_add, mul_assoc, ← hshape]
        exact hprice.trans hWb
    have hwindow := triplingPositive_smallPhaseCapWindow hp hW.2.1 ht
      (by omega : 4 ≤ r.depth - 2) horder hwindowPrice hbelow
    rw [show (r.depth - 2) / 2 = r.depth / 2 - 1 by omega,
      show (r.depth - 2) % 2 = 0 by omega,
      show (2 * r.phase) / 2 = r.phase by omega,
      show (2 * r.phase) % 2 = 0 by omega] at hwindow
    change P (3 ^ (r.depth / 2 - 1) * t) ↔ P (3 ^ r.phase * t) at hwindow
    have hleft := clock77MiddleLabel hp (shortcutFork_halvings 1 (1 + w))
    rw [show 2 ^ 1 * (1 + w) = 2 * w + 2 by ring] at hleft
    have hl := triplingRationalBridgePhase hp (n := r.depth) (E := 0) (i := r.depth / 2 - 1) ht (by omega)
    rw [pow_zero, one_mul, ← hshape, he] at hl
    change P (1 + w) ↔ P (3 ^ (r.depth / 2 - 1) * t) at hl
    simp only [Clock77MiddleRow.family, ite_eq_left he, add_zero, hright] at hchart
    exact hleft.trans (hl.trans (hwindow.trans (hchart.trans hattach)))
  · simp only [Clock77MiddleRow.family, ite_eq_right he, hright] at hchart
    rw [show 2 ^ (r.depth + 1) * t = 2 * w by rw [hshape, pow_succ]; ring] at hchart
    exact hchart.trans hattach

#print axioms triplingLateClock77_middle

end CollatzConjecture
