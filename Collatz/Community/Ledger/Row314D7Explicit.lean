import Collatz.Community.Ledger.Row314D7AtCaller
import Collatz.Community.Ledger.Row314D7Rank
import Collatz.Community.Ledger.Row314D7Full
import Collatz.Community.Ledger.Row314ShieldFloor
import Collatz.Community.Ledger.Row314ShieldOutsideAtMiddle

/-!
# Exact row 7 guards and the five-receipt budget

Formalize @ryansandford’s cofinal example from n-962c672f88 using the
original D7Full chart, the actual b729_278 gate and replace729_713 ticket.
The new witnesses belong to the explicit domain and escape both narrower
D7 cut predicates. This comparison is syntactic: it does not decide Paid.
The least common unit-receipt budget is proved for every parameter.
-/
set_option maxRecDepth 50000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 4096

namespace CollatzConjecture.Row314D7Explicit

open Row314TariffBottom (parent)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open ThreeHeightSixGateCertificates (Avoids)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private cheapCells spliceCells part0Cells part1Cells part2Cells from Collatz.Community.Ledger.Row314ShieldOutsideAtMiddle

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def index (t : ℕ) : ℕ := 42650 + 65536*t

theorem caller_eq (t : ℕ) : parent (index t) = 12283282 + 18874368*t := by
  unfold parent index
  omega

theorem chart_index (u : ℕ) : index (12+16*u) = Row314D7Full.index u := by
  unfold index Row314D7Full.index
  omega

private theorem index_mask (t : ℕ) : index t % 512 = 154 := by
  unfold index
  omega

theorem index_even (t : ℕ) : index t % 2 = 0 := by
  unfold index
  omega

theorem no_special (t : ℕ) : index t % 32768 ≠ 20871 := by
  have even := index_even t
  omega

theorem no_six (t : ℕ) : ¬Row314CompSixCuts.Six (index t) := by
  have even := index_even t
  have mask := index_mask t
  rintro ⟨v, h|h|h|h|h|h⟩ <;> omega

/-- The exact congruence guard on Row 7 after the fixed even-index exclusions.
Each pair is a residue and modulus in the index `42650 + 65536*t`. -/
def Guard (t : ℕ) : Prop :=
  (cheapCells ++ spliceCells).all (fun cell => decide (index t % cell.2 ≠ cell.1)) = true

instance (t : ℕ) : Decidable (Guard t) := by
  unfold Guard
  infer_instance

private theorem affine_iff_mod {a d h : ℕ} (lt : a < d) :
    (∃ v, h = a+d*v) ↔ h%d=a := by
  constructor
  · rintro ⟨v,rfl⟩
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
  · intro rem
    exact ⟨h/d, by simpa only [rem] using (Nat.mod_add_div h d).symm⟩

private theorem listed_affine_iff {cells : List (ℕ × ℕ)}
    (cap : cells.all (fun c => decide (c.1 < c.2)) = true) (h : ℕ) :
    (∃ v, cells.any (fun c => decide (h = c.1+c.2*v)) = true) ↔
      cells.any (fun c => decide (h % c.2 = c.1)) = true := by
  simp only [List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨v,c,mem,eq⟩
    have lt := of_decide_eq_true (List.all_eq_true.mp cap c mem)
    exact ⟨c,mem,(affine_iff_mod lt).mp ⟨v,eq⟩⟩
  · rintro ⟨c,mem,eq⟩
    have lt := of_decide_eq_true (List.all_eq_true.mp cap c mem)
    obtain ⟨v,aff⟩ := (affine_iff_mod lt).mpr eq
    exact ⟨v,c,mem,aff⟩

private theorem cheap_iff_list (h : ℕ) :
    Row314CheapOne.Cheap h ↔ cheapCells.any (fun c => decide (h % c.2 = c.1)) = true := by
  rw [←listed_affine_iff (cells:=cheapCells) (by decide +kernel)]
  unfold Row314CheapOne.Cheap
  exact exists_congr (fun v => by
    simp only [cheapCells,List.any_cons,Bool.or_eq_true,decide_eq_true_eq,
      List.any_nil,Bool.false_eq_true,or_false])

private theorem splice_iff_list (h : ℕ) :
    Row314CheapOneSplice.Splice h ↔ spliceCells.any (fun c => decide (h % c.2 = c.1)) = true := by
  rw [←listed_affine_iff (cells:=spliceCells) (by decide +kernel)]
  unfold Row314CheapOneSplice.Splice
  exact exists_congr (fun v => by
    simp only [spliceCells,List.any_cons,Bool.or_eq_true,decide_eq_true_eq,
      List.any_nil,Bool.false_eq_true,or_false])

theorem guard_iff (t : ℕ) :
    Guard t ↔ ¬Row314CheapOne.Cheap (index t) ∧ ¬Row314CheapOneSplice.Splice (index t) := by
  rw [cheap_iff_list,splice_iff_list]
  simp only [Guard,List.all_eq_true,List.any_eq_true,decide_eq_true_eq]
  constructor
  · intro all
    constructor
    · rintro ⟨c,mem,eq⟩
      exact all c (List.mem_append_left _ mem) eq
    · rintro ⟨c,mem,eq⟩
      exact all c (List.mem_append_right _ mem) eq
  · rintro ⟨cheap,splice⟩ c mem eq
    rcases List.mem_append.mp mem with left|right
    · exact cheap ⟨c,left,eq⟩
    · exact splice ⟨c,right,eq⟩

private theorem interior_cells_disjoint {cells : List (ℕ × ℕ)}
    (ok : cells.all (fun c => decide (512 ∣ c.2 ∧ c.1 % 512 ≠ 154)) = true)
    {t : ℕ} (hit : cells.any (fun c => decide (index t % c.2 = c.1)) = true) : False := by
  obtain ⟨c,mem,eq⟩ := List.any_eq_true.mp hit
  obtain ⟨dvd,off⟩ := of_decide_eq_true (List.all_eq_true.mp ok c mem)
  apply off
  rw [←of_decide_eq_true eq, Nat.mod_mod_of_dvd _ dvd, index_mask]

theorem not_interior (t : ℕ) : ¬Row314JointInterior.Interior (index t) := by
  rintro (p0|p1|p2)
  · unfold Row314JointInterior.Part0 at p0
    apply interior_cells_disjoint (cells:=part0Cells) (by decide +kernel) (t:=t)
    simpa only [part0Cells,List.any_cons,Bool.or_eq_true,decide_eq_true_eq,
      List.any_nil,Bool.false_eq_true,or_false] using p0
  · unfold Row314JointInterior.Part1 at p1
    apply interior_cells_disjoint (cells:=part1Cells) (by decide +kernel) (t:=t)
    simpa only [part1Cells,List.any_cons,Bool.or_eq_true,decide_eq_true_eq,
      List.any_nil,Bool.false_eq_true,or_false] using p1
  · unfold Row314JointInterior.Part2 at p2
    apply interior_cells_disjoint (cells:=part2Cells) (by decide +kernel) (t:=t)
    simpa only [part2Cells,List.any_cons,Bool.or_eq_true,decide_eq_true_eq,
      List.any_nil,Bool.false_eq_true,or_false] using p2

theorem not_checked_iff (t : ℕ) : ¬Checked (index t) ↔ Guard t := by
  rw [guard_iff]
  constructor
  · intro off
    exact ⟨fun cheap => off (Or.inl cheap),fun splice => off (Or.inr (Or.inl splice))⟩
  · rintro ⟨cheap,splice⟩ (a|b|inside|⟨v,eq,_⟩)
    · exact cheap a
    · exact splice b
    · exact not_interior t inside
    · have even := index_even t
      omega

theorem explicit_iff (t : ℕ) :
    Row314ShieldFloor.Explicit' (index t) ↔ Shield (12283282 + 18874368*t) ∧ Guard t := by
  rw [←caller_eq]
  constructor
  · rintro ⟨⟨_,shield⟩|⟨five,_⟩,_,_,off⟩
    · exact ⟨shield,(not_checked_iff t).mp off⟩
    · have even := index_even t
      omega
  · rintro ⟨shield,guard⟩
    exact ⟨Or.inl ⟨index_even t,shield⟩,no_special t,no_six t,(not_checked_iff t).mpr guard⟩

theorem chart_explicit_iff (u : ℕ) :
    Row314ShieldFloor.Explicit' (Row314D7Full.index u) ↔
      Shield (Row314D7Full.b u) ∧ Guard (12+16*u) := by
  rw [←chart_index,explicit_iff]
  have eq : 12283282 + 18874368*(12+16*u) = Row314D7Full.b u := by
    unfold Row314D7Full.b
    omega
  rw [eq]

def noteIndex (z : ℕ) : ℕ := index (12+16*(14068+46656*z))

private theorem note_index_affine (z : ℕ) : noteIndex z = 14752196250 + 48922361856*z := by
  unfold noteIndex index
  omega

theorem note_guard (z : ℕ) : Guard (12+16*(14068+46656*z)) := by
  have ok : (cheapCells ++ spliceCells).all
      (fun c => decide (Avoids 14752196250 48922361856 c.2 c.1)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro c mem
  have off := of_decide_eq_true (List.all_eq_true.mp ok c mem)
  apply decide_eq_true
  change noteIndex z % c.2 ≠ c.1
  rw [note_index_affine]
  exact avoids_at off z

theorem note_not_checked (z : ℕ) : ¬Checked (noteIndex z) :=
  (not_checked_iff _).mpr (note_guard z)

theorem note_explicit_iff (z : ℕ) :
    Row314ShieldFloor.Explicit' (noteIndex z) ↔ Shield (parent (noteIndex z)) := by
  unfold noteIndex
  rw [explicit_iff,caller_eq]
  exact ⟨And.left,fun shield => ⟨shield,note_guard z⟩⟩

#print axioms explicit_iff
#print axioms chart_explicit_iff
#print axioms note_not_checked
#print axioms note_explicit_iff
end CollatzConjecture.Row314D7Explicit

namespace CollatzConjecture.Row314D7Floor.Witness

open ThreeHeightSixGateCertificates (Form Gate value)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)

private def noteGate : Gate := Row314FootRank.b729_278[8]'(by decide +kernel)

private theorem note_gate_mem : noteGate ∈ Row314FootRank.b729_278 :=
  List.getElem_mem (by decide +kernel)

private theorem note_gate_form : noteGate.form = (⟨37129618,26873856⟩ : Form) := by
  decide +kernel

private def noteTicket : Row314FootOne.Ticket :=
  Row314IndependentOwnOne.replace729_713[0]'(by decide +kernel)

private theorem note_ticket_mem : noteTicket ∈ Row314IndependentOwnOne.replace729_713 :=
  List.getElem_mem (by decide +kernel)

private theorem note_ticket_form : noteTicket.gate.form = (⟨7876018,3981312⟩ : Form) := by
  decide +kernel

private def noteBuyer (z : ℕ) : ℕ := 531079065010+1761205026816*z

private theorem note_buyer_cheap (z : ℕ) : CheapSix (noteBuyer z) := by
  apply Or.inl
  have phase : noteBuyer z%4608=946 := by unfold noteBuyer; omega
  refine ⟨phase, _, .breplace729_713, noteTicket, note_ticket_mem, 133391+442368*z, ?_⟩
  rw [note_ticket_form]
  dsimp [value, noteBuyer]
  omega

private theorem note_gate_eq (z : ℕ) :
    Row314D7Full.b (14068+46656*z) = value noteGate.form (158094+524288*z) := by
  rw [note_gate_form]
  dsimp [Row314D7Full.b, value]
  omega

/-- The cofinal Shield family for the wider row 7 chain with parameter `u = 14068+46656*z`. -/
theorem note_shield (z : ℕ) : Shield (Row314D7Full.b (14068+46656*z)) := by
  have phase : Row314D7Full.b (14068+46656*z)%576=82 := by
    unfold Row314D7Full.b
    omega
  have different : Row314RebookCompSix.seeds Row314FootRank.b729_278 ≠
      Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
  have residue : Row314D7Full.b (14068+46656*z)%noteGate.form.slope =
      noteGate.form.constant%noteGate.form.slope := by
    rw [note_gate_eq, note_gate_form]
    dsimp [value]
    omega
  apply Row314CarrySixShield.Shield.seed
    (.seed (.inl ⟨phase, _, .of729_278, different, noteGate, note_gate_mem, residue⟩))
  refine Or.inr ⟨noteBuyer z, note_buyer_cheap z, ⟨4641202,3359232⟩, _, .b729_278,
    noteGate, note_gate_mem, 158094+524288*z, ?_, note_gate_eq z⟩
  dsimp [value, noteBuyer]
  omega

end CollatzConjecture.Row314D7Floor.Witness

namespace CollatzConjecture.Row314D7Explicit

open Row314ShieldFloor (Explicit')
open Row314D7Floor.Witness (note_shield)
open Row314TariffBottom (parent)
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000

/-- An actual family in the old explicit domain outside the D7 discount
phase. The full chart reaches it. We make no unpayment assumption. -/
theorem wider (z : ℕ) :
    Explicit' (noteIndex z) ∧ Row314D7Full.Cut (noteIndex z) ∧
    ¬ Row314D7AtCaller.Cut (noteIndex z) ∧ ¬ Row314D7Rank.Cut (noteIndex z) := by
  have phase : (12+16*(14068+46656*z))%256 = 76 := by omega
  have ix : noteIndex z = Row314D7Full.index (14068+46656*z) := chart_index _
  have exp : Explicit' (noteIndex z) := by
    rw [ix,chart_explicit_iff]
    exact ⟨note_shield z,note_guard z⟩
  have indexEq := note_index_affine z
  refine ⟨exp,⟨_,ix⟩,?_,?_⟩
  · rintro ⟨u,eq⟩
    unfold Row314D7AtCaller.index at eq
    omega
  · rintro (⟨u,eq⟩|⟨u,eq,_⟩)
    · unfold Row314D22AtCaller.index at eq
      omega
    · unfold parent Row314D7Rank.b at eq
      omega

/-- The guard difference has unbounded representatives. -/
theorem wider_cofinal (bound : ℕ) :
    ∃ h, bound < h ∧ Explicit' h ∧ Row314D7Full.Cut h ∧ ¬Row314D7Rank.Cut h := by
  have wit := wider bound
  refine ⟨noteIndex bound,?_,wit.1,wit.2.1,wit.2.2.2⟩
  rw [note_index_affine]
  omega

#print axioms wider
#print axioms wider_cofinal
end CollatzConjecture.Row314D7Explicit

namespace CollatzConjecture.Row314D7Budget

open AffineHelperChain (Hop)
open Row314D7Full (b chart chart_valid caller_eq)
open Row314TariffBottom (Goal)
open ThreeHeightSixGateCertificates (value)
open ThreeLowPairRank (Q)
open private c c_ready from Collatz.Community.Ledger.Row314D7Full

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 2048

private def receiptMultiplier (i : Fin 5) : ℕ :=
  match i.val with
  | 0 => 512
  | 1 => 39366
  | 2 => 31104
  | 3 => 2592
  | _ => 1024

private def receiptGap (i : Fin 5) : ℕ :=
  match i.val with
  | 0 => 3890
  | 1 => 302662
  | 2 => 239410
  | 3 => 19954
  | _ => 7986

private theorem receipt_value (i : Fin 5) (u : ℕ) :
    value (c i) u = receiptMultiplier i * b u + receiptGap i := by
  obtain ⟨base, slope⟩ := (by decide +kernel : ∀ j : Fin 5,
    (c j).constant = receiptMultiplier j * 238775698 + receiptGap j ∧
    (c j).slope = receiptMultiplier j * 301989888) i
  unfold value b
  rw [base, slope, Nat.mul_add, Nat.mul_assoc, Nat.add_right_comm]

private theorem gap_bounds (i : Fin 5) (u : ℕ) :
    0 < receiptGap i ∧ receiptGap i < b u := by
  obtain ⟨pos, small⟩ := (by decide +kernel : ∀ j : Fin 5,
    0 < receiptGap j ∧ receiptGap j < 238775698) i
  exact ⟨pos, Nat.lt_of_lt_of_le small (Nat.le_add_right _ _)⟩

private theorem receipt_budget_iff (i : Fin 5) (m u : ℕ) :
    value (c i) u < m * b u ↔ receiptMultiplier i < m := by
  rw [receipt_value]
  constructor
  · intro cheap
    apply Nat.lt_of_not_ge
    intro bound
    exact Nat.not_lt_of_ge
      (Nat.le_trans (Nat.mul_le_mul_right (b u) bound) (Nat.le_add_right _ _)) cheap
  · intro bound
    apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left (gap_bounds i u).2 _)
    simpa only [Nat.add_mul, Nat.one_mul] using
      Nat.mul_le_mul_right (b u) (show receiptMultiplier i + 1 ≤ m from bound)

private theorem hop_index {h : Hop} (mem : h ∈ chart.hops) :
    ∃ i : Fin 5, h.form = c i := by
  simp only [chart, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩

private theorem second_mem : (⟨c 1, true, 25, 22⟩ : Hop) ∈ chart.hops := by
  unfold chart
  exact List.mem_cons_of_mem _ List.mem_cons_self

/-- The least multiplier for the chart's five strict unit-price comparisons
is 39367 at every parameter of the full ray. -/
theorem budget_iff (m u : ℕ) :
    (∀ h ∈ chart.hops, value h.form u < m * b u) ↔ 39367 ≤ m := by
  constructor
  · intro cheap
    have atSecond := cheap (⟨c 1, true, 25, 22⟩ : Hop) second_mem
    change value (c 1) u < m * b u at atSecond
    have bound := (receipt_budget_iff 1 m u).mp atSecond
    rw [show receiptMultiplier 1 = 39366 by decide +kernel] at bound
    omega
  · intro enough h mem
    obtain ⟨i, eq⟩ := hop_index mem
    rw [eq, receipt_budget_iff]
    have cap := (by decide +kernel : ∀ i : Fin 5, receiptMultiplier i < 39367) i
    exact Nat.lt_of_lt_of_le cap enough

theorem uniform_budget_iff (m : ℕ) :
    (∀ u, ∀ h ∈ chart.hops, value h.form u < m * b u) ↔ 39367 ≤ m := by
  exact ⟨fun cheap => (budget_iff m 0).mp (cheap 0),
    fun enough u => (budget_iff m u).mpr enough⟩

/-- The second receipt exceeds the budget at multiplier 39366 by 302662
throughout the full ray. -/
theorem predecessor_receipt (u : ℕ) :
    ∃ h ∈ chart.hops, value h.form u = 39366 * b u + 302662 := by
  exact ⟨_, second_mem, receipt_value 1 u⟩

/-- At an individual caller the second receipt gives the exact price test
for all five receipts when they are unit-priced. -/
theorem unit_order_iff {W : ℕ → ℕ} (u : ℕ)
    (unit : ∀ h ∈ chart.hops, W (value h.form u) = value h.form u) :
    (∀ h ∈ chart.hops, W (value h.form u) < W (b u)) ↔
      9399644430130 + 11888133931008 * u < W (b u) := by
  have second : value (c 1) u = 9399644430130 + 11888133931008 * u := by
    rw [receipt_value]
    change 39366 * (238775698 + 301989888 * u) + 302662 = _
    omega
  constructor
  · intro cheap
    have order := cheap _ second_mem
    rw [unit _ second_mem] at order
    simpa only [second] using order
  · intro enough h mem
    rw [unit _ mem]
    obtain ⟨i, eq⟩ := hop_index mem
    rw [eq]
    apply Nat.lt_of_le_of_lt _ enough
    rw [← second, receipt_value i, receipt_value 1]
    obtain ⟨mulLe, gapLe⟩ := (by decide +kernel : ∀ j : Fin 5,
      receiptMultiplier j ≤ receiptMultiplier 1 ∧ receiptGap j ≤ receiptGap 1) i
    exact Nat.add_le_add (Nat.mul_le_mul_right _ mulLe) gapLe

/-- Replay the checked full-ray chart under any weight with unit receipt
prices and at least the exact uniform multiplier at the caller. -/
theorem pay_of_budget {W : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (u : ℕ)
    (unit : ∀ h ∈ chart.hops, W (value h.form u) = value h.form u)
    (budget : 39367 * b u ≤ W (b u))
    (below : TriplingAgreementBelowWith W P (b u)) : Q P (b u) := by
  apply AffineHelperChain.Chain.pay inv chart_valid u _ below
  intro h mem
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i, eq⟩ := hop_index mem
    rw [eq]
    exact (c_ready i u).1
  · obtain ⟨i, eq⟩ := hop_index mem
    rw [eq]
    exact (c_ready i u).2
  · rw [unit _ mem]
    exact Nat.lt_of_lt_of_le ((budget_iff 39367 u).mpr (Nat.le_refl _) h mem) budget

theorem goal_of_budget {W : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (u : ℕ)
    (unit : ∀ h ∈ chart.hops, W (value h.form u) = value h.form u)
    (budget : 39367 * b u ≤ W (b u)) :
    Goal W P (Row314D7Full.index u) := by
  unfold Goal
  rw [caller_eq u]
  exact pay_of_budget inv u unit budget

#print axioms budget_iff
#print axioms uniform_budget_iff
#print axioms predecessor_receipt
#print axioms unit_order_iff
#print axioms pay_of_budget
#print axioms goal_of_budget

end CollatzConjecture.Row314D7Budget
