import Collatz.Community.Ledger.Row314OffRayFullReceiptReplay

/-!
A repricing of the off-ray helpers can buy the buyer at the exact cost
of losing a single previously supported comparison. The comparison
crosses the cut of the old unpaid forest after deleting the buyer.
-/

namespace CollatzConjecture.Row314UnpaidForest

open private UnpaidEdge unbounded_path_has_finite_cutoff paid_by_two_helpers
  from Collatz.Community.Ledger.Row314OffRayFullReceiptReplay

open Relation
open Row314AllPriorReceipts (Paid)
open Row314SelectiveInversion (Replay cutPrice new_edge_iff)

private theorem comparison_below_of_unpaid {W : ℕ → ℕ} {P : ℕ → Prop} {T : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (unpaid : ∀ c, 0 < c → c % 9 = 1 → W c < T → ¬Paid W c → ThreeLowPairRank.Q P c) :
    ∀ c, 0 < c → c % 9 = 1 → W c < T → ThreeLowPairRank.Q P c := by
  classical
  have atFee : ∀ k c, W c = k → 0 < c → c % 9 = 1 → k < T → ThreeLowPairRank.Q P c := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro c e pc uc cheaper
      by_cases h : Paid W c
      · apply h P inv
        intro d pd ud lower
        exact ih (W d) (lower.trans_le e.le) d rfl pd ud ((lower.trans_le e.le).trans cheaper)
      · exact unpaid c pc uc (e ▸ cheaper) h
  exact fun c pc uc lower => atFee (W c) c rfl pc uc lower

/-- A new local proof for an originally unpaid comparison has to exchange it
for some originally paid comparison crossing its old cut. That comparison
was dearer under the original tariff and becomes cheaper under the new one. -/
theorem exchange_crosses_old_cut {W V : ℕ → ℕ} (injective : InjectiveFees W) {B : ℕ}
    (posB : 0 < B) (unitB : B % 9 = 1) (oldB : ¬Paid W B) (newB : Paid V B) :
    ∃ c, 0 < c ∧ c % 9 = 1 ∧ W B < W c ∧ V c < V B ∧ Paid W c ∧ ¬Paid V c ∧
      ¬ThreeLowPairRank.Q (EqvGen (UnpaidEdge W B) B) c := by
  classical
  let P := EqvGen (UnpaidEdge W B) B
  have label {a b : ℕ} (e : UnpaidEdge W B a b) : P a ↔ P b := by
    have step := EqvGen.rel a b e
    exact ⟨fun yes => .trans _ _ _ yes step, fun yes => .trans _ _ _ yes (.symm _ _ step)⟩
  have inv (a : ℕ) : P a ↔ P (shortcutStep a) := label (.inl rfl)
  have off {c : ℕ} (hc : c ≠ B) (pc : 0 < c) (uc : c % 9 = 1) (h : ¬Paid W c) :
      ThreeLowPairRank.Q P c := label (.inr ⟨h, hc, pc, uc, rfl⟩)
  have oldBelow := comparison_below_of_unpaid inv
    (fun c pc uc lt h => off (fun e => by subst c; exact (Nat.lt_irrefl _) lt) pc uc h :
      ∀ c, 0 < c → c % 9 = 1 → W c < W B → ¬Paid W c → ThreeLowPairRank.Q P c)
  have blocked : ¬P (9 * B - 1) := by
    intro h
    obtain ⟨T, path⟩ := unbounded_path_has_finite_cutoff h
    exact no_alternative_unpaid_path injective posB unitB oldB T path
  have witness : ∃ c, 0 < c ∧ c % 9 = 1 ∧ V c < V B ∧ ¬Paid V c ∧ ¬ThreeLowPairRank.Q P c := by
    by_contra none
    have fit : ∀ c, 0 < c → c % 9 = 1 → V c < V B → ¬Paid V c → ThreeLowPairRank.Q P c := by
      intro c pc uc lt h
      by_contra crosses
      exact none ⟨c, pc, uc, lt, h, crosses⟩
    apply blocked
    exact (newB P inv (comparison_below_of_unpaid inv fit)).mp (.refl _)
  obtain ⟨c, pc, uc, cheap, lost, crosses⟩ := witness
  have distinct : c ≠ B := fun e => by subst c; exact (Nat.lt_irrefl _) cheap
  have original : Paid W c := by
    by_contra h
    exact crosses (off distinct pc uc h)
  have dear : W B < W c := by
    by_contra notDear
    have le : W c ≤ W B := Nat.le_of_not_gt notDear
    exact crosses (original P inv (fun d pd ud lt => oldBelow d pd ud (lt.trans_le le)))
  exact ⟨c, pc, uc, dear, cheap, original, lost, crosses⟩

theorem cut_price_exchange_window {W : ℕ → ℕ} (injective : InjectiveFees W)
    {E : ℕ → ℕ → Prop} (replay : Replay E W) {B ceiling : ℕ}
    (posB : 0 < B) (unitB : B % 9 = 1) (prior : W B < W ceiling)
    (oldB : ¬Paid W B) (newB : Paid (cutPrice E W B ceiling) B) :
    ∃ c, 0 < c ∧ c % 9 = 1 ∧ W B < W c ∧ W c ≤ W ceiling ∧
      ¬ReflTransGen E B c ∧ Paid W c ∧ ¬Paid (cutPrice E W B ceiling) c ∧
      ¬ThreeLowPairRank.Q (EqvGen (UnpaidEdge W B) B) c := by
  obtain ⟨c, pc, uc, dear, cheap, original, lost, crosses⟩ :=
    exchange_crosses_old_cut injective posB unitB oldB newB
  obtain ⟨within, outside, _⟩ := (new_edge_iff replay prior dear.le).mp cheap
  exact ⟨c, pc, uc, dear, within, outside, original, lost, crosses⟩

open Row314ExternalBudget (previous)
open Row314OffRayTwoGate (buyer leftHelper rightHelper upper contacts)

theorem one_actual_offray_helper_crosses_old_cut (t : ℕ) (oldB : ¬Paid previous (buyer t)) :
    ∃ c, (c = leftHelper t ∨ c = rightHelper t) ∧ previous (buyer t) < previous c ∧ Paid previous c ∧
      ¬ThreeLowPairRank.Q (EqvGen (UnpaidEdge previous (buyer t)) (buyer t)) c := by
  classical
  let V (c : ℕ) := if c = leftHelper t ∨ c = rightHelper t then 0 else 1
  have posB : 0 < buyer t := by unfold buyer; omega
  have unitB : buyer t % 9 = 1 := by unfold buyer; omega
  have posH : 0 < leftHelper t := by unfold leftHelper buyer; omega
  have unitH : leftHelper t % 9 = 1 := by unfold leftHelper buyer; omega
  have posJ : 0 < rightHelper t := by unfold rightHelper upper buyer; omega
  have unitJ : rightHelper t % 9 = 1 := by unfold rightHelper upper buyer; omega
  have bNotH : buyer t ≠ leftHelper t := by unfold leftHelper buyer; omega
  have bNotJ : buyer t ≠ rightHelper t := by unfold rightHelper upper buyer; omega
  have bFee : V (buyer t) = 1 := by simp [V, bNotH, bNotJ]
  have hLow : V (leftHelper t) < V (buyer t) := by simp [V, bFee, bNotH, bNotJ]
  have jLow : V (rightHelper t) < V (buyer t) := by simp [V, bFee, bNotH, bNotJ]
  obtain ⟨locH, locJ, contact⟩ := contacts t
  have newB := paid_by_two_helpers posH unitH posJ unitJ locH locJ contact hLow jLow
  obtain ⟨c, _, _, dear, cheap, old, _, crosses⟩ :=
    exchange_crosses_old_cut original_injective_unpaid posB unitB oldB newB
  refine ⟨c, ?_, dear, old, crosses⟩
  by_contra notHelper
  have cFee : V c = 1 := by simp [V, notHelper]
  rw [bFee, cFee] at cheap
  exact (Nat.lt_irrefl 1) cheap

#print axioms exchange_crosses_old_cut
#print axioms cut_price_exchange_window
#print axioms one_actual_offray_helper_crosses_old_cut
end CollatzConjecture.Row314UnpaidForest

namespace CollatzConjecture.Row314UnpaidForest

open private UnpaidEdge from Collatz.Community.Ledger.Row314OffRayFullReceiptReplay

open Relation
open Row314AllPriorReceipts (Paid)

private theorem class_step {W : ℕ → ℕ} {B root a b : ℕ} (edge : UnpaidEdge W B a b) :
    EqvGen (UnpaidEdge W B) root a ↔ EqvGen (UnpaidEdge W B) root b :=
  ⟨fun path => .trans _ _ _ path (.rel _ _ edge),
   fun path => .trans _ _ _ path (.symm _ _ (.rel _ _ edge))⟩

private theorem invariant_of_path {W : ℕ → ℕ} {B a b : ℕ} {P : ℕ → Prop}
    (edge : ∀ {x y}, UnpaidEdge W B x y → (P x ↔ P y))
    (path : EqvGen (UnpaidEdge W B) a b) : P a ↔ P b := by
  induction path with
  | rel _ _ h => exact edge h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- A crossing originally paid comparison is enough for an exact exchange.
The resulting tariff prices every comparison other than B strictly below B. -/
theorem swap_with_crossing_paid_comparison {W : ℕ → ℕ} {B c : ℕ}
    (posB : 0 < B) (unitB : B % 9 = 1) (oldB : ¬Paid W B)
    (posC : 0 < c) (unitC : c % 9 = 1) (oldC : Paid W c)
    (crosses : ¬ThreeLowPairRank.Q (EqvGen (UnpaidEdge W B) B) c) :
    ∃ V : ℕ → ℕ, (∀ x, x ≠ B → V x < V B) ∧
      ∀ x, 0 < x → x % 9 = 1 → (Paid V x ↔ x = B ∨ (x ≠ c ∧ Paid W x)) := by
  classical
  let right := 9 * B - 1
  let Rel := UnpaidEdge W B
  let sideL := EqvGen Rel B
  let sideR := EqvGen Rel right
  let joined (x : ℕ) := sideL x ∨ sideR x
  have diff : c ≠ B := fun same => oldB (same ▸ oldC)
  have jstep {a b : ℕ} (e : Rel a b) : joined a ↔ joined b :=
    or_congr (class_step e) (class_step e)
  have jinv (x : ℕ) : joined x ↔ joined (shortcutStep x) := jstep (.inl rfl)
  have unpaidJoined (x : ℕ) (px : 0 < x) (ux : x % 9 = 1) (unpaid : ¬Paid W x) :
      ThreeLowPairRank.Q joined x := by
    by_cases distinct : x ≠ B
    · exact jstep (.inr ⟨unpaid, distinct, px, ux, rfl⟩)
    · have eq : x = B := Classical.byContradiction distinct
      subst x
      exact ⟨fun _ => .inr (.refl _), fun _ => .inl (.refl _)⟩
  have cJoined := oldC joined jinv
    (comparison_below_of_unpaid jinv (fun x px ux _ => unpaidJoined x px ux))
  have links : (sideL c ∧ sideR (9 * c - 1)) ∨ (sideR c ∧ sideL (9 * c - 1)) := by
    change ¬(sideL c ↔ sideL (9 * c - 1)) at crosses
    change joined c ↔ joined (9 * c - 1) at cJoined
    by_cases left : sideL c
    · have off : ¬sideL (9 * c - 1) := fun right => crosses ⟨fun _ => right, fun _ => left⟩
      exact .inl ⟨left, (cJoined.mp (.inl left)).resolve_left off⟩
    · have on : sideL (9 * c - 1) := by
        by_contra off
        exact crosses ⟨fun hc => (left hc).elim, fun hr => (off hr).elim⟩
      exact .inr ⟨(cJoined.mpr (.inl on)).resolve_left left, on⟩
  let V (x : ℕ) := if x = B then 2 else if x = c ∨ ¬Paid W x then 0 else 1
  have bFee : V B = 2 := by simp [V]
  have cFee : V c = 0 := by simp [V, diff]
  have lowAll (x : ℕ) (dist : x ≠ B) : V x < V B := by
    rw [bFee]
    simp only [V, dist, ite_false]
    split <;> decide
  have through (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n))
      (free : ∀ x, 0 < x → x % 9 = 1 → V x = 0 → ThreeLowPairRank.Q P x) :
      ∀ x, 0 < x → x % 9 = 1 → ¬Paid W x → ThreeLowPairRank.Q P x := by
    have step {a b : ℕ} (e : Rel a b) : P a ↔ P b := by
      rcases e with straight | ⟨unpaid, dist, px, ux, gate⟩
      · exact straight ▸ inv a
      · rw [gate]
        exact free a px ux (by simp [V, dist, unpaid])
    intro x px ux unpaid
    by_cases dist : x ≠ B
    · exact free x px ux (by simp [V, dist, unpaid])
    · have eq : x = B := Classical.byContradiction dist
      subst x
      rcases links with ⟨fromB, fromRight⟩ | ⟨fromRight, fromB⟩
      · exact (invariant_of_path step fromB).trans
          ((free c posC unitC cFee).trans (invariant_of_path step fromRight).symm)
      · exact (invariant_of_path step fromB).trans
          ((free c posC unitC cFee).symm.trans (invariant_of_path step fromRight).symm)
  have newB : Paid V B := by
    intro P inv affordable
    apply through P inv _ B posB unitB oldB
    intro x px ux zero
    exact affordable x px ux (by rw [zero, bFee]; decide)
  have outC : ¬Paid V c := by
    intro h
    apply crosses
    exact h sideL (fun x => class_step (.inl rfl)) (fun x _ _ fee => by rw [cFee] at fee; omega)
  refine ⟨V, lowAll, ?_⟩
  intro x px ux
  constructor
  · intro h
    by_cases atB : x = B
    · exact .inl atB
    have notC : x ≠ c := fun hit => outC (hit ▸ h)
    refine .inr ⟨notC, ?_⟩
    by_contra unpaid
    have zero : V x = 0 := by simp [V, atB, unpaid]
    exact unpaid (fun P inv _ => h P inv (fun y _ _ fee => by rw [zero] at fee; omega))
  · rintro (rfl | ⟨notC, old⟩)
    · exact newB
    have notB : x ≠ B := fun hit => oldB (hit ▸ old)
    have one : V x = 1 := by simp [V, notB, notC, old]
    intro P inv affordable
    apply old P inv
    apply comparison_below_of_unpaid inv
    intro y py uy _ unpaid
    exact through P inv
      (fun z pz uz zero => affordable z pz uz (by rw [zero, one]; decide)) y py uy unpaid

open Row314ExternalBudget (previous)
open Row314OffRayTwoGate (buyer leftHelper rightHelper upper)

theorem exact_one_loss_for_actual_offray_helpers (t : ℕ) (oldB : ¬Paid previous (buyer t)) :
    ∃ c V, (c = leftHelper t ∨ c = rightHelper t) ∧ previous (buyer t) < previous c ∧
      V (leftHelper t) < V (buyer t) ∧ V (rightHelper t) < V (buyer t) ∧
      ∀ x, 0 < x → x % 9 = 1 → (Paid V x ↔ x = buyer t ∨ (x ≠ c ∧ Paid previous x)) := by
  obtain ⟨c, helper, dear, paid, crosses⟩ := one_actual_offray_helper_crosses_old_cut t oldB
  have posB : 0 < buyer t := by unfold buyer; omega
  have unitB : buyer t % 9 = 1 := by unfold buyer; omega
  have posC : 0 < c := by
    rcases helper with rfl | rfl <;> simp only [leftHelper, rightHelper, upper, buyer] <;> omega
  have unitC : c % 9 = 1 := by
    rcases helper with rfl | rfl <;> simp only [leftHelper, rightHelper, upper, buyer] <;> omega
  have bNotH : buyer t ≠ leftHelper t := by unfold leftHelper buyer; omega
  have bNotJ : buyer t ≠ rightHelper t := by unfold rightHelper upper buyer; omega
  obtain ⟨V, below, classified⟩ :=
    swap_with_crossing_paid_comparison posB unitB oldB posC unitC paid crosses
  exact ⟨c, V, helper, dear, below _ bNotH.symm, below _ bNotJ.symm, classified⟩

#print axioms swap_with_crossing_paid_comparison
#print axioms exact_one_loss_for_actual_offray_helpers
end CollatzConjecture.Row314UnpaidForest
