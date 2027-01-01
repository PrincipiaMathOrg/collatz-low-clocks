import Collatz.Community.Ledger.Row314Ray40ThreeGates
import Collatz.Community.Ledger.Row314PairedSeparation
import Collatz.Community.Ledger.TriplingProfile214Core

namespace CollatzConjecture.Row314SelectiveInversion

open Relation

variable {Address : Type*}

def Replay (E : Address → Address → Prop) (price : Address → ℕ) : Prop :=
  ∀ ⦃helper buyer⦄, E helper buyer → price helper < price buyer

theorem path_nondecreasing {E : Address → Address → Prop} {price : Address → ℕ}
    (replay : Replay E price) {start finish : Address} (path : ReflTransGen E start finish) :
    price start ≤ price finish := by
  induction path with
  | refl => exact le_rfl
  | tail _ edge ih => exact ih.trans (le_of_lt (replay edge))

def Shift (E : Address → Address → Prop) (old : Address → ℕ)
    (buyer helper x : Address) : Prop :=
  old helper < old x ∨ ReflTransGen E buyer x

noncomputable def cutPrice (E : Address → Address → Prop) (old : Address → ℕ)
    (buyer helper x : Address) : ℕ :=
  open Classical in
  if Shift E old buyer helper x then old x + (old helper - old buyer + 1) else old x

theorem shift_forward {E : Address → Address → Prop} {old : Address → ℕ}
    (replay : Replay E old) {buyer helper x y : Address}
    (xy : E x y) (shifted : Shift E old buyer helper x) :
    Shift E old buyer helper y := by
  rcases shifted with exceeds|reachable
  · exact Or.inl (exceeds.trans (replay xy))
  · exact Or.inr (reachable.tail xy)

theorem cut_replays {E : Address → Address → Prop} {old : Address → ℕ}
    (replay : Replay E old) (buyer helper : Address) :
    Replay E (cutPrice E old buyer helper) := by
  classical
  intro x y e
  have order := replay e
  by_cases xShift : Shift E old buyer helper x
  · have yShift := shift_forward replay e xShift
    simpa [cutPrice, xShift, yShift] using order
  · by_cases yShift : Shift E old buyer helper y
    · simp only [cutPrice, xShift, yShift, ite_false, ite_true]
      omega
    · simpa [cutPrice, xShift, yShift] using order

theorem cut_admits {E : Address → Address → Prop} {old : Address → ℕ}
    {buyer ceiling target : Address} (prior : old buyer ≤ old ceiling)
    (lim : old target ≤ old ceiling) (noPath : ¬ReflTransGen E buyer target) :
    cutPrice E old buyer ceiling target < cutPrice E old buyer ceiling buyer := by
  classical
  have buyerShift : Shift E old buyer ceiling buyer := Or.inr .refl
  have targetFixed : ¬Shift E old buyer ceiling target :=
    fun shifted => shifted.elim (fun h => (Nat.not_lt_of_ge lim) h) noPath
  simp only [cutPrice, buyerShift, targetFixed, ite_true, ite_false]
  omega

theorem cut_inverts {E : Address → Address → Prop} {old : Address → ℕ}
    {buyer helper : Address} (prior : old buyer < old helper)
    (noPath : ¬ReflTransGen E buyer helper) :
    cutPrice E old buyer helper helper < cutPrice E old buyer helper buyer := by
  exact cut_admits prior.le le_rfl noPath

theorem inversion_iff {E : Address → Address → Prop} {old : Address → ℕ}
    (replay : Replay E old) {buyer helper : Address} (prior : old buyer < old helper) :
    (∃ price, Replay E price ∧ price helper < price buyer) ↔
      ¬ReflTransGen E buyer helper := by
  constructor
  · rintro ⟨price, hReplay, order⟩ path
    exact Nat.not_lt_of_ge (path_nondecreasing hReplay path) order
  · intro noPath
    exact ⟨cutPrice E old buyer helper, cut_replays replay buyer helper,
      cut_inverts prior noPath⟩

theorem two_inversions_iff {E : Address → Address → Prop} {old : Address → ℕ}
    (replay : Replay E old) {buyer left right : Address}
    (prior : old buyer ≤ max (old left) (old right)) :
    (∃ price, Replay E price ∧ price left < price buyer ∧ price right < price buyer) ↔
      ¬ReflTransGen E buyer left ∧ ¬ReflTransGen E buyer right := by
  constructor
  · rintro ⟨price, replays, leftLow, rightLow⟩
    exact ⟨fun path => Nat.not_lt_of_ge (path_nondecreasing replays path) leftLow,
      fun path => Nat.not_lt_of_ge (path_nondecreasing replays path) rightLow⟩
  · rintro ⟨leftOpen, rightOpen⟩
    rcases le_total (old left) (old right) with le|le
    · have room : old buyer ≤ old right := by simpa only [max_eq_right le] using prior
      exact ⟨cutPrice E old buyer right, cut_replays replay buyer right,
        cut_admits room le leftOpen, cut_admits room le_rfl rightOpen⟩
    · have room : old buyer ≤ old left := by simpa only [max_eq_left le] using prior
      exact ⟨cutPrice E old buyer left, cut_replays replay buyer left,
        cut_admits room le_rfl leftOpen, cut_admits room le rightOpen⟩

theorem below_window {E : Address → Address → Prop} {old : Address → ℕ}
    (replay : Replay E old) {buyer helper x : Address}
    (prior : old buyer < old helper) (below : old x < old buyer) :
    cutPrice E old buyer helper x = old x := by
  classical
  have notShift : ¬Shift E old buyer helper x := by
    rintro (exceeds|path)
    · omega
    · have pathOrder := path_nondecreasing replay path
      omega
  simp [cutPrice, notShift]

theorem above_window {E : Address → Address → Prop} {old : Address → ℕ}
    {buyer helper x : Address} (above : old helper < old x) :
    cutPrice E old buyer helper x = old x + (old helper-old buyer+1) := by
  classical
  simp [cutPrice, show Shift E old buyer helper x from Or.inl above]

theorem new_edge_iff {E : Address → Address → Prop} {old : Address → ℕ}
    (replay : Replay E old) {buyer helper x y : Address} (prior : old buyer < old helper)
    (denied : old y ≤ old x) :
    cutPrice E old buyer helper x < cutPrice E old buyer helper y ↔
      old x ≤ old helper ∧ ¬ReflTransGen E buyer x ∧ ReflTransGen E buyer y := by
  classical
  constructor
  · intro edge
    by_cases sx : Shift E old buyer helper x
    · by_cases sy : Shift E old buyer helper y
      · simp only [cutPrice, sx, sy, ite_true] at edge
        omega
      · simp only [cutPrice, sx, sy, ite_true, ite_false] at edge
        omega
    · have xBound : old x ≤ old helper := Nat.le_of_not_gt (fun high => sx (Or.inl high))
      have xOff : ¬ReflTransGen E buyer x := fun path => sx (Or.inr path)
      by_cases sy : Shift E old buyer helper y
      · refine ⟨xBound, xOff, ?_⟩
        rcases sy with high|path
        · omega
        · exact path
      · simp only [cutPrice, sx, sy, ite_false] at edge
        omega
  · rintro ⟨bounded, offPath, onPath⟩
    have sx : ¬Shift E old buyer helper x := by
      intro hx
      exact hx.elim (by omega) offPath
    have sy : Shift E old buyer helper y := Or.inr onPath
    have low := path_nondecreasing replay onPath
    simp only [cutPrice, sx, sy, ite_true, ite_false]
    omega

#print axioms new_edge_iff
#print axioms inversion_iff
#print axioms below_window
#print axioms above_window
end CollatzConjecture.Row314SelectiveInversion

namespace CollatzConjecture.Row314OffRayTwoGate

def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, n => odds i (step n) + n % 2

private theorem step_shift (n t : ℕ) :
    step (n + 2*t) = step n + (if n%2=0 then t else 3*t) := by
  have same : (n+2*t)%2 = n%2 := by omega
  simp only [step, same]
  split <;> omega

theorem iterate_shift (i n t : ℕ) :
    (step^[i]) (n+2^i*t) = (step^[i]) n + 3^(odds i n)*t := by
  induction i generalizing n t with
  | zero => simp [odds]
  | succ i ih =>
    have rewrite : n + 2^(i+1)*t = n + 2*(2^i*t) := by rw [pow_succ]; ring
    rw [rewrite, Function.iterate_succ_apply, step_shift]
    rw [Function.iterate_succ_apply]
    by_cases even : n%2=0
    · rw [ite_eq_left even, ih]
      simp [odds, even]
    · have odd : n%2=1 := by omega
      rw [ite_eq_right even, show 3*(2^i*t) = 2^i*(3*t) by ring, ih]
      simp only [odds, odd, pow_succ]
      ring

def buyer (t : ℕ) : ℕ := 82+576*2^23*t
def upper (b : ℕ) : ℕ := 9*b-1
def leftHelper (t : ℕ) : ℕ := 64*buyer t
def rightHelper (t : ℕ) : ℕ := 8*upper (buyer t)

theorem base :
    (step^[35]) 47231 = 533 ∧ odds 35 47231 = 18 ∧
    (step^[32]) 53063 = 533 ∧ odds 32 53063 = 16 :=
  by decide +kernel

theorem leftUpper (t : ℕ) :
    (step^[35]) (upper (leftHelper t)) = 533+3^22*t := by
  have input : upper (leftHelper t) = 47231+2^35*(81*t) := by
    unfold upper leftHelper buyer
    omega
  rw [input, iterate_shift, base.1, base.2.1]
  ring

theorem rightUpper (t : ℕ) :
    (step^[32]) (upper (rightHelper t)) = 533+3^22*t := by
  have input : upper (rightHelper t) = 53063+2^32*(729*t) := by
    simp only [upper, rightHelper, buyer]
    omega
  rw [input, iterate_shift, base.2.2.1, base.2.2.2]
  ring

theorem lowerFaces (t : ℕ) :
    (step^[6]) (leftHelper t) = buyer t ∧
    (step^[3]) (rightHelper t) = upper (buyer t) := by
  constructor
  · simpa [leftHelper, show (step^[6]) 0=0 by decide +kernel,
      show odds 6 0=0 by decide +kernel] using iterate_shift 6 0 (buyer t)
  · simpa [rightHelper, show (step^[3]) 0=0 by decide +kernel,
      show odds 3 0=0 by decide +kernel] using iterate_shift 3 0 (upper (buyer t))

theorem realAddresses (t : ℕ) :
    0<leftHelper t ∧ leftHelper t%9=1 ∧ leftHelper t%576=64 ∧
    0<rightHelper t ∧ rightHelper t%9=1 ∧ rightHelper t%576=136 := by
  unfold leftHelper rightHelper upper buyer
  omega

private theorem orbit_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (step n))
    (i x : ℕ) : P x ↔ P ((step^[i]) x) := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (inv _)

theorem compare {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (step n)) (t : ℕ)
    (l : P (leftHelper t) ↔ P (upper (leftHelper t)))
    (r : P (rightHelper t) ↔ P (upper (rightHelper t))) :
    P (buyer t) ↔ P (upper (buyer t)) := by
  have ll := orbit_label inv 6 (leftHelper t)
  rw [(lowerFaces t).1] at ll
  have rr := orbit_label inv 3 (rightHelper t)
  rw [(lowerFaces t).2] at rr
  have lu := orbit_label inv 35 (upper (leftHelper t))
  have ru := orbit_label inv 32 (upper (rightHelper t))
  rw [leftUpper] at lu
  rw [rightUpper] at ru
  exact ll.symm.trans (l.trans (lu.trans (ru.symm.trans (r.symm.trans rr))))

#print axioms base
#print axioms leftUpper
#print axioms rightUpper
#print axioms realAddresses
#print axioms compare
end CollatzConjecture.Row314OffRayTwoGate

namespace CollatzConjecture.Row314OffRayTwoGate
open Row314ComparisonExtension (Rule Allowed Same)
open Row314SmallerTransfers (Meets)
open Row314BudgetBasin (Inside)
open Row314FundedBasin (Path Covered)
open Row314ExternalBudget (previous)
open Row314ExternalFrontier (Gap intervalCost)
open Row314ResidualBuyerRank (Live rank)
open Row314SelectiveInversion (Replay two_inversions_iff)
open ThreeHeightSixGateCertificates (Form value)
open ThreeLowPairRank (Q)
open Relation
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

private theorem step_eq : step = shortcutStep := by
  funext n
  exact TriplingProfile214.stepN_eq n

theorem contacts (t : ℕ) :
    Meets (buyer t) (leftHelper t) ∧ Meets (upper (buyer t)) (rightHelper t) ∧
      Meets (upper (leftHelper t)) (upper (rightHelper t)) := by
  refine ⟨⟨0,6,?_⟩,⟨0,3,?_⟩,⟨35,32,?_⟩⟩
  · simpa only [← step_eq, Function.iterate_zero, id_eq] using (lowerFaces t).1.symm
  · simpa only [← step_eq, Function.iterate_zero, id_eq] using (lowerFaces t).2.symm
  · rw [← step_eq, leftUpper, rightUpper]

def ruleAt (price : ℕ → ℕ) (b : ℕ) : Rule :=
  fun c d => 0<c ∧ c%9=1 ∧ price c<price b ∧ d=upper c

theorem comparison_from_two_prices {price : ℕ → ℕ} {t : ℕ}
    (left : price (leftHelper t)<price (buyer t))
    (right : price (rightHelper t)<price (buyer t)) :
    Same (ruleAt price (buyer t)) (buyer t) (upper (buyer t)) := by
  intro P good
  obtain ⟨lp,lu,_,rp,ru,_⟩ := realAddresses t
  exact compare (fun n => by simpa only [step_eq] using good.1 n) t
    (good.2 _ _ ⟨lp,lu,left,rfl⟩) (good.2 _ _ ⟨rp,ru,right,rfl⟩)

theorem selective_bridge {E : ℕ → ℕ → Prop} (replay : Replay E rank) {t : ℕ}
    (prior : rank (buyer t) < max (rank (leftHelper t)) (rank (rightHelper t))) :
    (∃ price, Replay E price ∧ price (leftHelper t)<price (buyer t) ∧
      price (rightHelper t)<price (buyer t) ∧
      Same (ruleAt price (buyer t)) (buyer t) (upper (buyer t))) ↔
      ¬ReflTransGen E (buyer t) (leftHelper t) ∧
        ¬ReflTransGen E (buyer t) (rightHelper t) := by
  have prices := two_inversions_iff (buyer:=buyer t) (left:=leftHelper t)
    (right:=rightHelper t) replay prior.le
  constructor
  · rintro ⟨price, old, left, right, _⟩
    exact prices.mp ⟨price,old,left,right⟩
  · intro noPath
    obtain ⟨price,old,left,right⟩ := prices.mpr noPath
    exact ⟨price,old,left,right,comparison_from_two_prices left right⟩

theorem comparison_path_at_original_budget {t : ℕ} (live : Live (buyer t))
    (left : rank (leftHelper t)<rank (buyer t))
    (right : rank (rightHelper t)<rank (buyer t)) :
    Path previous (previous (buyer t)) (buyer t) (upper (buyer t)) := by
  have support : Row314CertifiedBudgetRank.Supports rank (buyer t) (rank (buyer t)) := by
    intro P inv below
    apply comparison_from_two_prices left right P
    refine ⟨inv,?_⟩
    rintro c d ⟨pos,unit,price,rfl⟩
    exact below c pos unit price
  have old := (Row314BudgetRankFusion.budget_iff (W:=previous)
    (M:=fun b => ¬Live b) (not_not_intro live)).mp support
  exact (Row314FundedBasin.supports_iff_path previous (buyer t) (previous (buyer t))).mp old

theorem both_endpoints_avoid_cash {b : ℕ} (gap : Gap b)
    (join : Path previous (previous b) b (upper b)) :
    (∀ a, 0<a → a≤previous b/intervalCost → ¬Path previous (previous b) b a) ∧
    (∀ a, 0<a → a≤previous b/intervalCost → ¬Path previous (previous b) (upper b) a) := by
  rcases gap with lower|higher
  · refine ⟨lower,?_⟩
    intro a pos lim contact
    exact lower a pos lim (EqvGen.trans _ _ _ join contact)
  · refine ⟨?_,higher⟩
    intro a pos lim contact
    exact higher a pos lim (EqvGen.trans _ _ _ (EqvGen.symm _ _ join) contact)

theorem gap_blocks_pair_of_covers {b l r : ℕ} (gap : Gap b)
    (leftMeet : Meets b l) (rightMeet : Meets (upper b) r)
    (left : Covered previous l (previous b)) (right : Covered previous r (previous b)) :
    False := by
  obtain ⟨a,ap,lo,_,apos,_,aRoom⟩ := left
  obtain ⟨c,cp,hi,_,cpos,_,cRoom⟩ := right
  have low : Path previous (previous b) b a :=
    EqvGen.trans _ _ _ (Row314FundedBasin.of_meets leftMeet) lo
  have high : Path previous (previous b) (upper b) c :=
    EqvGen.trans _ _ _ (Row314FundedBasin.of_meets rightMeet) hi
  have aBound := (Nat.mul_le_mul_left (2^4096)
    (Nat.mul_le_mul_left 196609 (le_max_left a ap))).trans aRoom
  have cBound := (Nat.mul_le_mul_left (2^4096)
    (Nat.mul_le_mul_left 196609 (le_max_left c cp))).trans cRoom
  have both : 2^4096*(196609*max a c) ≤ previous b := by
    rcases le_total a c with le|le
    · simpa only [max_eq_right le] using cBound
    · simpa only [max_eq_left le] using aBound
  exact Row314ExternalFrontier.gap_iff.mp gap ⟨a,c,low,high,apos,cpos,both⟩

private theorem inside_mono {b i j : ℕ} (hit : Inside b i) (room : i≤j) : Inside b j := by
  obtain ⟨a,c,lo,hi,ap,cp,budget⟩ := hit
  exact ⟨a,c,lo,hi,ap,cp,budget.trans room⟩

theorem gap_blocks_ordinary_menu {t trial : ℕ} (live : Live (buyer t))
    (budget : trial ≤ previous (buyer t)) (left : Inside (leftHelper t) trial)
    (right : Inside (rightHelper t) trial) : False :=
  gap_blocks_pair_of_covers (Row314ResidualBuyerRank.live_facts live).2.1
    (contacts t).1 (contacts t).2.1
    (Row314FundedBasin.of_inside (inside_mono left budget))
    (Row314FundedBasin.of_inside (inside_mono right budget))

private def leftForm : Form := ⟨5248,64*(576*2^23)⟩
private def rightForm : Form := ⟨5896,72*(576*2^23)⟩

private theorem left_form (t : ℕ) : value leftForm t = leftHelper t := by
  simp only [leftForm, value, leftHelper, buyer]
  omega

private theorem right_form (t : ℕ) : value rightForm t = rightHelper t := by
  simp only [rightForm, value, rightHelper, upper, buyer]
  omega

theorem simultaneous_menu_refinement_avoids_live :
    ∃ m r : ℕ, 0<r ∧ ∀ z, ¬Live (buyer (r+2^m*z)) := by
  have forms : ∀ f ∈ [leftForm,rightForm], 0<f.constant ∧ 0<f.slope := by
    intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl|rfl <;> decide +kernel
  obtain ⟨m,r,rPos,all⟩ := Row314SimultaneousBudgets.common _ forms
  refine ⟨m,r,rPos,?_⟩
  intro z live
  let t := r+2^m*z
  have left : Inside (leftHelper t) t := by
    rw [← left_form]
    exact all z leftForm (by simp)
  have right : Inside (rightHelper t) t := by
    rw [← right_form]
    exact all z rightForm (by simp)
  have phase := (Row314ResidualBuyerRank.live_facts live).1
  have physical := Row314PrepaidRank.physical (Row314BatchMixedPrice.physical Extra phase)
  have less : t≤buyer t := by unfold buyer; omega
  exact gap_blocks_ordinary_menu live (less.trans physical) left right

theorem strict_pivot_hypothesis_changes {E : ℕ → ℕ → Prop}
    (replay : Replay E rank) {t : ℕ}
    (prior : rank (buyer t) < max (rank (leftHelper t)) (rank (rightHelper t)))
    (leftOpen : ¬ReflTransGen E (buyer t) (leftHelper t))
    (rightOpen : ¬ReflTransGen E (buyer t) (rightHelper t))
    (oldSeparation : ¬Same (Row314PairedSeparation.edges
      (Row314CriticalOriginal.old (buyer t))) (buyer t) (upper (buyer t))) :
    ∃ price, Replay E price ∧
      ¬Same (Row314PairedSeparation.edges (Row314CriticalOriginal.old (buyer t)))
        (buyer t) (upper (buyer t)) ∧
      Same (ruleAt price (buyer t)) (buyer t) (upper (buyer t)) := by
  obtain ⟨price,kept,_,_,joined⟩ := (selective_bridge replay prior).mpr ⟨leftOpen,rightOpen⟩
  exact ⟨price,kept,oldSeparation,joined⟩

#print axioms contacts
#print axioms selective_bridge
#print axioms comparison_path_at_original_budget
#print axioms both_endpoints_avoid_cash
#print axioms gap_blocks_pair_of_covers
#print axioms gap_blocks_ordinary_menu
#print axioms simultaneous_menu_refinement_avoids_live
#print axioms strict_pivot_hypothesis_changes
end CollatzConjecture.Row314OffRayTwoGate
