import Collatz.Community.Ledger.Row314CompFiveGraph
import Collatz.Community.Ledger.Row314EnvelopeLocateAvoid
import Collatz.Community.Ledger.Row314CompFiveLocate
import Collatz.Community.Ledger.Row314TerminalEdge
import Collatz.Community.Ledger.Row314UpperCriterion
import Collatz.Community.Ledger.Row314CycleDeck
import Collatz.Community.Ledger.Row314BatchFloorDoubling
import Collatz.Community.Ledger.Row314BatchSiblingCircuits

namespace CollatzConjecture.Row314RelaySpan
open Row314UnitSingle (Root)
open Row314TerminalEdge (Drop excludes)
open Row314CompFiveData
open Row314CompFiveGraph (book Used)
open Row314EnvelopeFootprintBatch (Node)
open Row314EnvelopePaths (Claim Edge)
open Row314CheckedSegments (Segment ofList append)
open Row314GraphModularAvoid (In Ray disjoint disjoint_sound)
open Row314EnvelopeLocateAvoid (ChosenSafe locate_safe empty push)
open Row314CompFiveLocate
open Row314CompFiveSelector
open ThreeHeightSixGateCertificates (Form value)
open private matches_eq from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

set_option maxRecDepth 100000
set_option maxHeartbeats 240000000
set_option exponentiation.threshold 4096

def Unused (i : ℕ) := i∈[20,31,32,63,206,245,1753,1761,1763,1766,1972,1974,1978,1980,1982,2081,3198,3207,3459]
instance (i : ℕ) : Decidable (Unused i) := by unfold Unused;infer_instance
def bad (i : ℕ) : List Ray := if Unused i then [(0,1)] else []

/-- The only small primitive requests at selectable nodes. Each has an
upper label admitting a strict unit descent. -/
def Small (f : Form) : Prop :=
  f=⟨2514898,17915904⟩ ∨
  f=⟨29388754,35831808⟩ ∨
  f=⟨91090,165888⟩ ∨
  f=⟨161938,294912⟩ ∨
  f=⟨4030354,18874368⟩ ∨
  f=⟨18186130,28311552⟩
instance (f : Form) : Decidable (Small f) := by unfold Small;infer_instance

theorem drop {f : Form} (h : Small f) : Drop f := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨⟨12731671,90699264⟩,⟨10742348,76527504⟩,5,0,by decide +kernel⟩
  · exact ⟨⟨148780567,181398528⟩,⟨125533604,153055008⟩,5,0,by decide +kernel⟩
  · exact ⟨⟨461143,839808⟩,⟨389090,708588⟩,5,0,by decide +kernel⟩
  · exact ⟨⟨819811,1492992⟩,⟨461144,839808⟩,4,0,by decide +kernel⟩
  · exact ⟨⟨20403667,95551488⟩,⟨11477063,53747712⟩,4,0,by decide +kernel⟩
  · exact ⟨⟨92067283,143327232⟩,⟨51787847,80621568⟩,4,0,by decide +kernel⟩

def Grow (a b : ℕ) (f g : Form) : Prop :=
  a*f.constant < b*g.constant ∧ a*f.slope ≤ b*g.slope

instance (a b : ℕ) (f g : Form) : Decidable (Grow a b f g) := by unfold Grow;infer_instance

theorem grow {a b : ℕ} {f g : Form} (h : Grow a b f g) (u : ℕ) :
    a*value f u < b*value g u := by
  unfold value
  rw [Nat.mul_add,Nat.mul_add b,←Nat.mul_assoc a,←Nat.mul_assoc b]
  exact Nat.add_lt_add_of_lt_of_le h.1 (Nat.mul_le_mul_right _ h.2)

def embedded (f d : Form) : Form :=
  ⟨d.constant + d.slope*offset d f, d.slope*stride d f⟩

/-- One step to another book increases the owner by more than 14/3.
At a primitive step the possible loss is strictly less than that. -/
def step (i : ℕ) (n : Node) (e : Edge) : Bool :=
  let f:=e.gate.form
  let h:=n.claim.form
  match e.prior with
  | none => decide (Grow 3 14 h f ∧ (Grow 1 1 h f ∨ Unused i ∨ Small f))
  | some k => match (n.claims header)[k]? with
    | none => true
    | some d => decide (Grow 14 3 h (embedded f d.form))

def nodeCheck (i : ℕ) (n : Node) : Bool := n.edges.all (step i n)

private def chunk : ℕ → List Node → Bool
  | _, [] => true
  | start, n::ns => nodeCheck start n && chunk (start+1) ns

private def Checks {start count : ℕ} (segment : Segment header start count) : Prop :=
  ∀ k n, segment.get k = some n → nodeCheck (start+k) n = true

private theorem get_checked {start : ℕ} {ns : List Node} (ok : chunk start ns = true)
    {k : ℕ} {n : Node} (hit : ns[k]? = some n) : nodeCheck (start+k) n=true := by
  induction ns generalizing start k with
  | nil => simp at hit
  | cons a rest ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases k with
    | zero =>
      have eq : a=n := Option.some.inj hit
      simpa only [Nat.add_zero,eq] using head
    | succ k =>
      have next := ih tail (show rest[k]?=some n from hit)
      simpa only [Nat.add_assoc,Nat.add_comm 1 k] using next

private theorem ofList_checks {start : ℕ} {ns : List Node}
    {ok : Row314EnvelopeFootprintBatch.check header start ns=true}
    (audit : chunk start ns=true) : Checks (ofList ok) := by
  intro k n hit
  exact get_checked audit (show ns[k]?=some n from hit)

private theorem append_checks {start a b : ℕ}
    {left : Segment header start a} {right : Segment header (start+a) b}
    (lo : Checks left) (hi : Checks right) : Checks (append left right) := by
  intro k n hit
  change (if k<a then left.get k else right.get (k-a))=some n at hit
  split at hit
  · exact lo _ _ hit
  · have eq : start+a+(k-a)=start+k := by omega
    exact eq ▸ hi _ _ hit

-- BEGIN checked graph segments
private theorem part0_audit : Checks Row314CompFiveGraph.part0 := by
  unfold Row314CompFiveGraph.part0
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part1_audit : Checks Row314CompFiveGraph.part1 := by
  unfold Row314CompFiveGraph.part1
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part2_audit : Checks Row314CompFiveGraph.part2 := by
  unfold Row314CompFiveGraph.part2
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part3_audit : Checks Row314CompFiveGraph.part3 := by
  unfold Row314CompFiveGraph.part3
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part4_audit : Checks Row314CompFiveGraph.part4 := by
  unfold Row314CompFiveGraph.part4
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part5_audit : Checks Row314CompFiveGraph.part5 := by
  unfold Row314CompFiveGraph.part5
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part6_audit : Checks Row314CompFiveGraph.part6 := by
  unfold Row314CompFiveGraph.part6
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part7_audit : Checks Row314CompFiveGraph.part7 := by
  unfold Row314CompFiveGraph.part7
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part8_audit : Checks Row314CompFiveGraph.part8 := by
  unfold Row314CompFiveGraph.part8
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part9_audit : Checks Row314CompFiveGraph.part9 := by
  unfold Row314CompFiveGraph.part9
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part10_audit : Checks Row314CompFiveGraph.part10 := by
  unfold Row314CompFiveGraph.part10
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part11_audit : Checks Row314CompFiveGraph.part11 := by
  unfold Row314CompFiveGraph.part11
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part12_audit : Checks Row314CompFiveGraph.part12 := by
  unfold Row314CompFiveGraph.part12
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part13_audit : Checks Row314CompFiveGraph.part13 := by
  unfold Row314CompFiveGraph.part13
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part14_audit : Checks Row314CompFiveGraph.part14 := by
  unfold Row314CompFiveGraph.part14
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part15_audit : Checks Row314CompFiveGraph.part15 := by
  unfold Row314CompFiveGraph.part15
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part16_audit : Checks Row314CompFiveGraph.part16 := by
  unfold Row314CompFiveGraph.part16
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part17_audit : Checks Row314CompFiveGraph.part17 := by
  unfold Row314CompFiveGraph.part17
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part18_audit : Checks Row314CompFiveGraph.part18 := by
  unfold Row314CompFiveGraph.part18
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part19_audit : Checks Row314CompFiveGraph.part19 := by
  unfold Row314CompFiveGraph.part19
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part20_audit : Checks Row314CompFiveGraph.part20 := by
  unfold Row314CompFiveGraph.part20
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part21_audit : Checks Row314CompFiveGraph.part21 := by
  unfold Row314CompFiveGraph.part21
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part22_audit : Checks Row314CompFiveGraph.part22 := by
  unfold Row314CompFiveGraph.part22
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part23_audit : Checks Row314CompFiveGraph.part23 := by
  unfold Row314CompFiveGraph.part23
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part24_audit : Checks Row314CompFiveGraph.part24 := by
  unfold Row314CompFiveGraph.part24
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part25_audit : Checks Row314CompFiveGraph.part25 := by
  unfold Row314CompFiveGraph.part25
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem audit : ∀ i n, book.get i=some n → nodeCheck i n=true := by
  have assembled : Checks book :=
    (append_checks (append_checks (append_checks (append_checks part0_audit (append_checks part1_audit part2_audit)) (append_checks part3_audit (append_checks part4_audit part5_audit))) (append_checks (append_checks part6_audit (append_checks part7_audit part8_audit)) (append_checks (append_checks part9_audit part10_audit) (append_checks part11_audit part12_audit)))) (append_checks (append_checks (append_checks part13_audit (append_checks part14_audit part15_audit)) (append_checks part16_audit (append_checks part17_audit part18_audit))) (append_checks (append_checks part19_audit (append_checks part20_audit part21_audit)) (append_checks (append_checks part22_audit part23_audit) (append_checks part24_audit part25_audit)))))
  change ∀ i n, book.get i=some n → nodeCheck (0+i) n=true at assembled
  simpa only [Nat.zero_add] using assembled


open private prior0 tree0 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

/-- Certify the initial chapter against the excluded indices. -/
theorem safe0 : ChosenSafe bad take0 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior0) (tree:=tree0) (n:=root0)
    (by decide +kernel) empty

open private prior1 tree1 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe1 : ChosenSafe bad take1 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior1) (tree:=tree1) (n:=root1)
    (by decide +kernel) empty

open private prior2 tree2 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe2 : ChosenSafe bad take2 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior2) (tree:=tree2) (n:=root2)
    (by decide +kernel) (push empty safe0)

open private prior3 tree3 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe3 : ChosenSafe bad take3 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior3) (tree:=tree3) (n:=root3)
    (by decide +kernel) empty

open private prior4 tree4 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe4 : ChosenSafe bad take4 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior4) (tree:=tree4) (n:=root4)
    (by decide +kernel) empty

open private prior5 tree5 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe5 : ChosenSafe bad take5 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior5) (tree:=tree5) (n:=root5)
    (by decide +kernel) empty

open private prior6 tree6 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe6 : ChosenSafe bad take6 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior6) (tree:=tree6) (n:=root6)
    (by decide +kernel) empty

open private prior7 tree7 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe7 : ChosenSafe bad take7 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior7) (tree:=tree7) (n:=root7)
    (by decide +kernel) empty

open private prior8 tree8 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe8 : ChosenSafe bad take8 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior8) (tree:=tree8) (n:=root8)
    (by decide +kernel) (push empty safe7)

open private prior9 tree9 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe9 : ChosenSafe bad take9 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior9) (tree:=tree9) (n:=root9)
    (by decide +kernel) (push empty safe4)

open private prior10 tree10 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe10 : ChosenSafe bad take10 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior10) (tree:=tree10) (n:=root10)
    (by decide +kernel) (push empty safe8)

open private prior11 tree11 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe11 : ChosenSafe bad take11 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior11) (tree:=tree11) (n:=root11)
    (by decide +kernel) empty

open private prior12 tree12 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe12 : ChosenSafe bad take12 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior12) (tree:=tree12) (n:=root12)
    (by decide +kernel) empty

open private prior13 tree13 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe13 : ChosenSafe bad take13 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior13) (tree:=tree13) (n:=root13)
    (by decide +kernel) empty

open private prior14 tree14 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe14 : ChosenSafe bad take14 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior14) (tree:=tree14) (n:=root14)
    (by decide +kernel) empty

open private prior15 tree15 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe15 : ChosenSafe bad take15 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior15) (tree:=tree15) (n:=root15)
    (by decide +kernel) (push empty safe13)

open private prior16 tree16 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe16 : ChosenSafe bad take16 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior16) (tree:=tree16) (n:=root16)
    (by decide +kernel) empty

open private prior17 tree17 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe17 : ChosenSafe bad take17 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior17) (tree:=tree17) (n:=root17)
    (by decide +kernel) empty

open private prior18 tree18 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe18 : ChosenSafe bad take18 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior18) (tree:=tree18) (n:=root18)
    (by decide +kernel) (push empty safe17)

open private prior19 tree19 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe19 : ChosenSafe bad take19 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior19) (tree:=tree19) (n:=root19)
    (by decide +kernel) empty

open private prior20 tree20 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe20 : ChosenSafe bad take20 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior20) (tree:=tree20) (n:=root20)
    (by decide +kernel) empty

open private prior21 tree21 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe21 : ChosenSafe bad take21 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior21) (tree:=tree21) (n:=root21)
    (by decide +kernel) empty

open private prior22 tree22 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe22 : ChosenSafe bad take22 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior22) (tree:=tree22) (n:=root22)
    (by decide +kernel) empty

open private prior23 tree23 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe23 : ChosenSafe bad take23 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior23) (tree:=tree23) (n:=root23)
    (by decide +kernel) (push empty safe22)

open private prior24 tree24 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe24 : ChosenSafe bad take24 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior24) (tree:=tree24) (n:=root24)
    (by decide +kernel) (push (push (push empty safe16) safe18) safe19)

open private prior25 tree25 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe25 : ChosenSafe bad take25 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior25) (tree:=tree25) (n:=root25)
    (by decide +kernel) (push (push (push (push empty safe11) safe12) safe15) safe14)

open private prior26 tree26 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe26 : ChosenSafe bad take26 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior26) (tree:=tree26) (n:=root26)
    (by decide +kernel) (push (push (push (push empty safe9) safe6) safe5) safe10)

open private prior27 tree27 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe27 : ChosenSafe bad take27 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior27) (tree:=tree27) (n:=root27)
    (by decide +kernel) empty

open private prior28 tree28 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe28 : ChosenSafe bad take28 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior28) (tree:=tree28) (n:=root28)
    (by decide +kernel) empty

open private prior29 tree29 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe29 : ChosenSafe bad take29 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior29) (tree:=tree29) (n:=root29)
    (by decide +kernel) empty

open private prior30 tree30 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe30 : ChosenSafe bad take30 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior30) (tree:=tree30) (n:=root30)
    (by decide +kernel) (push empty safe27)

open private prior31 tree31 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe31 : ChosenSafe bad take31 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior31) (tree:=tree31) (n:=root31)
    (by decide +kernel) empty

open private prior32 tree32 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe32 : ChosenSafe bad take32 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior32) (tree:=tree32) (n:=root32)
    (by decide +kernel) empty

open private prior33 tree33 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe33 : ChosenSafe bad take33 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior33) (tree:=tree33) (n:=root33)
    (by decide +kernel) empty

open private prior34 tree34 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe34 : ChosenSafe bad take34 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior34) (tree:=tree34) (n:=root34)
    (by decide +kernel) empty

open private prior35 tree35 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe35 : ChosenSafe bad take35 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior35) (tree:=tree35) (n:=root35)
    (by decide +kernel) empty

open private prior36 tree36 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe36 : ChosenSafe bad take36 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior36) (tree:=tree36) (n:=root36)
    (by decide +kernel) empty

open private prior37 tree37 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe37 : ChosenSafe bad take37 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior37) (tree:=tree37) (n:=root37)
    (by decide +kernel) (push empty safe36)

open private prior38 tree38 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe38 : ChosenSafe bad take38 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior38) (tree:=tree38) (n:=root38)
    (by decide +kernel) (push empty safe32)

open private prior39 tree39 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe39 : ChosenSafe bad take39 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior39) (tree:=tree39) (n:=root39)
    (by decide +kernel) empty

open private prior40 tree40 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe40 : ChosenSafe bad take40 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior40) (tree:=tree40) (n:=root40)
    (by decide +kernel) empty

open private prior41 tree41 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe41 : ChosenSafe bad take41 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior41) (tree:=tree41) (n:=root41)
    (by decide +kernel) (push empty safe39)

open private prior42 tree42 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe42 : ChosenSafe bad take42 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior42) (tree:=tree42) (n:=root42)
    (by decide +kernel) (push (push empty safe41) safe40)

open private prior43 tree43 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe43 : ChosenSafe bad take43 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior43) (tree:=tree43) (n:=root43)
    (by decide +kernel) (push (push (push (push empty safe30) safe31) safe28) safe29)

open private prior44 tree44 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe44 : ChosenSafe bad take44 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior44) (tree:=tree44) (n:=root44)
    (by decide +kernel) (push (push (push empty safe2) safe1) safe3)

open private prior45 tree45 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe45 : ChosenSafe bad take45 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior45) (tree:=tree45) (n:=root45)
    (by decide +kernel) (push (push (push (push (push (push (push empty safe43) safe38) safe33) safe35) safe34) safe37) safe42)

open private prior46 tree46 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe46 : ChosenSafe bad take46 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior46) (tree:=tree46) (n:=root46)
    (by decide +kernel) (push (push (push (push (push (push (push (push empty safe44) safe26) safe25) safe24) safe21) safe20) safe23) safe45)

/-- Every selected graph entry avoids the accumulated backwards residues. -/
theorem pick_safe {z : Row314EnvelopeLocate.Contact} (t : ℕ) (hit : pick t = some z) :
    Row314GraphModularAvoid.Safe bad z.index z.parameter :=
  safe46 t z hit

#print axioms pick_safe


variable {i u c m r : ℕ}

theorem physical (root : Root m) (used : Used i u c) :
    ∀ {d : Claim}, header i=some d → 16*m+2=81*c →
      3*value d.form u < 14*c ∧ (value d.form u < c ∨ Unused i) := by
  induction used with
  | @primitive i u n e found mem bare =>
    intro d hdr eq
    have valid : n.Valid header i := by simpa using book.valid i n found
    have ident := matches_eq valid.1 hdr
    subst d
    have ok := List.all_eq_true.mp (audit _ _ found) e mem
    simp only [step,bare] at ok
    obtain ⟨a,b⟩ := of_decide_eq_true ok
    refine ⟨grow a u,?_⟩
    rcases b with b|b|b
    · exact .inl (by simpa only [one_mul] using grow b u)
    · exact .inr b
    exact (excludes (drop b) eq root).elim
  | @via i u n e k dst j c found mem ref dep member hs _ ih =>
    intro d hdr eq
    have valid : n.Valid header i := by simpa using book.valid i n found
    have ident := matches_eq valid.1 hdr
    subst d
    have ok := List.all_eq_true.mp (audit _ _ found) e mem
    simp only [step,ref,dep] at ok
    have high := grow (of_decide_eq_true ok) u
    have low := (ih hs eq).1
    have rel : value (embedded e.gate.form dst.form) u =
        value dst.form (offset dst.form e.gate.form + stride dst.form e.gate.form*u) := by
      simp only [embedded,value,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    rw [rel] at high
    exact ⟨by omega,.inl (by omega)⟩

theorem selected {z : Row314EnvelopeLocate.Contact}
    (root : Root m) (pickZ : pick r=some z)
    (used : Used z.index z.parameter c) (eq : 16*m+2=81*c) :
    2098+2304*r<c := by
  obtain ⟨y,p,h,e,_⟩ := Row314CompFiveLocate.pick_spec r
  rw [pickZ] at p
  cases Option.some.inj p
  have keep : ¬Unused z.index := by
    intro banned
    exact pick_safe r pickZ (0,1) (by simp [bad,banned]) (by change z.parameter%1=0%1;omega)
  exact e.symm.trans_lt ((physical root used h eq).2.resolve_right keep)

theorem larger {h : ℕ} (root : Root m) (five : h%8=7)
    (t : Row314CostedPointed.terminal h c) (eq : 16*m+2=81*c) :
    Row314CommonRank.parent h < c := by
  obtain ⟨z,p,g,_⟩ := t
  have b := selected root p g eq
  unfold Row314CommonRank.parent
  omega

#print axioms drop
#print axioms grow
#print axioms physical
#print axioms selected
#print axioms larger
end CollatzConjecture.Row314RelaySpan

namespace CollatzConjecture.Row314RelayCrown
open Row314UpperAddress (AtTop HasTop assigned issued)
open Row314UpperRank (cost)
open Row314UpperCriterion (Terminal Moved)
open Row314UnitSingle (Root)
open Row314JointUnit (Source)
open Row314OrbitRank (Agree single)
open Row314FirstCut (Genuine early root)
open Row314CommonRank (Guard parent Below)
open Row314CriticalOriginal (old L)
open Row314CostedPointed (terminal)
open Row314FloorTable (sub subst_value)
open Row314FourIntervalCore (clock_label)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor Middle)
open ThreeHeightSixGateCertificates (Form value endpoint)
open ThreeLowPairRank (Q)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open private stock Discounted Residual from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private live_of_guard from Collatz.Community.Ledger.Row314OwnTwoLift
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
set_option maxRecDepth 120000
set_option maxHeartbeats 240000000
set_option exponentiation.threshold 8192

variable {h n m b k x s : ℕ} {f : Form}

def Apart (x s : ℕ) (f : Form) : Prop :=
  x%Nat.gcd f.slope s ≠ f.constant%Nat.gcd f.slope s
instance (x s : ℕ) (f : Form) : Decidable (Apart x s f) := by
  unfold Apart
  infer_instance

private theorem miss (sep : Apart x s f)
    (hit : (x+s*k)%f.slope=f.constant%f.slope) : False := by
  apply sep
  have d := Nat.gcd_dvd_left f.slope s
  have q := congrArg (fun z => z%Nat.gcd f.slope s) hit
  change ((x+s*k)%f.slope)%Nat.gcd f.slope s=(f.constant%f.slope)%Nat.gcd f.slope s at q
  rw [Nat.mod_mod_of_dvd _ d,Nat.mod_mod_of_dvd _ d] at q
  obtain ⟨z,e⟩ := Nat.gcd_dvd_right f.slope s
  generalize Nat.gcd f.slope s = m at q e ⊢
  rw [e,Nat.mul_assoc,Nat.add_mul_mod_self_left] at q
  exact q

private theorem middle127 (h : Row314FootRank.Foot (65170+147456*k)) (l : k≤17) :
    False := by
  obtain ⟨gs,book,g,mem,hit⟩ := h
  have ok : ∀ g∈gs, Apart 65170 147456 g.form ∨
      2571922 < g.form.constant%g.form.slope := by
    cases book <;> decide +kernel
  rcases ok g mem with a|a
  · exact miss a hit
  exact (not_lt_of_ge ((Nat.mod_le _ _).trans (show 65170+147456*k≤2571922 by omega)))
    (a.trans_eq hit.symm)

/-- Include the three possible historical images up to the first ticket. -/
def Tiny (b : ℕ) : Prop :=
  b≤1460530 ∨ b=1375282 ∨ b=3734578 ∨ b=6093874

private theorem called (a : Row314FootCallerCheap.Called b) (s : Tiny b) : False := by
  obtain ⟨_,gs,book,g,mem,t,_,eq⟩ := a
  have ok : ∀ g∈gs, 6093874 < g.form.constant ∨
      g.form=⟨5211442,4718592⟩ := by
    cases book <;> decide +kernel
  unfold Tiny at s
  rcases ok g mem with u|e
  · unfold value at eq
    omega
  rw [e] at eq
  simp only [value] at eq
  omega

private theorem inside (a : Row314JointInterior.Donors b) (s : Tiny b) (r : b%2304=2098) :
    b=1460530 := by
  obtain ⟨gs,book,g,mem,hit⟩ := a
  have ok : ∀ w∈gs, Apart 2098 2304 w.gate.form ∨
      6093874 < w.gate.form.constant%w.gate.form.slope ∨
      w.gate.form=⟨1209420082,603979776⟩ := by
    cases book <;> decide +kernel
  unfold Tiny at s
  rcases ok g mem with v|v|e
  · rw [show b=2098+2304*(b/2304) by omega] at hit
    exact (miss v hit).elim
  · have bound : b%g.gate.form.slope ≤ 6093874 :=
      (Nat.mod_le _ _).trans (by omega)
    omega
  rw [e] at hit
  change b%603979776=1460530 at hit
  omega

private theorem direct (a : Row314DirectSupport.Donors b) (s : Tiny b) : False := by
  unfold Tiny at s
  cases a <;> omega

private theorem virtuals (a : Row314VirtualLocalRays.Donors b) (s : Tiny b) : False := by
  obtain ⟨gs,r,t,tag,g,mem,u,eq⟩ := a
  have ok : ∀ w∈gs, 6093874 < (sub w.form ⟨r,t⟩).constant := by
    cases tag <;> decide +kernel
  have e : b=value (sub g.form ⟨r,t⟩) u := by
    rw [subst_value]
    exact eq
  have l := ok g mem
  unfold Tiny at s
  unfold value at e
  omega

theorem narrow (a : LowDonors b) (s : Tiny b) (r : b%2304=2098) : b=1460530 := by
  rcases a with c|i|d|v
  · exact (called c s).elim
  · exact inside i s r
  · exact (direct d s).elim
  exact (virtuals v s).elim

theorem first_floor (fl : Floor LowDonors b) (r : b%2304=2098) : 1460530≤b := by
  by_contra! small
  rcases fl with a|⟨u,e,f⟩|⟨u,e,f⟩
  · exact small.ne (narrow a (.inl small.le) r)
  · change b=82+288*(127+288*u) at e
    change Row314FootRank.Foot (82+288*(226+512*u)) at f
    rw [show 82+288*(226+512*u)=65170+147456*u by omega] at f
    exact middle127 f (by omega)
  change b=82+288*(1007+1728*u) at e
  change LowDonors (82+288*(4775+8192*u)) at f
  have p : Tiny (82+288*(4775+8192*u)) := by unfold Tiny;omega
  have q := narrow f p (by omega)
  omega

theorem coin : stock 1460530=1460530 := by
  have w : Row314PositiveFloor.Ticket 1460530 := by
    refine ⟨by decide +kernel,by unfold Row314OwnThreeFourFive.Raised;omega,?_⟩
    apply Or.inl
    apply Or.inr
    apply Or.inl
    refine ⟨Row314JointInterior.b41472_100,.b41472_100Path,
      Row314JointInterior.b41472_100[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change 1460530%603979776=1209420082%603979776
    decide +kernel
  exact stock_floor w.1 w.2.1 w.2.2

theorem owner_stock (gd : Guard h) (res : Residual h) (five : h%8=7) :
    (Floor LowDonors (parent h) ∧ stock (parent h)=parent h) ∨
    (¬Floor LowDonors (parent h) ∧ Middle (parent h) ∧ stock (parent h)=2^65*parent h) := by
  classical
  have keep : Keep (parent h) := by
    rcases res.1 with ⟨one,_⟩ | ⟨_,k⟩
    · omega
    · exact k
  have phase : parent h % 2304=2098 := by unfold parent; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (parent h) := by
    have ns := res.2.1
    unfold Row314OwnThreeFourFive.Raised parent
    omega
  have eq : stock (parent h)=fee (parent h)*parent h :=
    ThreeRow314Price.at_open314 (live_of_guard gd) (by omega)
  rw [fee,Row314TwoFamilyPrice.off_six _ (by omega),Row314FlexiblePrice.at_not_one _ (by omega)] at eq
  by_cases fl : Floor LowDonors (parent h)
  · rw [Row314StratifiedPrice.at_floor _ phase nr keep fl,one_mul] at eq
    exact .inl ⟨fl,eq⟩
  have md := ((Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp keep).resolve_left fl
  rw [Row314StratifiedPrice.price,if_pos ⟨phase,nr⟩,if_neg (not_not_intro keep),
    if_neg fl,if_pos md] at eq
  exact .inr ⟨fl,md,eq⟩

theorem earlier (gd : Guard h) (r : Residual h) (ph : h%8=7) :
    stock 1460530 < stock (parent h) := by
  rw [coin]
  have ap : parent h%2304=2098 := by unfold parent;omega
  rcases owner_stock gd r ph with ⟨f,q⟩|⟨_,_,q⟩
  · rw [q]
    apply lt_of_le_of_ne (first_floor f ap)
    intro e
    apply r.2.2.2.1
    left
    rw [←e]
    exact ⟨130,by decide +kernel⟩
  rw [q]
  omega

private theorem meets {x y : ℕ} (a : ReachesOne x) (b : ReachesOne y) :
    Row314SmallerTransfers.Meets x y := by
  obtain ⟨i,e⟩ := (reachesOne_iff_shortcut x).mp a
  obtain ⟨j,g⟩ := (reachesOne_iff_shortcut y).mp b
  exact ⟨i,j,e.trans g.symm⟩

/-- At a genuine first failure, the two owner arms cannot both have
already reached 1. The third Paid alternative allows independent clocks. -/
theorem block (gd : Guard h) (r : Residual h) (ph : h%8=7)
    (a : ReachesOne (parent h)) (b : ReachesOne (9*parent h-1)) : False := by
  have l : ReachesOne 1460530 := (reachesOne_iff_shortcut _).mpr ⟨46,by decide +kernel⟩
  have u : ReachesOne (9*1460530-1) := (reachesOne_iff_shortcut _).mpr ⟨130,by decide +kernel⟩
  exact r.2.2.2.1 (.inr (.inr (.inl ⟨1460530,by decide,by decide,earlier gd r ph,
    meets a l,meets b u⟩)))

theorem size (first : Genuine n) (gd : Guard h) (r : Residual h) (ph : h%8=7) :
    128*n ≤ 243*parent h+10 := by
  by_contra! lt
  apply block gd r ph
  · exact early first (by unfold parent;omega) (by unfold parent;omega) (by omega)
  obtain ⟨t,e⟩ : ∃ t, parent h=2098+2304*t := ⟨h/8,by unfold parent;omega⟩
  have high := clock_label reachesOne_shortcut_invariant ⟨18881,20736⟩ 7 t (by decide +kernel)
  rw [show endpoint ⟨18881,20736⟩ 7=⟨3983,4374⟩ by decide +kernel] at high
  change ReachesOne (18881+20736*t) ↔ ReachesOne (3983+4374*t) at high
  rw [show 9*parent h-1=18881+20736*t by omega]
  exact high.mpr (early first (by omega) (by omega) (by omega))

theorem discount (s : AtTop b n) (r : Root n) : Discounted b := by
  classical
  have a := issued (assigned s r)
  obtain ⟨k,rfl,_,cb,_⟩ := Row314CriticalOriginal.critical a
  have one := s.1
  by_contra hit
  have held : Row314TwoFamilyIndependentFootprints.Shield (parent k) := by
    rcases (cb.resolve_right hit).1.1 with ⟨_,held⟩|⟨five,_⟩
    · exact held
    change (82+288*k)%576=82 at one
    omega
  have eq := (Row314CriticalOriginal.at_shield one held hit).symm.trans s.2.1
  have lt := Nat.mul_lt_mul_of_pos_right (show 1 < L by decide +kernel) a.1.1
  rw [one_mul,eq] at lt
  exact (lt_irrefl _ lt).elim

theorem noTop (first : Genuine n) : ¬HasTop n := by
  rintro ⟨b,s⟩
  obtain ⟨_,h,gd,res,ph,t,_⟩ := discount s (root first)
  have big := Row314RelaySpan.larger (root first) ph t s.2.2
  have small := size first gd res ph
  have eq := s.2.2
  omega

theorem noTerminal (first : Genuine n) : ¬Terminal b n :=
  fun t => noTop first ⟨b,t.1⟩

/-- Pointwise at the actual upper rank. Even away from the original
selector the only possible first unpaid request is the unit request. -/
theorem only_moved (v : Row314CriticalTransfer.Valid b)
    (l : Below cost ReachesOne b) (no : ¬Q ReachesOne b) :
    ∃ n, Genuine n ∧ ¬HasTop n ∧ single.pick n=some b ∧ b%72≠10 ∧ cost b=32*n+5 := by
  obtain ⟨z,f,w⟩ := Row314UpperRank.failed reachesOne_shortcut_invariant v l no
  rcases w with t|⟨h,p⟩
  · exact (noTop f ⟨b,t⟩).elim
  exact ⟨z,f,h,p,(single.right p).1.2.1,Row314UpperRank.price_unit (root f) h p⟩

theorem at_height (row : b%72=10) (l : Below cost ReachesOne b) : Q ReachesOne b := by
  by_contra no
  obtain ⟨_,_,_,_,off,_⟩ := only_moved (b:=b) ⟨by omega,by omega⟩ l no
  exact off row

/-- Keep the complete moved branch at its original price and caller. -/
def Remaining : Prop :=
  ∀ n b, Source b n → Agree ReachesOne n →
    ∀ d, Moved b n d → Below cost ReachesOne d → Q ReachesOne d

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining := by
  rw [Row314UpperCriterion.open_steps_iff]
  refine ⟨fun all n b v a => (all n b v a).2,?_⟩
  intro solve n b src a
  have first := Row314FirstCut.genuine_of_prior src.paired a
  exact ⟨fun t => (noTerminal first t).elim,solve n b src a⟩

#print axioms narrow
#print axioms first_floor
#print axioms coin
#print axioms earlier
#print axioms block
#print axioms size
#print axioms discount
#print axioms noTop
#print axioms noTerminal
#print axioms only_moved
#print axioms at_height
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayCrown
