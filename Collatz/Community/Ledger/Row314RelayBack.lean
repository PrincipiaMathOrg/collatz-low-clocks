import Collatz.Community.Ledger.Row314CompFiveGraph
import Collatz.Community.Ledger.Row314EnvelopeLocateAvoid
import Collatz.Community.Ledger.Row314CompFiveLocate
import Collatz.Ledger.GapTwoRationalRestart
import Collatz.Community.Ledger.Row314DirectRelays

namespace CollatzConjecture.Row314RelayBack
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

/-- On the two axes adjacent to C, a selected child has a sibling C.
The only other possible primitives lie at two unused selector roots. -/
abbrev child (x : Bool) : Ray :=
  if x then (6244781145490,1761205026816) else (1387729143442,391378894848)

abbrev leftFactor (x : Bool) : ℕ := if x then 16 else 8
abbrev rightFactor (x : Bool) : ℕ := if x then 9 else 1

def Unused (i : ℕ) := i=27 ∨ i=102
instance (i : ℕ) : Decidable (Unused i) := by unfold Unused;infer_instance
def bad (i : ℕ) : List Ray := if Unused i then [(0,1)] else []

def possible (h : Form) : List Form :=
  if h=⟨586162,1119744⟩ then [⟨1042066,1990656⟩] else
  if h=⟨212914,746496⟩ then [⟨378514,1327104⟩] else []

def back (f : Form) (x : Bool) (g : Edge) : Bool :=
  g.prior.isNone && decide
    (leftFactor x*f.constant+2=rightFactor x*g.gate.form.constant ∧
      leftFactor x*f.slope=rightFactor x*g.gate.form.slope)

def embedded (f g d : Form) : Form :=
  ⟨f.constant + f.slope*offset d g, f.slope*stride d g⟩

def bareCheck (i : ℕ) (n : Node) (f : Form) (x : Bool) : Bool :=
  disjoint f.constant f.slope (child x) ||
    (n.edges.any (back f x) || decide (Unused i ∧ f ∈ possible n.claim.form))

def step (i : ℕ) (n : Node) (e : Edge) : Bool :=
  let f:=e.gate.form
  match e.prior with
  | none => bareCheck i n f true && bareCheck i n f false
  | some k => match (n.claims header)[k]? with
    | none => true
    | some d => (possible d.form).all (fun y =>
        let g := embedded y f d.form
        disjoint g.constant g.slope (child true) && disjoint g.constant g.slope (child false))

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

/-- Certify the initial chapter against the two excluded indices. -/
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


variable {i u c r b : ℕ} {n : Node} {f : Form} {x : Bool}

def ParentAt (x : Bool) (c b : ℕ) : Prop :=
  leftFactor x*c+2=rightFactor x*b

theorem relative (get : book.get i=some n)
    (ok : n.edges.any (back f x)=true) (u : ℕ) :
    ∃ b, Used i u b ∧ ParentAt x (value f u) b := by
  obtain ⟨g,mem,h⟩ := List.any_eq_true.mp ok
  obtain ⟨bare,t⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨p,q⟩ := of_decide_eq_true t
  refine ⟨_,Row314AffineTerminals.Terminal.primitive get mem
    (show g.prior=none by simpa using bare),?_⟩
  unfold ParentAt value
  rw [Nat.mul_add,Nat.mul_add (rightFactor x),←Nat.mul_assoc,←Nat.mul_assoc (rightFactor x),q]
  omega

theorem physical (used : Used i u c) :
    ∀ {d : Claim}, header i=some d → In (child x) c →
      (∃ b, Used i u b ∧ ParentAt x c b) ∨
        (Unused i ∧ ∃ f ∈ possible d.form, value f u=c) := by
  induction used with
  | @primitive i u n e found mem bare =>
    intro d hdr hit
    have valid : n.Valid header i := by simpa using book.valid i n found
    have eq := matches_eq valid.1 hdr
    subst d
    have ok := List.all_eq_true.mp (audit _ _ found) e mem
    simp only [step,bare] at ok
    have checked : bareCheck i n e.gate.form x=true := by
      cases x
      · exact (Bool.and_eq_true_iff.mp ok).2
      · exact (Bool.and_eq_true_iff.mp ok).1
    unfold bareCheck at checked
    rcases Bool.or_eq_true_iff.mp checked with miss|h
    · exact (disjoint_sound miss u hit).elim
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact .inl (relative found h u)
    have pass := of_decide_eq_true h
    exact .inr ⟨pass.1,_,pass.2,rfl⟩
  | @via i u n e k dst j c found mem ref dep member hs _ ih =>
    intro d hdr hit
    rcases ih hs hit with ⟨b,used,eq⟩|⟨_,f,h,source⟩
    · exact .inl ⟨b,Row314AffineTerminals.Terminal.via found mem ref dep member hs used,eq⟩
    have ok := List.all_eq_true.mp (audit _ _ found) e mem
    simp only [step,ref,dep] at ok
    have passed := List.all_eq_true.mp ok f h
    let y:=embedded f e.gate.form dst.form
    have relation : value y u=c := by
      simpa only [y,embedded,value,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using source
    have sep : disjoint y.constant y.slope (child x)=true := by
      cases x
      · exact (Bool.and_eq_true_iff.mp passed).2
      · exact (Bool.and_eq_true_iff.mp passed).1
    rw [←relation] at hit
    exact (disjoint_sound sep u hit).elim

theorem selected {z : Row314EnvelopeLocate.Contact} (pickZ : pick r=some z)
    (used : Used z.index z.parameter c) (hit : In (child x) c) (parent : ParentAt x c b) :
    Used z.index z.parameter b := by
  obtain ⟨y,p,h,_,_⟩ := Row314CompFiveLocate.pick_spec r
  rw [pickZ] at p
  cases Option.some.inj p
  rcases physical used h hit with ⟨v,term,rel⟩|⟨banned,_⟩
  · have eq : v=b := by
      cases x <;> simp [ParentAt,rightFactor,leftFactor] at rel parent <;> omega
    exact eq ▸ term
  exact (pick_safe _ pickZ (0,1) (by simp [bad,banned]) (by change z.parameter%1=0%1;omega)).elim

#print axioms relative
#print axioms physical
#print axioms selected
end CollatzConjecture.Row314RelayBack

namespace CollatzConjecture.Row314RelayGerm
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private upper_value endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314CriticalTransfer (Inv Active)
open Row314CriticalOriginal (old L)
open Row314CommonRank (Below parent)
open Row314PositiveFloor (Ticket line Pool)
open ThreeLowPairRank (Q)
open Function
set_option maxRecDepth 70000
set_option maxHeartbeats 45000000
set_option exponentiation.threshold 8192

/-- At the rational input -A/D record the signed numerator with denominator
D and the coefficient of the free variable. D is odd in actual use. -/
@[ext] structure State where
  n : ℤ
  s : ℤ
  deriving DecidableEq

def encode (D A : ℕ) (f : Form) : State :=
  ⟨(D:ℤ)*f.constant-(A:ℤ)*f.slope,f.slope⟩

abbrev nextNum (D : ℕ) := shortcutRationalNumeratorStep (D:ℤ)

def step (D : ℕ) (z : State) : State :=
  ⟨nextNum D z.n,if z.n%2=0 then z.s else 3*z.s⟩

def atDepth (D A h : ℕ) (f : Form) : State :=
  (step D)^[h] (encode D A f)

def Address (D A h t : ℕ) : Prop := ∃ u, D*t+A=2^h*u

variable {D A h p j t b : ℕ} {x y : State} {f g : Form}
variable {P : ℕ → Prop}

theorem readout (D h : ℕ) (x : State) :
    (step D)^[h] x=⟨(nextNum D)^[h] x.n,3^(shortcutRationalOddCount D h x.n)*x.s⟩ := by
  induction h generalizing x with
  | zero => cases x; simp [shortcutRationalOddCount]
  | succ h ih =>
    rw [iterate_succ_apply,ih,iterate_succ_apply,shortcutRationalOddCount]
    simp only [step,nextNum,pow_add]
    split_ifs <;> simp <;> ring

theorem at_input (d : D%2=1) {k : ℕ} (e : D*t+A=2^h*k) (f : Form) :
    (D:ℤ)*(shortcutStep^[h] (value f t) : ℕ)=
      (atDepth D A h f).n+(k:ℤ)*(atDepth D A h f).s := by
  have odd : (D:ℤ)%2=1 := by omega
  have castEq : (D:ℤ)*t+A=2^h*(k:ℤ) := by exact_mod_cast e
  have inp : (D:ℤ)*(value f t : ℤ)=(encode D A f).n+2^h*(k*(encode D A f).s) := by
    simp only [encode,value]
    push_cast
    linear_combination (f.slope:ℤ)*castEq
  unfold atDepth
  rw [←shortcutRationalNumeratorIterate_mul_nat odd,inp,shortcutRationalNumeratorIterate_add_pow,
    readout]
  dsimp only [nextNum]
  ring

theorem contact (d : D%2=1) (a : Address D A h t)
    (m : atDepth D A h f=atDepth D A h g) :
    shortcutStep^[h] (value f t)=shortcutStep^[h] (value g t) := by
  obtain ⟨k,eq⟩ := a
  have lhs := at_input d eq f
  rw [m,←at_input d eq g] at lhs
  exact_mod_cast mul_left_cancel₀ (show (D:ℤ)≠0 by omega) lhs

theorem recover (d : D%2=1) (a : Address D A h t)
    (m : ∀ j, shortcutStep^[h] (value f (t+2^h*j))=
          shortcutStep^[h] (value g (t+2^h*j))) :
    atDepth D A h f=atDepth D A h g := by
  obtain ⟨k,eq⟩ := a
  have both (j : ℕ) :
      (atDepth D A h f).n+(↑(k+D*j):ℤ)*(atDepth D A h f).s =
      (atDepth D A h g).n+(↑(k+D*j):ℤ)*(atDepth D A h g).s := by
    have w : D*(t+2^h*j)+A=2^h*(k+D*j) := by
      calc
        _ = (D*t+A)+2^h*(D*j) := by ring
        _ = _ := by rw [eq];ring
    rw [←at_input d w f,←at_input d w g,m]
  have zero := both 0
  have one := both 1
  simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.cast_add] at zero one
  have sl : (atDepth D A h f).s=(atDepth D A h g).s := by
    apply mul_left_cancel₀ (show (D:ℤ)≠0 by omega)
    linear_combination one - zero
  rw [sl] at zero
  exact State.ext (add_right_cancel zero) sl

/-- A periodic numerator has only one periodic predecessor in its cycle.
At a fixed numerator the multiplier is also injective. -/
theorem cancel_step (a : (nextNum D)^[p+1] x.n=x.n)
    (b : (nextNum D)^[p+1] y.n=y.n) (e : step D x=step D y) : x=y := by
  have q : nextNum D x.n=nextNum D y.n := congrArg State.n e
  rw [iterate_succ_apply,q,←iterate_succ_apply] at a
  have r := a.symm.trans b
  have s := congrArg State.s e
  cases x with
  | mk n z =>
    cases y with
    | mk m w =>
      change n=m at r
      subst m
      have same : z=w := by simp only [step] at s; split at s <;> omega
      rw [same]

theorem stable (a : (nextNum D)^[p+1] x.n=x.n)
    (b : (nextNum D)^[p+1] y.n=y.n) :
    (step D)^[j] x=(step D)^[j] y ↔ x=y := by
  refine ⟨?_,fun e => congrArg _ e⟩
  induction j generalizing x y with
  | zero => exact id
  | succ j ih =>
    rw [iterate_succ_apply,iterate_succ_apply]
    have inc {z : State} (eq : (nextNum D)^[p+1] z.n=z.n) :
        (nextNum D)^[p+1] (step D z).n=(step D z).n := by
      change (nextNum D)^[p+1] (nextNum D z.n)=nextNum D z.n
      rw [←iterate_succ_apply,iterate_succ_apply' _ (p+1),eq]
    exact fun same => cancel_step a b (ih (inc a) (inc b) same)

theorem fixed (a : (nextNum D)^[p+1] (atDepth D A h f).n=(atDepth D A h f).n)
    (b : (nextNum D)^[p+1] (atDepth D A h g).n=(atDepth D A h g).n) :
    atDepth D A (h+j) f=atDepth D A (h+j) g ↔ atDepth D A h f=atDepth D A h g := by
  rw [Nat.add_comm h j]
  unfold atDepth
  rw [iterate_add_apply,iterate_add_apply]
  exact stable a b

/-- Every clock may have its own initial length. A collision is tested
after h further bits. The allowed comparisons are fixed at the caller. -/
inductive Join (D A h : ℕ) (U : Form → Prop) : Form → Form → Prop where
  | clock (f : Form) (j : ℕ) (ok : 2^j ∣ f.slope) : Join D A h U f (endpoint f j)
  | hit {f g : Form} (m : atDepth D A h f=atDepth D A h g) : Join D A h U f g
  | buy {f : Form} (p : 0<f.constant) (v : U f) : Join D A h U f (upper f)
  | flip {f g : Form} (l : Join D A h U f g) : Join D A h U g f
  | link {f g r : Form} (l : Join D A h U f g) (r' : Join D A h U g r) : Join D A h U f r

variable {U : Form → Prop}

theorem derive (d : D%2=1) (a : Address D A h t) (i : Inv P)
    (fund : ∀ z, U z → Q P (value z t))
    (route : Join D A h U f g) : P (value f t) ↔ P (value g t) := by
  induction route with
  | clock z c ok =>
    have prior := line i c (value z t)
    rw [endpoint_value _ _ _ ok] at prior
    exact prior
  | @hit z w m =>
    have r := line i h (value z t)
    rw [contact d a m] at r
    exact r.trans (line i h _).symm
  | @buy z pos tag => rw [upper_value z t pos];exact fund z tag
  | flip _ ih => exact ih.symm
  | link _ _ ih jh => exact ih.trans jh

def Allowed (f g : Form) : Prop :=
  (∀ t, Ticket (value g t)) ∧ g.constant<2^30*f.constant ∧ g.slope≤2^30*f.slope

def Signed (D A h : ℕ) (f : Form) : Prop :=
  D%2=1 ∧ 0<f.constant ∧ Join D A h (Allowed f) f (upper f)

theorem paid (s : Signed D A h f) (a : Address D A h t) (i : Inv P)
    (room : L*value f t ≤ old (value f t)) (l : Below old P (value f t)) :
    Q P (value f t) := by
  have buy (g : Form) (v : Allowed f g) : Q P (value g t) := by
    refine Row314PositiveFloor.cheap (M:=old (value f t)) l (v.1 t) ?_ room
    rw [value,value,Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le v.2.1 (Nat.mul_le_mul_right _ v.2.2)
  have out := derive s.1 a i buy s.2.2
  rw [upper_value f t s.2.1] at out
  exact out

def Cleared (b : ℕ) : Prop :=
  L*b ≤ old b ∧ ∃ (D A h t : ℕ) (f : Form),
    b=value f t ∧ Address D A h t ∧ Signed D A h f

theorem excluded (c : Cleared b) : ¬Active old b := by
  obtain ⟨room,_,_,_,_,_,rfl,a,s⟩ := c
  rintro ⟨_,P,i,l,no⟩
  exact no (paid s a i room l)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ h, Row314CriticalHead.Head h → ¬Cleared (parent h) → ¬Active old (parent h) := by
  rw [Row314CriticalHead.head_iff]
  refine ⟨fun h j v _ => h j v,?_⟩
  intro h j v a
  exact h j v (fun c => excluded c a) a

#print axioms readout
#print axioms at_input
#print axioms contact
#print axioms recover
#print axioms cancel_step
#print axioms stable
#print axioms fixed
#print axioms derive
#print axioms paid
#print axioms excluded
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayGerm
