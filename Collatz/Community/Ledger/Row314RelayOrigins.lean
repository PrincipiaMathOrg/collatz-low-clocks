import Collatz.Community.Ledger.Row314CompFiveGraph
import Collatz.Community.Ledger.Row314EnvelopeLocateAvoid
import Collatz.Community.Ledger.Row314CompFiveLocate

namespace CollatzConjecture.Row314RelayOrigins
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

abbrev origin : Ray := (11101833147538,3131031158784)

def Unused (i : ℕ) := i=1978 ∨ i=2130 ∨ i=2136
instance (i : ℕ) : Decidable (Unused i) := by unfold Unused;infer_instance
def bad (i : ℕ) : List Ray := if Unused i then [(0,1)] else []

/-- All intersections at an outer claim, with its own input variable. -/
def options (f : Form) : List Form :=
  if f.constant < 3640114 then
      (if f.constant < 967474 then
          (if f.constant < 876466 then
              (if f.constant < 727858 then
                  (if f=⟨576946,2239488⟩ then [⟨4839770829970,18786186952704⟩] else []) else
                  (if f=⟨727858,8957952⟩ then [⟨1843868261967551673490,22692953975176569028608⟩] else [])) else
              (if f.constant < 937522 then
                  (if f=⟨876466,4478976⟩ then [⟨12764460178,65229815808⟩] else []) else
                  (if f=⟨937522,2239488⟩ then [⟨1583333581205431006354,3782158995862761504768⟩] else []))) else
          (if f.constant < 1323442 then
              (if f.constant < 1010098 then
                  (if f=⟨967474,26873856⟩ then [⟨7146763125621499460990098,198517961374844625862262784⟩] else []) else
                  (if f=⟨1010098,2239488⟩ then [⟨119946339350261937298,265933054396600418304⟩] else [])) else
              (if f.constant < 1898290 then
                  (if f=⟨1323442,2239488⟩ then [⟨11101833147538,18786186952704⟩] else []) else
                  (if f.constant < 2969650 then
                      (if f=⟨1898290,2239488⟩ then [⟨11079688791664913489736850,13071141489701703760478208⟩] else []) else
                      (if f=⟨2969650,8957952⟩ then [⟨313455787543771624594,945539748965690376192⟩] else []))))) else
      (if f.constant < 20774962 then
          (if f.constant < 6326578 then
              (if f.constant < 4540978 then
                  (if f=⟨3640114,8957952⟩ then [⟨549639192458386,1352605460594688⟩] else []) else
                  (if f=⟨4540978,5971968⟩ then [⟨175530446532261010,230844665274826752⟩] else [])) else
              (if f.constant < 7448626 then
                  (if f=⟨6326578,8957952⟩ then [⟨11738503660669383826,16620815899787526144⟩] else []) else
                  (if f.constant < 16678450 then
                      (if f=⟨7448626,80621568⟩ then [⟨786225662026616812690,8509857740691213385728⟩] else []) else
                      (if f=⟨16678450,26873856⟩ then [⟨586820782740108096658,945539748965690376192⟩] else [])))) else
          (if f.constant < 61085746 then
              (if f.constant < 34322482 then
                  (if f=⟨20774962,80621568⟩ then [⟨1949210577940625110162,7564317991725523009536⟩] else []) else
                  (if f=⟨34322482,80621568⟩ then [⟨3622844908923687941266,8509857740691213385728⟩] else [])) else
              (if f.constant < 61196338 then
                  (if f=⟨61085746,80621568⟩ then [⟨5731369573803386614930,7564317991725523009536⟩] else []) else
                  (if f.constant < 68919346 then
                      (if f=⟨61196338,80621568⟩ then [⟨6459464155820759069842,8509857740691213385728⟩] else []) else
                      (if f=⟨68919346,80621568⟩ then [⟨4713974302369599259292818,5514387815967906273951744⟩] else [])))))

def Test (i : ℕ) (h f : Form) : Prop :=
  f ∈ options h ∧ (Unused i ∨
    (i=4319 ∧ h=⟨4540978,5971968⟩ ∧ f=⟨175530446532261010,230844665274826752⟩) ∨
    (i=2359 ∧ h=⟨3640114,8957952⟩ ∧ f=⟨549639192458386,1352605460594688⟩) ∨
    (274877906944*h.constant+2 ≤ f.constant ∧ 274877906944*h.slope ≤ f.slope ∧
      f.constant%12524124635136=4839770829970 ∧ f.slope%12524124635136=0))

instance (i : ℕ) (h f : Form) : Decidable (Test i h f) := by
  unfold Test;infer_instance

def passAt (i : ℕ) (h f : Form) : Bool :=
  disjoint f.constant f.slope origin || decide (Test i h f)

def pair (f : Form) (a b : ℕ) (g : Edge) : Bool :=
  g.prior.isNone && decide
    (a*g.gate.form.constant+2=b*f.constant ∧ a*g.gate.form.slope=b*f.slope)

def embedded (f g d : Form) : Form :=
  ⟨f.constant + f.slope*offset d g, f.slope*stride d g⟩

def step (i : ℕ) (n : Node) (e : Edge) : Bool :=
  let f:=e.gate.form
  match e.prior with
  | none =>
    disjoint f.constant f.slope origin ||
      ((decide (Test i n.claim.form f) && n.edges.any (pair f 16 9)) && n.edges.any (pair f 8 1))
  | some k => match (n.claims header)[k]? with
    | none => true
    | some d => (options d.form).all (fun x => passAt i n.claim.form (embedded x f d.form))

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

/-- Certify the initial chapter against the three excluded indices. -/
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


variable {i u c r a b : ℕ} {f : Form} {n : Node}

def Together (i u c : ℕ) : Prop :=
  ∃ x y, Used i u x ∧ Used i u y ∧ 16*x+2=9*c ∧ 8*y+2=c

theorem relative {k : ℕ} (get : book.get i=some n)
    (ok : n.edges.any (pair f a b)=true) :
    ∃ x, Used i k x ∧ a*x+2=b*value f k := by
  obtain ⟨g,mem,h⟩ := List.any_eq_true.mp ok
  obtain ⟨bare,t⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨p,q⟩ := of_decide_eq_true t
  refine ⟨_,Row314AffineTerminals.Terminal.primitive get mem
    (show g.prior=none by simpa using bare),?_⟩
  unfold value
  rw [Nat.mul_add,Nat.mul_add b,←Nat.mul_assoc,←Nat.mul_assoc b,q]
  omega

theorem physical (used : Used i u c) :
    ∀ {d : Claim}, header i=some d → In origin c →
      (∃ f, Test i d.form f ∧ value f u=c) ∧ Together i u c := by
  induction used with
  | @primitive i u n e found mem bare =>
    intro d hdr hit
    have valid : n.Valid header i := by simpa using book.valid i n found
    have eq := matches_eq valid.1 hdr
    subst d
    have ok := List.all_eq_true.mp (audit _ _ found) e mem
    simp only [step,bare] at ok
    rcases Bool.or_eq_true_iff.mp ok with miss|go
    · exact (disjoint_sound miss u hit).elim
    obtain ⟨left,y⟩ := Bool.and_eq_true_iff.mp go
    obtain ⟨h,x⟩ := Bool.and_eq_true_iff.mp left
    obtain ⟨v,vh,vq⟩ := relative (k:=u) found x
    obtain ⟨w,wh,wq⟩ := relative (k:=u) found y
    rw [one_mul] at wq
    exact ⟨⟨_,of_decide_eq_true h,rfl⟩,v,w,vh,wh,vq,wq⟩
  | @via i u n e k dst j c found mem ref dep member hs _ ih =>
    intro d hdr hit
    have valid : n.Valid header i := by simpa using book.valid i n found
    have eq := matches_eq valid.1 hdr
    subst d
    obtain ⟨⟨f,h,source⟩,v,w,vh,wh,vq,wq⟩ := ih hs hit
    have ok := List.all_eq_true.mp (audit _ _ found) e mem
    simp only [step,ref,dep] at ok
    have passed := List.all_eq_true.mp ok f h.1
    have relation : value (embedded f e.gate.form dst.form) u=c := by
      simpa only [embedded,value,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using source
    rcases Bool.or_eq_true_iff.mp passed with miss|yes
    · rw [←relation] at hit
      exact (disjoint_sound miss u hit).elim
    exact ⟨⟨_,of_decide_eq_true yes,relation⟩,v,w,
      Row314AffineTerminals.Terminal.via found mem ref dep member hs vh,
      Row314AffineTerminals.Terminal.via found mem ref dep member hs wh,vq,wq⟩

/-- All parameters are physical. The two remaining alternatives specify
both the companion owner and the billed terminal with one shared index. -/
def Shape (h c : ℕ) : Prop :=
  (274877906944*h+2 ≤ c ∧ c%12524124635136=4839770829970) ∨
  (∃ k, h=4540978+5971968*k ∧ c=175530446532261010+230844665274826752*k) ∨
  (∃ k, h=3640114+8957952*k ∧ c=549639192458386+1352605460594688*k)

theorem shape {h : Form} (keep : ¬Unused i) (ok : Test i h f) (u : ℕ) :
    Shape (value h u) (value f u) := by
  rcases ok.2 with no|⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩|⟨a,s,r,q⟩
  · exact (keep no).elim
  · exact .inr (.inl ⟨u,rfl,rfl⟩)
  · exact .inr (.inr ⟨u,rfl,rfl⟩)
  left
  have l := Nat.mul_le_mul_right u s
  unfold value
  constructor
  · rw [Nat.mul_add,←Nat.mul_assoc]
    omega
  rw [Nat.add_mod,Nat.mul_mod f.slope,q,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,r]

theorem selected {z : Row314EnvelopeLocate.Contact} (pickZ : pick r=some z)
    (used : Used z.index z.parameter c) (hit : In origin c) :
    Shape (2098+2304*r) c ∧ Together z.index z.parameter c := by
  obtain ⟨y,p,h,e,_⟩ := Row314CompFiveLocate.pick_spec r
  rw [pickZ] at p
  cases Option.some.inj p
  obtain ⟨⟨f,ok,eq⟩,same⟩ := physical used h hit
  have keep : ¬Unused z.index := by
    intro banned
    exact pick_safe r pickZ (0,1) (by simp [bad,banned]) (by simp [In];omega)
  have pay := shape keep ok z.parameter
  rw [eq,e] at pay
  exact ⟨pay,same⟩

#print axioms relative
#print axioms physical
#print axioms shape
#print axioms selected
end CollatzConjecture.Row314RelayOrigins
