import Collatz.Community.Ledger.Row314SelectedRays
import Collatz.Community.Ledger.Row314CompFiveLocate
import Collatz.Community.Ledger.Row314CompFiveGraph
import Collatz.Community.Ledger.Row314BatchPointed

/-! The actual selected companion-five envelope. Follows the selector and graph of
@uimspeedrun and the exact rebasing proposal in n-e17acd6f71. The executable
test tracks starting values as well as congruences. No terminal table is assumed. -/

namespace CollatzConjecture.Row314Selected

/-- A constant ray is a singleton. Positive-stride rays intersect precisely
when their starting points are congruent modulo the gcd of the strides. -/
def separate (r s : Ray) : Bool :=
  if r.2 = 0 then decide (¬(s.1 ≤ r.1 ∧ r.1 % s.2 = s.1 % s.2))
  else if s.2 = 0 then decide (¬(r.1 ≤ s.1 ∧ s.1 % r.2 = r.1 % r.2))
  else decide (r.1 % Nat.gcd r.2 s.2 ≠ s.1 % Nat.gcd r.2 s.2)

private theorem point_iff (r : Ray) (x : ℕ) :
    (∃ u, atN r u = x) ↔ r.1 ≤ x ∧ x % r.2 = r.1 % r.2 := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨Nat.le_add_right _ _, Nat.add_mul_mod_self_left _ _ _⟩
  · rintro ⟨lower, congr⟩
    obtain ⟨u, eq⟩ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq congr)
    exact ⟨u, by rw [atN, ←eq, Nat.add_sub_of_le lower]⟩

private theorem atN_mod_of_dvd (r : Ray) (u d : ℕ) (divides : d ∣ r.2) :
    atN r u % d = r.1 % d := by
  obtain ⟨q, eq⟩ := divides
  rw [atN, eq, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- The Boolean test characterizes disjointness of the physical sets of points. -/
theorem separate_iff (r s : Ray) : separate r s = true ↔ ∀ u v, atN r u ≠ atN s v := by
  by_cases r0 : r.2 = 0
  · rw [separate, ite_eq_left r0, decide_eq_true_eq, ← point_iff s r.1, not_exists]
    simp only [atN, r0, Nat.zero_mul, Nat.add_zero]
    exact ⟨fun off _ v eq => off v eq.symm, fun off v eq => off 0 v eq.symm⟩
  by_cases s0 : s.2 = 0
  · rw [separate, ite_eq_right r0, ite_eq_left s0, decide_eq_true_eq, ← point_iff r s.1, not_exists]
    simp only [atN, s0, Nat.zero_mul, Nat.add_zero]
    exact ⟨fun off u _ => off u, fun off u => off u 0⟩
  rw [separate, ite_eq_right r0, ite_eq_right s0, decide_eq_true_eq]
  constructor
  · intro off u v meet
    apply off
    rw [← atN_mod_of_dvd r u _ (Nat.gcd_dvd_left _ _), meet,
      atN_mod_of_dvd s v _ (Nat.gcd_dvd_right _ _)]
  · intro off baseEq
    have same : Nat.ModEq (Nat.gcd r.2 s.2) r.1 s.1 := baseEq
    obtain ⟨c, rMod, sMod⟩ := Nat.chineseRemainder' same
    let high := max r.1 s.1
    let x := c + (r.2 * s.2)*high
    have period : 0 < r.2 * s.2 := Nat.mul_pos (Nat.pos_of_ne_zero r0) (Nat.pos_of_ne_zero s0)
    have lower : high ≤ x :=
      Nat.le_trans (Nat.le_mul_of_pos_left high period) (Nat.le_add_left _ _)
    have rx : x % r.2 = r.1 % r.2 := by
      unfold x
      rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]
      exact rMod
    have sx : x % s.2 = s.1 % s.2 := by
      unfold x
      rw [Nat.mul_comm r.2 s.2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      exact sMod
    obtain ⟨u, hu⟩ := (point_iff r x).mpr ⟨Nat.le_trans (Nat.le_max_left _ _) lower, rx⟩
    obtain ⟨v, hv⟩ := (point_iff s x).mpr ⟨Nat.le_trans (Nat.le_max_right _ _) lower, sx⟩
    exact off u v (hu.trans hv.symm)

/-- A list of rays covers no point of `s` precisely when each ray is disjoint from it. -/
def separated (xs : List Ray) (s : Ray) : Bool := xs.all (fun r => separate r s)

theorem separated_iff (xs : List Ray) (s : Ray) :
    separated xs s = true ↔ ∀ v, ¬Covers xs (atN s v) := by
  rw [separated, List.all_eq_true]
  constructor
  · rintro h v ⟨r, mem, u, meet⟩
    exact (separate_iff r s).mp (h r mem) u v meet
  · intro h r mem
    exact (separate_iff r s).mpr (fun u v meet => h v ⟨r, mem, u, meet⟩)

end CollatzConjecture.Row314Selected

namespace CollatzConjecture.Row314Selected

open Row314CompFiveData (header)
open Row314CompFiveGraph (book Used)
open Row314EnvelopeFootprintBatch (Node)
open Row314EnvelopePaths (Claim Edge)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

private def headerMatches (d : Claim) (j : ℕ) : Bool :=
  match header j with
  | none => false
  | some found => decide (found.form = d.form ∧ found.fee = d.fee)

private theorem header_matches_iff {d : Claim} {j : ℕ} :
    headerMatches d j = true ↔ header j = some d := by
  cases found : header j with
  | none => simp [headerMatches, found]
  | some actual =>
    simp only [headerMatches, found, decide_eq_true_eq, Option.some.injEq]
    cases actual
    cases d
    simp

private def edgeRays (go : ℕ → Ray → List Ray) (n : Node) (r : Ray) (e : Edge) : List Ray :=
  match e.prior with
  | none => [push e.gate.form.constant e.gate.form.slope r]
  | some k =>
    match (n.claims header)[k]? with
    | none => []
    | some d =>
      (n.deps.filter (headerMatches d)).flatMap fun j =>
        go j (push (offset d.form e.gate.form) (stride d.form e.gate.form) r)

/-- Enumerate the physical donor rays of a graph node across an affine input ray. -/
def rays : ℕ → ℕ → Ray → List Ray
  | 0, _, _ => []
  | fuel + 1, i, r =>
    match book.get i with
    | none => []
    | some n => n.edges.flatMap (edgeRays (rays fuel) n r)

private theorem covers_flatMap {α : Type} {xs : List α} {f : α → List Ray} {c : ℕ} :
    Covers (xs.flatMap f) c ↔ ∃ a ∈ xs, Covers (f a) c := by
  constructor
  · rintro ⟨q, mem, u, eq⟩
    obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp mem
    exact ⟨a, ha, q, hq, u, eq⟩
  · rintro ⟨a, ha, q, hq, u, eq⟩
    exact ⟨q, List.mem_flatMap.mpr ⟨a, ha, hq⟩, u, eq⟩

private theorem earlier {i j : ℕ} {n : Node} (hit : book.get i = some n)
    (mem : j ∈ n.deps) : j < i := by
  have status := List.all_eq_true.mp (book.valid i n hit).2.1 j mem
  have bound := of_decide_eq_true (Bool.and_eq_true_iff.mp status).1
  simpa only [Nat.zero_add] using bound

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem rays_exact {fuel i : ℕ} (h : i < fuel) (r : Ray) (c : ℕ) :
    Covers (rays fuel i r) c ↔ ∃ u, Used i (atN r u) c := by
  induction fuel generalizing i r with
  | zero => omega
  | succ fuel ih =>
    cases hit : book.get i with
    | none =>
      rw [rays, hit]
      constructor
      · simp [Covers]
      · rintro ⟨_, used⟩
        cases used with
        | primitive found => simp [hit] at found
        | via found => simp [hit] at found
    | some n =>
      rw [rays, hit, covers_flatMap]
      constructor
      · rintro ⟨e, mem, used⟩
        cases ref : e.prior with
        | none =>
          simp only [edgeRays, ref] at used
          obtain ⟨q, hq, u, eq⟩ := used
          have same := List.mem_singleton.mp hq
          subst q
          rw [at_push] at eq
          exact ⟨u, eq ▸ .primitive hit mem ref⟩
        | some k =>
          cases dep : (n.claims header)[k]? with
          | none => simp [edgeRays, ref, dep, Covers] at used
          | some d =>
            simp only [edgeRays, ref, dep, covers_flatMap] at used
            obtain ⟨j, inFilter, sub⟩ := used
            obtain ⟨member, matchHit⟩ := List.mem_filter.mp inFilter
            have bound : j < fuel := by have := earlier hit member; omega
            obtain ⟨u, done⟩ := (ih bound _).mp sub
            rw [at_push] at done
            exact ⟨u, .via hit mem ref dep member (header_matches_iff.mp matchHit) done⟩
      · rintro ⟨u, used⟩
        cases used with
        | @primitive _ _ node e found mem bare =>
          have same : node = n := Option.some.inj (found.symm.trans hit)
          subst node
          refine ⟨e, mem, push e.gate.form.constant e.gate.form.slope r, ?_, u, ?_⟩
          · simp [edgeRays, bare]
          · exact at_push _ _ _ _
        | @via _ _ node e k d j _ found mem ref dep member index below =>
          have same : node = n := Option.some.inj (found.symm.trans hit)
          subst node
          have bound : j < fuel := by have := earlier hit member; omega
          refine ⟨e, mem, ?_⟩
          simp only [edgeRays, ref, dep, covers_flatMap]
          refine ⟨j, List.mem_filter.mpr ⟨member, header_matches_iff.mpr index⟩, ?_⟩
          apply (ih bound _).mpr
          exact ⟨u, by rw [at_push]; exact below⟩

end CollatzConjecture.Row314Selected

namespace CollatzConjecture.Row314Selected

open Row314CompFiveLocate Row314CompFiveSelector

open private prior0 tree0 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices0 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan0 : Walk :=
  traceTree Row314CompFiveData.header prior0
    #[] tree0 root0

theorem correct0 : Correct take0 plan0 :=
  trace_correct Row314CompFiveData.header prior0
    (show Aligned choices0
      #[] from
      nil_aligned)
    tree0 root0

open private prior1 tree1 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices1 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan1 : Walk :=
  traceTree Row314CompFiveData.header prior1
    #[] tree1 root1

theorem correct1 : Correct take1 plan1 :=
  trace_correct Row314CompFiveData.header prior1
    (show Aligned choices1
      #[] from
      nil_aligned)
    tree1 root1

open private prior2 tree2 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices2 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan2 : Walk :=
  traceTree Row314CompFiveData.header prior2
    (#[].push plan0) tree2 root2

theorem correct2 : Correct take2 plan2 :=
  trace_correct Row314CompFiveData.header prior2
    (show Aligned choices2
      (#[].push plan0) from
      (push_aligned nil_aligned correct0))
    tree2 root2

open private prior3 tree3 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices3 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan3 : Walk :=
  traceTree Row314CompFiveData.header prior3
    #[] tree3 root3

theorem correct3 : Correct take3 plan3 :=
  trace_correct Row314CompFiveData.header prior3
    (show Aligned choices3
      #[] from
      nil_aligned)
    tree3 root3

open private prior4 tree4 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices4 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan4 : Walk :=
  traceTree Row314CompFiveData.header prior4
    #[] tree4 root4

theorem correct4 : Correct take4 plan4 :=
  trace_correct Row314CompFiveData.header prior4
    (show Aligned choices4
      #[] from
      nil_aligned)
    tree4 root4

open private prior5 tree5 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices5 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan5 : Walk :=
  traceTree Row314CompFiveData.header prior5
    #[] tree5 root5

theorem correct5 : Correct take5 plan5 :=
  trace_correct Row314CompFiveData.header prior5
    (show Aligned choices5
      #[] from
      nil_aligned)
    tree5 root5

open private prior6 tree6 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices6 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan6 : Walk :=
  traceTree Row314CompFiveData.header prior6
    #[] tree6 root6

theorem correct6 : Correct take6 plan6 :=
  trace_correct Row314CompFiveData.header prior6
    (show Aligned choices6
      #[] from
      nil_aligned)
    tree6 root6

open private prior7 tree7 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices7 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan7 : Walk :=
  traceTree Row314CompFiveData.header prior7
    #[] tree7 root7

theorem correct7 : Correct take7 plan7 :=
  trace_correct Row314CompFiveData.header prior7
    (show Aligned choices7
      #[] from
      nil_aligned)
    tree7 root7

open private prior8 tree8 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices8 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan8 : Walk :=
  traceTree Row314CompFiveData.header prior8
    (#[].push plan7) tree8 root8

theorem correct8 : Correct take8 plan8 :=
  trace_correct Row314CompFiveData.header prior8
    (show Aligned choices8
      (#[].push plan7) from
      (push_aligned nil_aligned correct7))
    tree8 root8

open private prior9 tree9 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices9 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan9 : Walk :=
  traceTree Row314CompFiveData.header prior9
    (#[].push plan4) tree9 root9

theorem correct9 : Correct take9 plan9 :=
  trace_correct Row314CompFiveData.header prior9
    (show Aligned choices9
      (#[].push plan4) from
      (push_aligned nil_aligned correct4))
    tree9 root9

open private prior10 tree10 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices10 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan10 : Walk :=
  traceTree Row314CompFiveData.header prior10
    (#[].push plan8) tree10 root10

theorem correct10 : Correct take10 plan10 :=
  trace_correct Row314CompFiveData.header prior10
    (show Aligned choices10
      (#[].push plan8) from
      (push_aligned nil_aligned correct8))
    tree10 root10

open private prior11 tree11 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices11 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan11 : Walk :=
  traceTree Row314CompFiveData.header prior11
    #[] tree11 root11

theorem correct11 : Correct take11 plan11 :=
  trace_correct Row314CompFiveData.header prior11
    (show Aligned choices11
      #[] from
      nil_aligned)
    tree11 root11

open private prior12 tree12 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices12 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan12 : Walk :=
  traceTree Row314CompFiveData.header prior12
    #[] tree12 root12

theorem correct12 : Correct take12 plan12 :=
  trace_correct Row314CompFiveData.header prior12
    (show Aligned choices12
      #[] from
      nil_aligned)
    tree12 root12

open private prior13 tree13 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices13 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan13 : Walk :=
  traceTree Row314CompFiveData.header prior13
    #[] tree13 root13

theorem correct13 : Correct take13 plan13 :=
  trace_correct Row314CompFiveData.header prior13
    (show Aligned choices13
      #[] from
      nil_aligned)
    tree13 root13

open private prior14 tree14 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices14 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan14 : Walk :=
  traceTree Row314CompFiveData.header prior14
    #[] tree14 root14

theorem correct14 : Correct take14 plan14 :=
  trace_correct Row314CompFiveData.header prior14
    (show Aligned choices14
      #[] from
      nil_aligned)
    tree14 root14

open private prior15 tree15 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices15 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan15 : Walk :=
  traceTree Row314CompFiveData.header prior15
    (#[].push plan13) tree15 root15

theorem correct15 : Correct take15 plan15 :=
  trace_correct Row314CompFiveData.header prior15
    (show Aligned choices15
      (#[].push plan13) from
      (push_aligned nil_aligned correct13))
    tree15 root15

open private prior16 tree16 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices16 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan16 : Walk :=
  traceTree Row314CompFiveData.header prior16
    #[] tree16 root16

theorem correct16 : Correct take16 plan16 :=
  trace_correct Row314CompFiveData.header prior16
    (show Aligned choices16
      #[] from
      nil_aligned)
    tree16 root16

open private prior17 tree17 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices17 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan17 : Walk :=
  traceTree Row314CompFiveData.header prior17
    #[] tree17 root17

theorem correct17 : Correct take17 plan17 :=
  trace_correct Row314CompFiveData.header prior17
    (show Aligned choices17
      #[] from
      nil_aligned)
    tree17 root17

open private prior18 tree18 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices18 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan18 : Walk :=
  traceTree Row314CompFiveData.header prior18
    (#[].push plan17) tree18 root18

theorem correct18 : Correct take18 plan18 :=
  trace_correct Row314CompFiveData.header prior18
    (show Aligned choices18
      (#[].push plan17) from
      (push_aligned nil_aligned correct17))
    tree18 root18

open private prior19 tree19 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices19 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan19 : Walk :=
  traceTree Row314CompFiveData.header prior19
    #[] tree19 root19

theorem correct19 : Correct take19 plan19 :=
  trace_correct Row314CompFiveData.header prior19
    (show Aligned choices19
      #[] from
      nil_aligned)
    tree19 root19

open private prior20 tree20 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices20 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan20 : Walk :=
  traceTree Row314CompFiveData.header prior20
    #[] tree20 root20

theorem correct20 : Correct take20 plan20 :=
  trace_correct Row314CompFiveData.header prior20
    (show Aligned choices20
      #[] from
      nil_aligned)
    tree20 root20

open private prior21 tree21 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices21 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan21 : Walk :=
  traceTree Row314CompFiveData.header prior21
    #[] tree21 root21

theorem correct21 : Correct take21 plan21 :=
  trace_correct Row314CompFiveData.header prior21
    (show Aligned choices21
      #[] from
      nil_aligned)
    tree21 root21

open private prior22 tree22 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices22 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan22 : Walk :=
  traceTree Row314CompFiveData.header prior22
    #[] tree22 root22

theorem correct22 : Correct take22 plan22 :=
  trace_correct Row314CompFiveData.header prior22
    (show Aligned choices22
      #[] from
      nil_aligned)
    tree22 root22

open private prior23 tree23 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices23 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan23 : Walk :=
  traceTree Row314CompFiveData.header prior23
    (#[].push plan22) tree23 root23

theorem correct23 : Correct take23 plan23 :=
  trace_correct Row314CompFiveData.header prior23
    (show Aligned choices23
      (#[].push plan22) from
      (push_aligned nil_aligned correct22))
    tree23 root23

open private prior24 tree24 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices24 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan24 : Walk :=
  traceTree Row314CompFiveData.header prior24
    (((#[].push plan16).push plan18).push plan19) tree24 root24

theorem correct24 : Correct take24 plan24 :=
  trace_correct Row314CompFiveData.header prior24
    (show Aligned choices24
      (((#[].push plan16).push plan18).push plan19) from
      (push_aligned (push_aligned (push_aligned nil_aligned correct16) correct18) correct19))
    tree24 root24

open private prior25 tree25 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices25 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan25 : Walk :=
  traceTree Row314CompFiveData.header prior25
    ((((#[].push plan11).push plan12).push plan15).push plan14) tree25 root25

theorem correct25 : Correct take25 plan25 :=
  trace_correct Row314CompFiveData.header prior25
    (show Aligned choices25
      ((((#[].push plan11).push plan12).push plan15).push plan14) from
      (push_aligned (push_aligned (push_aligned (push_aligned nil_aligned correct11) correct12) correct15) correct14))
    tree25 root25

open private prior26 tree26 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices26 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan26 : Walk :=
  traceTree Row314CompFiveData.header prior26
    ((((#[].push plan9).push plan6).push plan5).push plan10) tree26 root26

theorem correct26 : Correct take26 plan26 :=
  trace_correct Row314CompFiveData.header prior26
    (show Aligned choices26
      ((((#[].push plan9).push plan6).push plan5).push plan10) from
      (push_aligned (push_aligned (push_aligned (push_aligned nil_aligned correct9) correct6) correct5) correct10))
    tree26 root26

open private prior27 tree27 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices27 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

def plan27 : Walk :=
  traceTree Row314CompFiveData.header prior27
    #[] tree27 root27

theorem correct27 : Correct take27 plan27 :=
  trace_correct Row314CompFiveData.header prior27
    (show Aligned choices27
      #[] from
      nil_aligned)
    tree27 root27

open private prior28 tree28 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices28 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1

def plan28 : Walk :=
  traceTree Row314CompFiveData.header prior28
    #[] tree28 root28

theorem correct28 : Correct take28 plan28 :=
  trace_correct Row314CompFiveData.header prior28
    (show Aligned choices28
      #[] from
      nil_aligned)
    tree28 root28

open private prior29 tree29 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices29 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1

def plan29 : Walk :=
  traceTree Row314CompFiveData.header prior29
    #[] tree29 root29

theorem correct29 : Correct take29 plan29 :=
  trace_correct Row314CompFiveData.header prior29
    (show Aligned choices29
      #[] from
      nil_aligned)
    tree29 root29

open private prior30 tree30 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices30 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1

def plan30 : Walk :=
  traceTree Row314CompFiveData.header prior30
    (#[].push plan27) tree30 root30

theorem correct30 : Correct take30 plan30 :=
  trace_correct Row314CompFiveData.header prior30
    (show Aligned choices30
      (#[].push plan27) from
      (push_aligned nil_aligned correct27))
    tree30 root30

open private prior31 tree31 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices31 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1

def plan31 : Walk :=
  traceTree Row314CompFiveData.header prior31
    #[] tree31 root31

theorem correct31 : Correct take31 plan31 :=
  trace_correct Row314CompFiveData.header prior31
    (show Aligned choices31
      #[] from
      nil_aligned)
    tree31 root31

open private prior32 tree32 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices32 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1

def plan32 : Walk :=
  traceTree Row314CompFiveData.header prior32
    #[] tree32 root32

theorem correct32 : Correct take32 plan32 :=
  trace_correct Row314CompFiveData.header prior32
    (show Aligned choices32
      #[] from
      nil_aligned)
    tree32 root32

open private prior33 tree33 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices33 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1

def plan33 : Walk :=
  traceTree Row314CompFiveData.header prior33
    #[] tree33 root33

theorem correct33 : Correct take33 plan33 :=
  trace_correct Row314CompFiveData.header prior33
    (show Aligned choices33
      #[] from
      nil_aligned)
    tree33 root33

open private prior34 tree34 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices34 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1

def plan34 : Walk :=
  traceTree Row314CompFiveData.header prior34
    #[] tree34 root34

theorem correct34 : Correct take34 plan34 :=
  trace_correct Row314CompFiveData.header prior34
    (show Aligned choices34
      #[] from
      nil_aligned)
    tree34 root34

open private prior35 tree35 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices35 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1

def plan35 : Walk :=
  traceTree Row314CompFiveData.header prior35
    #[] tree35 root35

theorem correct35 : Correct take35 plan35 :=
  trace_correct Row314CompFiveData.header prior35
    (show Aligned choices35
      #[] from
      nil_aligned)
    tree35 root35

open private prior36 tree36 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices36 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1

def plan36 : Walk :=
  traceTree Row314CompFiveData.header prior36
    #[] tree36 root36

theorem correct36 : Correct take36 plan36 :=
  trace_correct Row314CompFiveData.header prior36
    (show Aligned choices36
      #[] from
      nil_aligned)
    tree36 root36

open private prior37 tree37 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices37 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1

def plan37 : Walk :=
  traceTree Row314CompFiveData.header prior37
    (#[].push plan36) tree37 root37

theorem correct37 : Correct take37 plan37 :=
  trace_correct Row314CompFiveData.header prior37
    (show Aligned choices37
      (#[].push plan36) from
      (push_aligned nil_aligned correct36))
    tree37 root37

open private prior38 tree38 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices38 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1

def plan38 : Walk :=
  traceTree Row314CompFiveData.header prior38
    (#[].push plan32) tree38 root38

theorem correct38 : Correct take38 plan38 :=
  trace_correct Row314CompFiveData.header prior38
    (show Aligned choices38
      (#[].push plan32) from
      (push_aligned nil_aligned correct32))
    tree38 root38

open private prior39 tree39 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices39 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1

def plan39 : Walk :=
  traceTree Row314CompFiveData.header prior39
    #[] tree39 root39

theorem correct39 : Correct take39 plan39 :=
  trace_correct Row314CompFiveData.header prior39
    (show Aligned choices39
      #[] from
      nil_aligned)
    tree39 root39

open private prior40 tree40 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices40 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1

def plan40 : Walk :=
  traceTree Row314CompFiveData.header prior40
    #[] tree40 root40

theorem correct40 : Correct take40 plan40 :=
  trace_correct Row314CompFiveData.header prior40
    (show Aligned choices40
      #[] from
      nil_aligned)
    tree40 root40

open private prior41 tree41 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices41 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1

def plan41 : Walk :=
  traceTree Row314CompFiveData.header prior41
    (#[].push plan39) tree41 root41

theorem correct41 : Correct take41 plan41 :=
  trace_correct Row314CompFiveData.header prior41
    (show Aligned choices41
      (#[].push plan39) from
      (push_aligned nil_aligned correct39))
    tree41 root41

open private prior42 tree42 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices42 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1

def plan42 : Walk :=
  traceTree Row314CompFiveData.header prior42
    ((#[].push plan41).push plan40) tree42 root42

theorem correct42 : Correct take42 plan42 :=
  trace_correct Row314CompFiveData.header prior42
    (show Aligned choices42
      ((#[].push plan41).push plan40) from
      (push_aligned (push_aligned nil_aligned correct41) correct40))
    tree42 root42

open private prior43 tree43 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices43 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1

def plan43 : Walk :=
  traceTree Row314CompFiveData.header prior43
    ((((#[].push plan30).push plan31).push plan28).push plan29) tree43 root43

theorem correct43 : Correct take43 plan43 :=
  trace_correct Row314CompFiveData.header prior43
    (show Aligned choices43
      ((((#[].push plan30).push plan31).push plan28).push plan29) from
      (push_aligned (push_aligned (push_aligned (push_aligned nil_aligned correct30) correct31) correct28) correct29))
    tree43 root43

open private prior44 tree44 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices44 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1

def plan44 : Walk :=
  traceTree Row314CompFiveData.header prior44
    (((#[].push plan2).push plan1).push plan3) tree44 root44

theorem correct44 : Correct take44 plan44 :=
  trace_correct Row314CompFiveData.header prior44
    (show Aligned choices44
      (((#[].push plan2).push plan1).push plan3) from
      (push_aligned (push_aligned (push_aligned nil_aligned correct2) correct1) correct3))
    tree44 root44

open private prior45 tree45 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices45 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1

def plan45 : Walk :=
  traceTree Row314CompFiveData.header prior45
    (((((((#[].push plan43).push plan38).push plan33).push plan35).push plan34).push plan37).push plan42) tree45 root45

theorem correct45 : Correct take45 plan45 :=
  trace_correct Row314CompFiveData.header prior45
    (show Aligned choices45
      (((((((#[].push plan43).push plan38).push plan33).push plan35).push plan34).push plan37).push plan42) from
      (push_aligned (push_aligned (push_aligned (push_aligned (push_aligned (push_aligned (push_aligned nil_aligned correct43) correct38) correct33) correct35) correct34) correct37) correct42))
    tree45 root45

open private prior46 tree46 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices46 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1

def plan46 : Walk :=
  traceTree Row314CompFiveData.header prior46
    ((((((((#[].push plan44).push plan26).push plan25).push plan24).push plan21).push plan20).push plan23).push plan45) tree46 root46

theorem correct46 : Correct take46 plan46 :=
  trace_correct Row314CompFiveData.header prior46
    (show Aligned choices46
      ((((((((#[].push plan44).push plan26).push plan25).push plan24).push plan21).push plan20).push plan23).push plan45) from
      (push_aligned (push_aligned (push_aligned (push_aligned (push_aligned (push_aligned (push_aligned (push_aligned nil_aligned correct44) correct26) correct25) correct24) correct21) correct20) correct23) correct45))
    tree46 root46

end CollatzConjecture.Row314Selected

namespace CollatzConjecture.Row314Selected

open Row314EnvelopeLocate (Contact)
open Row314CompFiveLocate (pick)
open Row314CompFiveGraph (Used)
open Row314BatchPointed (Discounted)

/-- Terminal rays for precisely the selected parameters of B = 2098 + 2304*t,
where t itself ranges along seed. Fuel is sufficient by strict index descent. -/
def envelope (seed : Ray) : List Ray :=
  (plan46 seed).flatMap fun p => rays (p.1+1) p.1 p.2

def SelectedAt (t c : ℕ) : Prop :=
  ∃ z, pick t = some z ∧ Used z.index z.parameter c

/-- Every emitted point has a genuine selected origin and conversely. -/
theorem envelope_exact (seed : Ray) (c : ℕ) :
    Covers (envelope seed) c ↔ ∃ u, SelectedAt (atN seed u) c := by
  have locator : Correct pick plan46 := correct46
  rw [envelope, covers_flatMap]
  constructor
  · rintro ⟨⟨i,r⟩,mem,hit⟩
    obtain ⟨v,used⟩ := (rays_exact (Nat.lt_succ_self i) r c).mp hit
    obtain ⟨u,z,chosen,hidx,hparam⟩ :=
      (locator seed i (atN r v)).mp ⟨r,mem,v,rfl⟩
    exact ⟨u,z,chosen,by rw [hidx,hparam]; exact used⟩
  · rintro ⟨u,z,chosen,used⟩
    obtain ⟨r,mem,v,hparam⟩ :=
      (locator seed z.index z.parameter).mpr ⟨u,z,chosen,rfl,rfl⟩
    refine ⟨(z.index,r),mem,(rays_exact (Nat.lt_succ_self z.index) r c).mpr ?_⟩
    exact ⟨v,by rw [hparam]; exact used⟩

theorem possible_exact (c : ℕ) :
    possible (envelope (0,1)) c = true ↔ ∃ t, SelectedAt t c := by
  rw [possible_iff, envelope_exact]
  simp only [atN, Nat.one_mul, Nat.zero_add]

theorem separated_exact (r : Ray) :
    separated (envelope (0,1)) r = true ↔ ∀ v t, ¬SelectedAt t (atN r v) := by
  rw [separated_iff]
  simp only [envelope_exact, atN, Nat.one_mul, Nat.zero_add, not_exists]

/-- We only drop conditions in this direction. A selected terminal need
not witness the residual, guard and stock comparison in Costly. -/
theorem discounted_possible {c : ℕ} (marked : Discounted c) :
    possible (envelope (0,1)) c = true := by
  obtain ⟨_,h,_,_,_,⟨z,picked,used,_⟩,_⟩ := marked
  exact (possible_exact c).mpr ⟨h/8,z,picked,used⟩

theorem discounted_mem {c : ℕ} (marked : Discounted c) :
    Covers (envelope (0,1)) c :=
  (possible_iff _ _).mp (discounted_possible marked)

theorem unmarked_point {c : ℕ} (ok : possible (envelope (0,1)) c = false) :
    ¬Discounted c := fun marked => Bool.noConfusion (ok.symm.trans (discounted_possible marked))

theorem unmarked {r : Ray} (ok : separated (envelope (0,1)) r = true) (v : ℕ) :
    ¬Discounted (atN r v) :=
  fun marked => (separated_iff _ _).mp ok v (discounted_mem marked)

/-- Direct query in the height-one parameter q, without a global phase assumption. -/
def h1Separated (q : Ray) : Bool := separated (envelope (0,1)) (push 82 576 q)

theorem h1_unmarked {q : Ray} (ok : h1Separated q = true) (u : ℕ) :
    ¬Discounted (82 + 576*atN q u) := by
  rw [← at_push]
  exact unmarked ok u

#print axioms envelope_exact
#print axioms discounted_mem
#print axioms unmarked
end CollatzConjecture.Row314Selected
