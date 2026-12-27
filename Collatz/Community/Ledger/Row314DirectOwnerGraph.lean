import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Row314CompFiveGraph

/-!
Raw companion-five certificate for direct Shield images 8, 11, 28 and 30.
Following @kelvinleung's paired source test (n-10cfef8a8b), we keep the
original parameter. The segment construction follows Row314GraphModularAvoid
and the chunk strategy used in @thomasholloway's Row314DirectPrimitiveSites.
Here the invariant tracks the actual affine form and tests every rebase,
including possible duplicate header matches.
-/

namespace CollatzConjecture.Row314DirectTerminalChecker

open Row314CheckedSegments (Segment ofList append)
open Row314EnvelopeFootprintBatch (Header Node)
open Row314EnvelopePaths (Edge)
open Row314AffineTerminals (Terminal)
open Row314GraphModularAvoid (In disjoint disjoint_sound)
open ThreeHeightSixGateCertificates (value)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

abbrev Ray := ℕ × ℕ

def reject (targets : List Ray) (a d : ℕ) : Bool := targets.all (disjoint a d)

private theorem rejects {targets : List Ray} {a d : ℕ} (ok : reject targets a d = true)
    (u : ℕ) : ¬∃ r ∈ targets, In r (a+d*u) := by
  rintro ⟨r, mem, hit⟩
  exact disjoint_sound (List.all_eq_true.mp ok r mem) u hit

/-- Direct contacts must be retained in the table. For a dependency, check
that each retained child form misses at the actual rebased parameter. -/
def checkEdge (header : Header) (targets : List Ray) (table : ℕ → List Ray) (i : ℕ)
    (n : Node) (e : Edge) : Bool :=
  match e.prior with
  | none => decide ((e.gate.form.constant, e.gate.form.slope) ∈ table i) ||
      reject targets e.gate.form.constant e.gate.form.slope
  | some k =>
    if n.deps.all (fun j => (table j).isEmpty) then true else
      match (n.claims header)[k]? with
      | none => false
      | some d => n.deps.all fun j =>
        match header j with
        | none => true
        | some q =>
          if q.form = d.form ∧ q.fee = d.fee then
            (table j).all fun f => reject targets
              (f.1+f.2*offset d.form e.gate.form) (f.2*stride d.form e.gate.form)
          else true

def node (header : Header) (targets : List Ray) (table : ℕ → List Ray) (i : ℕ)
    (n : Node) : Bool := n.edges.all (checkEdge header targets table i n)

/-- Induction on a terminal witness preserves the original node parameter.
Every target contact therefore comes from one retained form at its root. -/
theorem covered {graph : ℕ → Option Node} {header : Header} {targets : List Ray}
    {table : ℕ → List Ray}
    (checks : ∀ i n, graph i = some n → node header targets table i n = true)
    {i u c : ℕ} (terminal : Terminal graph header i u c)
    (hit : ∃ r ∈ targets, In r c) : ∃ f ∈ table i, c = f.1+f.2*u := by
  induction terminal with
  | primitive found mem bare =>
    have ok := List.all_eq_true.mp (checks _ _ found) _ mem
    simp only [checkEdge, bare] at ok
    rcases Bool.or_eq_true_iff.mp ok with kept | skipped
    · exact ⟨_, of_decide_eq_true kept, rfl⟩
    · exact (rejects skipped _ hit).elim
  | via found mem ref dep member index _ ih =>
    obtain ⟨f, fMem, equal⟩ := ih hit
    have ok := List.all_eq_true.mp (checks _ _ found) _ mem
    simp only [checkEdge, ref] at ok
    split at ok
    · rename_i empty
      have noEntry := List.isEmpty_iff.mp (List.all_eq_true.mp empty _ member)
      simp [noEntry] at fMem
    · simp only [dep] at ok
      have verified := List.all_eq_true.mp ok _ member
      simp only [index, eq_self, true_and, ite_true] at verified
      have skip := List.all_eq_true.mp verified f fMem
      rw [equal, Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc] at hit
      exact (rejects skip _ hit).elim

def checkList (header : Header) (targets : List Ray) (table : ℕ → List Ray) :
    ℕ → List Node → Bool
  | _, [] => true
  | start, n::ns => node header targets table start n && checkList header targets table (start+1) ns

def Checks {header : Header} {start count : ℕ} (segment : Segment header start count)
    (targets : List Ray) (table : ℕ → List Ray) : Prop :=
  ∀ k n, segment.get k = some n → node header targets table (start+k) n = true

private theorem get_checked {header : Header} {targets : List Ray} {table : ℕ → List Ray}
    {start : ℕ} {ns : List Node} (audit : checkList header targets table start ns = true)
    {k : ℕ} {n : Node} (found : ns[k]? = some n) : node header targets table (start+k) n = true := by
  induction ns generalizing start k with
  | nil => simp at found
  | cons a rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp audit
    cases k with
    | zero =>
      have eq : a = n := Option.some.inj found
      simpa only [Nat.add_zero, eq] using head
    | succ k =>
      have later := ih tail (show rest[k]? = some n from found)
      simpa only [Nat.add_assoc, Nat.add_comm 1 k] using later

theorem ofList_checks {header : Header} {start : ℕ} {ns : List Node}
    {targets : List Ray} {table : ℕ → List Ray}
    {valid : Row314EnvelopeFootprintBatch.check header start ns = true}
    (audit : checkList header targets table start ns = true) :
    Checks (ofList valid) targets table := by
  intro k n found
  exact get_checked audit (show ns[k]? = some n from found)

theorem append_checks {header : Header} {start a b : ℕ} {targets : List Ray}
    {table : ℕ → List Ray} {left : Segment header start a}
    {right : Segment header (start+a) b}
    (lo : Checks left targets table) (hi : Checks right targets table) :
    Checks (append left right) targets table := by
  intro k n found
  change (if k < a then left.get k else right.get (k-a)) = some n at found
  split at found
  · exact lo _ _ found
  · have eq : start+a+(k-a) = start+k := by omega
    exact eq ▸ hi _ _ found

theorem segment_covered {header : Header} {count : ℕ} {targets : List Ray}
    {table : ℕ → List Ray} {segment : Segment header 0 count}
    (checks : Checks segment targets table) {i u c : ℕ}
    (terminal : Terminal segment.get header i u c)
    (hit : ∃ r ∈ targets, In r c) : ∃ f ∈ table i, c = f.1+f.2*u := by
  apply covered (graph := segment.get) (header := header) (targets := targets) _ terminal hit
  intro j n found
  simpa only [Nat.zero_add] using checks j n found

end CollatzConjecture.Row314DirectTerminalChecker

namespace CollatzConjecture.Row314DirectOwnerGraph
open Row314CompFiveData
open Row314CompFiveGraph
open Row314DirectTerminalChecker (Ray Checks ofList_checks append_checks segment_covered)
open Row314GraphModularAvoid (In)
open Row314CheckedSegments (append ofList)
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048

def targets : List Ray := [(94931992018, 77309411328),(161728380370, 154618822656),(2399057815186, 1391569403904),(6005282197906, 4696546738176)]

structure Site where
  idx : ℕ
  form : Ray
  seeds : List Ray

/-- A superset before selection. Seeds are checked separately at the owner. -/
def sites : List Site := [
  ⟨192,(5546386, 8957952),[(146097, 524288)]⟩,
  ⟨412,(173349586, 612220032),[(14591734, 67108864), (123692790, 134217728)]⟩,
  ⟨780,(44010804178, 66119763456),[(1726599, 16777216), (14542983, 33554432)]⟩,
  ⟨1060,(163023058, 204073344),[(11627182, 67108864), (3386030, 134217728)]⟩,
  ⟨1457,(274445650, 612220032),[(26161753, 67108864), (1045081, 134217728)]⟩,
  ⟨1462,(1453536082, 1836660096),[(34404223, 67108864), (93140863, 134217728)]⟩,
  ⟨1737,(4138642, 31850496),[(119013, 131072)]⟩,
  ⟨1738,(25372306, 31850496),[(31631, 131072)]⟩,
  ⟨1972,(298450, 995328),[(17705, 2097152), (628521, 4194304)]⟩,
  ⟨1974,(630226, 995328),[(1415806, 2097152), (2026622, 4194304)]⟩,
  ⟨2200,(506347858, 612220032),[(27312769, 67108864), (69304961, 134217728)]⟩,
  ⟨2640,(9072508114, 16529940864),[(29323350, 67108864), (13480022, 134217728)]⟩,
  ⟨2643,(141031378, 612220032),[(17923052, 67108864), (59915244, 134217728)]⟩,
  ⟨2734,(234406738, 612220032),[(40421981, 67108864), (15305309, 134217728)]⟩,
  ⟨2745,(710306002, 1224440064),[(21227837, 33554432), (42223933, 67108864)]⟩,
  ⟨2796,(111794770, 204073344),[(22950077, 67108864), (81817789, 134217728)]⟩,
  ⟨2854,(617392594, 816293376),[(1973070, 16777216), (16689998, 33554432)]⟩,
  ⟨2864,(11329205842, 16529940864),[(63131461, 67108864), (47288133, 134217728)]⟩,
  ⟨2887,(42174386002, 49589822592),[(41512053, 67108864), (58600565, 134217728)]⟩,
  ⟨2995,(489708370, 612220032),[(14278061, 67108864), (123379117, 134217728)]⟩,
  ⟨2998,(1862084242, 24461180928),[(98, 512)]⟩,
  ⟨3921,(47697490, 204073344),[(26289477, 67108864), (18048325, 134217728)]⟩,
  ⟨3993,(35524306, 136048896),[(27923231, 33554432), (49115935, 67108864)]⟩,
  ⟨4429,(2078211538, 2176782336),[(229508, 2097152), (3651204, 4194304)]⟩,
  ⟨4430,(18766876114, 19591041024),[(802223, 2097152), (2114479, 4194304)]⟩,
  ⟨4431,(51418611154, 58773123072),[(500424, 2097152), (238792, 4194304)]⟩,
  ⟨4432,(31827570130, 58773123072),[(1199475, 2097152), (3034995, 4194304)]⟩,
  ⟨4433,(12236529106, 58773123072),[(1898526, 2097152), (1636894, 4194304)]⟩,
  ⟨4434,(44888264146, 58773123072),[(733441, 2097152), (2568961, 4194304)]⟩,
  ⟨4435,(25297223122, 58773123072),[(1432492, 2097152), (1170860, 4194304)]⟩,
  ⟨4436,(5706182098, 58773123072),[(34391, 2097152), (3967063, 4194304)]⟩,
  ⟨4437,(3529399762, 6530347008),[(1008570, 2097152), (751034, 4194304)]⟩,
  ⟨4438,(1352617426, 6530347008),[(1707621, 2097152), (3547237, 4194304)]⟩,
  ⟨4439,(4980587986, 6530347008),[(542536, 2097152), (285000, 4194304)]⟩,
  ⟨4440,(15864499666, 19591041024),[(1811963, 2097152), (1027067, 4194304)]⟩,
  ⟨4441,(9334152658, 19591041024),[(413862, 2097152), (3823270, 4194304)]⟩,
  ⟨4442,(2803805650, 19591041024),[(1112913, 2097152), (2425169, 4194304)]⟩,
  ⟨4443,(13687717330, 19591041024),[(2044980, 2097152), (3357236, 4194304)]⟩,
  ⟨4444,(7157370322, 19591041024),[(646879, 2097152), (1959135, 4194304)]⟩,
  ⟨4445,(627023314, 19591041024),[(1345930, 2097152), (561034, 4194304)]⟩,
  ⟨4778,(4932675154, 5509980288),[(55340143, 67108864), (7810159, 134217728)]⟩,
  ⟨4816,(157330, 1327104),[(759163, 1048576)]⟩]

private def slot : ℕ → Option ℕ
  | 192 => some 0
  | 412 => some 1
  | 780 => some 2
  | 1060 => some 3
  | 1457 => some 4
  | 1462 => some 5
  | 1737 => some 6
  | 1738 => some 7
  | 1972 => some 8
  | 1974 => some 9
  | 2200 => some 10
  | 2640 => some 11
  | 2643 => some 12
  | 2734 => some 13
  | 2745 => some 14
  | 2796 => some 15
  | 2854 => some 16
  | 2864 => some 17
  | 2887 => some 18
  | 2995 => some 19
  | 2998 => some 20
  | 3921 => some 21
  | 3993 => some 22
  | 4429 => some 23
  | 4430 => some 24
  | 4431 => some 25
  | 4432 => some 26
  | 4433 => some 27
  | 4434 => some 28
  | 4435 => some 29
  | 4436 => some 30
  | 4437 => some 31
  | 4438 => some 32
  | 4439 => some 33
  | 4440 => some 34
  | 4441 => some 35
  | 4442 => some 36
  | 4443 => some 37
  | 4444 => some 38
  | 4445 => some 39
  | 4778 => some 40
  | 4816 => some 41
  | _ => none

def table (i : ℕ) : List Ray :=
  match slot i with
  | none => []
  | some k =>
    match sites[k]? with
    | none => []
    | some s => if s.idx = i then [s.form] else []

theorem registered {i : ℕ} {f : Ray} (mem : f ∈ table i) :
    ∃ s ∈ sites, s.idx = i ∧ s.form = f := by
  unfold table at mem
  split at mem
  · contradiction
  split at mem
  · contradiction
  rename_i s eq
  split at mem
  · rename_i same
    exact ⟨s,List.mem_of_getElem? eq,same,(List.mem_singleton.mp mem).symm⟩
  · contradiction

private theorem part0_ok : Checks part0 targets table := by
  change Checks (append (append (append (append (ofList valid0) (append (ofList valid1) (ofList valid2))) (append (ofList valid3) (append (ofList valid4) (ofList valid5)))) (append (append (ofList valid6) (append (ofList valid7) (ofList valid8))) (append (ofList valid9) (append (ofList valid10) (ofList valid11))))) (append (append (append (ofList valid12) (append (ofList valid13) (ofList valid14))) (append (ofList valid15) (append (ofList valid16) (ofList valid17)))) (append (append (ofList valid18) (append (ofList valid19) (ofList valid20))) (append (ofList valid21) (append (ofList valid22) (ofList valid23)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part1_ok : Checks part1 targets table := by
  change Checks (append (append (append (append (ofList valid24) (append (ofList valid25) (ofList valid26))) (append (ofList valid27) (append (ofList valid28) (ofList valid29)))) (append (append (ofList valid30) (append (ofList valid31) (ofList valid32))) (append (ofList valid33) (append (ofList valid34) (ofList valid35))))) (append (append (append (ofList valid36) (append (ofList valid37) (ofList valid38))) (append (ofList valid39) (append (ofList valid40) (ofList valid41)))) (append (append (ofList valid42) (append (ofList valid43) (ofList valid44))) (append (ofList valid45) (append (ofList valid46) (ofList valid47)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part2_ok : Checks part2 targets table := by
  change Checks (append (append (append (append (ofList valid48) (append (ofList valid49) (ofList valid50))) (append (ofList valid51) (append (ofList valid52) (ofList valid53)))) (append (append (ofList valid54) (append (ofList valid55) (ofList valid56))) (append (ofList valid57) (append (ofList valid58) (ofList valid59))))) (append (append (append (ofList valid60) (append (ofList valid61) (ofList valid62))) (append (ofList valid63) (append (ofList valid64) (ofList valid65)))) (append (append (ofList valid66) (append (ofList valid67) (ofList valid68))) (append (ofList valid69) (append (ofList valid70) (ofList valid71)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part3_ok : Checks part3 targets table := by
  change Checks (append (append (append (append (ofList valid72) (append (ofList valid73) (ofList valid74))) (append (ofList valid75) (append (ofList valid76) (ofList valid77)))) (append (append (ofList valid78) (append (ofList valid79) (ofList valid80))) (append (ofList valid81) (append (ofList valid82) (ofList valid83))))) (append (append (append (ofList valid84) (append (ofList valid85) (ofList valid86))) (append (ofList valid87) (append (ofList valid88) (ofList valid89)))) (append (append (ofList valid90) (append (ofList valid91) (ofList valid92))) (append (ofList valid93) (append (ofList valid94) (ofList valid95)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part4_ok : Checks part4 targets table := by
  change Checks (append (append (append (append (ofList valid96) (append (ofList valid97) (ofList valid98))) (append (ofList valid99) (append (ofList valid100) (ofList valid101)))) (append (append (ofList valid102) (append (ofList valid103) (ofList valid104))) (append (ofList valid105) (append (ofList valid106) (ofList valid107))))) (append (append (append (ofList valid108) (append (ofList valid109) (ofList valid110))) (append (ofList valid111) (append (ofList valid112) (ofList valid113)))) (append (append (ofList valid114) (append (ofList valid115) (ofList valid116))) (append (ofList valid117) (append (ofList valid118) (ofList valid119)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part5_ok : Checks part5 targets table := by
  change Checks (append (append (append (append (ofList valid120) (append (ofList valid121) (ofList valid122))) (append (ofList valid123) (append (ofList valid124) (ofList valid125)))) (append (append (ofList valid126) (append (ofList valid127) (ofList valid128))) (append (ofList valid129) (append (ofList valid130) (ofList valid131))))) (append (append (append (ofList valid132) (append (ofList valid133) (ofList valid134))) (append (ofList valid135) (append (ofList valid136) (ofList valid137)))) (append (append (ofList valid138) (append (ofList valid139) (ofList valid140))) (append (ofList valid141) (append (ofList valid142) (ofList valid143)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part6_ok : Checks part6 targets table := by
  change Checks (append (append (append (append (ofList valid144) (append (ofList valid145) (ofList valid146))) (append (ofList valid147) (append (ofList valid148) (ofList valid149)))) (append (append (ofList valid150) (append (ofList valid151) (ofList valid152))) (append (ofList valid153) (append (ofList valid154) (ofList valid155))))) (append (append (append (ofList valid156) (append (ofList valid157) (ofList valid158))) (append (ofList valid159) (append (ofList valid160) (ofList valid161)))) (append (append (ofList valid162) (append (ofList valid163) (ofList valid164))) (append (ofList valid165) (append (ofList valid166) (ofList valid167)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part7_ok : Checks part7 targets table := by
  change Checks (append (append (append (append (ofList valid168) (append (ofList valid169) (ofList valid170))) (append (ofList valid171) (append (ofList valid172) (ofList valid173)))) (append (append (ofList valid174) (append (ofList valid175) (ofList valid176))) (append (ofList valid177) (append (ofList valid178) (ofList valid179))))) (append (append (append (ofList valid180) (append (ofList valid181) (ofList valid182))) (append (ofList valid183) (append (ofList valid184) (ofList valid185)))) (append (append (ofList valid186) (append (ofList valid187) (ofList valid188))) (append (ofList valid189) (append (ofList valid190) (ofList valid191)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part8_ok : Checks part8 targets table := by
  change Checks (append (append (append (append (ofList valid192) (append (ofList valid193) (ofList valid194))) (append (ofList valid195) (append (ofList valid196) (ofList valid197)))) (append (append (ofList valid198) (append (ofList valid199) (ofList valid200))) (append (ofList valid201) (append (ofList valid202) (ofList valid203))))) (append (append (append (ofList valid204) (append (ofList valid205) (ofList valid206))) (append (ofList valid207) (append (ofList valid208) (ofList valid209)))) (append (append (ofList valid210) (append (ofList valid211) (ofList valid212))) (append (ofList valid213) (append (ofList valid214) (ofList valid215)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part9_ok : Checks part9 targets table := by
  change Checks (append (append (append (append (ofList valid216) (append (ofList valid217) (ofList valid218))) (append (ofList valid219) (append (ofList valid220) (ofList valid221)))) (append (append (ofList valid222) (append (ofList valid223) (ofList valid224))) (append (ofList valid225) (append (ofList valid226) (ofList valid227))))) (append (append (append (ofList valid228) (append (ofList valid229) (ofList valid230))) (append (ofList valid231) (append (ofList valid232) (ofList valid233)))) (append (append (ofList valid234) (append (ofList valid235) (ofList valid236))) (append (ofList valid237) (append (ofList valid238) (ofList valid239)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part10_ok : Checks part10 targets table := by
  change Checks (append (append (append (append (ofList valid240) (append (ofList valid241) (ofList valid242))) (append (ofList valid243) (append (ofList valid244) (ofList valid245)))) (append (append (ofList valid246) (append (ofList valid247) (ofList valid248))) (append (ofList valid249) (append (ofList valid250) (ofList valid251))))) (append (append (append (ofList valid252) (append (ofList valid253) (ofList valid254))) (append (ofList valid255) (append (ofList valid256) (ofList valid257)))) (append (append (ofList valid258) (append (ofList valid259) (ofList valid260))) (append (ofList valid261) (append (ofList valid262) (ofList valid263)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part11_ok : Checks part11 targets table := by
  change Checks (append (append (append (append (ofList valid264) (append (ofList valid265) (ofList valid266))) (append (ofList valid267) (append (ofList valid268) (ofList valid269)))) (append (append (ofList valid270) (append (ofList valid271) (ofList valid272))) (append (ofList valid273) (append (ofList valid274) (ofList valid275))))) (append (append (append (ofList valid276) (append (ofList valid277) (ofList valid278))) (append (ofList valid279) (append (ofList valid280) (ofList valid281)))) (append (append (ofList valid282) (append (ofList valid283) (ofList valid284))) (append (ofList valid285) (append (ofList valid286) (ofList valid287)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part12_ok : Checks part12 targets table := by
  change Checks (append (append (append (append (ofList valid288) (append (ofList valid289) (ofList valid290))) (append (ofList valid291) (append (ofList valid292) (ofList valid293)))) (append (append (ofList valid294) (append (ofList valid295) (ofList valid296))) (append (ofList valid297) (append (ofList valid298) (ofList valid299))))) (append (append (append (ofList valid300) (append (ofList valid301) (ofList valid302))) (append (ofList valid303) (append (ofList valid304) (ofList valid305)))) (append (append (ofList valid306) (append (ofList valid307) (ofList valid308))) (append (ofList valid309) (append (ofList valid310) (ofList valid311)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part13_ok : Checks part13 targets table := by
  change Checks (append (append (append (append (ofList valid312) (append (ofList valid313) (ofList valid314))) (append (ofList valid315) (append (ofList valid316) (ofList valid317)))) (append (append (ofList valid318) (append (ofList valid319) (ofList valid320))) (append (ofList valid321) (append (ofList valid322) (ofList valid323))))) (append (append (append (ofList valid324) (append (ofList valid325) (ofList valid326))) (append (ofList valid327) (append (ofList valid328) (ofList valid329)))) (append (append (ofList valid330) (append (ofList valid331) (ofList valid332))) (append (ofList valid333) (append (ofList valid334) (ofList valid335)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part14_ok : Checks part14 targets table := by
  change Checks (append (append (append (append (ofList valid336) (append (ofList valid337) (ofList valid338))) (append (ofList valid339) (append (ofList valid340) (ofList valid341)))) (append (append (ofList valid342) (append (ofList valid343) (ofList valid344))) (append (ofList valid345) (append (ofList valid346) (ofList valid347))))) (append (append (append (ofList valid348) (append (ofList valid349) (ofList valid350))) (append (ofList valid351) (append (ofList valid352) (ofList valid353)))) (append (append (ofList valid354) (append (ofList valid355) (ofList valid356))) (append (ofList valid357) (append (ofList valid358) (ofList valid359)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part15_ok : Checks part15 targets table := by
  change Checks (append (append (append (append (ofList valid360) (append (ofList valid361) (ofList valid362))) (append (ofList valid363) (append (ofList valid364) (ofList valid365)))) (append (append (ofList valid366) (append (ofList valid367) (ofList valid368))) (append (ofList valid369) (append (ofList valid370) (ofList valid371))))) (append (append (append (ofList valid372) (append (ofList valid373) (ofList valid374))) (append (ofList valid375) (append (ofList valid376) (ofList valid377)))) (append (append (ofList valid378) (append (ofList valid379) (ofList valid380))) (append (ofList valid381) (append (ofList valid382) (ofList valid383)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part16_ok : Checks part16 targets table := by
  change Checks (append (append (append (append (ofList valid384) (append (ofList valid385) (ofList valid386))) (append (ofList valid387) (append (ofList valid388) (ofList valid389)))) (append (append (ofList valid390) (append (ofList valid391) (ofList valid392))) (append (ofList valid393) (append (ofList valid394) (ofList valid395))))) (append (append (append (ofList valid396) (append (ofList valid397) (ofList valid398))) (append (ofList valid399) (append (ofList valid400) (ofList valid401)))) (append (append (ofList valid402) (append (ofList valid403) (ofList valid404))) (append (ofList valid405) (append (ofList valid406) (ofList valid407)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part17_ok : Checks part17 targets table := by
  change Checks (append (append (append (append (ofList valid408) (append (ofList valid409) (ofList valid410))) (append (ofList valid411) (append (ofList valid412) (ofList valid413)))) (append (append (ofList valid414) (append (ofList valid415) (ofList valid416))) (append (ofList valid417) (append (ofList valid418) (ofList valid419))))) (append (append (append (ofList valid420) (append (ofList valid421) (ofList valid422))) (append (ofList valid423) (append (ofList valid424) (ofList valid425)))) (append (append (ofList valid426) (append (ofList valid427) (ofList valid428))) (append (ofList valid429) (append (ofList valid430) (ofList valid431)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part18_ok : Checks part18 targets table := by
  change Checks (append (append (append (append (ofList valid432) (append (ofList valid433) (ofList valid434))) (append (ofList valid435) (append (ofList valid436) (ofList valid437)))) (append (append (ofList valid438) (append (ofList valid439) (ofList valid440))) (append (ofList valid441) (append (ofList valid442) (ofList valid443))))) (append (append (append (ofList valid444) (append (ofList valid445) (ofList valid446))) (append (ofList valid447) (append (ofList valid448) (ofList valid449)))) (append (append (ofList valid450) (append (ofList valid451) (ofList valid452))) (append (ofList valid453) (append (ofList valid454) (ofList valid455)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part19_ok : Checks part19 targets table := by
  change Checks (append (append (append (append (ofList valid456) (append (ofList valid457) (ofList valid458))) (append (ofList valid459) (append (ofList valid460) (ofList valid461)))) (append (append (ofList valid462) (append (ofList valid463) (ofList valid464))) (append (ofList valid465) (append (ofList valid466) (ofList valid467))))) (append (append (append (ofList valid468) (append (ofList valid469) (ofList valid470))) (append (ofList valid471) (append (ofList valid472) (ofList valid473)))) (append (append (ofList valid474) (append (ofList valid475) (ofList valid476))) (append (ofList valid477) (append (ofList valid478) (ofList valid479)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part20_ok : Checks part20 targets table := by
  change Checks (append (append (append (append (ofList valid480) (append (ofList valid481) (ofList valid482))) (append (ofList valid483) (append (ofList valid484) (ofList valid485)))) (append (append (ofList valid486) (append (ofList valid487) (ofList valid488))) (append (ofList valid489) (append (ofList valid490) (ofList valid491))))) (append (append (append (ofList valid492) (append (ofList valid493) (ofList valid494))) (append (ofList valid495) (append (ofList valid496) (ofList valid497)))) (append (append (ofList valid498) (append (ofList valid499) (ofList valid500))) (append (ofList valid501) (append (ofList valid502) (ofList valid503)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part21_ok : Checks part21 targets table := by
  change Checks (append (append (append (append (ofList valid504) (append (ofList valid505) (ofList valid506))) (append (ofList valid507) (append (ofList valid508) (ofList valid509)))) (append (append (ofList valid510) (append (ofList valid511) (ofList valid512))) (append (ofList valid513) (append (ofList valid514) (ofList valid515))))) (append (append (append (ofList valid516) (append (ofList valid517) (ofList valid518))) (append (ofList valid519) (append (ofList valid520) (ofList valid521)))) (append (append (ofList valid522) (append (ofList valid523) (ofList valid524))) (append (ofList valid525) (append (ofList valid526) (ofList valid527)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part22_ok : Checks part22 targets table := by
  change Checks (append (append (append (append (ofList valid528) (append (ofList valid529) (ofList valid530))) (append (ofList valid531) (append (ofList valid532) (ofList valid533)))) (append (append (ofList valid534) (append (ofList valid535) (ofList valid536))) (append (ofList valid537) (append (ofList valid538) (ofList valid539))))) (append (append (append (ofList valid540) (append (ofList valid541) (ofList valid542))) (append (ofList valid543) (append (ofList valid544) (ofList valid545)))) (append (append (ofList valid546) (append (ofList valid547) (ofList valid548))) (append (ofList valid549) (append (ofList valid550) (ofList valid551)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part23_ok : Checks part23 targets table := by
  change Checks (append (append (append (append (ofList valid552) (append (ofList valid553) (ofList valid554))) (append (ofList valid555) (append (ofList valid556) (ofList valid557)))) (append (append (ofList valid558) (append (ofList valid559) (ofList valid560))) (append (ofList valid561) (append (ofList valid562) (ofList valid563))))) (append (append (append (ofList valid564) (append (ofList valid565) (ofList valid566))) (append (ofList valid567) (append (ofList valid568) (ofList valid569)))) (append (append (ofList valid570) (append (ofList valid571) (ofList valid572))) (append (ofList valid573) (append (ofList valid574) (ofList valid575)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part24_ok : Checks part24 targets table := by
  change Checks (append (append (append (append (ofList valid576) (append (ofList valid577) (ofList valid578))) (append (ofList valid579) (append (ofList valid580) (ofList valid581)))) (append (append (ofList valid582) (append (ofList valid583) (ofList valid584))) (append (ofList valid585) (append (ofList valid586) (ofList valid587))))) (append (append (append (ofList valid588) (append (ofList valid589) (ofList valid590))) (append (ofList valid591) (append (ofList valid592) (ofList valid593)))) (append (append (ofList valid594) (append (ofList valid595) (ofList valid596))) (append (ofList valid597) (append (ofList valid598) (ofList valid599)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part25_ok : Checks part25 targets table := by
  change Checks (append (append (append (append (ofList valid600) (ofList valid601)) (append (ofList valid602) (append (ofList valid603) (ofList valid604)))) (append (append (ofList valid605) (ofList valid606)) (append (ofList valid607) (append (ofList valid608) (ofList valid609))))) (append (append (append (ofList valid610) (ofList valid611)) (append (ofList valid612) (append (ofList valid613) (ofList valid614)))) (append (append (ofList valid615) (append (ofList valid616) (ofList valid617))) (append (ofList valid618) (append (ofList valid619) (ofList valid620)))))) targets table
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem checked : Checks book targets table :=
  (append_checks (append_checks (append_checks (append_checks part0_ok (append_checks part1_ok part2_ok)) (append_checks part3_ok (append_checks part4_ok part5_ok))) (append_checks (append_checks part6_ok (append_checks part7_ok part8_ok)) (append_checks (append_checks part9_ok part10_ok) (append_checks part11_ok part12_ok)))) (append_checks (append_checks (append_checks part13_ok (append_checks part14_ok part15_ok)) (append_checks part16_ok (append_checks part17_ok part18_ok))) (append_checks (append_checks part19_ok (append_checks part20_ok part21_ok)) (append_checks (append_checks part22_ok part23_ok) (append_checks part24_ok part25_ok)))))

/-- A selected or unselected graph contact on any target ray has this exact
terminal form at the very same parameter. -/
theorem locate {i u c : ℕ} (used : Used i u c) (hit : ∃ r ∈ targets, In r c) :
    ∃ s ∈ sites, s.idx = i ∧ c = s.form.1 + s.form.2*u := by
  obtain ⟨f,mem,eq⟩ := segment_covered checked used hit
  obtain ⟨s,hs,hi,rfl⟩ := registered mem
  exact ⟨s,hs,hi,eq⟩

#print axioms checked
#print axioms locate
end CollatzConjecture.Row314DirectOwnerGraph
