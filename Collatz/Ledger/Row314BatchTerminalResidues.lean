import Collatz.Community.Ledger.Row314BatchSeedCriterion
import Collatz.Community.Ledger.Row314Cell28ThreeGates
import Collatz.Community.Ledger.Row314CompFiveGraph
import Collatz.Community.Ledger.Row314MiddleThreeFloorCuts


namespace CollatzConjecture.Row314BatchRetainedShield

open Row314BatchPointed (Callback Discounted Residual weight)
open Row314CommonRank (parent Guard Below Paid)
open Row314OwnTwoLift (OwnOne)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314TwoFamilyIndependentPointed (fee)
open ThreeRow224Closed (scale)
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Row314Cell28ThreeGates (Whole)
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private empty_promotion from Collatz.Community.Ledger.Row314BatchPointed
open private live_of_guard from Collatz.Community.Ledger.Row314OwnTwoLift
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2048
noncomputable local instance : DecidablePred Discounted := fun c => Classical.propDecidable (Discounted c)

noncomputable abbrev stock := Row314TwoFamilyIndependentFootprints.weight scale
abbrev K := Row314CostedPointed.K

theorem retained_scale {b : ℕ} (kept : ¬Discounted b) : weight b = K * stock b :=
  Row314CostlyTerminalLift.at_retained kept

theorem discounted_unit {b : ℕ} (hit : Discounted b) : weight b = b :=
  Row314CostlyTerminalLift.at_discount hit

theorem stock_below {P : ℕ → Prop} {b : ℕ} (kept : ¬Discounted b) (below : Below weight P b) :
    Below stock P b :=
  Row314OwnTwoLift.subset_old_below Row314CostlyTerminalLift.admissible
    (Nat.succ_pos _) (fun _ _ => positive _) kept below

theorem retained_shield {h : ℕ} (cb : Callback h) (kept : ¬Discounted (parent h)) :
    Residual h ∧ h % 2 = 0 ∧ Shield (parent h) := by
  rcases cb with ⟨res, one⟩ | hit
  · have mod := one.1
    unfold parent at mod
    have even : h % 2 = 0 := by omega
    rcases res.1 with ⟨_, sh⟩ | ⟨odd, _⟩
    · exact ⟨res, even, sh⟩
    · omega
  · exact (kept hit).elim

theorem retained_weight {h : ℕ} (g : Guard h) (cb : Callback h) (kept : ¬Discounted (parent h)) :
    weight (parent h) = K * (2^30 * parent h) := by
  obtain ⟨_,even,sh⟩ := retained_shield cb kept
  have one : parent h % 576 = 82 := by unfold parent; omega
  rw [retained_scale kept]
  congr 1
  change ThreeRow314Price.weight scale _ _ (parent h) = _
  rw [ThreeRow314Price.at_open314 (live_of_guard g) (by unfold parent; omega),
      Row314TwoFamilyPrice.off_six _ (by omega), Row314FlexiblePrice.at_low _ one sh]
  rfl

theorem cell28_pay {P : ℕ → Prop} {h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (cb : Callback h) (kept : ¬Discounted (parent h)) (hit : Whole h)
    (below : Below weight P (parent h)) : Q P (parent h) := by
  have old := stock_below kept below
  apply Row314Cell28ThreeGates.whole_pay (U := fun _ => False) (L := scale) inv hit (retained_shield cb kept).2.2
  simpa only [empty_promotion] using old

/-- On this entire physical progression the three old gates are too large even at unit price
    when the caller is discounted. This strict obstruction is independent of their memberships. -/
theorem discounted_gates {t : ℕ} (hit : Discounted (parent (Row314Cell28ThreeGates.index t)))
    (i : Fin 3) : weight (parent (Row314Cell28ThreeGates.index t)) <
      weight (value (Row314Cell28ThreeGates.gate i) t) := by
  let d := value (Row314Cell28ThreeGates.gate i) t
  have h2 : d % 2304 = 2098 := by fin_cases i <;> simp [d, Row314Cell28ThreeGates.gate,value] <;> omega
  have no : ¬Discounted d := fun discounted => by have one := discounted.1.1; omega
  have physical : parent (Row314Cell28ThreeGates.index t) < d := by
    change Row314TariffBottom.parent (Row314Cell28ThreeGates.index t) < d
    rw [Row314Cell28ThreeGates.parent_index]
    fin_cases i <;> simp [d,Row314Cell28ThreeGates.gate,Row314Cell28ThreeGates.caller,value] <;> omega
  have eq : d = 2098 + 2304*(d/2304) := by omega
  have live : ThreeRow224Price.Live d := eq ▸ Original54CrossedRank.h2live _
  have stock_le : d ≤ stock d := by
    change d ≤ ThreeRow314Price.weight scale fee _ d
    rw [ThreeRow314Price.at_open314 live (by omega)]
    exact Nat.le_mul_of_pos_left _ (positive _)
  change weight _ < weight d
  rw [discounted_unit hit, retained_scale no]
  exact physical.trans_le (stock_le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Paid weight h → ¬Row314BatchSeedCriterion.Covered h →
    (Whole h → Discounted (parent h)) → Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314BatchSeedCriterion.Remaining P ↔ Remaining P := by
  constructor
  · intro old h g cb np nc _ below
    exact old h g cb np nc below
  · intro next h g cb np nc below
    by_cases cut : Whole h
    · by_cases terminal : Discounted (parent h)
      · exact next h g cb np nc (fun _ => terminal) below
      exact cell28_pay inv cb terminal cut below
    exact next h g cb np nc (fun c => (cut c).elim) below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314BatchSeedCriterion.open_steps_iff.trans (remaining_iff invariant)

#print axioms retained_weight
#print axioms cell28_pay
#print axioms discounted_gates
#print axioms open_steps_iff
end CollatzConjecture.Row314BatchRetainedShield

namespace CollatzConjecture.Row314BatchTerminalGeometry
open Row314EnvelopeFootprintBatch (Node Header)
open Row314EnvelopeFootprint (primitiveForms primitiveForm)
open Row314CheckedSegments (Segment)
open ThreeHeightSixGateCertificates (Form value Avoids)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

abbrev modulus : ℕ := 1769472
def excluded : List ℕ := [15634,43282,51346,57106,65170,70930,212626,235666,264466,270226,319762,
  360082,375058,507538,596242,641170,650386,654994,706834,775954,802450,803602,810514,817426,823186,
  860050,900370,906130,928018,949906,976402,1083538,1097362,1135378,1154962,1230994,1244818,1315090,
  1392274,1413010,1415314,1493650,1536274,1539730,1567378,1673362,1687186,1695250,1702162,1729810,
  1744786,1750546]

def clear (f : Form) : Bool :=
  let d := Nat.gcd f.slope modulus
  let r := f.constant % d
  excluded.all (fun x => decide (r ≠ x % d)) &&
    decide (Avoids f.constant f.slope 1019215872 238775698)

def node (n : Node) : Bool := (primitiveForms n.edges).all clear

def Safe {header : Header} {start count : ℕ} (book : Segment header start count) : Prop :=
  ∀ i n, book.get i = some n → node n = true

theorem leaf {header : Header} {start : ℕ} {nodes : List Node}
    (ok : Row314EnvelopeFootprintBatch.check header start nodes = true)
    (data : nodes.all node = true) : Safe (Row314CheckedSegments.ofList ok) := by
  intro i n found
  exact List.all_eq_true.mp data n (List.mem_of_getElem? found)

theorem join {header : Header} {start a b : ℕ} {l : Segment header start a} {r : Segment header (start+a) b}
    (ls : Safe l) (rs : Safe r) : Safe (Row314CheckedSegments.append l r) := by
  intro i n found
  change (if i<a then l.get i else r.get (i-a)) = some n at found
  split at found
  · exact ls _ _ found
  · exact rs _ _ found

theorem bare_form {header : Header} {start count : ℕ} {book : Segment header start count}
    (ok : Safe book) {i u c : ℕ} (hit : Row314AffineTerminals.Terminal book.get header i u c) :
    ∃ f : Form, clear f = true ∧ ∃ z, c=value f z := by
  induction hit with
  | @primitive i u n e found mem bare =>
    have member : e.gate.form ∈ primitiveForms n.edges :=
      List.mem_filterMap.mpr ⟨e,mem,by simp [primitiveForm,bare]⟩
    exact ⟨_, List.all_eq_true.mp (ok _ _ found) e.gate.form member, u, rfl⟩
  | via _ _ _ _ _ _ _ ih => exact ih

theorem terminals {header : Header} {start count : ℕ} {book : Segment header start count}
    (ok : Safe book) {i u c : ℕ} (hit : Row314AffineTerminals.Terminal book.get header i u c) :
    c % modulus ∉ excluded ∧ c % 1019215872 ≠ 238775698 := by
  obtain ⟨f,checked,z,rfl⟩ := bare_form ok hit
  obtain ⟨wide,extra⟩ := Bool.and_eq_true_iff.mp checked
  constructor
  · intro bad
    have pass := of_decide_eq_true (List.all_eq_true.mp wide _ bad)
    exact (avoids_at (modulus := modulus) pass z) rfl
  · exact avoids_at (of_decide_eq_true extra) z

end CollatzConjecture.Row314BatchTerminalGeometry
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe0 : Safe Row314CompFiveGraph.part0 :=
  (join (join (join (join (leaf valid0 (by decide +kernel)) (join (leaf valid1 (by decide +kernel)) (leaf valid2 (by decide +kernel)))) (join (leaf valid3 (by decide +kernel)) (join (leaf valid4 (by decide +kernel)) (leaf valid5 (by decide +kernel))))) (join (join (leaf valid6 (by decide +kernel)) (join (leaf valid7 (by decide +kernel)) (leaf valid8 (by decide +kernel)))) (join (leaf valid9 (by decide +kernel)) (join (leaf valid10 (by decide +kernel)) (leaf valid11 (by decide +kernel)))))) (join (join (join (leaf valid12 (by decide +kernel)) (join (leaf valid13 (by decide +kernel)) (leaf valid14 (by decide +kernel)))) (join (leaf valid15 (by decide +kernel)) (join (leaf valid16 (by decide +kernel)) (leaf valid17 (by decide +kernel))))) (join (join (leaf valid18 (by decide +kernel)) (join (leaf valid19 (by decide +kernel)) (leaf valid20 (by decide +kernel)))) (join (leaf valid21 (by decide +kernel)) (join (leaf valid22 (by decide +kernel)) (leaf valid23 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe1 : Safe Row314CompFiveGraph.part1 :=
  (join (join (join (join (leaf valid24 (by decide +kernel)) (join (leaf valid25 (by decide +kernel)) (leaf valid26 (by decide +kernel)))) (join (leaf valid27 (by decide +kernel)) (join (leaf valid28 (by decide +kernel)) (leaf valid29 (by decide +kernel))))) (join (join (leaf valid30 (by decide +kernel)) (join (leaf valid31 (by decide +kernel)) (leaf valid32 (by decide +kernel)))) (join (leaf valid33 (by decide +kernel)) (join (leaf valid34 (by decide +kernel)) (leaf valid35 (by decide +kernel)))))) (join (join (join (leaf valid36 (by decide +kernel)) (join (leaf valid37 (by decide +kernel)) (leaf valid38 (by decide +kernel)))) (join (leaf valid39 (by decide +kernel)) (join (leaf valid40 (by decide +kernel)) (leaf valid41 (by decide +kernel))))) (join (join (leaf valid42 (by decide +kernel)) (join (leaf valid43 (by decide +kernel)) (leaf valid44 (by decide +kernel)))) (join (leaf valid45 (by decide +kernel)) (join (leaf valid46 (by decide +kernel)) (leaf valid47 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe2 : Safe Row314CompFiveGraph.part2 :=
  (join (join (join (join (leaf valid48 (by decide +kernel)) (join (leaf valid49 (by decide +kernel)) (leaf valid50 (by decide +kernel)))) (join (leaf valid51 (by decide +kernel)) (join (leaf valid52 (by decide +kernel)) (leaf valid53 (by decide +kernel))))) (join (join (leaf valid54 (by decide +kernel)) (join (leaf valid55 (by decide +kernel)) (leaf valid56 (by decide +kernel)))) (join (leaf valid57 (by decide +kernel)) (join (leaf valid58 (by decide +kernel)) (leaf valid59 (by decide +kernel)))))) (join (join (join (leaf valid60 (by decide +kernel)) (join (leaf valid61 (by decide +kernel)) (leaf valid62 (by decide +kernel)))) (join (leaf valid63 (by decide +kernel)) (join (leaf valid64 (by decide +kernel)) (leaf valid65 (by decide +kernel))))) (join (join (leaf valid66 (by decide +kernel)) (join (leaf valid67 (by decide +kernel)) (leaf valid68 (by decide +kernel)))) (join (leaf valid69 (by decide +kernel)) (join (leaf valid70 (by decide +kernel)) (leaf valid71 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe3 : Safe Row314CompFiveGraph.part3 :=
  (join (join (join (join (leaf valid72 (by decide +kernel)) (join (leaf valid73 (by decide +kernel)) (leaf valid74 (by decide +kernel)))) (join (leaf valid75 (by decide +kernel)) (join (leaf valid76 (by decide +kernel)) (leaf valid77 (by decide +kernel))))) (join (join (leaf valid78 (by decide +kernel)) (join (leaf valid79 (by decide +kernel)) (leaf valid80 (by decide +kernel)))) (join (leaf valid81 (by decide +kernel)) (join (leaf valid82 (by decide +kernel)) (leaf valid83 (by decide +kernel)))))) (join (join (join (leaf valid84 (by decide +kernel)) (join (leaf valid85 (by decide +kernel)) (leaf valid86 (by decide +kernel)))) (join (leaf valid87 (by decide +kernel)) (join (leaf valid88 (by decide +kernel)) (leaf valid89 (by decide +kernel))))) (join (join (leaf valid90 (by decide +kernel)) (join (leaf valid91 (by decide +kernel)) (leaf valid92 (by decide +kernel)))) (join (leaf valid93 (by decide +kernel)) (join (leaf valid94 (by decide +kernel)) (leaf valid95 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe4 : Safe Row314CompFiveGraph.part4 :=
  (join (join (join (join (leaf valid96 (by decide +kernel)) (join (leaf valid97 (by decide +kernel)) (leaf valid98 (by decide +kernel)))) (join (leaf valid99 (by decide +kernel)) (join (leaf valid100 (by decide +kernel)) (leaf valid101 (by decide +kernel))))) (join (join (leaf valid102 (by decide +kernel)) (join (leaf valid103 (by decide +kernel)) (leaf valid104 (by decide +kernel)))) (join (leaf valid105 (by decide +kernel)) (join (leaf valid106 (by decide +kernel)) (leaf valid107 (by decide +kernel)))))) (join (join (join (leaf valid108 (by decide +kernel)) (join (leaf valid109 (by decide +kernel)) (leaf valid110 (by decide +kernel)))) (join (leaf valid111 (by decide +kernel)) (join (leaf valid112 (by decide +kernel)) (leaf valid113 (by decide +kernel))))) (join (join (leaf valid114 (by decide +kernel)) (join (leaf valid115 (by decide +kernel)) (leaf valid116 (by decide +kernel)))) (join (leaf valid117 (by decide +kernel)) (join (leaf valid118 (by decide +kernel)) (leaf valid119 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe5 : Safe Row314CompFiveGraph.part5 :=
  (join (join (join (join (leaf valid120 (by decide +kernel)) (join (leaf valid121 (by decide +kernel)) (leaf valid122 (by decide +kernel)))) (join (leaf valid123 (by decide +kernel)) (join (leaf valid124 (by decide +kernel)) (leaf valid125 (by decide +kernel))))) (join (join (leaf valid126 (by decide +kernel)) (join (leaf valid127 (by decide +kernel)) (leaf valid128 (by decide +kernel)))) (join (leaf valid129 (by decide +kernel)) (join (leaf valid130 (by decide +kernel)) (leaf valid131 (by decide +kernel)))))) (join (join (join (leaf valid132 (by decide +kernel)) (join (leaf valid133 (by decide +kernel)) (leaf valid134 (by decide +kernel)))) (join (leaf valid135 (by decide +kernel)) (join (leaf valid136 (by decide +kernel)) (leaf valid137 (by decide +kernel))))) (join (join (leaf valid138 (by decide +kernel)) (join (leaf valid139 (by decide +kernel)) (leaf valid140 (by decide +kernel)))) (join (leaf valid141 (by decide +kernel)) (join (leaf valid142 (by decide +kernel)) (leaf valid143 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe6 : Safe Row314CompFiveGraph.part6 :=
  (join (join (join (join (leaf valid144 (by decide +kernel)) (join (leaf valid145 (by decide +kernel)) (leaf valid146 (by decide +kernel)))) (join (leaf valid147 (by decide +kernel)) (join (leaf valid148 (by decide +kernel)) (leaf valid149 (by decide +kernel))))) (join (join (leaf valid150 (by decide +kernel)) (join (leaf valid151 (by decide +kernel)) (leaf valid152 (by decide +kernel)))) (join (leaf valid153 (by decide +kernel)) (join (leaf valid154 (by decide +kernel)) (leaf valid155 (by decide +kernel)))))) (join (join (join (leaf valid156 (by decide +kernel)) (join (leaf valid157 (by decide +kernel)) (leaf valid158 (by decide +kernel)))) (join (leaf valid159 (by decide +kernel)) (join (leaf valid160 (by decide +kernel)) (leaf valid161 (by decide +kernel))))) (join (join (leaf valid162 (by decide +kernel)) (join (leaf valid163 (by decide +kernel)) (leaf valid164 (by decide +kernel)))) (join (leaf valid165 (by decide +kernel)) (join (leaf valid166 (by decide +kernel)) (leaf valid167 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe7 : Safe Row314CompFiveGraph.part7 :=
  (join (join (join (join (leaf valid168 (by decide +kernel)) (join (leaf valid169 (by decide +kernel)) (leaf valid170 (by decide +kernel)))) (join (leaf valid171 (by decide +kernel)) (join (leaf valid172 (by decide +kernel)) (leaf valid173 (by decide +kernel))))) (join (join (leaf valid174 (by decide +kernel)) (join (leaf valid175 (by decide +kernel)) (leaf valid176 (by decide +kernel)))) (join (leaf valid177 (by decide +kernel)) (join (leaf valid178 (by decide +kernel)) (leaf valid179 (by decide +kernel)))))) (join (join (join (leaf valid180 (by decide +kernel)) (join (leaf valid181 (by decide +kernel)) (leaf valid182 (by decide +kernel)))) (join (leaf valid183 (by decide +kernel)) (join (leaf valid184 (by decide +kernel)) (leaf valid185 (by decide +kernel))))) (join (join (leaf valid186 (by decide +kernel)) (join (leaf valid187 (by decide +kernel)) (leaf valid188 (by decide +kernel)))) (join (leaf valid189 (by decide +kernel)) (join (leaf valid190 (by decide +kernel)) (leaf valid191 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe8 : Safe Row314CompFiveGraph.part8 :=
  (join (join (join (join (leaf valid192 (by decide +kernel)) (join (leaf valid193 (by decide +kernel)) (leaf valid194 (by decide +kernel)))) (join (leaf valid195 (by decide +kernel)) (join (leaf valid196 (by decide +kernel)) (leaf valid197 (by decide +kernel))))) (join (join (leaf valid198 (by decide +kernel)) (join (leaf valid199 (by decide +kernel)) (leaf valid200 (by decide +kernel)))) (join (leaf valid201 (by decide +kernel)) (join (leaf valid202 (by decide +kernel)) (leaf valid203 (by decide +kernel)))))) (join (join (join (leaf valid204 (by decide +kernel)) (join (leaf valid205 (by decide +kernel)) (leaf valid206 (by decide +kernel)))) (join (leaf valid207 (by decide +kernel)) (join (leaf valid208 (by decide +kernel)) (leaf valid209 (by decide +kernel))))) (join (join (leaf valid210 (by decide +kernel)) (join (leaf valid211 (by decide +kernel)) (leaf valid212 (by decide +kernel)))) (join (leaf valid213 (by decide +kernel)) (join (leaf valid214 (by decide +kernel)) (leaf valid215 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe9 : Safe Row314CompFiveGraph.part9 :=
  (join (join (join (join (leaf valid216 (by decide +kernel)) (join (leaf valid217 (by decide +kernel)) (leaf valid218 (by decide +kernel)))) (join (leaf valid219 (by decide +kernel)) (join (leaf valid220 (by decide +kernel)) (leaf valid221 (by decide +kernel))))) (join (join (leaf valid222 (by decide +kernel)) (join (leaf valid223 (by decide +kernel)) (leaf valid224 (by decide +kernel)))) (join (leaf valid225 (by decide +kernel)) (join (leaf valid226 (by decide +kernel)) (leaf valid227 (by decide +kernel)))))) (join (join (join (leaf valid228 (by decide +kernel)) (join (leaf valid229 (by decide +kernel)) (leaf valid230 (by decide +kernel)))) (join (leaf valid231 (by decide +kernel)) (join (leaf valid232 (by decide +kernel)) (leaf valid233 (by decide +kernel))))) (join (join (leaf valid234 (by decide +kernel)) (join (leaf valid235 (by decide +kernel)) (leaf valid236 (by decide +kernel)))) (join (leaf valid237 (by decide +kernel)) (join (leaf valid238 (by decide +kernel)) (leaf valid239 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe10 : Safe Row314CompFiveGraph.part10 :=
  (join (join (join (join (leaf valid240 (by decide +kernel)) (join (leaf valid241 (by decide +kernel)) (leaf valid242 (by decide +kernel)))) (join (leaf valid243 (by decide +kernel)) (join (leaf valid244 (by decide +kernel)) (leaf valid245 (by decide +kernel))))) (join (join (leaf valid246 (by decide +kernel)) (join (leaf valid247 (by decide +kernel)) (leaf valid248 (by decide +kernel)))) (join (leaf valid249 (by decide +kernel)) (join (leaf valid250 (by decide +kernel)) (leaf valid251 (by decide +kernel)))))) (join (join (join (leaf valid252 (by decide +kernel)) (join (leaf valid253 (by decide +kernel)) (leaf valid254 (by decide +kernel)))) (join (leaf valid255 (by decide +kernel)) (join (leaf valid256 (by decide +kernel)) (leaf valid257 (by decide +kernel))))) (join (join (leaf valid258 (by decide +kernel)) (join (leaf valid259 (by decide +kernel)) (leaf valid260 (by decide +kernel)))) (join (leaf valid261 (by decide +kernel)) (join (leaf valid262 (by decide +kernel)) (leaf valid263 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe11 : Safe Row314CompFiveGraph.part11 :=
  (join (join (join (join (leaf valid264 (by decide +kernel)) (join (leaf valid265 (by decide +kernel)) (leaf valid266 (by decide +kernel)))) (join (leaf valid267 (by decide +kernel)) (join (leaf valid268 (by decide +kernel)) (leaf valid269 (by decide +kernel))))) (join (join (leaf valid270 (by decide +kernel)) (join (leaf valid271 (by decide +kernel)) (leaf valid272 (by decide +kernel)))) (join (leaf valid273 (by decide +kernel)) (join (leaf valid274 (by decide +kernel)) (leaf valid275 (by decide +kernel)))))) (join (join (join (leaf valid276 (by decide +kernel)) (join (leaf valid277 (by decide +kernel)) (leaf valid278 (by decide +kernel)))) (join (leaf valid279 (by decide +kernel)) (join (leaf valid280 (by decide +kernel)) (leaf valid281 (by decide +kernel))))) (join (join (leaf valid282 (by decide +kernel)) (join (leaf valid283 (by decide +kernel)) (leaf valid284 (by decide +kernel)))) (join (leaf valid285 (by decide +kernel)) (join (leaf valid286 (by decide +kernel)) (leaf valid287 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe12 : Safe Row314CompFiveGraph.part12 :=
  (join (join (join (join (leaf valid288 (by decide +kernel)) (join (leaf valid289 (by decide +kernel)) (leaf valid290 (by decide +kernel)))) (join (leaf valid291 (by decide +kernel)) (join (leaf valid292 (by decide +kernel)) (leaf valid293 (by decide +kernel))))) (join (join (leaf valid294 (by decide +kernel)) (join (leaf valid295 (by decide +kernel)) (leaf valid296 (by decide +kernel)))) (join (leaf valid297 (by decide +kernel)) (join (leaf valid298 (by decide +kernel)) (leaf valid299 (by decide +kernel)))))) (join (join (join (leaf valid300 (by decide +kernel)) (join (leaf valid301 (by decide +kernel)) (leaf valid302 (by decide +kernel)))) (join (leaf valid303 (by decide +kernel)) (join (leaf valid304 (by decide +kernel)) (leaf valid305 (by decide +kernel))))) (join (join (leaf valid306 (by decide +kernel)) (join (leaf valid307 (by decide +kernel)) (leaf valid308 (by decide +kernel)))) (join (leaf valid309 (by decide +kernel)) (join (leaf valid310 (by decide +kernel)) (leaf valid311 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe13 : Safe Row314CompFiveGraph.part13 :=
  (join (join (join (join (leaf valid312 (by decide +kernel)) (join (leaf valid313 (by decide +kernel)) (leaf valid314 (by decide +kernel)))) (join (leaf valid315 (by decide +kernel)) (join (leaf valid316 (by decide +kernel)) (leaf valid317 (by decide +kernel))))) (join (join (leaf valid318 (by decide +kernel)) (join (leaf valid319 (by decide +kernel)) (leaf valid320 (by decide +kernel)))) (join (leaf valid321 (by decide +kernel)) (join (leaf valid322 (by decide +kernel)) (leaf valid323 (by decide +kernel)))))) (join (join (join (leaf valid324 (by decide +kernel)) (join (leaf valid325 (by decide +kernel)) (leaf valid326 (by decide +kernel)))) (join (leaf valid327 (by decide +kernel)) (join (leaf valid328 (by decide +kernel)) (leaf valid329 (by decide +kernel))))) (join (join (leaf valid330 (by decide +kernel)) (join (leaf valid331 (by decide +kernel)) (leaf valid332 (by decide +kernel)))) (join (leaf valid333 (by decide +kernel)) (join (leaf valid334 (by decide +kernel)) (leaf valid335 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe14 : Safe Row314CompFiveGraph.part14 :=
  (join (join (join (join (leaf valid336 (by decide +kernel)) (join (leaf valid337 (by decide +kernel)) (leaf valid338 (by decide +kernel)))) (join (leaf valid339 (by decide +kernel)) (join (leaf valid340 (by decide +kernel)) (leaf valid341 (by decide +kernel))))) (join (join (leaf valid342 (by decide +kernel)) (join (leaf valid343 (by decide +kernel)) (leaf valid344 (by decide +kernel)))) (join (leaf valid345 (by decide +kernel)) (join (leaf valid346 (by decide +kernel)) (leaf valid347 (by decide +kernel)))))) (join (join (join (leaf valid348 (by decide +kernel)) (join (leaf valid349 (by decide +kernel)) (leaf valid350 (by decide +kernel)))) (join (leaf valid351 (by decide +kernel)) (join (leaf valid352 (by decide +kernel)) (leaf valid353 (by decide +kernel))))) (join (join (leaf valid354 (by decide +kernel)) (join (leaf valid355 (by decide +kernel)) (leaf valid356 (by decide +kernel)))) (join (leaf valid357 (by decide +kernel)) (join (leaf valid358 (by decide +kernel)) (leaf valid359 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe15 : Safe Row314CompFiveGraph.part15 :=
  (join (join (join (join (leaf valid360 (by decide +kernel)) (join (leaf valid361 (by decide +kernel)) (leaf valid362 (by decide +kernel)))) (join (leaf valid363 (by decide +kernel)) (join (leaf valid364 (by decide +kernel)) (leaf valid365 (by decide +kernel))))) (join (join (leaf valid366 (by decide +kernel)) (join (leaf valid367 (by decide +kernel)) (leaf valid368 (by decide +kernel)))) (join (leaf valid369 (by decide +kernel)) (join (leaf valid370 (by decide +kernel)) (leaf valid371 (by decide +kernel)))))) (join (join (join (leaf valid372 (by decide +kernel)) (join (leaf valid373 (by decide +kernel)) (leaf valid374 (by decide +kernel)))) (join (leaf valid375 (by decide +kernel)) (join (leaf valid376 (by decide +kernel)) (leaf valid377 (by decide +kernel))))) (join (join (leaf valid378 (by decide +kernel)) (join (leaf valid379 (by decide +kernel)) (leaf valid380 (by decide +kernel)))) (join (leaf valid381 (by decide +kernel)) (join (leaf valid382 (by decide +kernel)) (leaf valid383 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe16 : Safe Row314CompFiveGraph.part16 :=
  (join (join (join (join (leaf valid384 (by decide +kernel)) (join (leaf valid385 (by decide +kernel)) (leaf valid386 (by decide +kernel)))) (join (leaf valid387 (by decide +kernel)) (join (leaf valid388 (by decide +kernel)) (leaf valid389 (by decide +kernel))))) (join (join (leaf valid390 (by decide +kernel)) (join (leaf valid391 (by decide +kernel)) (leaf valid392 (by decide +kernel)))) (join (leaf valid393 (by decide +kernel)) (join (leaf valid394 (by decide +kernel)) (leaf valid395 (by decide +kernel)))))) (join (join (join (leaf valid396 (by decide +kernel)) (join (leaf valid397 (by decide +kernel)) (leaf valid398 (by decide +kernel)))) (join (leaf valid399 (by decide +kernel)) (join (leaf valid400 (by decide +kernel)) (leaf valid401 (by decide +kernel))))) (join (join (leaf valid402 (by decide +kernel)) (join (leaf valid403 (by decide +kernel)) (leaf valid404 (by decide +kernel)))) (join (leaf valid405 (by decide +kernel)) (join (leaf valid406 (by decide +kernel)) (leaf valid407 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe17 : Safe Row314CompFiveGraph.part17 :=
  (join (join (join (join (leaf valid408 (by decide +kernel)) (join (leaf valid409 (by decide +kernel)) (leaf valid410 (by decide +kernel)))) (join (leaf valid411 (by decide +kernel)) (join (leaf valid412 (by decide +kernel)) (leaf valid413 (by decide +kernel))))) (join (join (leaf valid414 (by decide +kernel)) (join (leaf valid415 (by decide +kernel)) (leaf valid416 (by decide +kernel)))) (join (leaf valid417 (by decide +kernel)) (join (leaf valid418 (by decide +kernel)) (leaf valid419 (by decide +kernel)))))) (join (join (join (leaf valid420 (by decide +kernel)) (join (leaf valid421 (by decide +kernel)) (leaf valid422 (by decide +kernel)))) (join (leaf valid423 (by decide +kernel)) (join (leaf valid424 (by decide +kernel)) (leaf valid425 (by decide +kernel))))) (join (join (leaf valid426 (by decide +kernel)) (join (leaf valid427 (by decide +kernel)) (leaf valid428 (by decide +kernel)))) (join (leaf valid429 (by decide +kernel)) (join (leaf valid430 (by decide +kernel)) (leaf valid431 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe18 : Safe Row314CompFiveGraph.part18 :=
  (join (join (join (join (leaf valid432 (by decide +kernel)) (join (leaf valid433 (by decide +kernel)) (leaf valid434 (by decide +kernel)))) (join (leaf valid435 (by decide +kernel)) (join (leaf valid436 (by decide +kernel)) (leaf valid437 (by decide +kernel))))) (join (join (leaf valid438 (by decide +kernel)) (join (leaf valid439 (by decide +kernel)) (leaf valid440 (by decide +kernel)))) (join (leaf valid441 (by decide +kernel)) (join (leaf valid442 (by decide +kernel)) (leaf valid443 (by decide +kernel)))))) (join (join (join (leaf valid444 (by decide +kernel)) (join (leaf valid445 (by decide +kernel)) (leaf valid446 (by decide +kernel)))) (join (leaf valid447 (by decide +kernel)) (join (leaf valid448 (by decide +kernel)) (leaf valid449 (by decide +kernel))))) (join (join (leaf valid450 (by decide +kernel)) (join (leaf valid451 (by decide +kernel)) (leaf valid452 (by decide +kernel)))) (join (leaf valid453 (by decide +kernel)) (join (leaf valid454 (by decide +kernel)) (leaf valid455 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe19 : Safe Row314CompFiveGraph.part19 :=
  (join (join (join (join (leaf valid456 (by decide +kernel)) (join (leaf valid457 (by decide +kernel)) (leaf valid458 (by decide +kernel)))) (join (leaf valid459 (by decide +kernel)) (join (leaf valid460 (by decide +kernel)) (leaf valid461 (by decide +kernel))))) (join (join (leaf valid462 (by decide +kernel)) (join (leaf valid463 (by decide +kernel)) (leaf valid464 (by decide +kernel)))) (join (leaf valid465 (by decide +kernel)) (join (leaf valid466 (by decide +kernel)) (leaf valid467 (by decide +kernel)))))) (join (join (join (leaf valid468 (by decide +kernel)) (join (leaf valid469 (by decide +kernel)) (leaf valid470 (by decide +kernel)))) (join (leaf valid471 (by decide +kernel)) (join (leaf valid472 (by decide +kernel)) (leaf valid473 (by decide +kernel))))) (join (join (leaf valid474 (by decide +kernel)) (join (leaf valid475 (by decide +kernel)) (leaf valid476 (by decide +kernel)))) (join (leaf valid477 (by decide +kernel)) (join (leaf valid478 (by decide +kernel)) (leaf valid479 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe20 : Safe Row314CompFiveGraph.part20 :=
  (join (join (join (join (leaf valid480 (by decide +kernel)) (join (leaf valid481 (by decide +kernel)) (leaf valid482 (by decide +kernel)))) (join (leaf valid483 (by decide +kernel)) (join (leaf valid484 (by decide +kernel)) (leaf valid485 (by decide +kernel))))) (join (join (leaf valid486 (by decide +kernel)) (join (leaf valid487 (by decide +kernel)) (leaf valid488 (by decide +kernel)))) (join (leaf valid489 (by decide +kernel)) (join (leaf valid490 (by decide +kernel)) (leaf valid491 (by decide +kernel)))))) (join (join (join (leaf valid492 (by decide +kernel)) (join (leaf valid493 (by decide +kernel)) (leaf valid494 (by decide +kernel)))) (join (leaf valid495 (by decide +kernel)) (join (leaf valid496 (by decide +kernel)) (leaf valid497 (by decide +kernel))))) (join (join (leaf valid498 (by decide +kernel)) (join (leaf valid499 (by decide +kernel)) (leaf valid500 (by decide +kernel)))) (join (leaf valid501 (by decide +kernel)) (join (leaf valid502 (by decide +kernel)) (leaf valid503 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe21 : Safe Row314CompFiveGraph.part21 :=
  (join (join (join (join (leaf valid504 (by decide +kernel)) (join (leaf valid505 (by decide +kernel)) (leaf valid506 (by decide +kernel)))) (join (leaf valid507 (by decide +kernel)) (join (leaf valid508 (by decide +kernel)) (leaf valid509 (by decide +kernel))))) (join (join (leaf valid510 (by decide +kernel)) (join (leaf valid511 (by decide +kernel)) (leaf valid512 (by decide +kernel)))) (join (leaf valid513 (by decide +kernel)) (join (leaf valid514 (by decide +kernel)) (leaf valid515 (by decide +kernel)))))) (join (join (join (leaf valid516 (by decide +kernel)) (join (leaf valid517 (by decide +kernel)) (leaf valid518 (by decide +kernel)))) (join (leaf valid519 (by decide +kernel)) (join (leaf valid520 (by decide +kernel)) (leaf valid521 (by decide +kernel))))) (join (join (leaf valid522 (by decide +kernel)) (join (leaf valid523 (by decide +kernel)) (leaf valid524 (by decide +kernel)))) (join (leaf valid525 (by decide +kernel)) (join (leaf valid526 (by decide +kernel)) (leaf valid527 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe22 : Safe Row314CompFiveGraph.part22 :=
  (join (join (join (join (leaf valid528 (by decide +kernel)) (join (leaf valid529 (by decide +kernel)) (leaf valid530 (by decide +kernel)))) (join (leaf valid531 (by decide +kernel)) (join (leaf valid532 (by decide +kernel)) (leaf valid533 (by decide +kernel))))) (join (join (leaf valid534 (by decide +kernel)) (join (leaf valid535 (by decide +kernel)) (leaf valid536 (by decide +kernel)))) (join (leaf valid537 (by decide +kernel)) (join (leaf valid538 (by decide +kernel)) (leaf valid539 (by decide +kernel)))))) (join (join (join (leaf valid540 (by decide +kernel)) (join (leaf valid541 (by decide +kernel)) (leaf valid542 (by decide +kernel)))) (join (leaf valid543 (by decide +kernel)) (join (leaf valid544 (by decide +kernel)) (leaf valid545 (by decide +kernel))))) (join (join (leaf valid546 (by decide +kernel)) (join (leaf valid547 (by decide +kernel)) (leaf valid548 (by decide +kernel)))) (join (leaf valid549 (by decide +kernel)) (join (leaf valid550 (by decide +kernel)) (leaf valid551 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe23 : Safe Row314CompFiveGraph.part23 :=
  (join (join (join (join (leaf valid552 (by decide +kernel)) (join (leaf valid553 (by decide +kernel)) (leaf valid554 (by decide +kernel)))) (join (leaf valid555 (by decide +kernel)) (join (leaf valid556 (by decide +kernel)) (leaf valid557 (by decide +kernel))))) (join (join (leaf valid558 (by decide +kernel)) (join (leaf valid559 (by decide +kernel)) (leaf valid560 (by decide +kernel)))) (join (leaf valid561 (by decide +kernel)) (join (leaf valid562 (by decide +kernel)) (leaf valid563 (by decide +kernel)))))) (join (join (join (leaf valid564 (by decide +kernel)) (join (leaf valid565 (by decide +kernel)) (leaf valid566 (by decide +kernel)))) (join (leaf valid567 (by decide +kernel)) (join (leaf valid568 (by decide +kernel)) (leaf valid569 (by decide +kernel))))) (join (join (leaf valid570 (by decide +kernel)) (join (leaf valid571 (by decide +kernel)) (leaf valid572 (by decide +kernel)))) (join (leaf valid573 (by decide +kernel)) (join (leaf valid574 (by decide +kernel)) (leaf valid575 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe24 : Safe Row314CompFiveGraph.part24 :=
  (join (join (join (join (leaf valid576 (by decide +kernel)) (join (leaf valid577 (by decide +kernel)) (leaf valid578 (by decide +kernel)))) (join (leaf valid579 (by decide +kernel)) (join (leaf valid580 (by decide +kernel)) (leaf valid581 (by decide +kernel))))) (join (join (leaf valid582 (by decide +kernel)) (join (leaf valid583 (by decide +kernel)) (leaf valid584 (by decide +kernel)))) (join (leaf valid585 (by decide +kernel)) (join (leaf valid586 (by decide +kernel)) (leaf valid587 (by decide +kernel)))))) (join (join (join (leaf valid588 (by decide +kernel)) (join (leaf valid589 (by decide +kernel)) (leaf valid590 (by decide +kernel)))) (join (leaf valid591 (by decide +kernel)) (join (leaf valid592 (by decide +kernel)) (leaf valid593 (by decide +kernel))))) (join (join (leaf valid594 (by decide +kernel)) (join (leaf valid595 (by decide +kernel)) (leaf valid596 (by decide +kernel)))) (join (leaf valid597 (by decide +kernel)) (join (leaf valid598 (by decide +kernel)) (leaf valid599 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof

open Row314CompFiveData
open Row314BatchTerminalGeometry
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000
theorem safe25 : Safe Row314CompFiveGraph.part25 :=
  (join (join (join (join (leaf valid600 (by decide +kernel)) (leaf valid601 (by decide +kernel))) (join (leaf valid602 (by decide +kernel)) (join (leaf valid603 (by decide +kernel)) (leaf valid604 (by decide +kernel))))) (join (join (leaf valid605 (by decide +kernel)) (leaf valid606 (by decide +kernel))) (join (leaf valid607 (by decide +kernel)) (join (leaf valid608 (by decide +kernel)) (leaf valid609 (by decide +kernel)))))) (join (join (join (leaf valid610 (by decide +kernel)) (leaf valid611 (by decide +kernel))) (join (leaf valid612 (by decide +kernel)) (join (leaf valid613 (by decide +kernel)) (leaf valid614 (by decide +kernel))))) (join (join (leaf valid615 (by decide +kernel)) (join (leaf valid616 (by decide +kernel)) (leaf valid617 (by decide +kernel)))) (join (leaf valid618 (by decide +kernel)) (join (leaf valid619 (by decide +kernel)) (leaf valid620 (by decide +kernel)))))))
end CollatzConjecture.Row314BatchTerminalProof
namespace CollatzConjecture.Row314BatchTerminalProof
open Row314BatchRetainedShield
open Row314BatchTerminalGeometry
open Row314BatchPointed (Discounted Callback weight)
open ThreeLowPairRank (Q)
open Row314CommonRank (Guard Paid Below parent)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private empty_promotion from Collatz.Community.Ledger.Row314BatchPointed
set_option exponentiation.threshold 2048
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem safe : Safe Row314CompFiveGraph.book :=
  (join (join (join (join safe0 (join safe1 safe2)) (join safe3 (join safe4 safe5))) (join (join safe6 (join safe7 safe8)) (join (join safe9 safe10) (join safe11 safe12)))) (join (join (join safe13 (join safe14 safe15)) (join safe16 (join safe17 safe18))) (join (join safe19 (join safe20 safe21)) (join (join safe22 safe23) (join safe24 safe25)))))
theorem no_discount {c : ℕ} (addr : c % modulus ∈ excluded) : ¬ Discounted c := by
  rintro ⟨_,h,_,_,_,⟨z,_,used,_⟩,_⟩
  exact (terminals safe used).1 addr

theorem extra_no_discount {c : ℕ} (addr : c % 1019215872 = 238775698) : ¬ Discounted c := by
  rintro ⟨_,h,_,_,_,⟨z,_,used,_⟩,_⟩
  exact (terminals safe used).2 addr

theorem stock_transfer {P : ℕ → Prop} {h : ℕ}
    (addr : parent h % modulus ∈ excluded ∨ parent h % 1019215872 = 238775698)
    (buy : Below stock P (parent h) → Q P (parent h))
    (below : Below weight P (parent h)) : Q P (parent h) :=
  buy (stock_below (addr.elim no_discount extra_no_discount) below)

theorem cell28_no_discount (t : ℕ) : ¬ Discounted (parent (Row314Cell28ThreeGates.index t)) := by
  apply no_discount
  have addr : parent (Row314Cell28ThreeGates.index t) % modulus = 1415314 := by
    unfold parent Row314Cell28ThreeGates.index modulus; omega
  rw [addr]; decide

theorem cell28 {P : ℕ → Prop} {h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (cb : Callback h) (whole : Row314Cell28ThreeGates.Whole h)
    (below : Below weight P (parent h)) : Q P (parent h) := by
  obtain ⟨t,rfl⟩ := whole
  exact cell28_pay inv cb (cell28_no_discount t) ⟨t,rfl⟩ below

private theorem extra_addr (a s z : ℕ) (base : (82+288*a)%1019215872=238775698)
    (step : 1019215872 ∣ 288*s) : parent (a+s*z)%1019215872=238775698 := by
  obtain ⟨k,eq⟩ := step
  have id : parent (a+s*z)=(82+288*a)+1019215872*(k*z) := by
    unfold parent; rw [Nat.mul_add,←Nat.mul_assoc,eq,Nat.mul_assoc,Nat.add_assoc]
  rw [id,Nat.add_mul_mod_self_left,base]

theorem three_floor {P : ℕ → Prop} {h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (hit : Row314MiddleThreeFloorCuts.Selected h) (below : Below weight P (parent h)) :
    Q P (parent h) := by
  have addr : parent h % 1019215872 = 238775698 := by
    rcases hit with ⟨z,rfl | rfl⟩
    · exact extra_addr 161276936769939098 (2^554*3^6) z (by decide +kernel) (by decide +kernel)
    · exact extra_addr 10162141133415818906 (2^541*3^6) z (by decide +kernel) (by decide +kernel)
  apply stock_transfer (Or.inr addr) _ below
  intro old
  apply Row314MiddleThreeFloorCuts.selected_paid (E:=fun _ => False) (L:=ThreeRow224Closed.scale) inv hit
  simpa only [empty_promotion] using old

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Paid weight h → ¬Row314BatchSeedCriterion.Covered h →
    ¬Row314Cell28ThreeGates.Whole h → ¬Row314MiddleThreeFloorCuts.Selected h →
    Below weight P (parent h) → Q P (parent h)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  rw [Row314BatchSeedCriterion.open_steps_iff]
  constructor
  · intro old h g cb np nc _ _ below; exact old h g cb np nc below
  · intro residual h g cb np nc below
    by_cases whole : Row314Cell28ThreeGates.Whole h
    · exact cell28 invariant cb whole below
    by_cases selected : Row314MiddleThreeFloorCuts.Selected h
    · exact three_floor invariant selected below
    exact residual h g cb np nc whole selected below

#print axioms no_discount
#print axioms cell28
#print axioms stock_transfer
#print axioms three_floor
#print axioms open_steps_iff
end CollatzConjecture.Row314BatchTerminalProof

namespace CollatzConjecture.Row314BatchTerminalProof
open Row314CommonRank (parent Below Guard)
open Row314BatchPointed (weight)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314BatchRetainedShield (stock_below)
open ThreeLowPairRank (Q)
open private extended_purchases empty_promotion from Collatz.Community.Ledger.Row314BatchPointed
open private guard_one live_of_guard from Collatz.Community.Ledger.Row314OwnTwoLift

/-- Every physical input of cell 28 is paid, including inputs outside the callback. -/
theorem cell28_all {P : ℕ → Prop} {h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (hit : Row314Cell28ThreeGates.Whole h) (below : Below weight P (parent h)) : Q P (parent h) := by
  obtain ⟨t,rfl⟩ := hit
  let h := Row314Cell28ThreeGates.index t
  have old := stock_below (cell28_no_discount t) below
  by_cases sh : Shield (parent h)
  · apply Row314Cell28ThreeGates.whole_pay (U:=fun _ => False) (L:=ThreeRow224Closed.scale)
      inv ⟨t,rfl⟩ sh
    simpa only [empty_promotion] using old
  have even : h%2=0 := by dsimp [h,Row314Cell28ThreeGates.index]; omega
  have addr : h=2*(h/2) := by omega
  have guard : Guard h := addr ▸ guard_one (h/2)
  exact (extended_purchases inv).one h even sh (live_of_guard guard) old

/-- A complete progression of guarded, Shield, nonterminal callers in cell 28. -/
theorem shield_witness (t : ℕ) :
    let h := Row314Cell28Reversed.index t
    Guard h ∧ Shield (parent h) ∧ Row314Cell28ThreeGates.Whole h ∧ ¬Row314BatchPointed.Discounted (parent h) := by
  let h := Row314Cell28Reversed.index t
  change Guard h ∧ Shield (parent h) ∧ Row314Cell28ThreeGates.Whole h ∧ _
  have even : h%2=0 := by dsimp [h,Row314Cell28Reversed.index]; omega
  have addr : h=2*(h/2) := by omega
  have guard : Guard h := addr ▸ guard_one (h/2)
  have sh := (TwoHelperCatalogCarry.donor_shields (R:=CheapSix) (fun _ hit => Or.inl hit) 4 t).2
  have s : Shield (parent h) := by
    change Shield (Row314TariffBottom.parent (Row314Cell28Reversed.index t))
    rwa [Row314Cell28Reversed.parent_index]
  obtain ⟨u,eq,_⟩ := Row314Cell28ThreeGates.contains_reversed (h:=h) ⟨t,rfl⟩
  refine ⟨guard,s,⟨u,eq⟩,?_⟩
  change ¬Row314BatchPointed.Discounted (parent h)
  rw [eq]; exact cell28_no_discount u

#print axioms cell28_all
#print axioms shield_witness
end CollatzConjecture.Row314BatchTerminalProof
