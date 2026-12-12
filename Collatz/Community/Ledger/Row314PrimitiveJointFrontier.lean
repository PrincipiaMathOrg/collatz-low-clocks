import Collatz.Community.Ledger.Row314NestedPhysicalCriterion
import Collatz.Community.Ledger.Row314BatchJointFrontier

namespace CollatzConjecture.Row314ActualTerminalBounds
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node)
open Row314CompFiveGraph (book Used)
open Row314CompFiveData (header)
open Row314OwnTwoLift (OwnOne)
open Row314CommonRank (Guard parent)
open Row314NestedSiblingRule (Base Mark)
open Row314BatchSiblingCircuits (stock)
open Row314NestedOriginAudit (Safe)
open private Cost ValidEdge from Collatz.Community.Ledger.Row314EnvelopePaths
open private matches_eq from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch
open private offset stride rebase_at cost_at from Collatz.Community.Ledger.Row224HeightThreeDAG
open private mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private live_of_guard ownOne_admissible from Collatz.Community.Ledger.Row314OwnTwoLift
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096

def lower (f g : Form) (k : ℕ) : Bool :=
  decide (f.constant≤k*g.constant ∧ f.slope≤k*g.slope)

def edgeTest (d : Claim) (e : Edge) : Bool :=
  lower d.form e.gate.form (if e.prior.isNone then 5 else 1)

def test (n : Node) : Bool := n.edges.all (edgeTest n.claim)

theorem lower_at {f g : Form} {k : ℕ} (ok : lower f g k=true) (u : ℕ) : value f u≤k*value g u := by
  obtain ⟨b,s⟩ := of_decide_eq_true ok
  unfold value
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_le_add b (Nat.mul_le_mul_right u s)

/-- A reference never shrinks from the physical owner to its child. The only
factor five is paid once, at the last primitive edge of the actual path. -/
theorem bounds (safe : Safe test book) {i u c : ℕ} (used : Used i u c) :
    ∀ {d : Claim}, header i=some d →
      OwnOne c ∧ c≤d.fee*value d.form u ∧ value d.form u≤5*c := by
  induction used with
  | @primitive i u n e found mem bare =>
    intro d hdr
    have valid : n.Valid header i := by simpa using book.valid i n found
    have agree := matches_eq valid.1 hdr
    subst d
    obtain ⟨_,_,_,_,edges,_⟩ := valid
    obtain ⟨_,_,cost⟩ : ValidEdge n.claim (n.claims header) e :=
      of_decide_eq_true (List.all_eq_true.mp edges e mem)
    simp only [Cost,bare] at cost
    obtain ⟨row,flat,apart,b,s⟩ := cost
    have lim := List.all_eq_true.mp (safe _ _ found) e mem
    refine ⟨⟨mod_val _ u _ _ row flat,avoids_at apart u⟩,?_,?_⟩
    · simpa using cost_at (f:=n.claim.form) (g:=e.gate.form) (fee:=n.claim.fee)
        (cost:=1) u (by simpa using b) (by simpa using s)
    · exact lower_at (by simpa [edgeTest,bare] using lim) u
  | @via i u n e k dst j c found mem ref dep _ child _ ih =>
    intro d hdr
    have valid : n.Valid header i := by simpa using book.valid i n found
    have agree := matches_eq valid.1 hdr
    subst d
    obtain ⟨_,_,_,_,edges,_⟩ := valid
    obtain ⟨_,_,cost⟩ : ValidEdge n.claim (n.claims header) e :=
      of_decide_eq_true (List.all_eq_true.mp edges e mem)
    simp only [Cost,ref,dep] at cost
    obtain ⟨reb,b,s⟩ := cost
    obtain ⟨own,budget,size⟩ := ih child
    rw [rebase_at reb u] at budget size
    have lim := List.all_eq_true.mp (safe _ _ found) e mem
    have first : value n.claim.form u≤value e.gate.form u := by
      simpa using lower_at (k:=1) (by simpa [edgeTest,ref] using lim) u
    exact ⟨own,budget.trans (cost_at u b s),first.trans size⟩

theorem outside_stock {c : ℕ} (own : OwnOne c) (off : ¬Row314FootRank.Foot c) :
    2^128*c ≤ stock c := by
  obtain ⟨h,addr,gd⟩ := ownOne_admissible c own
  have live : ThreeRow224Price.Live c := by rw [addr]; exact live_of_guard gd
  have row := own.1
  have outside : ¬Row314TwoFamilyIndependentFootprints.Shield c := fun sh =>
    off (Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset sh))
  change _ ≤ ThreeRow314Price.weight ThreeRow224Closed.scale _ _ c
  rw [ThreeRow314Price.at_open314 live (by omega),Row314TwoFamilyPrice.off_six _ (by omega),
    Row314FlexiblePrice.at_grade _ row outside]
  have grade := Row314OwnOneFullGradeTable.positive (Row314FootRank.idx c)
  exact Nat.mul_le_mul_right c (Row314FootRank.factor_mono (a:=1) grade)

theorem mark_used (safe : Safe test book) {extra : ℕ → Prop}
    (inc : ∀ h, Row314BatchPointed.Extra h → extra h) {h i z c : ℕ} {d : Claim}
    (gd : Guard h) (res : Base extra h) (five : h%8=7)
    (chosen : Row314CompFiveLocate.pick (h/8)=some ⟨i,d,z⟩) (used : Used i z c)
    (off : ¬Row314FootRank.Foot c) : Mark extra c := by
  obtain ⟨_,selected,hdr,addr,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [chosen] at selected
  cases Option.some.inj selected
  obtain ⟨own,budget,size⟩ := bounds safe used hdr
  have phys : value d.form z=parent h := addr.trans (by unfold parent; omega)
  rw [phys] at budget size
  have old : Row314BatchPointed.Residual h :=
    ⟨res.1,res.2.1,res.2.2.1,res.2.2.2.1,fun p => res.2.2.2.2 (inc h p)⟩
  refine ⟨own,h,gd,res,five,⟨⟨i,d,z⟩,chosen,used,budget⟩,?_⟩
  have cut := Row314BatchSiblingCircuits.fiveUpper gd old five
  have low := outside_stock own off
  change stock (parent h) ≤ stock c
  omega

#print axioms bounds
#print axioms outside_stock
#print axioms mark_used
end CollatzConjecture.Row314ActualTerminalBounds

namespace CollatzConjecture.Row314PrimitivePartner
open ThreeHeightSixGateCertificates (Form value Avoids)
open Row314EnvelopePaths (Edge)
open Row314EnvelopeFootprintBatch (Node)
open Row314CompFiveGraph (book Used)
open Row314NestedOriginAudit (Safe)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

/-- At the same local parameter, hitting the target form at outer parameter t
forces this partner to hit the requested helper at exactly that same t. -/
def aligns (target helper f g : Form) : Bool :=
  decide (target.slope*g.constant + helper.slope*target.constant =
      helper.slope*f.constant + target.slope*helper.constant ∧
    target.slope*g.slope = helper.slope*f.slope)

theorem align_at {target helper f g : Form} {u t : ℕ} (positive : 0<target.slope)
    (matched : aligns target helper f g=true) (hit : value f u=value target t) :
    value g u=value helper t := by
  obtain ⟨base,slope⟩ := of_decide_eq_true matched
  have align : target.slope*value g u + helper.slope*target.constant =
      helper.slope*value f u + target.slope*helper.constant := by
    unfold value
    calc
      _ = target.slope*g.constant + helper.slope*target.constant + (target.slope*g.slope)*u := by ring
      _ = helper.slope*f.constant + target.slope*helper.constant + (helper.slope*f.slope)*u := by rw [base,slope]
      _ = _ := by ring
  rw [hit] at align
  apply Nat.eq_of_mul_eq_mul_left positive
  unfold value at align ⊢
  nlinarith only [align]

def backed (target helper : Form) (n : Node) (e : Edge) : Bool :=
  e.prior.isSome || decide (Avoids e.gate.form.constant e.gate.form.slope target.slope
      (target.constant%target.slope)) ||
    n.edges.any (fun other => other.prior.isNone && aligns target helper e.gate.form other.gate.form)

def test (target helper : Form) (n : Node) : Bool := n.edges.all (backed target helper n)

/-- Only the last primitive gate needs a partner. Every ancestor inherits
both terminal references at its identical rebased parameter. -/
theorem follows {target helper : Form} (positive : 0<target.slope)
    (safe : Safe (test target helper) book) {i u c : ℕ} (used : Used i u c) :
    ∀ {t : ℕ}, c=value target t → Used i u (value helper t) := by
  induction used with
  | @primitive i u n e found mem bare =>
    intro t hit
    have checked := List.all_eq_true.mp (safe _ _ found) e mem
    simp only [backed,bare,Option.isSome_none,Bool.false_or] at checked
    rcases Bool.or_eq_true_iff.mp checked with apart | paired
    · exfalso
      apply (avoids_at (of_decide_eq_true apart) u)
      change value e.gate.form u%target.slope=_
      rw [hit]
      simp [value,Nat.add_mod]
    · obtain ⟨g,member,cert⟩ := List.any_eq_true.mp paired
      obtain ⟨prim,comp⟩ := Bool.and_eq_true_iff.mp cert
      rw [←align_at positive comp hit]
      exact Row314AffineTerminals.Terminal.primitive found member (by simpa using prim)
  | @via i u n e k dst j c found mem ref dep member child _ ih =>
    intro t hit
    exact Row314AffineTerminals.Terminal.via found mem ref dep member child (ih hit)

#print axioms align_at
#print axioms follows
end CollatzConjecture.Row314PrimitivePartner

namespace CollatzConjecture.Row314GradedTerminalAudit
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopeFootprintBatch (Node)
open Row314NestedOriginAudit (Safe leaf join)
open Row314CompFiveData
set_option maxRecDepth 120000
set_option maxHeartbeats 240000000
set_option exponentiation.threshold 4096

def caller : Form := ⟨2250894571263442,9618527719784448⟩
def donor : Form := ⟨333465862409362,1424967069597696⟩

def test (n : Node) : Bool :=
  Row314ActualTerminalBounds.test n && Row314PrimitivePartner.test caller donor n

theorem safe0 : Safe test Row314CompFiveGraph.part0 :=
  (join (join (join (join (leaf valid0 (by decide +kernel)) (join (leaf valid1 (by decide +kernel)) (leaf valid2 (by decide +kernel)))) (join (leaf valid3 (by decide +kernel)) (join (leaf valid4 (by decide +kernel)) (leaf valid5 (by decide +kernel))))) (join (join (leaf valid6 (by decide +kernel)) (join (leaf valid7 (by decide +kernel)) (leaf valid8 (by decide +kernel)))) (join (leaf valid9 (by decide +kernel)) (join (leaf valid10 (by decide +kernel)) (leaf valid11 (by decide +kernel)))))) (join (join (join (leaf valid12 (by decide +kernel)) (join (leaf valid13 (by decide +kernel)) (leaf valid14 (by decide +kernel)))) (join (leaf valid15 (by decide +kernel)) (join (leaf valid16 (by decide +kernel)) (leaf valid17 (by decide +kernel))))) (join (join (leaf valid18 (by decide +kernel)) (join (leaf valid19 (by decide +kernel)) (leaf valid20 (by decide +kernel)))) (join (leaf valid21 (by decide +kernel)) (join (leaf valid22 (by decide +kernel)) (leaf valid23 (by decide +kernel)))))))

theorem safe1 : Safe test Row314CompFiveGraph.part1 :=
  (join (join (join (join (leaf valid24 (by decide +kernel)) (join (leaf valid25 (by decide +kernel)) (leaf valid26 (by decide +kernel)))) (join (leaf valid27 (by decide +kernel)) (join (leaf valid28 (by decide +kernel)) (leaf valid29 (by decide +kernel))))) (join (join (leaf valid30 (by decide +kernel)) (join (leaf valid31 (by decide +kernel)) (leaf valid32 (by decide +kernel)))) (join (leaf valid33 (by decide +kernel)) (join (leaf valid34 (by decide +kernel)) (leaf valid35 (by decide +kernel)))))) (join (join (join (leaf valid36 (by decide +kernel)) (join (leaf valid37 (by decide +kernel)) (leaf valid38 (by decide +kernel)))) (join (leaf valid39 (by decide +kernel)) (join (leaf valid40 (by decide +kernel)) (leaf valid41 (by decide +kernel))))) (join (join (leaf valid42 (by decide +kernel)) (join (leaf valid43 (by decide +kernel)) (leaf valid44 (by decide +kernel)))) (join (leaf valid45 (by decide +kernel)) (join (leaf valid46 (by decide +kernel)) (leaf valid47 (by decide +kernel)))))))

theorem safe2 : Safe test Row314CompFiveGraph.part2 :=
  (join (join (join (join (leaf valid48 (by decide +kernel)) (join (leaf valid49 (by decide +kernel)) (leaf valid50 (by decide +kernel)))) (join (leaf valid51 (by decide +kernel)) (join (leaf valid52 (by decide +kernel)) (leaf valid53 (by decide +kernel))))) (join (join (leaf valid54 (by decide +kernel)) (join (leaf valid55 (by decide +kernel)) (leaf valid56 (by decide +kernel)))) (join (leaf valid57 (by decide +kernel)) (join (leaf valid58 (by decide +kernel)) (leaf valid59 (by decide +kernel)))))) (join (join (join (leaf valid60 (by decide +kernel)) (join (leaf valid61 (by decide +kernel)) (leaf valid62 (by decide +kernel)))) (join (leaf valid63 (by decide +kernel)) (join (leaf valid64 (by decide +kernel)) (leaf valid65 (by decide +kernel))))) (join (join (leaf valid66 (by decide +kernel)) (join (leaf valid67 (by decide +kernel)) (leaf valid68 (by decide +kernel)))) (join (leaf valid69 (by decide +kernel)) (join (leaf valid70 (by decide +kernel)) (leaf valid71 (by decide +kernel)))))))

theorem safe3 : Safe test Row314CompFiveGraph.part3 :=
  (join (join (join (join (leaf valid72 (by decide +kernel)) (join (leaf valid73 (by decide +kernel)) (leaf valid74 (by decide +kernel)))) (join (leaf valid75 (by decide +kernel)) (join (leaf valid76 (by decide +kernel)) (leaf valid77 (by decide +kernel))))) (join (join (leaf valid78 (by decide +kernel)) (join (leaf valid79 (by decide +kernel)) (leaf valid80 (by decide +kernel)))) (join (leaf valid81 (by decide +kernel)) (join (leaf valid82 (by decide +kernel)) (leaf valid83 (by decide +kernel)))))) (join (join (join (leaf valid84 (by decide +kernel)) (join (leaf valid85 (by decide +kernel)) (leaf valid86 (by decide +kernel)))) (join (leaf valid87 (by decide +kernel)) (join (leaf valid88 (by decide +kernel)) (leaf valid89 (by decide +kernel))))) (join (join (leaf valid90 (by decide +kernel)) (join (leaf valid91 (by decide +kernel)) (leaf valid92 (by decide +kernel)))) (join (leaf valid93 (by decide +kernel)) (join (leaf valid94 (by decide +kernel)) (leaf valid95 (by decide +kernel)))))))

theorem safe4 : Safe test Row314CompFiveGraph.part4 :=
  (join (join (join (join (leaf valid96 (by decide +kernel)) (join (leaf valid97 (by decide +kernel)) (leaf valid98 (by decide +kernel)))) (join (leaf valid99 (by decide +kernel)) (join (leaf valid100 (by decide +kernel)) (leaf valid101 (by decide +kernel))))) (join (join (leaf valid102 (by decide +kernel)) (join (leaf valid103 (by decide +kernel)) (leaf valid104 (by decide +kernel)))) (join (leaf valid105 (by decide +kernel)) (join (leaf valid106 (by decide +kernel)) (leaf valid107 (by decide +kernel)))))) (join (join (join (leaf valid108 (by decide +kernel)) (join (leaf valid109 (by decide +kernel)) (leaf valid110 (by decide +kernel)))) (join (leaf valid111 (by decide +kernel)) (join (leaf valid112 (by decide +kernel)) (leaf valid113 (by decide +kernel))))) (join (join (leaf valid114 (by decide +kernel)) (join (leaf valid115 (by decide +kernel)) (leaf valid116 (by decide +kernel)))) (join (leaf valid117 (by decide +kernel)) (join (leaf valid118 (by decide +kernel)) (leaf valid119 (by decide +kernel)))))))

theorem safe5 : Safe test Row314CompFiveGraph.part5 :=
  (join (join (join (join (leaf valid120 (by decide +kernel)) (join (leaf valid121 (by decide +kernel)) (leaf valid122 (by decide +kernel)))) (join (leaf valid123 (by decide +kernel)) (join (leaf valid124 (by decide +kernel)) (leaf valid125 (by decide +kernel))))) (join (join (leaf valid126 (by decide +kernel)) (join (leaf valid127 (by decide +kernel)) (leaf valid128 (by decide +kernel)))) (join (leaf valid129 (by decide +kernel)) (join (leaf valid130 (by decide +kernel)) (leaf valid131 (by decide +kernel)))))) (join (join (join (leaf valid132 (by decide +kernel)) (join (leaf valid133 (by decide +kernel)) (leaf valid134 (by decide +kernel)))) (join (leaf valid135 (by decide +kernel)) (join (leaf valid136 (by decide +kernel)) (leaf valid137 (by decide +kernel))))) (join (join (leaf valid138 (by decide +kernel)) (join (leaf valid139 (by decide +kernel)) (leaf valid140 (by decide +kernel)))) (join (leaf valid141 (by decide +kernel)) (join (leaf valid142 (by decide +kernel)) (leaf valid143 (by decide +kernel)))))))

theorem safe6 : Safe test Row314CompFiveGraph.part6 :=
  (join (join (join (join (leaf valid144 (by decide +kernel)) (join (leaf valid145 (by decide +kernel)) (leaf valid146 (by decide +kernel)))) (join (leaf valid147 (by decide +kernel)) (join (leaf valid148 (by decide +kernel)) (leaf valid149 (by decide +kernel))))) (join (join (leaf valid150 (by decide +kernel)) (join (leaf valid151 (by decide +kernel)) (leaf valid152 (by decide +kernel)))) (join (leaf valid153 (by decide +kernel)) (join (leaf valid154 (by decide +kernel)) (leaf valid155 (by decide +kernel)))))) (join (join (join (leaf valid156 (by decide +kernel)) (join (leaf valid157 (by decide +kernel)) (leaf valid158 (by decide +kernel)))) (join (leaf valid159 (by decide +kernel)) (join (leaf valid160 (by decide +kernel)) (leaf valid161 (by decide +kernel))))) (join (join (leaf valid162 (by decide +kernel)) (join (leaf valid163 (by decide +kernel)) (leaf valid164 (by decide +kernel)))) (join (leaf valid165 (by decide +kernel)) (join (leaf valid166 (by decide +kernel)) (leaf valid167 (by decide +kernel)))))))

theorem safe7 : Safe test Row314CompFiveGraph.part7 :=
  (join (join (join (join (leaf valid168 (by decide +kernel)) (join (leaf valid169 (by decide +kernel)) (leaf valid170 (by decide +kernel)))) (join (leaf valid171 (by decide +kernel)) (join (leaf valid172 (by decide +kernel)) (leaf valid173 (by decide +kernel))))) (join (join (leaf valid174 (by decide +kernel)) (join (leaf valid175 (by decide +kernel)) (leaf valid176 (by decide +kernel)))) (join (leaf valid177 (by decide +kernel)) (join (leaf valid178 (by decide +kernel)) (leaf valid179 (by decide +kernel)))))) (join (join (join (leaf valid180 (by decide +kernel)) (join (leaf valid181 (by decide +kernel)) (leaf valid182 (by decide +kernel)))) (join (leaf valid183 (by decide +kernel)) (join (leaf valid184 (by decide +kernel)) (leaf valid185 (by decide +kernel))))) (join (join (leaf valid186 (by decide +kernel)) (join (leaf valid187 (by decide +kernel)) (leaf valid188 (by decide +kernel)))) (join (leaf valid189 (by decide +kernel)) (join (leaf valid190 (by decide +kernel)) (leaf valid191 (by decide +kernel)))))))

theorem safe8 : Safe test Row314CompFiveGraph.part8 :=
  (join (join (join (join (leaf valid192 (by decide +kernel)) (join (leaf valid193 (by decide +kernel)) (leaf valid194 (by decide +kernel)))) (join (leaf valid195 (by decide +kernel)) (join (leaf valid196 (by decide +kernel)) (leaf valid197 (by decide +kernel))))) (join (join (leaf valid198 (by decide +kernel)) (join (leaf valid199 (by decide +kernel)) (leaf valid200 (by decide +kernel)))) (join (leaf valid201 (by decide +kernel)) (join (leaf valid202 (by decide +kernel)) (leaf valid203 (by decide +kernel)))))) (join (join (join (leaf valid204 (by decide +kernel)) (join (leaf valid205 (by decide +kernel)) (leaf valid206 (by decide +kernel)))) (join (leaf valid207 (by decide +kernel)) (join (leaf valid208 (by decide +kernel)) (leaf valid209 (by decide +kernel))))) (join (join (leaf valid210 (by decide +kernel)) (join (leaf valid211 (by decide +kernel)) (leaf valid212 (by decide +kernel)))) (join (leaf valid213 (by decide +kernel)) (join (leaf valid214 (by decide +kernel)) (leaf valid215 (by decide +kernel)))))))

theorem safe9 : Safe test Row314CompFiveGraph.part9 :=
  (join (join (join (join (leaf valid216 (by decide +kernel)) (join (leaf valid217 (by decide +kernel)) (leaf valid218 (by decide +kernel)))) (join (leaf valid219 (by decide +kernel)) (join (leaf valid220 (by decide +kernel)) (leaf valid221 (by decide +kernel))))) (join (join (leaf valid222 (by decide +kernel)) (join (leaf valid223 (by decide +kernel)) (leaf valid224 (by decide +kernel)))) (join (leaf valid225 (by decide +kernel)) (join (leaf valid226 (by decide +kernel)) (leaf valid227 (by decide +kernel)))))) (join (join (join (leaf valid228 (by decide +kernel)) (join (leaf valid229 (by decide +kernel)) (leaf valid230 (by decide +kernel)))) (join (leaf valid231 (by decide +kernel)) (join (leaf valid232 (by decide +kernel)) (leaf valid233 (by decide +kernel))))) (join (join (leaf valid234 (by decide +kernel)) (join (leaf valid235 (by decide +kernel)) (leaf valid236 (by decide +kernel)))) (join (leaf valid237 (by decide +kernel)) (join (leaf valid238 (by decide +kernel)) (leaf valid239 (by decide +kernel)))))))

theorem safe10 : Safe test Row314CompFiveGraph.part10 :=
  (join (join (join (join (leaf valid240 (by decide +kernel)) (join (leaf valid241 (by decide +kernel)) (leaf valid242 (by decide +kernel)))) (join (leaf valid243 (by decide +kernel)) (join (leaf valid244 (by decide +kernel)) (leaf valid245 (by decide +kernel))))) (join (join (leaf valid246 (by decide +kernel)) (join (leaf valid247 (by decide +kernel)) (leaf valid248 (by decide +kernel)))) (join (leaf valid249 (by decide +kernel)) (join (leaf valid250 (by decide +kernel)) (leaf valid251 (by decide +kernel)))))) (join (join (join (leaf valid252 (by decide +kernel)) (join (leaf valid253 (by decide +kernel)) (leaf valid254 (by decide +kernel)))) (join (leaf valid255 (by decide +kernel)) (join (leaf valid256 (by decide +kernel)) (leaf valid257 (by decide +kernel))))) (join (join (leaf valid258 (by decide +kernel)) (join (leaf valid259 (by decide +kernel)) (leaf valid260 (by decide +kernel)))) (join (leaf valid261 (by decide +kernel)) (join (leaf valid262 (by decide +kernel)) (leaf valid263 (by decide +kernel)))))))

theorem safe11 : Safe test Row314CompFiveGraph.part11 :=
  (join (join (join (join (leaf valid264 (by decide +kernel)) (join (leaf valid265 (by decide +kernel)) (leaf valid266 (by decide +kernel)))) (join (leaf valid267 (by decide +kernel)) (join (leaf valid268 (by decide +kernel)) (leaf valid269 (by decide +kernel))))) (join (join (leaf valid270 (by decide +kernel)) (join (leaf valid271 (by decide +kernel)) (leaf valid272 (by decide +kernel)))) (join (leaf valid273 (by decide +kernel)) (join (leaf valid274 (by decide +kernel)) (leaf valid275 (by decide +kernel)))))) (join (join (join (leaf valid276 (by decide +kernel)) (join (leaf valid277 (by decide +kernel)) (leaf valid278 (by decide +kernel)))) (join (leaf valid279 (by decide +kernel)) (join (leaf valid280 (by decide +kernel)) (leaf valid281 (by decide +kernel))))) (join (join (leaf valid282 (by decide +kernel)) (join (leaf valid283 (by decide +kernel)) (leaf valid284 (by decide +kernel)))) (join (leaf valid285 (by decide +kernel)) (join (leaf valid286 (by decide +kernel)) (leaf valid287 (by decide +kernel)))))))

theorem safe12 : Safe test Row314CompFiveGraph.part12 :=
  (join (join (join (join (leaf valid288 (by decide +kernel)) (join (leaf valid289 (by decide +kernel)) (leaf valid290 (by decide +kernel)))) (join (leaf valid291 (by decide +kernel)) (join (leaf valid292 (by decide +kernel)) (leaf valid293 (by decide +kernel))))) (join (join (leaf valid294 (by decide +kernel)) (join (leaf valid295 (by decide +kernel)) (leaf valid296 (by decide +kernel)))) (join (leaf valid297 (by decide +kernel)) (join (leaf valid298 (by decide +kernel)) (leaf valid299 (by decide +kernel)))))) (join (join (join (leaf valid300 (by decide +kernel)) (join (leaf valid301 (by decide +kernel)) (leaf valid302 (by decide +kernel)))) (join (leaf valid303 (by decide +kernel)) (join (leaf valid304 (by decide +kernel)) (leaf valid305 (by decide +kernel))))) (join (join (leaf valid306 (by decide +kernel)) (join (leaf valid307 (by decide +kernel)) (leaf valid308 (by decide +kernel)))) (join (leaf valid309 (by decide +kernel)) (join (leaf valid310 (by decide +kernel)) (leaf valid311 (by decide +kernel)))))))

theorem safe13 : Safe test Row314CompFiveGraph.part13 :=
  (join (join (join (join (leaf valid312 (by decide +kernel)) (join (leaf valid313 (by decide +kernel)) (leaf valid314 (by decide +kernel)))) (join (leaf valid315 (by decide +kernel)) (join (leaf valid316 (by decide +kernel)) (leaf valid317 (by decide +kernel))))) (join (join (leaf valid318 (by decide +kernel)) (join (leaf valid319 (by decide +kernel)) (leaf valid320 (by decide +kernel)))) (join (leaf valid321 (by decide +kernel)) (join (leaf valid322 (by decide +kernel)) (leaf valid323 (by decide +kernel)))))) (join (join (join (leaf valid324 (by decide +kernel)) (join (leaf valid325 (by decide +kernel)) (leaf valid326 (by decide +kernel)))) (join (leaf valid327 (by decide +kernel)) (join (leaf valid328 (by decide +kernel)) (leaf valid329 (by decide +kernel))))) (join (join (leaf valid330 (by decide +kernel)) (join (leaf valid331 (by decide +kernel)) (leaf valid332 (by decide +kernel)))) (join (leaf valid333 (by decide +kernel)) (join (leaf valid334 (by decide +kernel)) (leaf valid335 (by decide +kernel)))))))

theorem safe14 : Safe test Row314CompFiveGraph.part14 :=
  (join (join (join (join (leaf valid336 (by decide +kernel)) (join (leaf valid337 (by decide +kernel)) (leaf valid338 (by decide +kernel)))) (join (leaf valid339 (by decide +kernel)) (join (leaf valid340 (by decide +kernel)) (leaf valid341 (by decide +kernel))))) (join (join (leaf valid342 (by decide +kernel)) (join (leaf valid343 (by decide +kernel)) (leaf valid344 (by decide +kernel)))) (join (leaf valid345 (by decide +kernel)) (join (leaf valid346 (by decide +kernel)) (leaf valid347 (by decide +kernel)))))) (join (join (join (leaf valid348 (by decide +kernel)) (join (leaf valid349 (by decide +kernel)) (leaf valid350 (by decide +kernel)))) (join (leaf valid351 (by decide +kernel)) (join (leaf valid352 (by decide +kernel)) (leaf valid353 (by decide +kernel))))) (join (join (leaf valid354 (by decide +kernel)) (join (leaf valid355 (by decide +kernel)) (leaf valid356 (by decide +kernel)))) (join (leaf valid357 (by decide +kernel)) (join (leaf valid358 (by decide +kernel)) (leaf valid359 (by decide +kernel)))))))

theorem safe15 : Safe test Row314CompFiveGraph.part15 :=
  (join (join (join (join (leaf valid360 (by decide +kernel)) (join (leaf valid361 (by decide +kernel)) (leaf valid362 (by decide +kernel)))) (join (leaf valid363 (by decide +kernel)) (join (leaf valid364 (by decide +kernel)) (leaf valid365 (by decide +kernel))))) (join (join (leaf valid366 (by decide +kernel)) (join (leaf valid367 (by decide +kernel)) (leaf valid368 (by decide +kernel)))) (join (leaf valid369 (by decide +kernel)) (join (leaf valid370 (by decide +kernel)) (leaf valid371 (by decide +kernel)))))) (join (join (join (leaf valid372 (by decide +kernel)) (join (leaf valid373 (by decide +kernel)) (leaf valid374 (by decide +kernel)))) (join (leaf valid375 (by decide +kernel)) (join (leaf valid376 (by decide +kernel)) (leaf valid377 (by decide +kernel))))) (join (join (leaf valid378 (by decide +kernel)) (join (leaf valid379 (by decide +kernel)) (leaf valid380 (by decide +kernel)))) (join (leaf valid381 (by decide +kernel)) (join (leaf valid382 (by decide +kernel)) (leaf valid383 (by decide +kernel)))))))

theorem safe16 : Safe test Row314CompFiveGraph.part16 :=
  (join (join (join (join (leaf valid384 (by decide +kernel)) (join (leaf valid385 (by decide +kernel)) (leaf valid386 (by decide +kernel)))) (join (leaf valid387 (by decide +kernel)) (join (leaf valid388 (by decide +kernel)) (leaf valid389 (by decide +kernel))))) (join (join (leaf valid390 (by decide +kernel)) (join (leaf valid391 (by decide +kernel)) (leaf valid392 (by decide +kernel)))) (join (leaf valid393 (by decide +kernel)) (join (leaf valid394 (by decide +kernel)) (leaf valid395 (by decide +kernel)))))) (join (join (join (leaf valid396 (by decide +kernel)) (join (leaf valid397 (by decide +kernel)) (leaf valid398 (by decide +kernel)))) (join (leaf valid399 (by decide +kernel)) (join (leaf valid400 (by decide +kernel)) (leaf valid401 (by decide +kernel))))) (join (join (leaf valid402 (by decide +kernel)) (join (leaf valid403 (by decide +kernel)) (leaf valid404 (by decide +kernel)))) (join (leaf valid405 (by decide +kernel)) (join (leaf valid406 (by decide +kernel)) (leaf valid407 (by decide +kernel)))))))

theorem safe17 : Safe test Row314CompFiveGraph.part17 :=
  (join (join (join (join (leaf valid408 (by decide +kernel)) (join (leaf valid409 (by decide +kernel)) (leaf valid410 (by decide +kernel)))) (join (leaf valid411 (by decide +kernel)) (join (leaf valid412 (by decide +kernel)) (leaf valid413 (by decide +kernel))))) (join (join (leaf valid414 (by decide +kernel)) (join (leaf valid415 (by decide +kernel)) (leaf valid416 (by decide +kernel)))) (join (leaf valid417 (by decide +kernel)) (join (leaf valid418 (by decide +kernel)) (leaf valid419 (by decide +kernel)))))) (join (join (join (leaf valid420 (by decide +kernel)) (join (leaf valid421 (by decide +kernel)) (leaf valid422 (by decide +kernel)))) (join (leaf valid423 (by decide +kernel)) (join (leaf valid424 (by decide +kernel)) (leaf valid425 (by decide +kernel))))) (join (join (leaf valid426 (by decide +kernel)) (join (leaf valid427 (by decide +kernel)) (leaf valid428 (by decide +kernel)))) (join (leaf valid429 (by decide +kernel)) (join (leaf valid430 (by decide +kernel)) (leaf valid431 (by decide +kernel)))))))

theorem safe18 : Safe test Row314CompFiveGraph.part18 :=
  (join (join (join (join (leaf valid432 (by decide +kernel)) (join (leaf valid433 (by decide +kernel)) (leaf valid434 (by decide +kernel)))) (join (leaf valid435 (by decide +kernel)) (join (leaf valid436 (by decide +kernel)) (leaf valid437 (by decide +kernel))))) (join (join (leaf valid438 (by decide +kernel)) (join (leaf valid439 (by decide +kernel)) (leaf valid440 (by decide +kernel)))) (join (leaf valid441 (by decide +kernel)) (join (leaf valid442 (by decide +kernel)) (leaf valid443 (by decide +kernel)))))) (join (join (join (leaf valid444 (by decide +kernel)) (join (leaf valid445 (by decide +kernel)) (leaf valid446 (by decide +kernel)))) (join (leaf valid447 (by decide +kernel)) (join (leaf valid448 (by decide +kernel)) (leaf valid449 (by decide +kernel))))) (join (join (leaf valid450 (by decide +kernel)) (join (leaf valid451 (by decide +kernel)) (leaf valid452 (by decide +kernel)))) (join (leaf valid453 (by decide +kernel)) (join (leaf valid454 (by decide +kernel)) (leaf valid455 (by decide +kernel)))))))

theorem safe19 : Safe test Row314CompFiveGraph.part19 :=
  (join (join (join (join (leaf valid456 (by decide +kernel)) (join (leaf valid457 (by decide +kernel)) (leaf valid458 (by decide +kernel)))) (join (leaf valid459 (by decide +kernel)) (join (leaf valid460 (by decide +kernel)) (leaf valid461 (by decide +kernel))))) (join (join (leaf valid462 (by decide +kernel)) (join (leaf valid463 (by decide +kernel)) (leaf valid464 (by decide +kernel)))) (join (leaf valid465 (by decide +kernel)) (join (leaf valid466 (by decide +kernel)) (leaf valid467 (by decide +kernel)))))) (join (join (join (leaf valid468 (by decide +kernel)) (join (leaf valid469 (by decide +kernel)) (leaf valid470 (by decide +kernel)))) (join (leaf valid471 (by decide +kernel)) (join (leaf valid472 (by decide +kernel)) (leaf valid473 (by decide +kernel))))) (join (join (leaf valid474 (by decide +kernel)) (join (leaf valid475 (by decide +kernel)) (leaf valid476 (by decide +kernel)))) (join (leaf valid477 (by decide +kernel)) (join (leaf valid478 (by decide +kernel)) (leaf valid479 (by decide +kernel)))))))

theorem safe20 : Safe test Row314CompFiveGraph.part20 :=
  (join (join (join (join (leaf valid480 (by decide +kernel)) (join (leaf valid481 (by decide +kernel)) (leaf valid482 (by decide +kernel)))) (join (leaf valid483 (by decide +kernel)) (join (leaf valid484 (by decide +kernel)) (leaf valid485 (by decide +kernel))))) (join (join (leaf valid486 (by decide +kernel)) (join (leaf valid487 (by decide +kernel)) (leaf valid488 (by decide +kernel)))) (join (leaf valid489 (by decide +kernel)) (join (leaf valid490 (by decide +kernel)) (leaf valid491 (by decide +kernel)))))) (join (join (join (leaf valid492 (by decide +kernel)) (join (leaf valid493 (by decide +kernel)) (leaf valid494 (by decide +kernel)))) (join (leaf valid495 (by decide +kernel)) (join (leaf valid496 (by decide +kernel)) (leaf valid497 (by decide +kernel))))) (join (join (leaf valid498 (by decide +kernel)) (join (leaf valid499 (by decide +kernel)) (leaf valid500 (by decide +kernel)))) (join (leaf valid501 (by decide +kernel)) (join (leaf valid502 (by decide +kernel)) (leaf valid503 (by decide +kernel)))))))

theorem safe21 : Safe test Row314CompFiveGraph.part21 :=
  (join (join (join (join (leaf valid504 (by decide +kernel)) (join (leaf valid505 (by decide +kernel)) (leaf valid506 (by decide +kernel)))) (join (leaf valid507 (by decide +kernel)) (join (leaf valid508 (by decide +kernel)) (leaf valid509 (by decide +kernel))))) (join (join (leaf valid510 (by decide +kernel)) (join (leaf valid511 (by decide +kernel)) (leaf valid512 (by decide +kernel)))) (join (leaf valid513 (by decide +kernel)) (join (leaf valid514 (by decide +kernel)) (leaf valid515 (by decide +kernel)))))) (join (join (join (leaf valid516 (by decide +kernel)) (join (leaf valid517 (by decide +kernel)) (leaf valid518 (by decide +kernel)))) (join (leaf valid519 (by decide +kernel)) (join (leaf valid520 (by decide +kernel)) (leaf valid521 (by decide +kernel))))) (join (join (leaf valid522 (by decide +kernel)) (join (leaf valid523 (by decide +kernel)) (leaf valid524 (by decide +kernel)))) (join (leaf valid525 (by decide +kernel)) (join (leaf valid526 (by decide +kernel)) (leaf valid527 (by decide +kernel)))))))

theorem safe22 : Safe test Row314CompFiveGraph.part22 :=
  (join (join (join (join (leaf valid528 (by decide +kernel)) (join (leaf valid529 (by decide +kernel)) (leaf valid530 (by decide +kernel)))) (join (leaf valid531 (by decide +kernel)) (join (leaf valid532 (by decide +kernel)) (leaf valid533 (by decide +kernel))))) (join (join (leaf valid534 (by decide +kernel)) (join (leaf valid535 (by decide +kernel)) (leaf valid536 (by decide +kernel)))) (join (leaf valid537 (by decide +kernel)) (join (leaf valid538 (by decide +kernel)) (leaf valid539 (by decide +kernel)))))) (join (join (join (leaf valid540 (by decide +kernel)) (join (leaf valid541 (by decide +kernel)) (leaf valid542 (by decide +kernel)))) (join (leaf valid543 (by decide +kernel)) (join (leaf valid544 (by decide +kernel)) (leaf valid545 (by decide +kernel))))) (join (join (leaf valid546 (by decide +kernel)) (join (leaf valid547 (by decide +kernel)) (leaf valid548 (by decide +kernel)))) (join (leaf valid549 (by decide +kernel)) (join (leaf valid550 (by decide +kernel)) (leaf valid551 (by decide +kernel)))))))

theorem safe23 : Safe test Row314CompFiveGraph.part23 :=
  (join (join (join (join (leaf valid552 (by decide +kernel)) (join (leaf valid553 (by decide +kernel)) (leaf valid554 (by decide +kernel)))) (join (leaf valid555 (by decide +kernel)) (join (leaf valid556 (by decide +kernel)) (leaf valid557 (by decide +kernel))))) (join (join (leaf valid558 (by decide +kernel)) (join (leaf valid559 (by decide +kernel)) (leaf valid560 (by decide +kernel)))) (join (leaf valid561 (by decide +kernel)) (join (leaf valid562 (by decide +kernel)) (leaf valid563 (by decide +kernel)))))) (join (join (join (leaf valid564 (by decide +kernel)) (join (leaf valid565 (by decide +kernel)) (leaf valid566 (by decide +kernel)))) (join (leaf valid567 (by decide +kernel)) (join (leaf valid568 (by decide +kernel)) (leaf valid569 (by decide +kernel))))) (join (join (leaf valid570 (by decide +kernel)) (join (leaf valid571 (by decide +kernel)) (leaf valid572 (by decide +kernel)))) (join (leaf valid573 (by decide +kernel)) (join (leaf valid574 (by decide +kernel)) (leaf valid575 (by decide +kernel)))))))

theorem safe24 : Safe test Row314CompFiveGraph.part24 :=
  (join (join (join (join (leaf valid576 (by decide +kernel)) (join (leaf valid577 (by decide +kernel)) (leaf valid578 (by decide +kernel)))) (join (leaf valid579 (by decide +kernel)) (join (leaf valid580 (by decide +kernel)) (leaf valid581 (by decide +kernel))))) (join (join (leaf valid582 (by decide +kernel)) (join (leaf valid583 (by decide +kernel)) (leaf valid584 (by decide +kernel)))) (join (leaf valid585 (by decide +kernel)) (join (leaf valid586 (by decide +kernel)) (leaf valid587 (by decide +kernel)))))) (join (join (join (leaf valid588 (by decide +kernel)) (join (leaf valid589 (by decide +kernel)) (leaf valid590 (by decide +kernel)))) (join (leaf valid591 (by decide +kernel)) (join (leaf valid592 (by decide +kernel)) (leaf valid593 (by decide +kernel))))) (join (join (leaf valid594 (by decide +kernel)) (join (leaf valid595 (by decide +kernel)) (leaf valid596 (by decide +kernel)))) (join (leaf valid597 (by decide +kernel)) (join (leaf valid598 (by decide +kernel)) (leaf valid599 (by decide +kernel)))))))

theorem safe25 : Safe test Row314CompFiveGraph.part25 :=
  (join (join (join (join (leaf valid600 (by decide +kernel)) (leaf valid601 (by decide +kernel))) (join (leaf valid602 (by decide +kernel)) (join (leaf valid603 (by decide +kernel)) (leaf valid604 (by decide +kernel))))) (join (join (leaf valid605 (by decide +kernel)) (leaf valid606 (by decide +kernel))) (join (leaf valid607 (by decide +kernel)) (join (leaf valid608 (by decide +kernel)) (leaf valid609 (by decide +kernel)))))) (join (join (join (leaf valid610 (by decide +kernel)) (leaf valid611 (by decide +kernel))) (join (leaf valid612 (by decide +kernel)) (join (leaf valid613 (by decide +kernel)) (leaf valid614 (by decide +kernel))))) (join (join (leaf valid615 (by decide +kernel)) (join (leaf valid616 (by decide +kernel)) (leaf valid617 (by decide +kernel)))) (join (leaf valid618 (by decide +kernel)) (join (leaf valid619 (by decide +kernel)) (leaf valid620 (by decide +kernel)))))))

theorem safe : Safe test Row314CompFiveGraph.book :=
  (join (join (join (join safe0 (join safe1 safe2)) (join safe3 (join safe4 safe5))) (join (join safe6 (join safe7 safe8)) (join (join safe9 safe10) (join safe11 safe12)))) (join (join (join safe13 (join safe14 safe15)) (join safe16 (join safe17 safe18))) (join (join safe19 (join safe20 safe21)) (join (join safe22 safe23) (join safe24 safe25)))))

theorem bounds_safe : Safe Row314ActualTerminalBounds.test Row314CompFiveGraph.book := by
  intro i n found
  exact (Bool.and_eq_true_iff.mp (safe i n found)).1

theorem partner_safe : Safe (Row314PrimitivePartner.test caller donor) Row314CompFiveGraph.book := by
  intro i n found
  exact (Bool.and_eq_true_iff.mp (safe i n found)).2

#print axioms bounds_safe
#print axioms partner_safe
end CollatzConjecture.Row314GradedTerminalAudit

namespace CollatzConjecture.Row314GradedPhysicalPayments
open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open Row314FootRank (Foot CompanionBook)
open Row314EnvelopePaths (Claim)
open Row314CommonRank (Below Guard parent)
open Row314NestedSiblingRule (Base Mark price)
open Row314CompFiveGraph (Used)
open Row314OwnTwoLift (OwnOne)
open Row314NestedPhysicalPayments (off_foot)
open Row314GradedTerminalAudit (bounds_safe partner_safe caller donor)
open ThreeLowPairRank (Q)
open AffineHelperChain (Chain)
open private Extra Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
set_option exponentiation.threshold 4096

def Linked (extra : ℕ → Prop) (c : ℕ) : Prop :=
  ∃ h i d z, Guard h ∧ Base extra h ∧ h%8=7 ∧
    Row314CompFiveLocate.pick (h/8)=some ⟨i,d,z⟩ ∧ Used i z c

/-- On the entire complement of the old Foot catalogue, only the genuine
owner and its terminal matter. Admission, budget and stock cost follow. -/
theorem mark_iff_linked {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    {c : ℕ} (off : ¬Foot c) : Mark extra c ↔ Linked extra c := by
  constructor
  · rintro ⟨_,h,g,r,f,⟨⟨i,d,z⟩,chosen,used,_⟩,_⟩
    exact ⟨h,i,d,z,g,r,f,chosen,used⟩
  · rintro ⟨h,i,d,z,g,r,f,chosen,used⟩
    exact Row314ActualTerminalBounds.mark_used bounds_safe inc g r f chosen used off

/-- A discounted caller pays for any physically smaller circuit of off-Foot
helpers inherited from its actual terminal witness at the same parameter. -/
theorem marked_chain {extra P : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (C : Chain) (valid : C.Valid) (small : C.Small) (t : ℕ)
    (off : ∀ g ∈ C.hops, ¬Foot (value g.form t))
    (paired : ∀ g ∈ C.hops, ∀ {i z}, Used i z (value C.caller t) → Used i z (value g.form t))
    (marked : Mark extra (value C.caller t))
    (below : Below (price extra) P (value C.caller t)) : Q P (value C.caller t) := by
  classical
  have callerPrice : price extra (value C.caller t)=value C.caller t :=
    Row314CostlyTerminalLift.at_discount marked
  obtain ⟨_,h,guard,res,five,⟨⟨i,d,z⟩,sel,used,_⟩,_⟩ := marked
  apply C.pay inv valid t _ below
  intro g mem
  obtain ⟨pos,lt,mod⟩ := C.small_values small t g mem
  have mark := (mark_iff_linked inc (off g mem)).mpr
    ⟨h,i,d,z,guard,res,five,sel,paired g mem used⟩
  have unit : price extra (value g.form t)=value g.form t := Row314CostlyTerminalLift.at_discount mark
  exact ⟨pos,mod,(unit.trans_lt lt).trans_eq callerPrice.symm⟩

def clear (g : Gate) : Bool :=
  decide (Avoids caller.constant caller.slope g.form.slope (g.form.constant%g.form.slope)) &&
  decide (Avoids donor.constant donor.slope g.form.slope (g.form.constant%g.form.slope))

theorem registry {gs : List Gate} (book : CompanionBook gs) : gs.all clear=true := by
  cases book <;> decide +kernel

theorem outside (t : ℕ) : ¬Foot (value caller t) ∧ ¬Foot (value donor t) := by
  constructor <;> rintro ⟨gs,book,g,mem,res⟩
  · have test := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (registry book) g mem)).1
    exact (avoids_at (of_decide_eq_true test) t) res
  · have test := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (registry book) g mem)).2
    exact (avoids_at (of_decide_eq_true test) t) res

def circuit : Chain := ⟨caller,42,[⟨donor,false,44,44⟩],42⟩

/-- All original owners inherit the one primitive partner. No callback,
discount, selector or source assumptions are required. -/
theorem physical_pay {extra P : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : Below (price extra) P (value caller t)) : Q P (value caller t) := by
  obtain ⟨callerOff,donorOff⟩ := outside t
  have own : OwnOne (value caller t) := by
    change (2250894571263442+9618527719784448*t)%576=82 ∧
      (2250894571263442+9618527719784448*t)%147456≠65170
    omega
  apply off_foot inv own callerOff _ below
  apply marked_chain inc inv circuit (by decide +kernel) (by decide +kernel) t
  · intro g mem
    have e : g=⟨donor,false,44,44⟩ := List.mem_singleton.mp mem
    subst g
    exact donorOff
  · intro g mem i z used
    have e : g=⟨donor,false,44,44⟩ := List.mem_singleton.mp mem
    subst g
    exact Row314PrimitivePartner.follows (by decide) partner_safe used rfl

/-- The original uniform physical threshold for this helper fails on the
entire chart of owner 108. -/
theorem old_threshold_fails (t : ℕ) : value donor t < 2^35*(87346+373248*t) := by
  change 333465862409362+1424967069597696*t < 2^35*(87346+373248*t)
  omega

theorem selected108 (t : ℕ) : Row314CompFiveLocate.pick (199+486*t) =
    some ⟨108,⟨⟨87346,373248⟩,56358711168229⟩,1+3*t⟩ := by
  apply Row314UniqueSelectedOwner.pick_exact (f:=⟨460594,1119744⟩) (z:=t)
    (by decide +kernel) (by rfl) (by decide)
  · change 87346+373248*(1+3*t)=2098+2304*(199+486*t)
    omega
  · change 460594+1119744*t=87346+373248*(1+3*t)
    omega

theorem outside_prior (t : ℕ) : ¬Row314NestedPhysicalFamilies.Whole (value caller t) := by
  rintro (⟨s,eq⟩ | ⟨s,eq⟩)
  · change 2250894571263442+9618527719784448*t=460135862761352914+547187354725515264*s at eq
    omega
  · change 2250894571263442+9618527719784448*t=194437884514605082346386+306354878664883681886208*s at eq
    omega

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h →
    ¬Row314BatchSeedCriterion.Covered h → ¬Row314NestedPhysicalFamilies.Whole (parent h) →
    (¬∃ t, parent h=value caller t) → Below Row314CrossedFloorBatchCriterion.weight P (parent h) →
    Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314NestedPhysicalFamilies.SuccessorRemaining P ↔ Remaining P := by
  constructor
  · intro prior h gd cb old seed priorCut _ below
    exact prior h gd cb old seed priorCut below
  · intro rest h gd cb old seed priorCut below
    by_cases hit : ∃ t, parent h=value caller t
    · obtain ⟨t,eq⟩ := hit
      rw [eq] at below ⊢
      exact physical_pay (extra:=Extra) (fun _ p => Or.inl p) inv t below
    exact rest h gd cb old seed priorCut hit below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314NestedPhysicalFamilies.successor_open_steps_iff.trans (remaining_iff invariant)

#print axioms mark_iff_linked
#print axioms marked_chain
#print axioms outside
#print axioms physical_pay
#print axioms old_threshold_fails
#print axioms selected108
#print axioms outside_prior
#print axioms open_steps_iff
end CollatzConjecture.Row314GradedPhysicalPayments

namespace CollatzConjecture.Row314PrimitiveLeafCriterion
open ThreeHeightSixGateCertificates (value)
open Row314EnvelopePaths (Edge)
open Row314EnvelopeFootprintBatch (Node)
open Row314FootRank (Foot)
open Row314CompFiveGraph (book Used)
open Row314CommonRank (Guard Below parent)
open Row314OwnTwoLift (OwnOne)
open Row314NestedSiblingRule (price Mark)
open Row314GradedPhysicalPayments (mark_iff_linked)
open ThreeLowPairRank (Q)
open AffineHelperChain (Chain)
open private Extra Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 4096

def Primitive (j v c : ℕ) : Prop :=
  ∃ n e, book.get j=some n ∧ e∈n.edges ∧ e.prior=none ∧ c=value e.gate.form v

/-- A primitive occurrence and a transport for every sibling share the same
reference chain to the actual original caller. -/
theorem leaf {i z c : ℕ} (used : Used i z c) :
    ∃ j v, Primitive j v c ∧ ∀ w, Used j v w → Used i z w := by
  induction used with
  | @primitive i z n e found mem bare =>
    exact ⟨i,z,⟨n,e,found,mem,bare,rfl⟩,fun _ other => other⟩
  | @via i z n e k dst j c found mem ref dep member hdr _ ih =>
    obtain ⟨j',v,primitive,carry⟩ := ih
    exact ⟨j',v,primitive,fun w source => Row314AffineTerminals.Terminal.via
      found mem ref dep member hdr (carry w source)⟩

/-- A circuit for the target using only off-Foot helpers present at this
leaf's own node and parameter. Its certificate is independent of ancestor owners. -/
def LocalCircuit (j v c : ℕ) : Prop :=
  ∃ C : Chain, ∃ t : ℕ, c=value C.caller t ∧ C.Valid ∧ C.Small ∧
    ∀ g ∈ C.hops, ¬Foot (value g.form t) ∧ Used j v (value g.form t)

def Unsupported (c : ℕ) : Prop :=
  ∃ j v, Primitive j v c ∧ ¬LocalCircuit j v c

/-- Every marked point all of whose primitive leaves have a local circuit is
paid from the original caller's induction hypothesis. -/
theorem pay_marked {extra P : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {c : ℕ} (mark : Mark extra c)
    (clear : ¬Unsupported c) (below : Below (price extra) P c) : Q P c := by
  classical
  have callerPrice : price extra c=c := Row314CostlyTerminalLift.at_discount mark
  obtain ⟨_,h,gd,res,five,⟨⟨i,d,z⟩,chosen,used,_⟩,_⟩ := mark
  obtain ⟨j,v,primitive,carry⟩ := leaf used
  have ok : LocalCircuit j v c := by
    by_contra none
    exact clear ⟨j,v,primitive,none⟩
  obtain ⟨C,t,rfl,valid,small,helpers⟩ := ok
  apply C.pay inv valid t _ below
  intro g mem
  obtain ⟨off,branch⟩ := helpers g mem
  have marked := (mark_iff_linked inc off).mpr ⟨h,i,d,z,gd,res,five,chosen,carry _ branch⟩
  have unit : price extra (value g.form t)=value g.form t := Row314CostlyTerminalLift.at_discount marked
  obtain ⟨pos,lower,mod⟩ := C.small_values small t g mem
  exact ⟨pos,mod,(unit.trans_lt lower).trans_eq callerPrice.symm⟩

theorem pay {extra P : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {c : ℕ} (own : OwnOne c)
    (outside : ¬Foot c) (clear : ¬Unsupported c) (below : Below (price extra) P c) : Q P c :=
  Row314NestedPhysicalPayments.off_foot inv own outside (fun m => pay_marked inc inv m clear) below

open Row314GradedTerminalAudit (caller donor partner_safe)
open Row314GradedPhysicalPayments (circuit outside)

theorem family_supported (t : ℕ) : ¬Unsupported (value caller t) := by
  rintro ⟨j,v,⟨n,e,found,mem,bare,hit⟩,missing⟩
  apply missing
  refine ⟨circuit,t,rfl,by decide +kernel,by decide +kernel,?_⟩
  intro g member
  have eq : g=⟨donor,false,44,44⟩ := List.mem_singleton.mp member
  subst g
  exact ⟨(outside t).2,Row314PrimitivePartner.follows (by decide) partner_safe
    (Row314AffineTerminals.Terminal.primitive found mem bare) hit.symm⟩

/-- Outside the old Foot catalogue only primitive leaves without a local
circuit can still be requested. The earlier named physical cuts are retained. -/
def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h →
    ¬Row314BatchSeedCriterion.Covered h → ¬Row314NestedPhysicalFamilies.Whole (parent h) →
    (Foot (parent h) ∨ Unsupported (parent h)) →
    Below Row314CrossedFloorBatchCriterion.weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314GradedPhysicalPayments.Remaining P ↔ Remaining P := by
  constructor
  · intro old h gd cb paid seed earlier keep below
    apply old h gd cb paid seed earlier _ below
    rintro ⟨t,hit⟩
    rw [hit] at keep
    exact keep.elim (outside t).1 (family_supported t)
  · intro next h gd cb paid seed earlier _ below
    by_cases keep : Foot (parent h) ∨ Unsupported (parent h)
    · exact next h gd cb paid seed earlier keep below
    exact pay (extra:=Extra) (fun _ p => Or.inl p) inv (Row314CostedPointed.only_height_one cb)
      (fun p => keep (.inl p)) (fun fail => keep (.inr fail)) below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314GradedPhysicalPayments.open_steps_iff.trans (remaining_iff invariant)

#print axioms leaf
#print axioms pay_marked
#print axioms pay
#print axioms family_supported
#print axioms open_steps_iff
end CollatzConjecture.Row314PrimitiveLeafCriterion

namespace CollatzConjecture.Row314PrimitiveJointFrontier
open Row314CommonRank (Guard Below parent)
open Row314CrossedFloorBatchCriterion (weight)
open Row314PrimitiveLeafCriterion (Unsupported)
open Row314FootRank (Foot)
open ThreeLowPairRank (Q)
open private Callback Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Row314PaidCrossed.PaidCrossed weight h →
    ¬Row314BatchSeedCriterion.Covered h → ¬Row314BatchFloorRay16.Cut (parent h) →
    ¬((parent h)%576=82 ∧ Row314BatchFloorAllScales.Covered (parent h) ∧
      ∃ m r, (m,r) ∈ Row314BatchShieldGeometry.charts ∧ parent h%m=r) →
    ¬((parent h)%576=82 ∧ Row314BatchMixedPrice.Covered (parent h)) →
    ¬Row314BatchJointFrontier.Quarter (parent h) → ¬Row314NestedPhysicalFamilies.Whole (parent h) →
    (Foot (parent h) ∨ Unsupported (parent h)) → Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314BatchJointFrontier.Remaining P ↔ Remaining P := by
  constructor
  · intro old h gd cb paid seed ray covered mixed quarter whole _ below
    exact old h gd cb paid seed ray covered mixed quarter whole below
  · intro next h gd cb paid seed ray covered mixed quarter whole below
    by_cases keep : Foot (parent h) ∨ Unsupported (parent h)
    · exact next h gd cb paid seed ray covered mixed quarter whole keep below
    exact Row314PrimitiveLeafCriterion.pay (extra:=Extra) (fun _ p => Or.inl p) inv
      (Row314CostedPointed.only_height_one cb) (fun p => keep (.inl p))
      (fun fail => keep (.inr fail)) below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314BatchJointFrontier.open_steps_iff.trans (remaining_iff invariant)

#print axioms remaining_iff
#print axioms open_steps_iff
end CollatzConjecture.Row314PrimitiveJointFrontier
