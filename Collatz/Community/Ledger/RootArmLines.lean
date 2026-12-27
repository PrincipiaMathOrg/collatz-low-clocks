import Collatz.Community.Ledger.WalletNativeRadius

/-!
# Direct owner arms on the literal companion-five graph
The comparison is at seven forward shortcut steps, with exact top arm
(243 O + 10)/128. We retain a larger set than RootArmLines
because replacing that endpoint by an inverse predecessor does not
supply a forward iterate. Reuse the nested growth theorem unchanged.
-/

namespace CollatzConjecture.RootArmLines
open Row314CheckedSegments (Segment)
open Row314EnvelopeFootprintBatch (Node Header)
open Row314EnvelopePaths (Edge Claim)
open ThreeHeightSixGateCertificates (value Form)
open private matches_eq from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch

structure Line where
  index : ℕ
  a : ℕ
  s : ℕ
  b : ℕ
  m : ℕ
  deriving DecidableEq

def shapes : List Line := [
⟨5,382258,2239488,402706,2359296⟩,
⟨24,57394,248832,102034,442368⟩,
⟨45,161074,2239488,286354,3981312⟩,
⟨87,15922,124416,28306,221184⟩,
⟨97,181810,248832,323218,442368⟩,
⟨156,78130,746496,138898,1327104⟩,
⟨196,942130,1119744,992530,1179648⟩,
⟨215,98866,1492992,175762,2654208⟩,
⟨398,11317042,80621568,2514898,17915904⟩,
⟨409,132249394,161243136,29388754,35831808⟩,
⟨835,9342514,13436928,13123090,18874368⟩,
⟨886,2895922,13436928,4067794,18874368⟩,
⟨1015,30023218,35831808,31629394,37748736⟩,
⟨1106,297010,995328,352018,1179648⟩,
⟨1195,7628338,17915904,8036434,18874368⟩,
⟨1600,28239922,80621568,52890130,150994944⟩,
⟨1638,68550706,80621568,128387602,150994944⟩,
⟨1667,16586290,161243136,17473618,169869312⟩,
⟨1872,98244658,241864704,184000978,452984832⟩,
⟨1924,106410034,161243136,199293778,301989888⟩,
⟨1951,57394,248832,102034,442368⟩,
⟨1953,98866,497664,175762,884736⟩,
⟨1955,264754,497664,470674,884736⟩,
⟨1956,430642,497664,765586,884736⟩,
⟨1958,409906,746496,161938,294912⟩,
⟨1958,409906,746496,91090,165888⟩,
⟨1959,140338,746496,249490,1327104⟩,
⟨1960,264754,746496,470674,1327104⟩,
⟨1972,1343026,4478976,530578,1769472⟩,
⟨1972,1343026,4478976,298450,995328⟩,
⟨1974,2836018,4478976,1120402,1769472⟩,
⟨1974,2836018,4478976,630226,995328⟩,
⟨1987,15922,124416,28306,221184⟩,
⟨1988,223282,248832,396946,442368⟩,
⟨1989,658738,746496,1171090,1327104⟩,
⟨1990,575794,746496,1023634,1327104⟩,
⟨1991,326962,746496,581266,1327104⟩,
⟨2007,244018,248832,433810,442368⟩,
⟨2008,347698,373248,618130,663552⟩,
⟨2011,161074,746496,286354,1327104⟩,
⟨2013,78130,1492992,138898,2654208⟩,
⟨2014,824626,1492992,1466002,2654208⟩,
⟨2018,98866,2239488,175762,3981312⟩,
⟨2043,3831346,4478976,6811282,7962624⟩,
⟨2047,845362,4478976,1502866,7962624⟩,
⟨2951,11022130,26873856,15482386,37748736⟩,
⟨3183,7651378,35831808,4030354,18874368⟩,
⟨3185,34525234,53747712,18186130,28311552⟩,
⟨3246,2490418,11943936,3151954,15116544⟩,
⟨3307,102193714,322486272,121118482,382205952⟩,
⟨3340,25788466,161243136,48298834,301989888⟩,
⟨3922,19692082,26873856,27660754,37748736⟩,
⟨3993,21051442,80621568,35524306,136048896⟩,
⟨4019,12701746,26873856,17841682,37748736⟩,
⟨4020,26138674,26873856,36716050,37748736⟩,
⟨4273,1502002,2239488,1582354,2359296⟩,
⟨4289,18586162,322486272,22028050,382205952⟩,
⟨4731,106165810,161243136,111845458,169869312⟩,
⟨4864,33529906,35831808,37721170,40310784⟩]

def raw (i : ℕ) (n : Node) (e : Edge) : Line :=
  ⟨i,n.claim.form.constant,n.claim.form.slope,e.gate.form.constant,e.gate.form.slope⟩

def ok (i : ℕ) (n : Node) (e : Edge) : Bool :=
  if e.prior.isSome then true else
  let w:=raw i n e
  decide (243*w.a+10<128*w.b ∧ 243*w.s≤128*w.m) ||
  decide (w.a%2304≠2098 ∧ w.s%2304=0) || decide (w∈shapes)

def node (_header : Header) (i : ℕ) (n : Node) :=
  n.edges.all (ok i n)
def batch (header : Header) : ℕ → List Node → Bool
  | _,[] => true
  | i,n::ns => node header i n && batch header (i+1) ns

def Checks {header : Header} {start count : ℕ} (book : Segment header start count) :=
  ∀ i n,book.get i=some n → node header (start+i) n=true

private theorem scan {header : Header} {i k : ℕ} {ns : List Node} {n : Node} (ok : batch header i ns=true) (at' : ns[k]?=some n) :
    node header (i+k) n=true := by
  induction ns generalizing i k with
  | nil => simp at at'
  | cons a ns ih =>
    obtain ⟨first,tail⟩:=Bool.and_eq_true_iff.mp ok
    cases k with
    | zero => simp at at';subst n;simpa using first
    | succ k => exact (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih tail at')

theorem leaf {header : Header} {start : ℕ} {nodes : List Node}
    (checked : Row314EnvelopeFootprintBatch.check header start nodes=true)
    (ok : batch header start nodes=true) : Checks (Row314CheckedSegments.ofList checked) := by
  intro i n found
  exact scan ok found

theorem join {header : Header} {start a b : ℕ} {l : Segment header start a}
    {r : Segment header (start+a) b} (left : Checks l) (right : Checks r) : Checks (Row314CheckedSegments.append l r) := by
  intro i n at'
  change (if i<a then l.get i else r.get (i-a))=some n at at'
  split at at'
  · exact left _ _ at'
  · have z:=right _ _ at'
    convert z using 2 <;> omega




theorem classify {header : Header} {length : ℕ} {book : Segment header 0 length}
    {i u c : ℕ} {r : Claim} (cert : Checks book) (hd : header i=some r)
    (direct : WalletNestedGrowth.Direct book i u c) (row : value r.form u%2304=2098)
    (cost : 128*c≤243*value r.form u+10) :
    ∃ w∈shapes,w.index=i ∧ value r.form u=w.a+w.s*u ∧ c=w.b+w.m*u :=by
  obtain ⟨n,e,atN,member,prim,rfl⟩:=direct
  have valid:=book.valid i n atN
  simp only [Nat.zero_add] at valid
  obtain rfl:=matches_eq valid.1 hd
  have pass:=List.all_eq_true.mp (cert i n atN) e member
  simp only [Nat.zero_add,ok,prim,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Bool.or_eq_true,
    decide_eq_true_eq,raw] at pass
  rcases pass with ((⟨small,slope⟩|⟨moda,mods⟩)|inside)
  · have scaled:=Nat.mul_le_mul_right u slope
    simp only [value,Nat.mul_add,←Nat.mul_assoc] at cost
    omega
  · simp only [value,Nat.add_mod,Nat.mul_mod,mods,Nat.zero_mul,Nat.add_zero,Nat.mod_mod] at row
    exact False.elim (moda (by simpa using row))
  · exact ⟨_,inside,rfl,rfl,rfl⟩
#print axioms classify

open Row314CompFiveData
set_option maxRecDepth 50000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 4000

private theorem safe0 : Checks Row314CompFiveGraph.part0 :=
  (join (join (join (join (leaf valid0 (by decide +kernel)) (join (leaf valid1 (by decide +kernel)) (leaf valid2 (by decide +kernel)))) (join (leaf valid3 (by decide +kernel)) (join (leaf valid4 (by decide +kernel)) (leaf valid5 (by decide +kernel))))) (join (join (leaf valid6 (by decide +kernel)) (join (leaf valid7 (by decide +kernel)) (leaf valid8 (by decide +kernel)))) (join (leaf valid9 (by decide +kernel)) (join (leaf valid10 (by decide +kernel)) (leaf valid11 (by decide +kernel)))))) (join (join (join (leaf valid12 (by decide +kernel)) (join (leaf valid13 (by decide +kernel)) (leaf valid14 (by decide +kernel)))) (join (leaf valid15 (by decide +kernel)) (join (leaf valid16 (by decide +kernel)) (leaf valid17 (by decide +kernel))))) (join (join (leaf valid18 (by decide +kernel)) (join (leaf valid19 (by decide +kernel)) (leaf valid20 (by decide +kernel)))) (join (leaf valid21 (by decide +kernel)) (join (leaf valid22 (by decide +kernel)) (leaf valid23 (by decide +kernel)))))))

private theorem safe1 : Checks Row314CompFiveGraph.part1 :=
  (join (join (join (join (leaf valid24 (by decide +kernel)) (join (leaf valid25 (by decide +kernel)) (leaf valid26 (by decide +kernel)))) (join (leaf valid27 (by decide +kernel)) (join (leaf valid28 (by decide +kernel)) (leaf valid29 (by decide +kernel))))) (join (join (leaf valid30 (by decide +kernel)) (join (leaf valid31 (by decide +kernel)) (leaf valid32 (by decide +kernel)))) (join (leaf valid33 (by decide +kernel)) (join (leaf valid34 (by decide +kernel)) (leaf valid35 (by decide +kernel)))))) (join (join (join (leaf valid36 (by decide +kernel)) (join (leaf valid37 (by decide +kernel)) (leaf valid38 (by decide +kernel)))) (join (leaf valid39 (by decide +kernel)) (join (leaf valid40 (by decide +kernel)) (leaf valid41 (by decide +kernel))))) (join (join (leaf valid42 (by decide +kernel)) (join (leaf valid43 (by decide +kernel)) (leaf valid44 (by decide +kernel)))) (join (leaf valid45 (by decide +kernel)) (join (leaf valid46 (by decide +kernel)) (leaf valid47 (by decide +kernel)))))))

private theorem safe2 : Checks Row314CompFiveGraph.part2 :=
  (join (join (join (join (leaf valid48 (by decide +kernel)) (join (leaf valid49 (by decide +kernel)) (leaf valid50 (by decide +kernel)))) (join (leaf valid51 (by decide +kernel)) (join (leaf valid52 (by decide +kernel)) (leaf valid53 (by decide +kernel))))) (join (join (leaf valid54 (by decide +kernel)) (join (leaf valid55 (by decide +kernel)) (leaf valid56 (by decide +kernel)))) (join (leaf valid57 (by decide +kernel)) (join (leaf valid58 (by decide +kernel)) (leaf valid59 (by decide +kernel)))))) (join (join (join (leaf valid60 (by decide +kernel)) (join (leaf valid61 (by decide +kernel)) (leaf valid62 (by decide +kernel)))) (join (leaf valid63 (by decide +kernel)) (join (leaf valid64 (by decide +kernel)) (leaf valid65 (by decide +kernel))))) (join (join (leaf valid66 (by decide +kernel)) (join (leaf valid67 (by decide +kernel)) (leaf valid68 (by decide +kernel)))) (join (leaf valid69 (by decide +kernel)) (join (leaf valid70 (by decide +kernel)) (leaf valid71 (by decide +kernel)))))))

private theorem safe3 : Checks Row314CompFiveGraph.part3 :=
  (join (join (join (join (leaf valid72 (by decide +kernel)) (join (leaf valid73 (by decide +kernel)) (leaf valid74 (by decide +kernel)))) (join (leaf valid75 (by decide +kernel)) (join (leaf valid76 (by decide +kernel)) (leaf valid77 (by decide +kernel))))) (join (join (leaf valid78 (by decide +kernel)) (join (leaf valid79 (by decide +kernel)) (leaf valid80 (by decide +kernel)))) (join (leaf valid81 (by decide +kernel)) (join (leaf valid82 (by decide +kernel)) (leaf valid83 (by decide +kernel)))))) (join (join (join (leaf valid84 (by decide +kernel)) (join (leaf valid85 (by decide +kernel)) (leaf valid86 (by decide +kernel)))) (join (leaf valid87 (by decide +kernel)) (join (leaf valid88 (by decide +kernel)) (leaf valid89 (by decide +kernel))))) (join (join (leaf valid90 (by decide +kernel)) (join (leaf valid91 (by decide +kernel)) (leaf valid92 (by decide +kernel)))) (join (leaf valid93 (by decide +kernel)) (join (leaf valid94 (by decide +kernel)) (leaf valid95 (by decide +kernel)))))))

private theorem safe4 : Checks Row314CompFiveGraph.part4 :=
  (join (join (join (join (leaf valid96 (by decide +kernel)) (join (leaf valid97 (by decide +kernel)) (leaf valid98 (by decide +kernel)))) (join (leaf valid99 (by decide +kernel)) (join (leaf valid100 (by decide +kernel)) (leaf valid101 (by decide +kernel))))) (join (join (leaf valid102 (by decide +kernel)) (join (leaf valid103 (by decide +kernel)) (leaf valid104 (by decide +kernel)))) (join (leaf valid105 (by decide +kernel)) (join (leaf valid106 (by decide +kernel)) (leaf valid107 (by decide +kernel)))))) (join (join (join (leaf valid108 (by decide +kernel)) (join (leaf valid109 (by decide +kernel)) (leaf valid110 (by decide +kernel)))) (join (leaf valid111 (by decide +kernel)) (join (leaf valid112 (by decide +kernel)) (leaf valid113 (by decide +kernel))))) (join (join (leaf valid114 (by decide +kernel)) (join (leaf valid115 (by decide +kernel)) (leaf valid116 (by decide +kernel)))) (join (leaf valid117 (by decide +kernel)) (join (leaf valid118 (by decide +kernel)) (leaf valid119 (by decide +kernel)))))))

private theorem safe5 : Checks Row314CompFiveGraph.part5 :=
  (join (join (join (join (leaf valid120 (by decide +kernel)) (join (leaf valid121 (by decide +kernel)) (leaf valid122 (by decide +kernel)))) (join (leaf valid123 (by decide +kernel)) (join (leaf valid124 (by decide +kernel)) (leaf valid125 (by decide +kernel))))) (join (join (leaf valid126 (by decide +kernel)) (join (leaf valid127 (by decide +kernel)) (leaf valid128 (by decide +kernel)))) (join (leaf valid129 (by decide +kernel)) (join (leaf valid130 (by decide +kernel)) (leaf valid131 (by decide +kernel)))))) (join (join (join (leaf valid132 (by decide +kernel)) (join (leaf valid133 (by decide +kernel)) (leaf valid134 (by decide +kernel)))) (join (leaf valid135 (by decide +kernel)) (join (leaf valid136 (by decide +kernel)) (leaf valid137 (by decide +kernel))))) (join (join (leaf valid138 (by decide +kernel)) (join (leaf valid139 (by decide +kernel)) (leaf valid140 (by decide +kernel)))) (join (leaf valid141 (by decide +kernel)) (join (leaf valid142 (by decide +kernel)) (leaf valid143 (by decide +kernel)))))))

private theorem safe6 : Checks Row314CompFiveGraph.part6 :=
  (join (join (join (join (leaf valid144 (by decide +kernel)) (join (leaf valid145 (by decide +kernel)) (leaf valid146 (by decide +kernel)))) (join (leaf valid147 (by decide +kernel)) (join (leaf valid148 (by decide +kernel)) (leaf valid149 (by decide +kernel))))) (join (join (leaf valid150 (by decide +kernel)) (join (leaf valid151 (by decide +kernel)) (leaf valid152 (by decide +kernel)))) (join (leaf valid153 (by decide +kernel)) (join (leaf valid154 (by decide +kernel)) (leaf valid155 (by decide +kernel)))))) (join (join (join (leaf valid156 (by decide +kernel)) (join (leaf valid157 (by decide +kernel)) (leaf valid158 (by decide +kernel)))) (join (leaf valid159 (by decide +kernel)) (join (leaf valid160 (by decide +kernel)) (leaf valid161 (by decide +kernel))))) (join (join (leaf valid162 (by decide +kernel)) (join (leaf valid163 (by decide +kernel)) (leaf valid164 (by decide +kernel)))) (join (leaf valid165 (by decide +kernel)) (join (leaf valid166 (by decide +kernel)) (leaf valid167 (by decide +kernel)))))))

private theorem safe7 : Checks Row314CompFiveGraph.part7 :=
  (join (join (join (join (leaf valid168 (by decide +kernel)) (join (leaf valid169 (by decide +kernel)) (leaf valid170 (by decide +kernel)))) (join (leaf valid171 (by decide +kernel)) (join (leaf valid172 (by decide +kernel)) (leaf valid173 (by decide +kernel))))) (join (join (leaf valid174 (by decide +kernel)) (join (leaf valid175 (by decide +kernel)) (leaf valid176 (by decide +kernel)))) (join (leaf valid177 (by decide +kernel)) (join (leaf valid178 (by decide +kernel)) (leaf valid179 (by decide +kernel)))))) (join (join (join (leaf valid180 (by decide +kernel)) (join (leaf valid181 (by decide +kernel)) (leaf valid182 (by decide +kernel)))) (join (leaf valid183 (by decide +kernel)) (join (leaf valid184 (by decide +kernel)) (leaf valid185 (by decide +kernel))))) (join (join (leaf valid186 (by decide +kernel)) (join (leaf valid187 (by decide +kernel)) (leaf valid188 (by decide +kernel)))) (join (leaf valid189 (by decide +kernel)) (join (leaf valid190 (by decide +kernel)) (leaf valid191 (by decide +kernel)))))))

private theorem safe8 : Checks Row314CompFiveGraph.part8 :=
  (join (join (join (join (leaf valid192 (by decide +kernel)) (join (leaf valid193 (by decide +kernel)) (leaf valid194 (by decide +kernel)))) (join (leaf valid195 (by decide +kernel)) (join (leaf valid196 (by decide +kernel)) (leaf valid197 (by decide +kernel))))) (join (join (leaf valid198 (by decide +kernel)) (join (leaf valid199 (by decide +kernel)) (leaf valid200 (by decide +kernel)))) (join (leaf valid201 (by decide +kernel)) (join (leaf valid202 (by decide +kernel)) (leaf valid203 (by decide +kernel)))))) (join (join (join (leaf valid204 (by decide +kernel)) (join (leaf valid205 (by decide +kernel)) (leaf valid206 (by decide +kernel)))) (join (leaf valid207 (by decide +kernel)) (join (leaf valid208 (by decide +kernel)) (leaf valid209 (by decide +kernel))))) (join (join (leaf valid210 (by decide +kernel)) (join (leaf valid211 (by decide +kernel)) (leaf valid212 (by decide +kernel)))) (join (leaf valid213 (by decide +kernel)) (join (leaf valid214 (by decide +kernel)) (leaf valid215 (by decide +kernel)))))))

private theorem safe9 : Checks Row314CompFiveGraph.part9 :=
  (join (join (join (join (leaf valid216 (by decide +kernel)) (join (leaf valid217 (by decide +kernel)) (leaf valid218 (by decide +kernel)))) (join (leaf valid219 (by decide +kernel)) (join (leaf valid220 (by decide +kernel)) (leaf valid221 (by decide +kernel))))) (join (join (leaf valid222 (by decide +kernel)) (join (leaf valid223 (by decide +kernel)) (leaf valid224 (by decide +kernel)))) (join (leaf valid225 (by decide +kernel)) (join (leaf valid226 (by decide +kernel)) (leaf valid227 (by decide +kernel)))))) (join (join (join (leaf valid228 (by decide +kernel)) (join (leaf valid229 (by decide +kernel)) (leaf valid230 (by decide +kernel)))) (join (leaf valid231 (by decide +kernel)) (join (leaf valid232 (by decide +kernel)) (leaf valid233 (by decide +kernel))))) (join (join (leaf valid234 (by decide +kernel)) (join (leaf valid235 (by decide +kernel)) (leaf valid236 (by decide +kernel)))) (join (leaf valid237 (by decide +kernel)) (join (leaf valid238 (by decide +kernel)) (leaf valid239 (by decide +kernel)))))))

private theorem safe10 : Checks Row314CompFiveGraph.part10 :=
  (join (join (join (join (leaf valid240 (by decide +kernel)) (join (leaf valid241 (by decide +kernel)) (leaf valid242 (by decide +kernel)))) (join (leaf valid243 (by decide +kernel)) (join (leaf valid244 (by decide +kernel)) (leaf valid245 (by decide +kernel))))) (join (join (leaf valid246 (by decide +kernel)) (join (leaf valid247 (by decide +kernel)) (leaf valid248 (by decide +kernel)))) (join (leaf valid249 (by decide +kernel)) (join (leaf valid250 (by decide +kernel)) (leaf valid251 (by decide +kernel)))))) (join (join (join (leaf valid252 (by decide +kernel)) (join (leaf valid253 (by decide +kernel)) (leaf valid254 (by decide +kernel)))) (join (leaf valid255 (by decide +kernel)) (join (leaf valid256 (by decide +kernel)) (leaf valid257 (by decide +kernel))))) (join (join (leaf valid258 (by decide +kernel)) (join (leaf valid259 (by decide +kernel)) (leaf valid260 (by decide +kernel)))) (join (leaf valid261 (by decide +kernel)) (join (leaf valid262 (by decide +kernel)) (leaf valid263 (by decide +kernel)))))))

private theorem safe11 : Checks Row314CompFiveGraph.part11 :=
  (join (join (join (join (leaf valid264 (by decide +kernel)) (join (leaf valid265 (by decide +kernel)) (leaf valid266 (by decide +kernel)))) (join (leaf valid267 (by decide +kernel)) (join (leaf valid268 (by decide +kernel)) (leaf valid269 (by decide +kernel))))) (join (join (leaf valid270 (by decide +kernel)) (join (leaf valid271 (by decide +kernel)) (leaf valid272 (by decide +kernel)))) (join (leaf valid273 (by decide +kernel)) (join (leaf valid274 (by decide +kernel)) (leaf valid275 (by decide +kernel)))))) (join (join (join (leaf valid276 (by decide +kernel)) (join (leaf valid277 (by decide +kernel)) (leaf valid278 (by decide +kernel)))) (join (leaf valid279 (by decide +kernel)) (join (leaf valid280 (by decide +kernel)) (leaf valid281 (by decide +kernel))))) (join (join (leaf valid282 (by decide +kernel)) (join (leaf valid283 (by decide +kernel)) (leaf valid284 (by decide +kernel)))) (join (leaf valid285 (by decide +kernel)) (join (leaf valid286 (by decide +kernel)) (leaf valid287 (by decide +kernel)))))))

private theorem safe12 : Checks Row314CompFiveGraph.part12 :=
  (join (join (join (join (leaf valid288 (by decide +kernel)) (join (leaf valid289 (by decide +kernel)) (leaf valid290 (by decide +kernel)))) (join (leaf valid291 (by decide +kernel)) (join (leaf valid292 (by decide +kernel)) (leaf valid293 (by decide +kernel))))) (join (join (leaf valid294 (by decide +kernel)) (join (leaf valid295 (by decide +kernel)) (leaf valid296 (by decide +kernel)))) (join (leaf valid297 (by decide +kernel)) (join (leaf valid298 (by decide +kernel)) (leaf valid299 (by decide +kernel)))))) (join (join (join (leaf valid300 (by decide +kernel)) (join (leaf valid301 (by decide +kernel)) (leaf valid302 (by decide +kernel)))) (join (leaf valid303 (by decide +kernel)) (join (leaf valid304 (by decide +kernel)) (leaf valid305 (by decide +kernel))))) (join (join (leaf valid306 (by decide +kernel)) (join (leaf valid307 (by decide +kernel)) (leaf valid308 (by decide +kernel)))) (join (leaf valid309 (by decide +kernel)) (join (leaf valid310 (by decide +kernel)) (leaf valid311 (by decide +kernel)))))))

private theorem safe13 : Checks Row314CompFiveGraph.part13 :=
  (join (join (join (join (leaf valid312 (by decide +kernel)) (join (leaf valid313 (by decide +kernel)) (leaf valid314 (by decide +kernel)))) (join (leaf valid315 (by decide +kernel)) (join (leaf valid316 (by decide +kernel)) (leaf valid317 (by decide +kernel))))) (join (join (leaf valid318 (by decide +kernel)) (join (leaf valid319 (by decide +kernel)) (leaf valid320 (by decide +kernel)))) (join (leaf valid321 (by decide +kernel)) (join (leaf valid322 (by decide +kernel)) (leaf valid323 (by decide +kernel)))))) (join (join (join (leaf valid324 (by decide +kernel)) (join (leaf valid325 (by decide +kernel)) (leaf valid326 (by decide +kernel)))) (join (leaf valid327 (by decide +kernel)) (join (leaf valid328 (by decide +kernel)) (leaf valid329 (by decide +kernel))))) (join (join (leaf valid330 (by decide +kernel)) (join (leaf valid331 (by decide +kernel)) (leaf valid332 (by decide +kernel)))) (join (leaf valid333 (by decide +kernel)) (join (leaf valid334 (by decide +kernel)) (leaf valid335 (by decide +kernel)))))))

private theorem safe14 : Checks Row314CompFiveGraph.part14 :=
  (join (join (join (join (leaf valid336 (by decide +kernel)) (join (leaf valid337 (by decide +kernel)) (leaf valid338 (by decide +kernel)))) (join (leaf valid339 (by decide +kernel)) (join (leaf valid340 (by decide +kernel)) (leaf valid341 (by decide +kernel))))) (join (join (leaf valid342 (by decide +kernel)) (join (leaf valid343 (by decide +kernel)) (leaf valid344 (by decide +kernel)))) (join (leaf valid345 (by decide +kernel)) (join (leaf valid346 (by decide +kernel)) (leaf valid347 (by decide +kernel)))))) (join (join (join (leaf valid348 (by decide +kernel)) (join (leaf valid349 (by decide +kernel)) (leaf valid350 (by decide +kernel)))) (join (leaf valid351 (by decide +kernel)) (join (leaf valid352 (by decide +kernel)) (leaf valid353 (by decide +kernel))))) (join (join (leaf valid354 (by decide +kernel)) (join (leaf valid355 (by decide +kernel)) (leaf valid356 (by decide +kernel)))) (join (leaf valid357 (by decide +kernel)) (join (leaf valid358 (by decide +kernel)) (leaf valid359 (by decide +kernel)))))))

private theorem safe15 : Checks Row314CompFiveGraph.part15 :=
  (join (join (join (join (leaf valid360 (by decide +kernel)) (join (leaf valid361 (by decide +kernel)) (leaf valid362 (by decide +kernel)))) (join (leaf valid363 (by decide +kernel)) (join (leaf valid364 (by decide +kernel)) (leaf valid365 (by decide +kernel))))) (join (join (leaf valid366 (by decide +kernel)) (join (leaf valid367 (by decide +kernel)) (leaf valid368 (by decide +kernel)))) (join (leaf valid369 (by decide +kernel)) (join (leaf valid370 (by decide +kernel)) (leaf valid371 (by decide +kernel)))))) (join (join (join (leaf valid372 (by decide +kernel)) (join (leaf valid373 (by decide +kernel)) (leaf valid374 (by decide +kernel)))) (join (leaf valid375 (by decide +kernel)) (join (leaf valid376 (by decide +kernel)) (leaf valid377 (by decide +kernel))))) (join (join (leaf valid378 (by decide +kernel)) (join (leaf valid379 (by decide +kernel)) (leaf valid380 (by decide +kernel)))) (join (leaf valid381 (by decide +kernel)) (join (leaf valid382 (by decide +kernel)) (leaf valid383 (by decide +kernel)))))))

private theorem safe16 : Checks Row314CompFiveGraph.part16 :=
  (join (join (join (join (leaf valid384 (by decide +kernel)) (join (leaf valid385 (by decide +kernel)) (leaf valid386 (by decide +kernel)))) (join (leaf valid387 (by decide +kernel)) (join (leaf valid388 (by decide +kernel)) (leaf valid389 (by decide +kernel))))) (join (join (leaf valid390 (by decide +kernel)) (join (leaf valid391 (by decide +kernel)) (leaf valid392 (by decide +kernel)))) (join (leaf valid393 (by decide +kernel)) (join (leaf valid394 (by decide +kernel)) (leaf valid395 (by decide +kernel)))))) (join (join (join (leaf valid396 (by decide +kernel)) (join (leaf valid397 (by decide +kernel)) (leaf valid398 (by decide +kernel)))) (join (leaf valid399 (by decide +kernel)) (join (leaf valid400 (by decide +kernel)) (leaf valid401 (by decide +kernel))))) (join (join (leaf valid402 (by decide +kernel)) (join (leaf valid403 (by decide +kernel)) (leaf valid404 (by decide +kernel)))) (join (leaf valid405 (by decide +kernel)) (join (leaf valid406 (by decide +kernel)) (leaf valid407 (by decide +kernel)))))))

private theorem safe17 : Checks Row314CompFiveGraph.part17 :=
  (join (join (join (join (leaf valid408 (by decide +kernel)) (join (leaf valid409 (by decide +kernel)) (leaf valid410 (by decide +kernel)))) (join (leaf valid411 (by decide +kernel)) (join (leaf valid412 (by decide +kernel)) (leaf valid413 (by decide +kernel))))) (join (join (leaf valid414 (by decide +kernel)) (join (leaf valid415 (by decide +kernel)) (leaf valid416 (by decide +kernel)))) (join (leaf valid417 (by decide +kernel)) (join (leaf valid418 (by decide +kernel)) (leaf valid419 (by decide +kernel)))))) (join (join (join (leaf valid420 (by decide +kernel)) (join (leaf valid421 (by decide +kernel)) (leaf valid422 (by decide +kernel)))) (join (leaf valid423 (by decide +kernel)) (join (leaf valid424 (by decide +kernel)) (leaf valid425 (by decide +kernel))))) (join (join (leaf valid426 (by decide +kernel)) (join (leaf valid427 (by decide +kernel)) (leaf valid428 (by decide +kernel)))) (join (leaf valid429 (by decide +kernel)) (join (leaf valid430 (by decide +kernel)) (leaf valid431 (by decide +kernel)))))))

private theorem safe18 : Checks Row314CompFiveGraph.part18 :=
  (join (join (join (join (leaf valid432 (by decide +kernel)) (join (leaf valid433 (by decide +kernel)) (leaf valid434 (by decide +kernel)))) (join (leaf valid435 (by decide +kernel)) (join (leaf valid436 (by decide +kernel)) (leaf valid437 (by decide +kernel))))) (join (join (leaf valid438 (by decide +kernel)) (join (leaf valid439 (by decide +kernel)) (leaf valid440 (by decide +kernel)))) (join (leaf valid441 (by decide +kernel)) (join (leaf valid442 (by decide +kernel)) (leaf valid443 (by decide +kernel)))))) (join (join (join (leaf valid444 (by decide +kernel)) (join (leaf valid445 (by decide +kernel)) (leaf valid446 (by decide +kernel)))) (join (leaf valid447 (by decide +kernel)) (join (leaf valid448 (by decide +kernel)) (leaf valid449 (by decide +kernel))))) (join (join (leaf valid450 (by decide +kernel)) (join (leaf valid451 (by decide +kernel)) (leaf valid452 (by decide +kernel)))) (join (leaf valid453 (by decide +kernel)) (join (leaf valid454 (by decide +kernel)) (leaf valid455 (by decide +kernel)))))))

private theorem safe19 : Checks Row314CompFiveGraph.part19 :=
  (join (join (join (join (leaf valid456 (by decide +kernel)) (join (leaf valid457 (by decide +kernel)) (leaf valid458 (by decide +kernel)))) (join (leaf valid459 (by decide +kernel)) (join (leaf valid460 (by decide +kernel)) (leaf valid461 (by decide +kernel))))) (join (join (leaf valid462 (by decide +kernel)) (join (leaf valid463 (by decide +kernel)) (leaf valid464 (by decide +kernel)))) (join (leaf valid465 (by decide +kernel)) (join (leaf valid466 (by decide +kernel)) (leaf valid467 (by decide +kernel)))))) (join (join (join (leaf valid468 (by decide +kernel)) (join (leaf valid469 (by decide +kernel)) (leaf valid470 (by decide +kernel)))) (join (leaf valid471 (by decide +kernel)) (join (leaf valid472 (by decide +kernel)) (leaf valid473 (by decide +kernel))))) (join (join (leaf valid474 (by decide +kernel)) (join (leaf valid475 (by decide +kernel)) (leaf valid476 (by decide +kernel)))) (join (leaf valid477 (by decide +kernel)) (join (leaf valid478 (by decide +kernel)) (leaf valid479 (by decide +kernel)))))))

private theorem safe20 : Checks Row314CompFiveGraph.part20 :=
  (join (join (join (join (leaf valid480 (by decide +kernel)) (join (leaf valid481 (by decide +kernel)) (leaf valid482 (by decide +kernel)))) (join (leaf valid483 (by decide +kernel)) (join (leaf valid484 (by decide +kernel)) (leaf valid485 (by decide +kernel))))) (join (join (leaf valid486 (by decide +kernel)) (join (leaf valid487 (by decide +kernel)) (leaf valid488 (by decide +kernel)))) (join (leaf valid489 (by decide +kernel)) (join (leaf valid490 (by decide +kernel)) (leaf valid491 (by decide +kernel)))))) (join (join (join (leaf valid492 (by decide +kernel)) (join (leaf valid493 (by decide +kernel)) (leaf valid494 (by decide +kernel)))) (join (leaf valid495 (by decide +kernel)) (join (leaf valid496 (by decide +kernel)) (leaf valid497 (by decide +kernel))))) (join (join (leaf valid498 (by decide +kernel)) (join (leaf valid499 (by decide +kernel)) (leaf valid500 (by decide +kernel)))) (join (leaf valid501 (by decide +kernel)) (join (leaf valid502 (by decide +kernel)) (leaf valid503 (by decide +kernel)))))))

private theorem safe21 : Checks Row314CompFiveGraph.part21 :=
  (join (join (join (join (leaf valid504 (by decide +kernel)) (join (leaf valid505 (by decide +kernel)) (leaf valid506 (by decide +kernel)))) (join (leaf valid507 (by decide +kernel)) (join (leaf valid508 (by decide +kernel)) (leaf valid509 (by decide +kernel))))) (join (join (leaf valid510 (by decide +kernel)) (join (leaf valid511 (by decide +kernel)) (leaf valid512 (by decide +kernel)))) (join (leaf valid513 (by decide +kernel)) (join (leaf valid514 (by decide +kernel)) (leaf valid515 (by decide +kernel)))))) (join (join (join (leaf valid516 (by decide +kernel)) (join (leaf valid517 (by decide +kernel)) (leaf valid518 (by decide +kernel)))) (join (leaf valid519 (by decide +kernel)) (join (leaf valid520 (by decide +kernel)) (leaf valid521 (by decide +kernel))))) (join (join (leaf valid522 (by decide +kernel)) (join (leaf valid523 (by decide +kernel)) (leaf valid524 (by decide +kernel)))) (join (leaf valid525 (by decide +kernel)) (join (leaf valid526 (by decide +kernel)) (leaf valid527 (by decide +kernel)))))))

private theorem safe22 : Checks Row314CompFiveGraph.part22 :=
  (join (join (join (join (leaf valid528 (by decide +kernel)) (join (leaf valid529 (by decide +kernel)) (leaf valid530 (by decide +kernel)))) (join (leaf valid531 (by decide +kernel)) (join (leaf valid532 (by decide +kernel)) (leaf valid533 (by decide +kernel))))) (join (join (leaf valid534 (by decide +kernel)) (join (leaf valid535 (by decide +kernel)) (leaf valid536 (by decide +kernel)))) (join (leaf valid537 (by decide +kernel)) (join (leaf valid538 (by decide +kernel)) (leaf valid539 (by decide +kernel)))))) (join (join (join (leaf valid540 (by decide +kernel)) (join (leaf valid541 (by decide +kernel)) (leaf valid542 (by decide +kernel)))) (join (leaf valid543 (by decide +kernel)) (join (leaf valid544 (by decide +kernel)) (leaf valid545 (by decide +kernel))))) (join (join (leaf valid546 (by decide +kernel)) (join (leaf valid547 (by decide +kernel)) (leaf valid548 (by decide +kernel)))) (join (leaf valid549 (by decide +kernel)) (join (leaf valid550 (by decide +kernel)) (leaf valid551 (by decide +kernel)))))))

private theorem safe23 : Checks Row314CompFiveGraph.part23 :=
  (join (join (join (join (leaf valid552 (by decide +kernel)) (join (leaf valid553 (by decide +kernel)) (leaf valid554 (by decide +kernel)))) (join (leaf valid555 (by decide +kernel)) (join (leaf valid556 (by decide +kernel)) (leaf valid557 (by decide +kernel))))) (join (join (leaf valid558 (by decide +kernel)) (join (leaf valid559 (by decide +kernel)) (leaf valid560 (by decide +kernel)))) (join (leaf valid561 (by decide +kernel)) (join (leaf valid562 (by decide +kernel)) (leaf valid563 (by decide +kernel)))))) (join (join (join (leaf valid564 (by decide +kernel)) (join (leaf valid565 (by decide +kernel)) (leaf valid566 (by decide +kernel)))) (join (leaf valid567 (by decide +kernel)) (join (leaf valid568 (by decide +kernel)) (leaf valid569 (by decide +kernel))))) (join (join (leaf valid570 (by decide +kernel)) (join (leaf valid571 (by decide +kernel)) (leaf valid572 (by decide +kernel)))) (join (leaf valid573 (by decide +kernel)) (join (leaf valid574 (by decide +kernel)) (leaf valid575 (by decide +kernel)))))))

private theorem safe24 : Checks Row314CompFiveGraph.part24 :=
  (join (join (join (join (leaf valid576 (by decide +kernel)) (join (leaf valid577 (by decide +kernel)) (leaf valid578 (by decide +kernel)))) (join (leaf valid579 (by decide +kernel)) (join (leaf valid580 (by decide +kernel)) (leaf valid581 (by decide +kernel))))) (join (join (leaf valid582 (by decide +kernel)) (join (leaf valid583 (by decide +kernel)) (leaf valid584 (by decide +kernel)))) (join (leaf valid585 (by decide +kernel)) (join (leaf valid586 (by decide +kernel)) (leaf valid587 (by decide +kernel)))))) (join (join (join (leaf valid588 (by decide +kernel)) (join (leaf valid589 (by decide +kernel)) (leaf valid590 (by decide +kernel)))) (join (leaf valid591 (by decide +kernel)) (join (leaf valid592 (by decide +kernel)) (leaf valid593 (by decide +kernel))))) (join (join (leaf valid594 (by decide +kernel)) (join (leaf valid595 (by decide +kernel)) (leaf valid596 (by decide +kernel)))) (join (leaf valid597 (by decide +kernel)) (join (leaf valid598 (by decide +kernel)) (leaf valid599 (by decide +kernel)))))))

private theorem safe25 : Checks Row314CompFiveGraph.part25 :=
  (join (join (join (join (leaf valid600 (by decide +kernel)) (leaf valid601 (by decide +kernel))) (join (leaf valid602 (by decide +kernel)) (join (leaf valid603 (by decide +kernel)) (leaf valid604 (by decide +kernel))))) (join (join (leaf valid605 (by decide +kernel)) (leaf valid606 (by decide +kernel))) (join (leaf valid607 (by decide +kernel)) (join (leaf valid608 (by decide +kernel)) (leaf valid609 (by decide +kernel)))))) (join (join (join (leaf valid610 (by decide +kernel)) (leaf valid611 (by decide +kernel))) (join (leaf valid612 (by decide +kernel)) (join (leaf valid613 (by decide +kernel)) (leaf valid614 (by decide +kernel))))) (join (join (leaf valid615 (by decide +kernel)) (join (leaf valid616 (by decide +kernel)) (leaf valid617 (by decide +kernel)))) (join (leaf valid618 (by decide +kernel)) (join (leaf valid619 (by decide +kernel)) (leaf valid620 (by decide +kernel)))))))

theorem audit : Checks Row314CompFiveGraph.book :=
  (join (join (join (join safe0 (join safe1 safe2)) (join safe3 (join safe4 safe5))) (join (join safe6 (join safe7 safe8)) (join (join safe9 safe10) (join safe11 safe12)))) (join (join (join safe13 (join safe14 safe15)) (join safe16 (join safe17 safe18))) (join (join safe19 (join safe20 safe21)) (join (join safe22 safe23) (join safe24 safe25)))))

open Row314CommonRank (parent)
theorem direct_line {h c : ℕ} (used : Row314CostedPointed.terminal h c) (five : h%8=7)
    (cost : 128*c≤243*parent h+10) :
    ∃ z w, Row314CompFiveLocate.pick (h/8)=some z ∧ w∈shapes ∧
      w.index=z.index ∧ parent h=w.a+w.s*z.parameter ∧ c=w.b+w.m*z.parameter :=by
  rcases WalletMonotoneBatches.direct_or_growth used five with ⟨z,pick,direct⟩|growth
  · obtain ⟨w,kw,hd,form,_⟩:=Row314CompFiveLocate.pick_spec (h/8)
    obtain rfl : z=w := Option.some.inj (pick.symm.trans kw)
    have own : value z.claim.form z.parameter=parent h :=by rw [form];unfold parent;omega
    obtain ⟨l,hit,idx,owner,term⟩:=classify audit hd direct
      (by rw [own];unfold parent;omega) (by rwa [own])
    exact ⟨z,l,pick,hit,idx,own.symm.trans owner,term⟩
  · have pos : 0<parent h :=by unfold parent;omega
    omega

#print axioms audit
#print axioms direct_line
end CollatzConjecture.RootArmLines
