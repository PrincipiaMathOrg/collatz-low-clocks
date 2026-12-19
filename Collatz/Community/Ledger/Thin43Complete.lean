import Collatz.Community.Ledger.Row314BatchShieldCrossed
import Collatz.Community.Ledger.Thin43Shield
import Collatz.Community.Ledger.Thin43Payments

/- The m=43 buyer sits inside this much larger class z=1857 mod 2048.
   The parameter u is shared by the claim header and the terminal edge.
   The list records all physical header progressions before the phase test.
   This arithmetic alone does not establish graph reachability or a mark. -/
namespace CollatzConjecture.Thin43Owner
open ThreeHeightSixGateCertificates (Form value)

set_option maxRecDepth 45000
set_option maxHeartbeats 18000000

def buyer (t : ℕ) := 4278610 + 4718592*t

/-- For a row with period m, the common factor is f.slope/m. -/
def Good (f : Form) (r m : ℕ) : Prop :=
  r < m ∧ 0 < f.slope/m ∧ (f.slope/m)*m = f.slope ∧
  (f.slope/m)*(4718592/(f.slope/m)) = 4718592 ∧
  Nat.Coprime m (4718592/(f.slope/m)) ∧
  buyer r = value f ((buyer r - f.constant)/f.slope)

instance (f : Form) (r m : ℕ) : Decidable (Good f r m) := by
  unfold Good
  infer_instance

private theorem diff {f : Form} {g m w i j x y : ℕ} (pos : 0 < g)
    (first : g*m = f.slope) (second : g*w = 4718592)
    (cop : Nat.Coprime m w) (a : buyer i = value f x) (b : buyer j = value f y) :
    m ∣ i-j := by
  apply cop.dvd_of_dvd_mul_left
  refine ⟨x-y,?_⟩
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [← Nat.mul_assoc g w,← Nat.mul_assoc g m,second,first,Nat.mul_sub,Nat.mul_sub]
  unfold buyer value at a b
  omega

theorem residue {f : Form} {r m t z : ℕ} (ok : Good f r m)
    (eq : buyer t = value f z) : t % m = r := by
  obtain ⟨sm,pos,first,second,cop,base⟩ := ok
  by_cases h : r ≤ t
  · obtain ⟨u,hu⟩ := diff pos first second cop eq base
    rw [show t = r+m*u by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm]
  · have le := Nat.le_of_dvd (by omega : 0 < r-t) (diff pos first second cop base eq)
    omega

private theorem progression {f : Form} {r m z g w : ℕ} (first : g*m = f.slope)
    (second : g*w = 4718592) (base : buyer r = value f z) (u : ℕ) :
    buyer (r+m*u) = value f (z+w*u) := by
  calc
    _ = buyer r + 4718592*(m*u) := by unfold buyer; ring
    _ = value f z + (g*w)*(m*u) := by rw [base,second]
    _ = value f z + (g*m)*(w*u) := by ac_rfl
    _ = _ := by rw [first]; unfold value; ring

structure OwnerRow where
  src : Form
  edge : Form
  r : ℕ
  m : ℕ

def OwnerRow.origin (w : OwnerRow) : ℕ :=
  (buyer w.r - w.edge.constant)/w.edge.slope

def OwnerRow.stride (w : OwnerRow) : ℕ :=
  4718592/(w.edge.slope/w.m)

def OwnerRow.physical (w : OwnerRow) : Form :=
  ⟨value w.src w.origin,w.src.slope*w.stride⟩

/-- Exact progression, before reducing modulo the physical slope. -/
theorem owner_progression {w : OwnerRow} {t u : ℕ}
    (ok : Good w.edge w.r w.m) (pos : 0 < w.edge.slope)
    (eq : buyer t = value w.edge u) :
    value w.src u = value w.physical (t/w.m) := by
  have phase := residue ok eq
  have decomp := Nat.mod_add_div t w.m
  rw [phase] at decomp
  obtain ⟨_,_,first,second,_,base⟩ := ok
  have lift : buyer (w.r+w.m*(t/w.m)) =
      value w.edge (w.origin+w.stride*(t/w.m)) :=
    progression first second base (t/w.m)
  rw [decomp,eq] at lift
  unfold value at lift
  have step : u = w.origin+w.stride*(t/w.m) :=
    Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel lift)
  rw [step]
  simp only [OwnerRow.physical,value]
  ring

-- Input order follows the packet ledger. Each row has header, terminal, residue, period.
def pairRows : List OwnerRow :=
  [⟨⟨580402,746496⟩,⟨317334610,408146688⟩,136300,177147⟩,
   ⟨⟨138034,1492992⟩,⟨37734994,408146688⟩,91781,177147⟩,
   ⟨⟨1133362,1492992⟩,⟨309832786,408146688⟩,150830,177147⟩,
   ⟨⟨1336114,1492992⟩,⟨365260114,408146688⟩,159578,177147⟩,
   ⟨⟨45655858,161243136⟩,⟨173349586,612220032⟩,233190,531441⟩,
   ⟨⟨1681714,4478976⟩,⟨51082066,136048896⟩,8948,59049⟩,
   ⟨⟨308493874,429981696⟩,⟨2635453522,3673320192⟩,323626,1594323⟩,
   ⟨⟨10602802,13436928⟩,⟨322060114,408146688⟩,12350,177147⟩,
   ⟨⟨8575282,13436928⟩,⟨260474194,408146688⟩,81362,177147⟩,
   ⟨⟨2935090,13436928⟩,⟨89153362,408146688⟩,70427,177147⟩,
   ⟨⟨7156018,8957952⟩,⟨163023058,204073344⟩,120222,177147⟩,
   ⟨⟨4015666,8957952⟩,⟨274445650,612220032⟩,79981,531441⟩,
   ⟨⟨21268018,26873856⟩,⟨1453536082,1836660096⟩,749203,1594323⟩,
   ⟨⟨16078258,17915904⟩,⟨13566034,15116544⟩,2158,6561⟩,
   ⟨⟨453211570,1451188224⟩,⟨382397266,1224440064⟩,252826,531441⟩,
   ⟨⟨1778482,2985984⟩,⟨486192466,816293376⟩,146456,177147⟩,
   ⟨⟨1147186,1492992⟩,⟨34845778,45349632⟩,18911,19683⟩,
   ⟨⟨1852210,2239488⟩,⟨506347858,612220032⟩,85220,531441⟩,
   ⟨⟨211527730,241864704⟩,⟨1561312611154,1785233613312⟩,127074892,387420489⟩,
   ⟨⟨372770866,725594112⟩,⟨2751468353362,5355700839936⟩,385355218,1162261467⟩,
   ⟨⟨130906162,725594112⟩,⟨966234740050,5355700839936⟩,1160196196,1162261467⟩,
   ⟨⟨50284594,241864704⟩,⟨371156868946,1785233613312⟩,256215055,387420489⟩,
   ⟨⟨184653874,241864704⟩,⟨1362953320786,1785233613312⟩,342308497,387420489⟩,
   ⟨⟨4130866,13436928⟩,⟨3387827026,11019960576⟩,4573497,4782969⟩,
   ⟨⟨2640178,4478976⟩,⟨80195410,136048896⟩,38594,59049⟩,
   ⟨⟨4133170,4478976⟩,⟨125545042,136048896⟩,18911,59049⟩,
   ⟨⟨3266866,4478976⟩,⟨16075429714,22039921152⟩,1913791,4782969⟩,
   ⟨⟨7374898,13436928⟩,⟨9072508114,16529940864⟩,6682431,14348907⟩,
   ⟨⟨515890,2239488⟩,⟨141031378,612220032⟩,397961,531441⟩,
   ⟨⟨10289458,26873856⟩,⟨234406738,612220032⟩,346212,531441⟩,
   ⟨⟨4907314,8957952⟩,⟨111794770,204073344⟩,10143,177147⟩,
   ⟨⟨1299250,2985984⟩,⟨355182418,816293376⟩,13049,177147⟩,
   ⟨⟨165767986,241864704⟩,⟨11329205842,16529940864⟩,5726549,14348907⟩,
   ⟨⟨137131570,161243136⟩,⟨42174386002,49589822592⟩,39902822,43046721⟩,
   ⟨⟨21496114,26873856⟩,⟨489708370,612220032⟩,456291,531441⟩,
   ⟨⟨9295282,17915904⟩,⟨7842898,15116544⟩,6424,6561⟩,
   ⟨⟨2490418,11943936⟩,⟨3151954,15116544⟩,2694,6561⟩,
   ⟨⟨1128754,4478976⟩,⟨34285906,136048896⟩,929,59049⟩,
   ⟨⟨838450,1492992⟩,⟨229211218,408146688⟩,41480,177147⟩,
   ⟨⟨77158450,80621568⟩,⟨569516159314,595077871104⟩,40981450,129140163⟩,
   ⟨⟨614635570,725594112⟩,⟨4536701966674,5355700839936⟩,772775707,1162261467⟩,
   ⟨⟨23410738,241864704⟩,⟨172797578578,1785233613312⟩,84028171,387420489⟩,
   ⟨⟨49591090,80621568⟩,⟨549057058642,892616806656⟩,160910996,387420489⟩,
   ⟨⟨3596338,4478976⟩,⟨2949447250,3673320192⟩,1122411,1594323⟩,
   ⟨⟨7082290,13436928⟩,⟨215124562,408146688⟩,41996,177147⟩,
   ⟨⟨697906,2985984⟩,⟨47697490,204073344⟩,60298,177147⟩,
   ⟨⟨20003122,26873856⟩,⟨607594834,816293376⟩,30575,177147⟩,
   ⟨⟨4170034,8957952⟩,⟨63332434,136048896⟩,47788,59049⟩,
   ⟨⟨104032306,241864704⟩,⟨767875449682,1785233613312⟩,213168334,387420489⟩,
   ⟨⟨1644850,4478976⟩,⟨49962322,136048896⟩,12350,59049⟩,
   ⟨⟨24058162,26873856⟩,⟨4932675154,5509980288⟩,531188,4782969⟩]

def pairs : List (Form × Form) := pairRows.map fun w => (w.src,w.edge)

def bare (src f : Form) : Bool := decide ((src,f) ∈ pairs)

-- Explicit values keep the graph and price checks inexpensive.
def owners : List Form :=
  [⟨1176311602,1528823808⟩,
   ⟨1584202546,3057647616⟩,
   ⟨2603418418,3057647616⟩,
   ⟨2754413362,3057647616⟩,
   ⟨289799571250,660451885056⟩,
   ⟨1390164274,9172942848⟩,
   ⟨178750897714,880602513408⟩,
   ⟨1918646578,27518828544⟩,
   ⟨12639287602,27518828544⟩,
   ⟨10940594482,27518828544⟩,
   ⟨24901304626,36691771392⟩,
   ⟨5522114098,36691771392⟩,
   ⟨51726566962,110075314176⟩,
   ⟨12073481650,36691771392⟩,
   ⟨1413910541746,2972033482752⟩,
   ⟨2527920946,3057647616⟩,
   ⟨2937862450,3057647616⟩,
   ⟨1470956338,9172942848⟩,
   ⟨81236203570,247669456896⟩,
   ⟨246349174834,743008370688⟩,
   ⟨741688088626,743008370688⟩,
   ⟨163792689202,247669456896⟩,
   ⟨218830346290,247669456896⟩,
   ⟨26313635890,27518828544⟩,
   ⟨5995510066,9172942848⟩,
   ⟨2937862450,9172942848⟩,
   ⟨1835168050,4586471424⟩,
   ⟨25631596594,55037657088⟩,
   ⟨6869025586,9172942848⟩,
   ⟨71709737266,110075314176⟩,
   ⟨2101068082,36691771392⟩,
   ⟨225248050,3057647616⟩,
   ⟨395372694322,990677827584⟩,
   ⟨612216075826,660451885056⟩,
   ⟨94509973810,110075314176⟩,
   ⟨35930682802,36691771392⟩,
   ⟨10047340594,24461180928⟩,
   ⟨144455986,9172942848⟩,
   ⟨715981618,3057647616⟩,
   ⟨26198546482,82556485632⟩,
   ⟨494018631730,743008370688⟩,
   ⟨53717375026,247669456896⟩,
   ⟨68577923890,165112971264⟩,
   ⟨6457800754,9172942848⟩,
   ⟨6523992370,27518828544⟩,
   ⟨4163159602,12230590464⟩,
   ⟨4749801778,27518828544⟩,
   ⟨14847496498,18345885696⟩,
   ⟨136273860658,247669456896⟩,
   ⟨1918646578,9172942848⟩,
   ⟨12224788786,110075314176⟩]

def Address (y : ℕ) : Prop :=
  ∃ g ∈ owners, y % g.slope = g.constant % g.slope

private theorem row_checks : (pairRows.all fun w =>
    decide (Good w.edge w.r w.m ∧ 0 < w.edge.slope)) = true := by
  decide +kernel

private theorem physical_checks : pairRows.map OwnerRow.physical = owners := by
  decide +kernel

theorem address_of_pair {g f : Form} {t u : ℕ}
    (mem : (g,f) ∈ pairs) (eq : buyer t = value f u) :
    Address (value g u) := by
  unfold pairs at mem
  obtain ⟨w,hw,hp⟩ := List.mem_map.mp mem
  change (w.src,w.edge) = (g,f) at hp
  have hs : w.src = g := congrArg Prod.fst hp
  have hf : w.edge = f := congrArg Prod.snd hp
  rw [← hs]
  rw [← hf] at eq
  have valid : Good w.edge w.r w.m ∧ 0 < w.edge.slope :=
    of_decide_eq_true (List.all_eq_true.mp row_checks w hw)
  have member : w.physical ∈ owners := by
    rw [← physical_checks]
    exact List.mem_map.mpr ⟨w,hw,rfl⟩
  refine ⟨w.physical,member,?_⟩
  rw [owner_progression (w := w) valid.1 valid.2 eq,value,Nat.add_mul_mod_self_left]

theorem bare_sound {src f : Form} {u t : ℕ} (ok : bare src f = true)
    (eq : value f u = buyer t) : Address (value src u) := by
  unfold bare at ok
  exact address_of_pair (of_decide_eq_true ok) eq.symm

theorem owner_counts : owners.length = 51 ∧ owners.Nodup ∧
    (owners.all fun g => decide (g.constant < g.slope ∧ 2304 ∣ g.slope)) = true ∧
    (owners.filter fun g => decide (g.constant % 2304 = 2098)).length = 48 := by
  decide +kernel

#print axioms owner_progression
#print axioms address_of_pair
#print axioms bare_sound
#print axioms owner_counts
end CollatzConjecture.Thin43Owner

/- Exclude every indirect terminal by the exact physical rebase.
   A positive screen hit only triggers the full modular exclusion. -/
namespace CollatzConjecture.Thin43Owner
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
open ThreeHeightSixGateCertificates (Form value Avoids)
open Row314EnvelopeFootprintBatch (Node Header)
open Row314EnvelopePaths (Claim Edge)
open Row314AffineTerminals (Terminal)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private offset stride rebase_at from Collatz.Community.Ledger.Row224HeightThreeDAG
open private Cost ValidEdge from Collatz.Community.Ledger.Row314EnvelopePaths
open private matches_eq from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch

-- Index by bits 7 through 16. A set bit records a possible physical
-- owner, with no assertion that the corresponding header is selected.
private def ownerBit (r : ℕ) : ℕ :=
  ((171441377149802771351748007849602402867949312533870786550139728205682243569388682269344778145190033076131728481972529457996651626854397821137237971481507385681403399497036193397739261502394282923584485265078917338940261823517056399379664758855781184960032212080705713748658451925713634010319940736778240 : ℕ)
    >>> (r/128)) % 2

private theorem owner_bits :
    (owners.all fun g => decide
      (131072 ∣ g.slope ∧ ownerBit (g.constant % 131072) = 1)) = true := by
  decide +kernel

private theorem marked_bit {y : ℕ} (hy : Address y) :
    ownerBit (y % 131072) = 1 := by
  obtain ⟨g,mem,phase⟩ := hy
  obtain ⟨dv,bit⟩ := of_decide_eq_true (List.all_eq_true.mp owner_bits g mem)
  have eq : y % 131072 = g.constant % 131072 := by
    calc
      _ = (y % g.slope) % 131072 := (Nat.mod_mod_of_dvd _ dv).symm
      _ = _ := by rw [phase,Nat.mod_mod_of_dvd _ dv]
  rw [eq]
  exact bit

def depClear (f : Form) : Bool :=
  if 131072 ∣ f.slope ∧ ownerBit (f.constant % 131072) = 0 then true
  else owners.all fun g =>
    decide (Avoids f.constant f.slope g.slope (g.constant % g.slope))

theorem depClear_sound {f : Form} (ok : depClear f = true) (u : ℕ) :
    ¬Address (value f u) := by
  intro hit
  by_cases fast : 131072 ∣ f.slope ∧ ownerBit (f.constant % 131072) = 0
  · obtain ⟨⟨v,hv⟩,off⟩ := fast
    have on := marked_bit hit
    rw [value,hv,Nat.mul_assoc,Nat.add_mul_mod_self_left,off] at on
    exact Nat.zero_ne_one on
  · rw [depClear,if_neg fast] at ok
    obtain ⟨g,mem,phase⟩ := hit
    exact avoids_at (of_decide_eq_true (List.all_eq_true.mp ok g mem)) u phase

-- Only 51 primitive occurrences reach the source/edge lookup.
def bareClear (src f : Form) : Bool :=
  if Avoids f.constant f.slope 4718592 4278610
    then true else bare src f

theorem bareClear_sound {src f : Form} {u t : ℕ} (ok : bareClear src f = true)
    (eq : value f u = buyer t) : Address (value src u) := by
  by_cases off : Avoids f.constant f.slope 4718592 4278610
  · exfalso
    apply avoids_at off u
    change value f u % 4718592 = 4278610
    simpa only [eq,buyer,Nat.add_mul_mod_self_left] using
      (Nat.mod_eq_of_lt (by decide : 4278610 < 4718592))
  · rw [bareClear,if_neg off] at ok
    exact bare_sound ok eq

def checkEdge (src : Form) (e : Edge) : Bool :=
  match e.prior with
  | none => bareClear src e.gate.form
  | some _ => depClear e.gate.form

def checkNode (n : Node) : Bool := n.edges.all (checkEdge n.claim.form)

/-- The induction uses the exact parameter carried by the dependency.
    A reference to an earlier occurrence would put its physical value
    in the owner list, contradicting the reference edge's exclusion. -/
theorem terminal_owner {graph : ℕ → Option Node} {header : Header}
    (valid : ∀ i n, graph i = some n → n.Valid header i)
    (scanned : ∀ i n, graph i = some n → checkNode n = true)
    {i u c : ℕ} (hit : Terminal graph header i u c) :
    ∀ {d : Claim} {t : ℕ}, header i = some d → c = buyer t →
      Address (value d.form u) ∧
      ∃ n, graph i = some n ∧ ∃ e ∈ n.edges, e.prior = none ∧ value e.gate.form u = c := by
  induction hit with
  | @primitive i u n e found mem raw =>
    intro d t index eq
    have same := matches_eq (valid i n found).1 index
    have ok := List.all_eq_true.mp (scanned i n found) e mem
    have direct : bareClear n.claim.form e.gate.form = true := by
      simpa only [checkEdge,raw] using ok
    refine ⟨?_,n,found,e,mem,raw,rfl⟩
    rw [same]
    exact bareClear_sound direct eq
  | @via i u n e k d j c found mem ref dep member index below ih =>
    intro src t atSrc eq
    have ok := List.all_eq_true.mp (scanned i n found) e mem
    have clear : depClear e.gate.form = true := by
      simpa only [checkEdge,ref] using ok
    obtain ⟨_,_,_,_,checked,_⟩ := valid i n found
    obtain ⟨_,_,cost⟩ : ValidEdge n.claim (n.claims header) e :=
      of_decide_eq_true (List.all_eq_true.mp checked e mem)
    simp only [Cost,ref,dep] at cost
    obtain ⟨reb,_,_⟩ := cost
    have earlier := (ih index eq).1
    rw [rebase_at reb u] at earlier
    exact (depClear_sound clear u earlier).elim

theorem owner_of_used
    (scanned : ∀ i n, Row314CompFiveGraph.book.get i = some n → checkNode n = true)
    {i u t : ℕ} {d : Claim} (found : Row314CompFiveData.header i = some d)
    (used : Row314CompFiveGraph.Used i u (buyer t)) : Address (value d.form u) := by
  have valid (j n) (hit : Row314CompFiveGraph.book.get j = some n) :
      n.Valid Row314CompFiveData.header j := by
    simpa only [Nat.zero_add] using Row314CompFiveGraph.book.valid j n hit
  exact (terminal_owner valid scanned used found (t:=t) rfl).1

#print axioms depClear_sound
#print axioms terminal_owner
#print axioms owner_of_used
end CollatzConjecture.Thin43Owner

/- Replay every decoded packet in the order of Row314CompFiveGraph,
   using the segment construction from Row314BatchShieldGeometry. -/
namespace CollatzConjecture.Thin43Owner
open Row314EnvelopeFootprintBatch (Node Header)
open Row314CheckedSegments (Segment)
open Row314CompFiveData
open ThreeHeightSixGateCertificates (value)
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000

def Scanned {h : Header} {a b : ℕ} (segment : Segment h a b) : Prop :=
  ∀ i n, segment.get i = some n → checkNode n = true

private theorem packet {h : Header} {a : ℕ} {ns : List Node}
    (valid : Row314EnvelopeFootprintBatch.check h a ns = true)
    (ok : ns.all checkNode = true) : Scanned (Row314CheckedSegments.ofList valid) := by
  intro i n found
  exact List.all_eq_true.mp ok n (List.mem_of_getElem? found)

private theorem merge {h : Header} {a b c : ℕ}
    {xs : Segment h a b} {ys : Segment h (a+b) c}
    (l : Scanned xs) (r : Scanned ys) : Scanned (Row314CheckedSegments.append xs ys) := by
  intro i n got
  change (if i<b then xs.get i else ys.get (i-b)) = some n at got
  split at got
  · exact l _ _ got
  · exact r _ _ got

private theorem scanned0 : Scanned Row314CompFiveGraph.part0 :=
  (merge (merge (merge (merge (packet valid0 (by decide +kernel)) (merge (packet valid1 (by decide +kernel)) (packet valid2 (by decide +kernel)))) (merge (packet valid3 (by decide +kernel)) (merge (packet valid4 (by decide +kernel)) (packet valid5 (by decide +kernel))))) (merge (merge (packet valid6 (by decide +kernel)) (merge (packet valid7 (by decide +kernel)) (packet valid8 (by decide +kernel)))) (merge (packet valid9 (by decide +kernel)) (merge (packet valid10 (by decide +kernel)) (packet valid11 (by decide +kernel)))))) (merge (merge (merge (packet valid12 (by decide +kernel)) (merge (packet valid13 (by decide +kernel)) (packet valid14 (by decide +kernel)))) (merge (packet valid15 (by decide +kernel)) (merge (packet valid16 (by decide +kernel)) (packet valid17 (by decide +kernel))))) (merge (merge (packet valid18 (by decide +kernel)) (merge (packet valid19 (by decide +kernel)) (packet valid20 (by decide +kernel)))) (merge (packet valid21 (by decide +kernel)) (merge (packet valid22 (by decide +kernel)) (packet valid23 (by decide +kernel)))))))

private theorem scanned1 : Scanned Row314CompFiveGraph.part1 :=
  (merge (merge (merge (merge (packet valid24 (by decide +kernel)) (merge (packet valid25 (by decide +kernel)) (packet valid26 (by decide +kernel)))) (merge (packet valid27 (by decide +kernel)) (merge (packet valid28 (by decide +kernel)) (packet valid29 (by decide +kernel))))) (merge (merge (packet valid30 (by decide +kernel)) (merge (packet valid31 (by decide +kernel)) (packet valid32 (by decide +kernel)))) (merge (packet valid33 (by decide +kernel)) (merge (packet valid34 (by decide +kernel)) (packet valid35 (by decide +kernel)))))) (merge (merge (merge (packet valid36 (by decide +kernel)) (merge (packet valid37 (by decide +kernel)) (packet valid38 (by decide +kernel)))) (merge (packet valid39 (by decide +kernel)) (merge (packet valid40 (by decide +kernel)) (packet valid41 (by decide +kernel))))) (merge (merge (packet valid42 (by decide +kernel)) (merge (packet valid43 (by decide +kernel)) (packet valid44 (by decide +kernel)))) (merge (packet valid45 (by decide +kernel)) (merge (packet valid46 (by decide +kernel)) (packet valid47 (by decide +kernel)))))))

private theorem scanned2 : Scanned Row314CompFiveGraph.part2 :=
  (merge (merge (merge (merge (packet valid48 (by decide +kernel)) (merge (packet valid49 (by decide +kernel)) (packet valid50 (by decide +kernel)))) (merge (packet valid51 (by decide +kernel)) (merge (packet valid52 (by decide +kernel)) (packet valid53 (by decide +kernel))))) (merge (merge (packet valid54 (by decide +kernel)) (merge (packet valid55 (by decide +kernel)) (packet valid56 (by decide +kernel)))) (merge (packet valid57 (by decide +kernel)) (merge (packet valid58 (by decide +kernel)) (packet valid59 (by decide +kernel)))))) (merge (merge (merge (packet valid60 (by decide +kernel)) (merge (packet valid61 (by decide +kernel)) (packet valid62 (by decide +kernel)))) (merge (packet valid63 (by decide +kernel)) (merge (packet valid64 (by decide +kernel)) (packet valid65 (by decide +kernel))))) (merge (merge (packet valid66 (by decide +kernel)) (merge (packet valid67 (by decide +kernel)) (packet valid68 (by decide +kernel)))) (merge (packet valid69 (by decide +kernel)) (merge (packet valid70 (by decide +kernel)) (packet valid71 (by decide +kernel)))))))

private theorem scanned3 : Scanned Row314CompFiveGraph.part3 :=
  (merge (merge (merge (merge (packet valid72 (by decide +kernel)) (merge (packet valid73 (by decide +kernel)) (packet valid74 (by decide +kernel)))) (merge (packet valid75 (by decide +kernel)) (merge (packet valid76 (by decide +kernel)) (packet valid77 (by decide +kernel))))) (merge (merge (packet valid78 (by decide +kernel)) (merge (packet valid79 (by decide +kernel)) (packet valid80 (by decide +kernel)))) (merge (packet valid81 (by decide +kernel)) (merge (packet valid82 (by decide +kernel)) (packet valid83 (by decide +kernel)))))) (merge (merge (merge (packet valid84 (by decide +kernel)) (merge (packet valid85 (by decide +kernel)) (packet valid86 (by decide +kernel)))) (merge (packet valid87 (by decide +kernel)) (merge (packet valid88 (by decide +kernel)) (packet valid89 (by decide +kernel))))) (merge (merge (packet valid90 (by decide +kernel)) (merge (packet valid91 (by decide +kernel)) (packet valid92 (by decide +kernel)))) (merge (packet valid93 (by decide +kernel)) (merge (packet valid94 (by decide +kernel)) (packet valid95 (by decide +kernel)))))))

private theorem scanned4 : Scanned Row314CompFiveGraph.part4 :=
  (merge (merge (merge (merge (packet valid96 (by decide +kernel)) (merge (packet valid97 (by decide +kernel)) (packet valid98 (by decide +kernel)))) (merge (packet valid99 (by decide +kernel)) (merge (packet valid100 (by decide +kernel)) (packet valid101 (by decide +kernel))))) (merge (merge (packet valid102 (by decide +kernel)) (merge (packet valid103 (by decide +kernel)) (packet valid104 (by decide +kernel)))) (merge (packet valid105 (by decide +kernel)) (merge (packet valid106 (by decide +kernel)) (packet valid107 (by decide +kernel)))))) (merge (merge (merge (packet valid108 (by decide +kernel)) (merge (packet valid109 (by decide +kernel)) (packet valid110 (by decide +kernel)))) (merge (packet valid111 (by decide +kernel)) (merge (packet valid112 (by decide +kernel)) (packet valid113 (by decide +kernel))))) (merge (merge (packet valid114 (by decide +kernel)) (merge (packet valid115 (by decide +kernel)) (packet valid116 (by decide +kernel)))) (merge (packet valid117 (by decide +kernel)) (merge (packet valid118 (by decide +kernel)) (packet valid119 (by decide +kernel)))))))

private theorem scanned5 : Scanned Row314CompFiveGraph.part5 :=
  (merge (merge (merge (merge (packet valid120 (by decide +kernel)) (merge (packet valid121 (by decide +kernel)) (packet valid122 (by decide +kernel)))) (merge (packet valid123 (by decide +kernel)) (merge (packet valid124 (by decide +kernel)) (packet valid125 (by decide +kernel))))) (merge (merge (packet valid126 (by decide +kernel)) (merge (packet valid127 (by decide +kernel)) (packet valid128 (by decide +kernel)))) (merge (packet valid129 (by decide +kernel)) (merge (packet valid130 (by decide +kernel)) (packet valid131 (by decide +kernel)))))) (merge (merge (merge (packet valid132 (by decide +kernel)) (merge (packet valid133 (by decide +kernel)) (packet valid134 (by decide +kernel)))) (merge (packet valid135 (by decide +kernel)) (merge (packet valid136 (by decide +kernel)) (packet valid137 (by decide +kernel))))) (merge (merge (packet valid138 (by decide +kernel)) (merge (packet valid139 (by decide +kernel)) (packet valid140 (by decide +kernel)))) (merge (packet valid141 (by decide +kernel)) (merge (packet valid142 (by decide +kernel)) (packet valid143 (by decide +kernel)))))))

private theorem scanned6 : Scanned Row314CompFiveGraph.part6 :=
  (merge (merge (merge (merge (packet valid144 (by decide +kernel)) (merge (packet valid145 (by decide +kernel)) (packet valid146 (by decide +kernel)))) (merge (packet valid147 (by decide +kernel)) (merge (packet valid148 (by decide +kernel)) (packet valid149 (by decide +kernel))))) (merge (merge (packet valid150 (by decide +kernel)) (merge (packet valid151 (by decide +kernel)) (packet valid152 (by decide +kernel)))) (merge (packet valid153 (by decide +kernel)) (merge (packet valid154 (by decide +kernel)) (packet valid155 (by decide +kernel)))))) (merge (merge (merge (packet valid156 (by decide +kernel)) (merge (packet valid157 (by decide +kernel)) (packet valid158 (by decide +kernel)))) (merge (packet valid159 (by decide +kernel)) (merge (packet valid160 (by decide +kernel)) (packet valid161 (by decide +kernel))))) (merge (merge (packet valid162 (by decide +kernel)) (merge (packet valid163 (by decide +kernel)) (packet valid164 (by decide +kernel)))) (merge (packet valid165 (by decide +kernel)) (merge (packet valid166 (by decide +kernel)) (packet valid167 (by decide +kernel)))))))

private theorem scanned7 : Scanned Row314CompFiveGraph.part7 :=
  (merge (merge (merge (merge (packet valid168 (by decide +kernel)) (merge (packet valid169 (by decide +kernel)) (packet valid170 (by decide +kernel)))) (merge (packet valid171 (by decide +kernel)) (merge (packet valid172 (by decide +kernel)) (packet valid173 (by decide +kernel))))) (merge (merge (packet valid174 (by decide +kernel)) (merge (packet valid175 (by decide +kernel)) (packet valid176 (by decide +kernel)))) (merge (packet valid177 (by decide +kernel)) (merge (packet valid178 (by decide +kernel)) (packet valid179 (by decide +kernel)))))) (merge (merge (merge (packet valid180 (by decide +kernel)) (merge (packet valid181 (by decide +kernel)) (packet valid182 (by decide +kernel)))) (merge (packet valid183 (by decide +kernel)) (merge (packet valid184 (by decide +kernel)) (packet valid185 (by decide +kernel))))) (merge (merge (packet valid186 (by decide +kernel)) (merge (packet valid187 (by decide +kernel)) (packet valid188 (by decide +kernel)))) (merge (packet valid189 (by decide +kernel)) (merge (packet valid190 (by decide +kernel)) (packet valid191 (by decide +kernel)))))))

private theorem scanned8 : Scanned Row314CompFiveGraph.part8 :=
  (merge (merge (merge (merge (packet valid192 (by decide +kernel)) (merge (packet valid193 (by decide +kernel)) (packet valid194 (by decide +kernel)))) (merge (packet valid195 (by decide +kernel)) (merge (packet valid196 (by decide +kernel)) (packet valid197 (by decide +kernel))))) (merge (merge (packet valid198 (by decide +kernel)) (merge (packet valid199 (by decide +kernel)) (packet valid200 (by decide +kernel)))) (merge (packet valid201 (by decide +kernel)) (merge (packet valid202 (by decide +kernel)) (packet valid203 (by decide +kernel)))))) (merge (merge (merge (packet valid204 (by decide +kernel)) (merge (packet valid205 (by decide +kernel)) (packet valid206 (by decide +kernel)))) (merge (packet valid207 (by decide +kernel)) (merge (packet valid208 (by decide +kernel)) (packet valid209 (by decide +kernel))))) (merge (merge (packet valid210 (by decide +kernel)) (merge (packet valid211 (by decide +kernel)) (packet valid212 (by decide +kernel)))) (merge (packet valid213 (by decide +kernel)) (merge (packet valid214 (by decide +kernel)) (packet valid215 (by decide +kernel)))))))

private theorem scanned9 : Scanned Row314CompFiveGraph.part9 :=
  (merge (merge (merge (merge (packet valid216 (by decide +kernel)) (merge (packet valid217 (by decide +kernel)) (packet valid218 (by decide +kernel)))) (merge (packet valid219 (by decide +kernel)) (merge (packet valid220 (by decide +kernel)) (packet valid221 (by decide +kernel))))) (merge (merge (packet valid222 (by decide +kernel)) (merge (packet valid223 (by decide +kernel)) (packet valid224 (by decide +kernel)))) (merge (packet valid225 (by decide +kernel)) (merge (packet valid226 (by decide +kernel)) (packet valid227 (by decide +kernel)))))) (merge (merge (merge (packet valid228 (by decide +kernel)) (merge (packet valid229 (by decide +kernel)) (packet valid230 (by decide +kernel)))) (merge (packet valid231 (by decide +kernel)) (merge (packet valid232 (by decide +kernel)) (packet valid233 (by decide +kernel))))) (merge (merge (packet valid234 (by decide +kernel)) (merge (packet valid235 (by decide +kernel)) (packet valid236 (by decide +kernel)))) (merge (packet valid237 (by decide +kernel)) (merge (packet valid238 (by decide +kernel)) (packet valid239 (by decide +kernel)))))))

private theorem scanned10 : Scanned Row314CompFiveGraph.part10 :=
  (merge (merge (merge (merge (packet valid240 (by decide +kernel)) (merge (packet valid241 (by decide +kernel)) (packet valid242 (by decide +kernel)))) (merge (packet valid243 (by decide +kernel)) (merge (packet valid244 (by decide +kernel)) (packet valid245 (by decide +kernel))))) (merge (merge (packet valid246 (by decide +kernel)) (merge (packet valid247 (by decide +kernel)) (packet valid248 (by decide +kernel)))) (merge (packet valid249 (by decide +kernel)) (merge (packet valid250 (by decide +kernel)) (packet valid251 (by decide +kernel)))))) (merge (merge (merge (packet valid252 (by decide +kernel)) (merge (packet valid253 (by decide +kernel)) (packet valid254 (by decide +kernel)))) (merge (packet valid255 (by decide +kernel)) (merge (packet valid256 (by decide +kernel)) (packet valid257 (by decide +kernel))))) (merge (merge (packet valid258 (by decide +kernel)) (merge (packet valid259 (by decide +kernel)) (packet valid260 (by decide +kernel)))) (merge (packet valid261 (by decide +kernel)) (merge (packet valid262 (by decide +kernel)) (packet valid263 (by decide +kernel)))))))

private theorem scanned11 : Scanned Row314CompFiveGraph.part11 :=
  (merge (merge (merge (merge (packet valid264 (by decide +kernel)) (merge (packet valid265 (by decide +kernel)) (packet valid266 (by decide +kernel)))) (merge (packet valid267 (by decide +kernel)) (merge (packet valid268 (by decide +kernel)) (packet valid269 (by decide +kernel))))) (merge (merge (packet valid270 (by decide +kernel)) (merge (packet valid271 (by decide +kernel)) (packet valid272 (by decide +kernel)))) (merge (packet valid273 (by decide +kernel)) (merge (packet valid274 (by decide +kernel)) (packet valid275 (by decide +kernel)))))) (merge (merge (merge (packet valid276 (by decide +kernel)) (merge (packet valid277 (by decide +kernel)) (packet valid278 (by decide +kernel)))) (merge (packet valid279 (by decide +kernel)) (merge (packet valid280 (by decide +kernel)) (packet valid281 (by decide +kernel))))) (merge (merge (packet valid282 (by decide +kernel)) (merge (packet valid283 (by decide +kernel)) (packet valid284 (by decide +kernel)))) (merge (packet valid285 (by decide +kernel)) (merge (packet valid286 (by decide +kernel)) (packet valid287 (by decide +kernel)))))))

private theorem scanned12 : Scanned Row314CompFiveGraph.part12 :=
  (merge (merge (merge (merge (packet valid288 (by decide +kernel)) (merge (packet valid289 (by decide +kernel)) (packet valid290 (by decide +kernel)))) (merge (packet valid291 (by decide +kernel)) (merge (packet valid292 (by decide +kernel)) (packet valid293 (by decide +kernel))))) (merge (merge (packet valid294 (by decide +kernel)) (merge (packet valid295 (by decide +kernel)) (packet valid296 (by decide +kernel)))) (merge (packet valid297 (by decide +kernel)) (merge (packet valid298 (by decide +kernel)) (packet valid299 (by decide +kernel)))))) (merge (merge (merge (packet valid300 (by decide +kernel)) (merge (packet valid301 (by decide +kernel)) (packet valid302 (by decide +kernel)))) (merge (packet valid303 (by decide +kernel)) (merge (packet valid304 (by decide +kernel)) (packet valid305 (by decide +kernel))))) (merge (merge (packet valid306 (by decide +kernel)) (merge (packet valid307 (by decide +kernel)) (packet valid308 (by decide +kernel)))) (merge (packet valid309 (by decide +kernel)) (merge (packet valid310 (by decide +kernel)) (packet valid311 (by decide +kernel)))))))

private theorem scanned13 : Scanned Row314CompFiveGraph.part13 :=
  (merge (merge (merge (merge (packet valid312 (by decide +kernel)) (merge (packet valid313 (by decide +kernel)) (packet valid314 (by decide +kernel)))) (merge (packet valid315 (by decide +kernel)) (merge (packet valid316 (by decide +kernel)) (packet valid317 (by decide +kernel))))) (merge (merge (packet valid318 (by decide +kernel)) (merge (packet valid319 (by decide +kernel)) (packet valid320 (by decide +kernel)))) (merge (packet valid321 (by decide +kernel)) (merge (packet valid322 (by decide +kernel)) (packet valid323 (by decide +kernel)))))) (merge (merge (merge (packet valid324 (by decide +kernel)) (merge (packet valid325 (by decide +kernel)) (packet valid326 (by decide +kernel)))) (merge (packet valid327 (by decide +kernel)) (merge (packet valid328 (by decide +kernel)) (packet valid329 (by decide +kernel))))) (merge (merge (packet valid330 (by decide +kernel)) (merge (packet valid331 (by decide +kernel)) (packet valid332 (by decide +kernel)))) (merge (packet valid333 (by decide +kernel)) (merge (packet valid334 (by decide +kernel)) (packet valid335 (by decide +kernel)))))))

private theorem scanned14 : Scanned Row314CompFiveGraph.part14 :=
  (merge (merge (merge (merge (packet valid336 (by decide +kernel)) (merge (packet valid337 (by decide +kernel)) (packet valid338 (by decide +kernel)))) (merge (packet valid339 (by decide +kernel)) (merge (packet valid340 (by decide +kernel)) (packet valid341 (by decide +kernel))))) (merge (merge (packet valid342 (by decide +kernel)) (merge (packet valid343 (by decide +kernel)) (packet valid344 (by decide +kernel)))) (merge (packet valid345 (by decide +kernel)) (merge (packet valid346 (by decide +kernel)) (packet valid347 (by decide +kernel)))))) (merge (merge (merge (packet valid348 (by decide +kernel)) (merge (packet valid349 (by decide +kernel)) (packet valid350 (by decide +kernel)))) (merge (packet valid351 (by decide +kernel)) (merge (packet valid352 (by decide +kernel)) (packet valid353 (by decide +kernel))))) (merge (merge (packet valid354 (by decide +kernel)) (merge (packet valid355 (by decide +kernel)) (packet valid356 (by decide +kernel)))) (merge (packet valid357 (by decide +kernel)) (merge (packet valid358 (by decide +kernel)) (packet valid359 (by decide +kernel)))))))

private theorem scanned15 : Scanned Row314CompFiveGraph.part15 :=
  (merge (merge (merge (merge (packet valid360 (by decide +kernel)) (merge (packet valid361 (by decide +kernel)) (packet valid362 (by decide +kernel)))) (merge (packet valid363 (by decide +kernel)) (merge (packet valid364 (by decide +kernel)) (packet valid365 (by decide +kernel))))) (merge (merge (packet valid366 (by decide +kernel)) (merge (packet valid367 (by decide +kernel)) (packet valid368 (by decide +kernel)))) (merge (packet valid369 (by decide +kernel)) (merge (packet valid370 (by decide +kernel)) (packet valid371 (by decide +kernel)))))) (merge (merge (merge (packet valid372 (by decide +kernel)) (merge (packet valid373 (by decide +kernel)) (packet valid374 (by decide +kernel)))) (merge (packet valid375 (by decide +kernel)) (merge (packet valid376 (by decide +kernel)) (packet valid377 (by decide +kernel))))) (merge (merge (packet valid378 (by decide +kernel)) (merge (packet valid379 (by decide +kernel)) (packet valid380 (by decide +kernel)))) (merge (packet valid381 (by decide +kernel)) (merge (packet valid382 (by decide +kernel)) (packet valid383 (by decide +kernel)))))))

private theorem scanned16 : Scanned Row314CompFiveGraph.part16 :=
  (merge (merge (merge (merge (packet valid384 (by decide +kernel)) (merge (packet valid385 (by decide +kernel)) (packet valid386 (by decide +kernel)))) (merge (packet valid387 (by decide +kernel)) (merge (packet valid388 (by decide +kernel)) (packet valid389 (by decide +kernel))))) (merge (merge (packet valid390 (by decide +kernel)) (merge (packet valid391 (by decide +kernel)) (packet valid392 (by decide +kernel)))) (merge (packet valid393 (by decide +kernel)) (merge (packet valid394 (by decide +kernel)) (packet valid395 (by decide +kernel)))))) (merge (merge (merge (packet valid396 (by decide +kernel)) (merge (packet valid397 (by decide +kernel)) (packet valid398 (by decide +kernel)))) (merge (packet valid399 (by decide +kernel)) (merge (packet valid400 (by decide +kernel)) (packet valid401 (by decide +kernel))))) (merge (merge (packet valid402 (by decide +kernel)) (merge (packet valid403 (by decide +kernel)) (packet valid404 (by decide +kernel)))) (merge (packet valid405 (by decide +kernel)) (merge (packet valid406 (by decide +kernel)) (packet valid407 (by decide +kernel)))))))

private theorem scanned17 : Scanned Row314CompFiveGraph.part17 :=
  (merge (merge (merge (merge (packet valid408 (by decide +kernel)) (merge (packet valid409 (by decide +kernel)) (packet valid410 (by decide +kernel)))) (merge (packet valid411 (by decide +kernel)) (merge (packet valid412 (by decide +kernel)) (packet valid413 (by decide +kernel))))) (merge (merge (packet valid414 (by decide +kernel)) (merge (packet valid415 (by decide +kernel)) (packet valid416 (by decide +kernel)))) (merge (packet valid417 (by decide +kernel)) (merge (packet valid418 (by decide +kernel)) (packet valid419 (by decide +kernel)))))) (merge (merge (merge (packet valid420 (by decide +kernel)) (merge (packet valid421 (by decide +kernel)) (packet valid422 (by decide +kernel)))) (merge (packet valid423 (by decide +kernel)) (merge (packet valid424 (by decide +kernel)) (packet valid425 (by decide +kernel))))) (merge (merge (packet valid426 (by decide +kernel)) (merge (packet valid427 (by decide +kernel)) (packet valid428 (by decide +kernel)))) (merge (packet valid429 (by decide +kernel)) (merge (packet valid430 (by decide +kernel)) (packet valid431 (by decide +kernel)))))))

private theorem scanned18 : Scanned Row314CompFiveGraph.part18 :=
  (merge (merge (merge (merge (packet valid432 (by decide +kernel)) (merge (packet valid433 (by decide +kernel)) (packet valid434 (by decide +kernel)))) (merge (packet valid435 (by decide +kernel)) (merge (packet valid436 (by decide +kernel)) (packet valid437 (by decide +kernel))))) (merge (merge (packet valid438 (by decide +kernel)) (merge (packet valid439 (by decide +kernel)) (packet valid440 (by decide +kernel)))) (merge (packet valid441 (by decide +kernel)) (merge (packet valid442 (by decide +kernel)) (packet valid443 (by decide +kernel)))))) (merge (merge (merge (packet valid444 (by decide +kernel)) (merge (packet valid445 (by decide +kernel)) (packet valid446 (by decide +kernel)))) (merge (packet valid447 (by decide +kernel)) (merge (packet valid448 (by decide +kernel)) (packet valid449 (by decide +kernel))))) (merge (merge (packet valid450 (by decide +kernel)) (merge (packet valid451 (by decide +kernel)) (packet valid452 (by decide +kernel)))) (merge (packet valid453 (by decide +kernel)) (merge (packet valid454 (by decide +kernel)) (packet valid455 (by decide +kernel)))))))

private theorem scanned19 : Scanned Row314CompFiveGraph.part19 :=
  (merge (merge (merge (merge (packet valid456 (by decide +kernel)) (merge (packet valid457 (by decide +kernel)) (packet valid458 (by decide +kernel)))) (merge (packet valid459 (by decide +kernel)) (merge (packet valid460 (by decide +kernel)) (packet valid461 (by decide +kernel))))) (merge (merge (packet valid462 (by decide +kernel)) (merge (packet valid463 (by decide +kernel)) (packet valid464 (by decide +kernel)))) (merge (packet valid465 (by decide +kernel)) (merge (packet valid466 (by decide +kernel)) (packet valid467 (by decide +kernel)))))) (merge (merge (merge (packet valid468 (by decide +kernel)) (merge (packet valid469 (by decide +kernel)) (packet valid470 (by decide +kernel)))) (merge (packet valid471 (by decide +kernel)) (merge (packet valid472 (by decide +kernel)) (packet valid473 (by decide +kernel))))) (merge (merge (packet valid474 (by decide +kernel)) (merge (packet valid475 (by decide +kernel)) (packet valid476 (by decide +kernel)))) (merge (packet valid477 (by decide +kernel)) (merge (packet valid478 (by decide +kernel)) (packet valid479 (by decide +kernel)))))))

private theorem scanned20 : Scanned Row314CompFiveGraph.part20 :=
  (merge (merge (merge (merge (packet valid480 (by decide +kernel)) (merge (packet valid481 (by decide +kernel)) (packet valid482 (by decide +kernel)))) (merge (packet valid483 (by decide +kernel)) (merge (packet valid484 (by decide +kernel)) (packet valid485 (by decide +kernel))))) (merge (merge (packet valid486 (by decide +kernel)) (merge (packet valid487 (by decide +kernel)) (packet valid488 (by decide +kernel)))) (merge (packet valid489 (by decide +kernel)) (merge (packet valid490 (by decide +kernel)) (packet valid491 (by decide +kernel)))))) (merge (merge (merge (packet valid492 (by decide +kernel)) (merge (packet valid493 (by decide +kernel)) (packet valid494 (by decide +kernel)))) (merge (packet valid495 (by decide +kernel)) (merge (packet valid496 (by decide +kernel)) (packet valid497 (by decide +kernel))))) (merge (merge (packet valid498 (by decide +kernel)) (merge (packet valid499 (by decide +kernel)) (packet valid500 (by decide +kernel)))) (merge (packet valid501 (by decide +kernel)) (merge (packet valid502 (by decide +kernel)) (packet valid503 (by decide +kernel)))))))

private theorem scanned21 : Scanned Row314CompFiveGraph.part21 :=
  (merge (merge (merge (merge (packet valid504 (by decide +kernel)) (merge (packet valid505 (by decide +kernel)) (packet valid506 (by decide +kernel)))) (merge (packet valid507 (by decide +kernel)) (merge (packet valid508 (by decide +kernel)) (packet valid509 (by decide +kernel))))) (merge (merge (packet valid510 (by decide +kernel)) (merge (packet valid511 (by decide +kernel)) (packet valid512 (by decide +kernel)))) (merge (packet valid513 (by decide +kernel)) (merge (packet valid514 (by decide +kernel)) (packet valid515 (by decide +kernel)))))) (merge (merge (merge (packet valid516 (by decide +kernel)) (merge (packet valid517 (by decide +kernel)) (packet valid518 (by decide +kernel)))) (merge (packet valid519 (by decide +kernel)) (merge (packet valid520 (by decide +kernel)) (packet valid521 (by decide +kernel))))) (merge (merge (packet valid522 (by decide +kernel)) (merge (packet valid523 (by decide +kernel)) (packet valid524 (by decide +kernel)))) (merge (packet valid525 (by decide +kernel)) (merge (packet valid526 (by decide +kernel)) (packet valid527 (by decide +kernel)))))))

private theorem scanned22 : Scanned Row314CompFiveGraph.part22 :=
  (merge (merge (merge (merge (packet valid528 (by decide +kernel)) (merge (packet valid529 (by decide +kernel)) (packet valid530 (by decide +kernel)))) (merge (packet valid531 (by decide +kernel)) (merge (packet valid532 (by decide +kernel)) (packet valid533 (by decide +kernel))))) (merge (merge (packet valid534 (by decide +kernel)) (merge (packet valid535 (by decide +kernel)) (packet valid536 (by decide +kernel)))) (merge (packet valid537 (by decide +kernel)) (merge (packet valid538 (by decide +kernel)) (packet valid539 (by decide +kernel)))))) (merge (merge (merge (packet valid540 (by decide +kernel)) (merge (packet valid541 (by decide +kernel)) (packet valid542 (by decide +kernel)))) (merge (packet valid543 (by decide +kernel)) (merge (packet valid544 (by decide +kernel)) (packet valid545 (by decide +kernel))))) (merge (merge (packet valid546 (by decide +kernel)) (merge (packet valid547 (by decide +kernel)) (packet valid548 (by decide +kernel)))) (merge (packet valid549 (by decide +kernel)) (merge (packet valid550 (by decide +kernel)) (packet valid551 (by decide +kernel)))))))

private theorem scanned23 : Scanned Row314CompFiveGraph.part23 :=
  (merge (merge (merge (merge (packet valid552 (by decide +kernel)) (merge (packet valid553 (by decide +kernel)) (packet valid554 (by decide +kernel)))) (merge (packet valid555 (by decide +kernel)) (merge (packet valid556 (by decide +kernel)) (packet valid557 (by decide +kernel))))) (merge (merge (packet valid558 (by decide +kernel)) (merge (packet valid559 (by decide +kernel)) (packet valid560 (by decide +kernel)))) (merge (packet valid561 (by decide +kernel)) (merge (packet valid562 (by decide +kernel)) (packet valid563 (by decide +kernel)))))) (merge (merge (merge (packet valid564 (by decide +kernel)) (merge (packet valid565 (by decide +kernel)) (packet valid566 (by decide +kernel)))) (merge (packet valid567 (by decide +kernel)) (merge (packet valid568 (by decide +kernel)) (packet valid569 (by decide +kernel))))) (merge (merge (packet valid570 (by decide +kernel)) (merge (packet valid571 (by decide +kernel)) (packet valid572 (by decide +kernel)))) (merge (packet valid573 (by decide +kernel)) (merge (packet valid574 (by decide +kernel)) (packet valid575 (by decide +kernel)))))))

private theorem scanned24 : Scanned Row314CompFiveGraph.part24 :=
  (merge (merge (merge (merge (packet valid576 (by decide +kernel)) (merge (packet valid577 (by decide +kernel)) (packet valid578 (by decide +kernel)))) (merge (packet valid579 (by decide +kernel)) (merge (packet valid580 (by decide +kernel)) (packet valid581 (by decide +kernel))))) (merge (merge (packet valid582 (by decide +kernel)) (merge (packet valid583 (by decide +kernel)) (packet valid584 (by decide +kernel)))) (merge (packet valid585 (by decide +kernel)) (merge (packet valid586 (by decide +kernel)) (packet valid587 (by decide +kernel)))))) (merge (merge (merge (packet valid588 (by decide +kernel)) (merge (packet valid589 (by decide +kernel)) (packet valid590 (by decide +kernel)))) (merge (packet valid591 (by decide +kernel)) (merge (packet valid592 (by decide +kernel)) (packet valid593 (by decide +kernel))))) (merge (merge (packet valid594 (by decide +kernel)) (merge (packet valid595 (by decide +kernel)) (packet valid596 (by decide +kernel)))) (merge (packet valid597 (by decide +kernel)) (merge (packet valid598 (by decide +kernel)) (packet valid599 (by decide +kernel)))))))

private theorem scanned25 : Scanned Row314CompFiveGraph.part25 :=
  (merge (merge (merge (merge (packet valid600 (by decide +kernel)) (packet valid601 (by decide +kernel))) (merge (packet valid602 (by decide +kernel)) (merge (packet valid603 (by decide +kernel)) (packet valid604 (by decide +kernel))))) (merge (merge (packet valid605 (by decide +kernel)) (packet valid606 (by decide +kernel))) (merge (packet valid607 (by decide +kernel)) (merge (packet valid608 (by decide +kernel)) (packet valid609 (by decide +kernel)))))) (merge (merge (merge (packet valid610 (by decide +kernel)) (packet valid611 (by decide +kernel))) (merge (packet valid612 (by decide +kernel)) (merge (packet valid613 (by decide +kernel)) (packet valid614 (by decide +kernel))))) (merge (merge (packet valid615 (by decide +kernel)) (merge (packet valid616 (by decide +kernel)) (packet valid617 (by decide +kernel)))) (merge (packet valid618 (by decide +kernel)) (merge (packet valid619 (by decide +kernel)) (packet valid620 (by decide +kernel)))))))

private theorem scanned26 : Scanned Row314CompFiveGraph.book :=
  (merge (merge (merge (merge scanned0 (merge scanned1 scanned2)) (merge scanned3 (merge scanned4 scanned5))) (merge (merge scanned6 (merge scanned7 scanned8)) (merge (merge scanned9 scanned10) (merge scanned11 scanned12)))) (merge (merge (merge scanned13 (merge scanned14 scanned15)) (merge scanned16 (merge scanned17 scanned18))) (merge (merge scanned19 (merge scanned20 scanned21)) (merge (merge scanned22 scanned23) (merge scanned24 scanned25)))))

/-- This is an owner constraint on every terminal occurrence, even
    before applying the selected-leaf or price tests. -/
theorem physical {i u t : ℕ} {d : Row314EnvelopePaths.Claim}
    (found : Row314CompFiveData.header i = some d)
    (used : Row314CompFiveGraph.Used i u (buyer t)) :
    Address (value d.form u) :=
  owner_of_used scanned26 found used

/-- No guard or other residual hypothesis is needed to force the
    address of the selected physical companion-five buyer. -/
theorem physical_parent {h t : ℕ} (five : h%8=7)
    (hit : Row314CostedPointed.terminal h (buyer t)) :
    Address (Row314CommonRank.parent h) := by
  obtain ⟨z,picked,used,_⟩ := hit
  obtain ⟨j,hj,entry,eq,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [picked] at hj
  cases Option.some.inj hj
  have addr := physical entry used
  rw [eq] at addr
  rw [show Row314CommonRank.parent h = 2098 + 2304*(h/8) by
    unfold Row314CommonRank.parent; omega]
  exact addr

#print axioms physical
#print axioms physical_parent
end CollatzConjecture.Thin43Owner

/- The buyer chart is not used here. The only hypothesis about a physical
   owner is membership in the common-parameter projection, plus phase five.
   Book coverage is checked by induction on the ledger witnesses themselves. -/
namespace CollatzConjecture.Thin43Owner
open ThreeHeightSixGateCertificates (Form Gate)

set_option maxRecDepth 60000
set_option maxHeartbeats 80000000

private theorem nk_reduce {x y n m : ℕ} (h : x % n = y % n) (d : m ∣ n) :
    x % m = y % m := by
  calc
    _ = (x % n) % m := (Nat.mod_mod_of_dvd _ d).symm
    _ = (y % n) % m := congrArg (fun z => z % m) h
    _ = _ := Nat.mod_mod_of_dvd _ d

-- Two additional classes suffice for the companion of the legacy 127 gate.
private def nkForms : List Form :=
  ⟨1539730,5308416⟩ :: ⟨3161746,5308416⟩ ::
    owners.filter (fun f => decide (f.constant % 2304 = 2098))

private def NkTarget (y : ℕ) : Prop :=
  ∃ f ∈ nkForms, y % f.slope = f.constant % f.slope

private theorem nk_shapes : (owners.all fun f => decide (
    f.slope % 47775744 = 0 ∧ f.constant % 497664 ≠ 290098 ∧
    (f.constant % 82944 ≠ 36658 ∨
      (16*f.constant+2) % 47775744 = 13857570 ∨
      (16*f.constant+2) % 47775744 = 28455714))) = true := by
  decide +kernel

private theorem nk_targets {y : ℕ} (hit : Address y) (five : y % 2304 = 2098) :
    NkTarget y ∧ y % 497664 ≠ 290098 ∧
    (∀ t : ℕ, y = 82+288*(127+288*t) → NkTarget (82+288*(226+512*t))) := by
  obtain ⟨f,hf,eq⟩ := hit
  obtain ⟨flat,off,legacy⟩ := of_decide_eq_true (List.all_eq_true.mp nk_shapes f hf)
  have h := nk_reduce eq (Nat.dvd_of_mod_eq_zero flat)
  have row := nk_reduce h (by decide : 2304 ∣ 47775744)
  have ph := nk_reduce h (by decide : 497664 ∣ 47775744)
  refine ⟨⟨f,?_,eq⟩,fun bad => off (ph.symm.trans bad),?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_filter.mpr ⟨hf,decide_eq_true (row.symm.trans five)⟩))
  intro t ht
  have row127 := nk_reduce h (by decide : 82944 ∣ 47775744)
  have shift : (16*y+2) % 47775744 = (16*f.constant+2) % 47775744 := by
    rw [Nat.add_mod, Nat.add_mod (16*f.constant), Nat.mul_mod 16 y,
      Nat.mul_mod 16 f.constant, h]
  -- The exact relation of the two physical values is 9 z = 16 y + 2.
  have cases127 : (82+288*(226+512*t)) % 5308416 = 1539730 ∨
      (82+288*(226+512*t)) % 5308416 = 3161746 := by omega
  rcases cases127 with c | c
  · exact ⟨⟨1539730,5308416⟩,List.mem_cons_self,c⟩
  · exact ⟨⟨3161746,5308416⟩,List.mem_cons_of_mem _ List.mem_cons_self,c⟩

-- A rejection filter, certified on all targets. A positive bit still
-- requires the full gcd calculation. No completeness of the mask is assumed.
private def nkMask (a : ℕ) : Bool :=
  if a % 256 = 50 then
    Nat.testBit 113078212146639763660706178589555423223438836905897841735543970960098459656 (a / 256)
  else if a % 256 = 146 then
    Nat.testBit 85070591730234615870455337876369440768 (a / 256)
  else false

private theorem nk_mask_ok : (nkForms.all fun f => decide
    (f.slope % 65536 = 0 ∧ nkMask (f.constant % 65536) = true)) = true := by
  decide +kernel

private def nkAway (g : Form) : Bool :=
  if g.slope % 65536 = 0 ∧ nkMask (g.constant % 65536) = false then true
  else nkForms.all fun f =>
    decide (g.constant % Nat.gcd g.slope f.slope ≠ f.constant % Nat.gcd g.slope f.slope)

private theorem nk_away {y : ℕ} (hit : NkTarget y) (g : Form) (ok : nkAway g = true)
    (eq : y % g.slope = g.constant % g.slope) : False := by
  obtain ⟨f,hf,ef⟩ := hit
  unfold nkAway at ok
  split at ok
  · rename_i h
    obtain ⟨flat,mask⟩ := of_decide_eq_true (List.all_eq_true.mp nk_mask_ok f hf)
    have same := (nk_reduce eq (Nat.dvd_of_mod_eq_zero h.1)).symm.trans
      (nk_reduce ef (Nat.dvd_of_mod_eq_zero flat))
    rw [← same,h.2] at mask
    contradiction
  · have diff := of_decide_eq_true (List.all_eq_true.mp ok f hf)
    exact diff ((nk_reduce eq (Nat.gcd_dvd_left g.slope f.slope)).symm.trans
      (nk_reduce ef (Nat.gcd_dvd_right g.slope f.slope)))

private theorem nk_interior {rs : List Row314FootInterior.Receipt}
    (data : Row314JointInterior.PathData rs) :
    (rs.all fun r => nkAway r.gate.form) = true := by
  cases data <;> decide +kernel

private theorem nk_cheap {gs : List Gate} (data : Row314JointCheap.Known gs) :
    (gs.all fun g => nkAway g.form) = true := by
  cases data <;> decide +kernel

private theorem nk_foot {gs : List Gate} (data : Row314FootRank.CompanionBook gs) :
    (gs.all fun g => nkAway g.form) = true := by
  cases data <;> decide +kernel

private theorem nk_no_foot {y : ℕ} (hit : NkTarget y) : ¬Row314FootRank.Foot y := by
  rintro ⟨gs,data,g,hg,eq⟩
  exact nk_away hit g.form (List.all_eq_true.mp (nk_foot data) g hg) eq

private theorem nk_no_cheap {y : ℕ} (hit : NkTarget y) : ¬Row314JointCheap.ExtraCheap y := by
  rintro ⟨gs,data,g,hg,eq⟩
  exact nk_away hit g.form (List.all_eq_true.mp (nk_cheap data) g hg) eq

private theorem nk_no_low {y : ℕ} (hit : NkTarget y) : ¬Row314LocalizedFootprints.LowDonors y := by
  rintro (call | ⟨rs,data,r,hr,eq⟩ | direct | ray)
  · exact nk_no_cheap hit (Row314FootCallerCheap.called_in_original call)
  · exact nk_away hit r.gate.form (List.all_eq_true.mp (nk_interior data) r hr) eq
  · exact nk_no_cheap hit (Row314DirectSupport.subset_cheap direct)
  · exact nk_no_cheap hit (Row314VirtualLocalRays.donors_are_extraCheap ray)

private theorem nk_no_image {y : ℕ} (off : y % 497664 ≠ 290098) (P : ℕ → Prop) :
    ¬Row314StratifiedPrice.Image P y := by
  rintro ⟨t,eq,_⟩
  change y = 82+288*(1007+1728*t) at eq
  omega

/-- A phase-five physical owner on this list fails every branch of Keep. -/
theorem no_keep {y : ℕ} (hit : Address y) (five : y % 2304 = 2098) :
    ¬Row314TwoFamilyIndependentPointed.Keep y := by
  obtain ⟨target,off,legacy⟩ := nk_targets hit five
  intro keep
  rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff y).mp keep with floor | middle
  · rcases floor with low | ⟨t,eq,foot⟩ | image
    · exact nk_no_low target low
    · exact nk_no_foot (legacy t eq) foot
    · exact nk_no_image off _ image
  · rcases middle with foot | image
    · exact nk_no_foot target foot
    · exact nk_no_image off _ image

#print axioms no_keep
end CollatzConjecture.Thin43Owner

namespace CollatzConjecture.Thin43Owner

/-- The necessary owner from Costly must itself be kept at phase five.
    This contradiction uses neither the buyer's Shield nor the residual
    rank's Below assumption. -/
theorem unmarked {scale t : ℕ} {fee : ℕ → ℕ} {F extra : ℕ → Prop} :
    ¬ Row314CostedPointed.Discounted scale fee F
      Row314TwoFamilyIndependentPointed.Keep extra (buyer t) := by
  rintro ⟨_,h,_,res,five,term,_⟩
  have addr := physical_parent five term
  have phase : Row314CommonRank.parent h % 2304 = 2098 := by
    unfold Row314CommonRank.parent
    omega
  rcases res.1 with ⟨even,_⟩ | ⟨_,kept⟩
  · omega
  · exact no_keep addr phase kept

/-- The m=43 family from the assignment, inside the 11-bit class. -/
theorem thin {scale t : ℕ} {fee : ℕ → ℕ} {F extra : ℕ → Prop} :
    ¬ Row314CostedPointed.Discounted scale fee F
      Row314TwoFamilyIndependentPointed.Keep extra
      (2940128977307986 + 20266198323167232*t) := by
  rw [show 2940128977307986 + 20266198323167232*t =
    buyer (623094553+4294967296*t) by unfold buyer; omega]
  exact unmarked

#print axioms thin
#print axioms unmarked
end CollatzConjecture.Thin43Owner

/- Eliminate h=8(1857+2048x) at the current residual buyer rank. The
   assigned thin progression is strictly inside this class. Both
   remaining price cases are handled at their actual physical addresses. -/
namespace CollatzConjecture.Thin43Elimination
open Row314CommonRank (Below parent)
open Row314ResidualBuyerRank (Source Purchased rank)
open Row314Ray40ThreeGates (Funded Remaining)
open ThreeHeightSixGateCertificates (value)
open Row314Ray40Expanded (caller)
open ThreeLowPairRank (Q)
open Thin43Transport (Mark)
open Thin43Shield (target)

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem unmarked (x : ℕ) : ¬ Mark (target x) :=
  Thin43Owner.unmarked (t := x)

/-- The original assignment needs no computation of a path or of Below. -/
theorem thin_no_source (t : ℕ) :
    ¬ Source (8*(1276097646401 + 2^43*t)) := by
  intro src
  have off : ¬ Mark (Thin43Transport.B t) := Thin43Owner.thin (t := t)
  exact Thin43Shield.thin_no_shield t (Thin43Transport.buyer_price (t := t) src off).1

/-- Combining exact Shield necessity with a two-hop and a five-hop payment.
    The external twin converts a paid path to a contradiction with Source. -/
theorem no_source {h x : ℕ} (addr : parent h = target x) : ¬ Source h := by
  intro src
  have off : ¬ Mark (parent h) := by rw [addr]; exact unmarked x
  have shield := (Thin43Transport.source_price src off).1
  rw [addr] at shield
  exact Thin43Payments.close (x := x) addr off (Thin43Shield.necessary shield) src

theorem no_prefix (x : ℕ) : ¬ Source (8*(1857 + 2048*x)) := by
  apply no_source (x := x)
  unfold parent target
  ring

theorem residues {h : ℕ} (src : Source h) : h % 16384 ≠ 14856 := by
  intro hit
  have addr : h = 8*(1857 + 2048*(h/16384)) := by omega
  rw [addr] at src
  exact no_prefix _ src

/-- Same rank, same obligations outside the excluded congruence. -/
def Outside (P : ℕ → Prop) : Prop :=
  ∀ h, h % 16384 ≠ 14856 → Source h → ¬ Purchased (parent h) →
    (∀ t, parent h = value caller t → ¬ Funded t) →
    Below rank P (parent h) → Q P (parent h)

theorem remaining_iff (P : ℕ → Prop) : Remaining P ↔ Outside P := by
  constructor
  · exact fun all h _ => all h
  · exact fun all h src => all h (residues src) src

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Outside ReachesOne :=
  Row314Ray40ThreeGates.open_steps_iff.trans (remaining_iff ReachesOne)

#print axioms thin_no_source
#print axioms no_source
#print axioms residues
#print axioms open_steps_iff
end CollatzConjecture.Thin43Elimination
