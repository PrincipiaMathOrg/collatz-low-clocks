import Collatz.Community.Ledger.PowerThreadPair

/-!
# A backward congruence check on selected companion-five paths

A primitive edge that intersects a target forces a parameter class
at its node. Each use of such a node pulls that class back along the
actual rebase. It suffices to verify the implications on the finite
graph and to exclude the resulting classes at the original caller.
-/
namespace CollatzConjecture.PowerDirectPullback
open Row314EnvelopeFootprintBatch (Node Header)
open Row314EnvelopePaths (Claim Edge)
open Row314CheckedSegments (Segment)
open Row314CompFiveGraph (book Used)
open Row314CompFiveData (header)
open Row314CompFiveLocate (pick_spec)
open ThreeHeightSixGateCertificates (Form value Avoids)
open PowerThreadPair (Marked)
open private matches_eq from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 64000
set_option maxHeartbeats 60000000

structure Flag where
  form : Form
  period : ℕ
  residue : ℕ

abbrev Chart := ℕ × ℕ

def At (rows : List Flag) (f : Form) (u : ℕ) :=
  ∃ h ∈ rows, f=h.form ∧ u ≡ h.residue [MOD h.period]

def accounts (p f : Form) (m a : ℕ) (h : Flag) :=
  p=h.form ∧ 0 < m ∧ value f h.residue % m = a ∧ h.period ∣ m / Nat.gcd m f.slope

instance (p f : Form) (m a : ℕ) (h : Flag) : Decidable (accounts p f m a h) := by
  unfold accounts
  infer_instance

def check (rows : List Flag) (p f : Form) (m a : ℕ) : Bool :=
  decide (Avoids f.constant f.slope m a) || rows.any (fun h => decide (accounts p f m a h))

theorem pull {rows : List Flag} {p f : Form} {m a u : ℕ}
    (pass : check rows p f m a=true) (hit : value f u % m = a) :
    At rows p u := by
  obtain l|r := Bool.or_eq_true_iff.mp pass
  · exact (avoids_at (of_decide_eq_true l) u hit).elim
  obtain ⟨h,mem,ok⟩ := List.any_eq_true.mp r
  obtain ⟨tag,pos,whereAt,dvd⟩ := of_decide_eq_true ok
  refine ⟨h,mem,tag,?_⟩
  have eq : value f u ≡ value f h.residue [MOD m] := hit.trans whereAt.symm
  have prod : f.slope*u ≡ f.slope*h.residue [MOD m] :=
    Nat.ModEq.add_left_cancel' f.constant eq
  exact (prod.cancel_left_div_gcd pos).of_dvd dvd

def changeArg (d : Claim) (e : Edge) : Form :=
  ⟨offset d.form e.gate.form, stride d.form e.gate.form⟩

def edge (ts : List Chart) (rows : List Flag) (n : Node) (e : Edge) : Bool :=
  match e.prior with
  | none => ts.all (fun t => check rows n.claim.form e.gate.form t.1 t.2)
  | some k =>
    match (n.claims header)[k]? with
    | none => false
    | some d => rows.all (fun h => if d.form=h.form then
          check rows n.claim.form (changeArg d e) h.period (h.residue%h.period)
        else true)

def node (ts : List Chart) (rows : List Flag) (n : Node) : Bool :=
  n.edges.all (edge ts rows n)

def Safe (ts : List Chart) (rows : List Flag)
    {hdr : Header} {start count : ℕ} (b : Segment hdr start count) : Prop :=
  ∀ i n, b.get i = some n → node ts rows n = true

variable {ts : List Chart} {rows : List Flag}

theorem leaf {hdr : Header} {start : ℕ} {nodes : List Node}
    (ok : Row314EnvelopeFootprintBatch.check hdr start nodes = true)
    (data : nodes.all (node ts rows) = true) : Safe ts rows (Row314CheckedSegments.ofList ok) := by
  intro i n found
  exact List.all_eq_true.mp data n (List.mem_of_getElem? found)

theorem join {hdr : Header} {start a b : ℕ} {l : Segment hdr start a} {r : Segment hdr (start+a) b}
    (ls : Safe ts rows l) (rs : Safe ts rows r) :
    Safe ts rows (Row314CheckedSegments.append l r) := by
  intro i n found
  change (if i<a then l.get i else r.get (i-a)) = some n at found
  split at found
  · exact ls _ _ found
  · exact rs _ _ found

theorem trace {i u b m r : ℕ} {d : Claim} (ok : Safe ts rows book)
    (target : (m,r) ∈ ts) (address : b%m=r) (path : Used i u b)
    (idx : header i=some d) : At rows d.form u := by
  induction path generalizing d with
  | @primitive i u n e found mem bare =>
    have same:=matches_eq (book.valid i n found).1 (by simpa using idx :
      header (0+i)=some d)
    have pass:=List.all_eq_true.mp (ok i n found) e mem
    simp only [edge,bare] at pass
    rw [same]
    exact pull (List.all_eq_true.mp pass (m,r) target) address
  | @via i u n e k child j c found mem ref dep member index below ih =>
    have same:=matches_eq (book.valid i n found).1 (by simpa using idx :
      header (0+i)=some d)
    have pass:=List.all_eq_true.mp (ok i n found) e mem
    simp only [edge,ref,dep] at pass
    obtain ⟨h,seen,agree,res⟩:=ih address index
    have test:=List.all_eq_true.mp pass h seen
    simp only [agree,ite_true] at test
    rw [same]
    exact pull (u:=u) test res

def exempt (h : Flag) : Prop :=
  Avoids (value h.form h.residue) (h.form.slope*h.period) 2304 2098
instance (h : Flag) : Decidable (exempt h) := by unfold exempt;infer_instance

theorem root {d : Claim} {u : ℕ} (tags : rows.all (fun h => decide (exempt h)) = true)
    (atNode : At rows d.form u) : value d.form u % 2304 ≠ 2098 := by
  obtain ⟨h,mem,tag,modulo⟩:=atNode
  rw [tag]
  have safe:=of_decide_eq_true (List.all_eq_true.mp tags h mem)
  unfold exempt Avoids at safe
  have eq : value h.form u ≡ value h.form h.residue [MOD h.form.slope*h.period] :=
    (modulo.mul_left' h.form.slope).add_left h.form.constant
  intro hit
  have q:=Nat.gcd_dvd_left (h.form.slope*h.period) 2304
  have r:=Nat.gcd_dvd_right (h.form.slope*h.period) 2304
  have a:=eq.of_dvd q
  have b:=(Nat.mod_mod_of_dvd (value h.form u) r)
  rw [hit] at b
  exact safe (a.symm.trans b.symm)

theorem unmarked {b m r : ℕ} (ok : Safe ts rows book)
    (tags : rows.all (fun h => decide (exempt h)) = true)
    (target : (m,r) ∈ ts) (address : b%m=r) : ¬Marked b := by
  rintro ⟨_,h,_,_,_,⟨z,sel,used,_⟩,_⟩
  obtain ⟨w,picked,idx,physical,_⟩:=pick_spec (h/8)
  have same : z=w := Option.some.inj (sel.symm.trans picked)
  subst z
  apply root tags (trace ok target address used idx)
  rw [physical]
  omega

#print axioms pull
#print axioms leaf
#print axioms join
#print axioms trace
#print axioms root
#print axioms unmarked
end CollatzConjecture.PowerDirectPullback


/-!
# Unmarked direct rays by exact congruence pullback

27 target charts. Every matching primitive edge or reference
forces one of 34 parameter congruences at its parent.
No flagged parent can be the actual companion-five root.
-/
namespace CollatzConjecture.PowerDirectMask
open PowerDirectPullback (Safe Chart Flag exempt join leaf)
open Row314CompFiveData
open PowerThreadPair (Marked)
set_option maxRecDepth 90000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 4096

def charts : List Chart :=
  [(4831838208,255150226),
   (2579890176,2564450578),
   (77309411328,59435141266),
   (77309411328,76846745746),
   (97844723712,75222600850),
   (173946175488,26876290258),
   (173946175488,106608698578),
   (309237645312,47780071570),
   (309237645312,189526575250),
   (660451885056,451560490642),
   (1391569403904,60391499410),
   (1391569403904,79775475346),
   (1391569403904,234394298002),
   (1391569403904,369629144722),
   (1391569403904,698250765970),
   (1391569403904,833485612690),
   (1391569403904,988104435346),
   (2972033482752,2032022207890),
   (4174708211712,2553676637842),
   (4174708211712,3172151928466),
   (4174708211712,3307386775186),
   (4174708211712,3925862065810),
   (5283615080448,3612483925138),
   (21134460321792,5889309568786),
   (95105071448064,94535906117266),
   (427972821516288,425411577527698),
   (760840571584512,756287248938130)]

def rows : List Flag :=
  [⟨⟨47026,746496⟩,497664,340260⟩,
   ⟨⟨47026,2239488⟩,165888,113420⟩,
   ⟨⟨88498,746496⟩,1048576,278523⟩,
   ⟨⟨212914,746496⟩,71663616,71234738⟩,
   ⟨⟨295858,373248⟩,2097152,353241⟩,
   ⟨⟨295858,373248⟩,2097152,1489113⟩,
   ⟨⟨576946,2239488⟩,81,40⟩,
   ⟨⟨586162,1119744⟩,47775744,47489825⟩,
   ⟨⟨710578,1119744⟩,2097152,739125⟩,
   ⟨⟨710578,1119744⟩,2097152,1117749⟩,
   ⟨⟨876466,4478976⟩,8192,144⟩,
   ⟨⟨876466,4478976⟩,11664,11594⟩,
   ⟨⟨876466,4478976⟩,131072,33589⟩,
   ⟨⟨876466,4478976⟩,131072,43429⟩,
   ⟨⟨1000882,1119744⟩,2097152,1593520⟩,
   ⟨⟨1000882,1119744⟩,2097152,1972144⟩,
   ⟨⟨1000882,2985984⟩,786432,597570⟩,
   ⟨⟨1000882,2985984⟩,786432,739554⟩,
   ⟨⟨1083826,1119744⟩,2097152,40074⟩,
   ⟨⟨1083826,1119744⟩,2097152,418698⟩,
   ⟨⟨1664434,2985984⟩,262144,11376⟩,
   ⟨⟨1664434,2985984⟩,262144,131536⟩,
   ⟨⟨1664434,17915904⟩,131072,1896⟩,
   ⟨⟨1664434,17915904⟩,131072,109304⟩,
   ⟨⟨2327986,17915904⟩,131072,11605⟩,
   ⟨⟨2369458,4478976⟩,8192,5605⟩,
   ⟨⟨2369458,4478976⟩,131072,120970⟩,
   ⟨⟨2369458,4478976⟩,131072,130810⟩,
   ⟨⟨2659762,2985984⟩,786432,481061⟩,
   ⟨⟨2659762,2985984⟩,786432,623045⟩,
   ⟨⟨3862450,4478976⟩,8192,2874⟩,
   ⟨⟨3862450,4478976⟩,131072,77279⟩,
   ⟨⟨3862450,4478976⟩,131072,87119⟩,
   ⟨⟨14271922,17915904⟩,131072,55295⟩]

theorem outside : rows.all (fun h => decide (exempt h))=true := by decide +kernel

theorem safe0 : Safe charts rows Row314CompFiveGraph.part0 :=
  (join (join (join (join (leaf valid0 (by decide +kernel)) (join (leaf valid1 (by decide +kernel)) (leaf valid2 (by decide +kernel)))) (join (leaf valid3 (by decide +kernel)) (join (leaf valid4 (by decide +kernel)) (leaf valid5 (by decide +kernel))))) (join (join (leaf valid6 (by decide +kernel)) (join (leaf valid7 (by decide +kernel)) (leaf valid8 (by decide +kernel)))) (join (leaf valid9 (by decide +kernel)) (join (leaf valid10 (by decide +kernel)) (leaf valid11 (by decide +kernel)))))) (join (join (join (leaf valid12 (by decide +kernel)) (join (leaf valid13 (by decide +kernel)) (leaf valid14 (by decide +kernel)))) (join (leaf valid15 (by decide +kernel)) (join (leaf valid16 (by decide +kernel)) (leaf valid17 (by decide +kernel))))) (join (join (leaf valid18 (by decide +kernel)) (join (leaf valid19 (by decide +kernel)) (leaf valid20 (by decide +kernel)))) (join (leaf valid21 (by decide +kernel)) (join (leaf valid22 (by decide +kernel)) (leaf valid23 (by decide +kernel)))))))

theorem safe1 : Safe charts rows Row314CompFiveGraph.part1 :=
  (join (join (join (join (leaf valid24 (by decide +kernel)) (join (leaf valid25 (by decide +kernel)) (leaf valid26 (by decide +kernel)))) (join (leaf valid27 (by decide +kernel)) (join (leaf valid28 (by decide +kernel)) (leaf valid29 (by decide +kernel))))) (join (join (leaf valid30 (by decide +kernel)) (join (leaf valid31 (by decide +kernel)) (leaf valid32 (by decide +kernel)))) (join (leaf valid33 (by decide +kernel)) (join (leaf valid34 (by decide +kernel)) (leaf valid35 (by decide +kernel)))))) (join (join (join (leaf valid36 (by decide +kernel)) (join (leaf valid37 (by decide +kernel)) (leaf valid38 (by decide +kernel)))) (join (leaf valid39 (by decide +kernel)) (join (leaf valid40 (by decide +kernel)) (leaf valid41 (by decide +kernel))))) (join (join (leaf valid42 (by decide +kernel)) (join (leaf valid43 (by decide +kernel)) (leaf valid44 (by decide +kernel)))) (join (leaf valid45 (by decide +kernel)) (join (leaf valid46 (by decide +kernel)) (leaf valid47 (by decide +kernel)))))))

theorem safe2 : Safe charts rows Row314CompFiveGraph.part2 :=
  (join (join (join (join (leaf valid48 (by decide +kernel)) (join (leaf valid49 (by decide +kernel)) (leaf valid50 (by decide +kernel)))) (join (leaf valid51 (by decide +kernel)) (join (leaf valid52 (by decide +kernel)) (leaf valid53 (by decide +kernel))))) (join (join (leaf valid54 (by decide +kernel)) (join (leaf valid55 (by decide +kernel)) (leaf valid56 (by decide +kernel)))) (join (leaf valid57 (by decide +kernel)) (join (leaf valid58 (by decide +kernel)) (leaf valid59 (by decide +kernel)))))) (join (join (join (leaf valid60 (by decide +kernel)) (join (leaf valid61 (by decide +kernel)) (leaf valid62 (by decide +kernel)))) (join (leaf valid63 (by decide +kernel)) (join (leaf valid64 (by decide +kernel)) (leaf valid65 (by decide +kernel))))) (join (join (leaf valid66 (by decide +kernel)) (join (leaf valid67 (by decide +kernel)) (leaf valid68 (by decide +kernel)))) (join (leaf valid69 (by decide +kernel)) (join (leaf valid70 (by decide +kernel)) (leaf valid71 (by decide +kernel)))))))

theorem safe3 : Safe charts rows Row314CompFiveGraph.part3 :=
  (join (join (join (join (leaf valid72 (by decide +kernel)) (join (leaf valid73 (by decide +kernel)) (leaf valid74 (by decide +kernel)))) (join (leaf valid75 (by decide +kernel)) (join (leaf valid76 (by decide +kernel)) (leaf valid77 (by decide +kernel))))) (join (join (leaf valid78 (by decide +kernel)) (join (leaf valid79 (by decide +kernel)) (leaf valid80 (by decide +kernel)))) (join (leaf valid81 (by decide +kernel)) (join (leaf valid82 (by decide +kernel)) (leaf valid83 (by decide +kernel)))))) (join (join (join (leaf valid84 (by decide +kernel)) (join (leaf valid85 (by decide +kernel)) (leaf valid86 (by decide +kernel)))) (join (leaf valid87 (by decide +kernel)) (join (leaf valid88 (by decide +kernel)) (leaf valid89 (by decide +kernel))))) (join (join (leaf valid90 (by decide +kernel)) (join (leaf valid91 (by decide +kernel)) (leaf valid92 (by decide +kernel)))) (join (leaf valid93 (by decide +kernel)) (join (leaf valid94 (by decide +kernel)) (leaf valid95 (by decide +kernel)))))))

theorem safe4 : Safe charts rows Row314CompFiveGraph.part4 :=
  (join (join (join (join (leaf valid96 (by decide +kernel)) (join (leaf valid97 (by decide +kernel)) (leaf valid98 (by decide +kernel)))) (join (leaf valid99 (by decide +kernel)) (join (leaf valid100 (by decide +kernel)) (leaf valid101 (by decide +kernel))))) (join (join (leaf valid102 (by decide +kernel)) (join (leaf valid103 (by decide +kernel)) (leaf valid104 (by decide +kernel)))) (join (leaf valid105 (by decide +kernel)) (join (leaf valid106 (by decide +kernel)) (leaf valid107 (by decide +kernel)))))) (join (join (join (leaf valid108 (by decide +kernel)) (join (leaf valid109 (by decide +kernel)) (leaf valid110 (by decide +kernel)))) (join (leaf valid111 (by decide +kernel)) (join (leaf valid112 (by decide +kernel)) (leaf valid113 (by decide +kernel))))) (join (join (leaf valid114 (by decide +kernel)) (join (leaf valid115 (by decide +kernel)) (leaf valid116 (by decide +kernel)))) (join (leaf valid117 (by decide +kernel)) (join (leaf valid118 (by decide +kernel)) (leaf valid119 (by decide +kernel)))))))

theorem safe5 : Safe charts rows Row314CompFiveGraph.part5 :=
  (join (join (join (join (leaf valid120 (by decide +kernel)) (join (leaf valid121 (by decide +kernel)) (leaf valid122 (by decide +kernel)))) (join (leaf valid123 (by decide +kernel)) (join (leaf valid124 (by decide +kernel)) (leaf valid125 (by decide +kernel))))) (join (join (leaf valid126 (by decide +kernel)) (join (leaf valid127 (by decide +kernel)) (leaf valid128 (by decide +kernel)))) (join (leaf valid129 (by decide +kernel)) (join (leaf valid130 (by decide +kernel)) (leaf valid131 (by decide +kernel)))))) (join (join (join (leaf valid132 (by decide +kernel)) (join (leaf valid133 (by decide +kernel)) (leaf valid134 (by decide +kernel)))) (join (leaf valid135 (by decide +kernel)) (join (leaf valid136 (by decide +kernel)) (leaf valid137 (by decide +kernel))))) (join (join (leaf valid138 (by decide +kernel)) (join (leaf valid139 (by decide +kernel)) (leaf valid140 (by decide +kernel)))) (join (leaf valid141 (by decide +kernel)) (join (leaf valid142 (by decide +kernel)) (leaf valid143 (by decide +kernel)))))))

theorem safe6 : Safe charts rows Row314CompFiveGraph.part6 :=
  (join (join (join (join (leaf valid144 (by decide +kernel)) (join (leaf valid145 (by decide +kernel)) (leaf valid146 (by decide +kernel)))) (join (leaf valid147 (by decide +kernel)) (join (leaf valid148 (by decide +kernel)) (leaf valid149 (by decide +kernel))))) (join (join (leaf valid150 (by decide +kernel)) (join (leaf valid151 (by decide +kernel)) (leaf valid152 (by decide +kernel)))) (join (leaf valid153 (by decide +kernel)) (join (leaf valid154 (by decide +kernel)) (leaf valid155 (by decide +kernel)))))) (join (join (join (leaf valid156 (by decide +kernel)) (join (leaf valid157 (by decide +kernel)) (leaf valid158 (by decide +kernel)))) (join (leaf valid159 (by decide +kernel)) (join (leaf valid160 (by decide +kernel)) (leaf valid161 (by decide +kernel))))) (join (join (leaf valid162 (by decide +kernel)) (join (leaf valid163 (by decide +kernel)) (leaf valid164 (by decide +kernel)))) (join (leaf valid165 (by decide +kernel)) (join (leaf valid166 (by decide +kernel)) (leaf valid167 (by decide +kernel)))))))

theorem safe7 : Safe charts rows Row314CompFiveGraph.part7 :=
  (join (join (join (join (leaf valid168 (by decide +kernel)) (join (leaf valid169 (by decide +kernel)) (leaf valid170 (by decide +kernel)))) (join (leaf valid171 (by decide +kernel)) (join (leaf valid172 (by decide +kernel)) (leaf valid173 (by decide +kernel))))) (join (join (leaf valid174 (by decide +kernel)) (join (leaf valid175 (by decide +kernel)) (leaf valid176 (by decide +kernel)))) (join (leaf valid177 (by decide +kernel)) (join (leaf valid178 (by decide +kernel)) (leaf valid179 (by decide +kernel)))))) (join (join (join (leaf valid180 (by decide +kernel)) (join (leaf valid181 (by decide +kernel)) (leaf valid182 (by decide +kernel)))) (join (leaf valid183 (by decide +kernel)) (join (leaf valid184 (by decide +kernel)) (leaf valid185 (by decide +kernel))))) (join (join (leaf valid186 (by decide +kernel)) (join (leaf valid187 (by decide +kernel)) (leaf valid188 (by decide +kernel)))) (join (leaf valid189 (by decide +kernel)) (join (leaf valid190 (by decide +kernel)) (leaf valid191 (by decide +kernel)))))))

theorem safe8 : Safe charts rows Row314CompFiveGraph.part8 :=
  (join (join (join (join (leaf valid192 (by decide +kernel)) (join (leaf valid193 (by decide +kernel)) (leaf valid194 (by decide +kernel)))) (join (leaf valid195 (by decide +kernel)) (join (leaf valid196 (by decide +kernel)) (leaf valid197 (by decide +kernel))))) (join (join (leaf valid198 (by decide +kernel)) (join (leaf valid199 (by decide +kernel)) (leaf valid200 (by decide +kernel)))) (join (leaf valid201 (by decide +kernel)) (join (leaf valid202 (by decide +kernel)) (leaf valid203 (by decide +kernel)))))) (join (join (join (leaf valid204 (by decide +kernel)) (join (leaf valid205 (by decide +kernel)) (leaf valid206 (by decide +kernel)))) (join (leaf valid207 (by decide +kernel)) (join (leaf valid208 (by decide +kernel)) (leaf valid209 (by decide +kernel))))) (join (join (leaf valid210 (by decide +kernel)) (join (leaf valid211 (by decide +kernel)) (leaf valid212 (by decide +kernel)))) (join (leaf valid213 (by decide +kernel)) (join (leaf valid214 (by decide +kernel)) (leaf valid215 (by decide +kernel)))))))

theorem safe9 : Safe charts rows Row314CompFiveGraph.part9 :=
  (join (join (join (join (leaf valid216 (by decide +kernel)) (join (leaf valid217 (by decide +kernel)) (leaf valid218 (by decide +kernel)))) (join (leaf valid219 (by decide +kernel)) (join (leaf valid220 (by decide +kernel)) (leaf valid221 (by decide +kernel))))) (join (join (leaf valid222 (by decide +kernel)) (join (leaf valid223 (by decide +kernel)) (leaf valid224 (by decide +kernel)))) (join (leaf valid225 (by decide +kernel)) (join (leaf valid226 (by decide +kernel)) (leaf valid227 (by decide +kernel)))))) (join (join (join (leaf valid228 (by decide +kernel)) (join (leaf valid229 (by decide +kernel)) (leaf valid230 (by decide +kernel)))) (join (leaf valid231 (by decide +kernel)) (join (leaf valid232 (by decide +kernel)) (leaf valid233 (by decide +kernel))))) (join (join (leaf valid234 (by decide +kernel)) (join (leaf valid235 (by decide +kernel)) (leaf valid236 (by decide +kernel)))) (join (leaf valid237 (by decide +kernel)) (join (leaf valid238 (by decide +kernel)) (leaf valid239 (by decide +kernel)))))))

theorem safe10 : Safe charts rows Row314CompFiveGraph.part10 :=
  (join (join (join (join (leaf valid240 (by decide +kernel)) (join (leaf valid241 (by decide +kernel)) (leaf valid242 (by decide +kernel)))) (join (leaf valid243 (by decide +kernel)) (join (leaf valid244 (by decide +kernel)) (leaf valid245 (by decide +kernel))))) (join (join (leaf valid246 (by decide +kernel)) (join (leaf valid247 (by decide +kernel)) (leaf valid248 (by decide +kernel)))) (join (leaf valid249 (by decide +kernel)) (join (leaf valid250 (by decide +kernel)) (leaf valid251 (by decide +kernel)))))) (join (join (join (leaf valid252 (by decide +kernel)) (join (leaf valid253 (by decide +kernel)) (leaf valid254 (by decide +kernel)))) (join (leaf valid255 (by decide +kernel)) (join (leaf valid256 (by decide +kernel)) (leaf valid257 (by decide +kernel))))) (join (join (leaf valid258 (by decide +kernel)) (join (leaf valid259 (by decide +kernel)) (leaf valid260 (by decide +kernel)))) (join (leaf valid261 (by decide +kernel)) (join (leaf valid262 (by decide +kernel)) (leaf valid263 (by decide +kernel)))))))

theorem safe11 : Safe charts rows Row314CompFiveGraph.part11 :=
  (join (join (join (join (leaf valid264 (by decide +kernel)) (join (leaf valid265 (by decide +kernel)) (leaf valid266 (by decide +kernel)))) (join (leaf valid267 (by decide +kernel)) (join (leaf valid268 (by decide +kernel)) (leaf valid269 (by decide +kernel))))) (join (join (leaf valid270 (by decide +kernel)) (join (leaf valid271 (by decide +kernel)) (leaf valid272 (by decide +kernel)))) (join (leaf valid273 (by decide +kernel)) (join (leaf valid274 (by decide +kernel)) (leaf valid275 (by decide +kernel)))))) (join (join (join (leaf valid276 (by decide +kernel)) (join (leaf valid277 (by decide +kernel)) (leaf valid278 (by decide +kernel)))) (join (leaf valid279 (by decide +kernel)) (join (leaf valid280 (by decide +kernel)) (leaf valid281 (by decide +kernel))))) (join (join (leaf valid282 (by decide +kernel)) (join (leaf valid283 (by decide +kernel)) (leaf valid284 (by decide +kernel)))) (join (leaf valid285 (by decide +kernel)) (join (leaf valid286 (by decide +kernel)) (leaf valid287 (by decide +kernel)))))))

theorem safe12 : Safe charts rows Row314CompFiveGraph.part12 :=
  (join (join (join (join (leaf valid288 (by decide +kernel)) (join (leaf valid289 (by decide +kernel)) (leaf valid290 (by decide +kernel)))) (join (leaf valid291 (by decide +kernel)) (join (leaf valid292 (by decide +kernel)) (leaf valid293 (by decide +kernel))))) (join (join (leaf valid294 (by decide +kernel)) (join (leaf valid295 (by decide +kernel)) (leaf valid296 (by decide +kernel)))) (join (leaf valid297 (by decide +kernel)) (join (leaf valid298 (by decide +kernel)) (leaf valid299 (by decide +kernel)))))) (join (join (join (leaf valid300 (by decide +kernel)) (join (leaf valid301 (by decide +kernel)) (leaf valid302 (by decide +kernel)))) (join (leaf valid303 (by decide +kernel)) (join (leaf valid304 (by decide +kernel)) (leaf valid305 (by decide +kernel))))) (join (join (leaf valid306 (by decide +kernel)) (join (leaf valid307 (by decide +kernel)) (leaf valid308 (by decide +kernel)))) (join (leaf valid309 (by decide +kernel)) (join (leaf valid310 (by decide +kernel)) (leaf valid311 (by decide +kernel)))))))

theorem safe13 : Safe charts rows Row314CompFiveGraph.part13 :=
  (join (join (join (join (leaf valid312 (by decide +kernel)) (join (leaf valid313 (by decide +kernel)) (leaf valid314 (by decide +kernel)))) (join (leaf valid315 (by decide +kernel)) (join (leaf valid316 (by decide +kernel)) (leaf valid317 (by decide +kernel))))) (join (join (leaf valid318 (by decide +kernel)) (join (leaf valid319 (by decide +kernel)) (leaf valid320 (by decide +kernel)))) (join (leaf valid321 (by decide +kernel)) (join (leaf valid322 (by decide +kernel)) (leaf valid323 (by decide +kernel)))))) (join (join (join (leaf valid324 (by decide +kernel)) (join (leaf valid325 (by decide +kernel)) (leaf valid326 (by decide +kernel)))) (join (leaf valid327 (by decide +kernel)) (join (leaf valid328 (by decide +kernel)) (leaf valid329 (by decide +kernel))))) (join (join (leaf valid330 (by decide +kernel)) (join (leaf valid331 (by decide +kernel)) (leaf valid332 (by decide +kernel)))) (join (leaf valid333 (by decide +kernel)) (join (leaf valid334 (by decide +kernel)) (leaf valid335 (by decide +kernel)))))))

theorem safe14 : Safe charts rows Row314CompFiveGraph.part14 :=
  (join (join (join (join (leaf valid336 (by decide +kernel)) (join (leaf valid337 (by decide +kernel)) (leaf valid338 (by decide +kernel)))) (join (leaf valid339 (by decide +kernel)) (join (leaf valid340 (by decide +kernel)) (leaf valid341 (by decide +kernel))))) (join (join (leaf valid342 (by decide +kernel)) (join (leaf valid343 (by decide +kernel)) (leaf valid344 (by decide +kernel)))) (join (leaf valid345 (by decide +kernel)) (join (leaf valid346 (by decide +kernel)) (leaf valid347 (by decide +kernel)))))) (join (join (join (leaf valid348 (by decide +kernel)) (join (leaf valid349 (by decide +kernel)) (leaf valid350 (by decide +kernel)))) (join (leaf valid351 (by decide +kernel)) (join (leaf valid352 (by decide +kernel)) (leaf valid353 (by decide +kernel))))) (join (join (leaf valid354 (by decide +kernel)) (join (leaf valid355 (by decide +kernel)) (leaf valid356 (by decide +kernel)))) (join (leaf valid357 (by decide +kernel)) (join (leaf valid358 (by decide +kernel)) (leaf valid359 (by decide +kernel)))))))

theorem safe15 : Safe charts rows Row314CompFiveGraph.part15 :=
  (join (join (join (join (leaf valid360 (by decide +kernel)) (join (leaf valid361 (by decide +kernel)) (leaf valid362 (by decide +kernel)))) (join (leaf valid363 (by decide +kernel)) (join (leaf valid364 (by decide +kernel)) (leaf valid365 (by decide +kernel))))) (join (join (leaf valid366 (by decide +kernel)) (join (leaf valid367 (by decide +kernel)) (leaf valid368 (by decide +kernel)))) (join (leaf valid369 (by decide +kernel)) (join (leaf valid370 (by decide +kernel)) (leaf valid371 (by decide +kernel)))))) (join (join (join (leaf valid372 (by decide +kernel)) (join (leaf valid373 (by decide +kernel)) (leaf valid374 (by decide +kernel)))) (join (leaf valid375 (by decide +kernel)) (join (leaf valid376 (by decide +kernel)) (leaf valid377 (by decide +kernel))))) (join (join (leaf valid378 (by decide +kernel)) (join (leaf valid379 (by decide +kernel)) (leaf valid380 (by decide +kernel)))) (join (leaf valid381 (by decide +kernel)) (join (leaf valid382 (by decide +kernel)) (leaf valid383 (by decide +kernel)))))))

theorem safe16 : Safe charts rows Row314CompFiveGraph.part16 :=
  (join (join (join (join (leaf valid384 (by decide +kernel)) (join (leaf valid385 (by decide +kernel)) (leaf valid386 (by decide +kernel)))) (join (leaf valid387 (by decide +kernel)) (join (leaf valid388 (by decide +kernel)) (leaf valid389 (by decide +kernel))))) (join (join (leaf valid390 (by decide +kernel)) (join (leaf valid391 (by decide +kernel)) (leaf valid392 (by decide +kernel)))) (join (leaf valid393 (by decide +kernel)) (join (leaf valid394 (by decide +kernel)) (leaf valid395 (by decide +kernel)))))) (join (join (join (leaf valid396 (by decide +kernel)) (join (leaf valid397 (by decide +kernel)) (leaf valid398 (by decide +kernel)))) (join (leaf valid399 (by decide +kernel)) (join (leaf valid400 (by decide +kernel)) (leaf valid401 (by decide +kernel))))) (join (join (leaf valid402 (by decide +kernel)) (join (leaf valid403 (by decide +kernel)) (leaf valid404 (by decide +kernel)))) (join (leaf valid405 (by decide +kernel)) (join (leaf valid406 (by decide +kernel)) (leaf valid407 (by decide +kernel)))))))

theorem safe17 : Safe charts rows Row314CompFiveGraph.part17 :=
  (join (join (join (join (leaf valid408 (by decide +kernel)) (join (leaf valid409 (by decide +kernel)) (leaf valid410 (by decide +kernel)))) (join (leaf valid411 (by decide +kernel)) (join (leaf valid412 (by decide +kernel)) (leaf valid413 (by decide +kernel))))) (join (join (leaf valid414 (by decide +kernel)) (join (leaf valid415 (by decide +kernel)) (leaf valid416 (by decide +kernel)))) (join (leaf valid417 (by decide +kernel)) (join (leaf valid418 (by decide +kernel)) (leaf valid419 (by decide +kernel)))))) (join (join (join (leaf valid420 (by decide +kernel)) (join (leaf valid421 (by decide +kernel)) (leaf valid422 (by decide +kernel)))) (join (leaf valid423 (by decide +kernel)) (join (leaf valid424 (by decide +kernel)) (leaf valid425 (by decide +kernel))))) (join (join (leaf valid426 (by decide +kernel)) (join (leaf valid427 (by decide +kernel)) (leaf valid428 (by decide +kernel)))) (join (leaf valid429 (by decide +kernel)) (join (leaf valid430 (by decide +kernel)) (leaf valid431 (by decide +kernel)))))))

theorem safe18 : Safe charts rows Row314CompFiveGraph.part18 :=
  (join (join (join (join (leaf valid432 (by decide +kernel)) (join (leaf valid433 (by decide +kernel)) (leaf valid434 (by decide +kernel)))) (join (leaf valid435 (by decide +kernel)) (join (leaf valid436 (by decide +kernel)) (leaf valid437 (by decide +kernel))))) (join (join (leaf valid438 (by decide +kernel)) (join (leaf valid439 (by decide +kernel)) (leaf valid440 (by decide +kernel)))) (join (leaf valid441 (by decide +kernel)) (join (leaf valid442 (by decide +kernel)) (leaf valid443 (by decide +kernel)))))) (join (join (join (leaf valid444 (by decide +kernel)) (join (leaf valid445 (by decide +kernel)) (leaf valid446 (by decide +kernel)))) (join (leaf valid447 (by decide +kernel)) (join (leaf valid448 (by decide +kernel)) (leaf valid449 (by decide +kernel))))) (join (join (leaf valid450 (by decide +kernel)) (join (leaf valid451 (by decide +kernel)) (leaf valid452 (by decide +kernel)))) (join (leaf valid453 (by decide +kernel)) (join (leaf valid454 (by decide +kernel)) (leaf valid455 (by decide +kernel)))))))

theorem safe19 : Safe charts rows Row314CompFiveGraph.part19 :=
  (join (join (join (join (leaf valid456 (by decide +kernel)) (join (leaf valid457 (by decide +kernel)) (leaf valid458 (by decide +kernel)))) (join (leaf valid459 (by decide +kernel)) (join (leaf valid460 (by decide +kernel)) (leaf valid461 (by decide +kernel))))) (join (join (leaf valid462 (by decide +kernel)) (join (leaf valid463 (by decide +kernel)) (leaf valid464 (by decide +kernel)))) (join (leaf valid465 (by decide +kernel)) (join (leaf valid466 (by decide +kernel)) (leaf valid467 (by decide +kernel)))))) (join (join (join (leaf valid468 (by decide +kernel)) (join (leaf valid469 (by decide +kernel)) (leaf valid470 (by decide +kernel)))) (join (leaf valid471 (by decide +kernel)) (join (leaf valid472 (by decide +kernel)) (leaf valid473 (by decide +kernel))))) (join (join (leaf valid474 (by decide +kernel)) (join (leaf valid475 (by decide +kernel)) (leaf valid476 (by decide +kernel)))) (join (leaf valid477 (by decide +kernel)) (join (leaf valid478 (by decide +kernel)) (leaf valid479 (by decide +kernel)))))))

theorem safe20 : Safe charts rows Row314CompFiveGraph.part20 :=
  (join (join (join (join (leaf valid480 (by decide +kernel)) (join (leaf valid481 (by decide +kernel)) (leaf valid482 (by decide +kernel)))) (join (leaf valid483 (by decide +kernel)) (join (leaf valid484 (by decide +kernel)) (leaf valid485 (by decide +kernel))))) (join (join (leaf valid486 (by decide +kernel)) (join (leaf valid487 (by decide +kernel)) (leaf valid488 (by decide +kernel)))) (join (leaf valid489 (by decide +kernel)) (join (leaf valid490 (by decide +kernel)) (leaf valid491 (by decide +kernel)))))) (join (join (join (leaf valid492 (by decide +kernel)) (join (leaf valid493 (by decide +kernel)) (leaf valid494 (by decide +kernel)))) (join (leaf valid495 (by decide +kernel)) (join (leaf valid496 (by decide +kernel)) (leaf valid497 (by decide +kernel))))) (join (join (leaf valid498 (by decide +kernel)) (join (leaf valid499 (by decide +kernel)) (leaf valid500 (by decide +kernel)))) (join (leaf valid501 (by decide +kernel)) (join (leaf valid502 (by decide +kernel)) (leaf valid503 (by decide +kernel)))))))

theorem safe21 : Safe charts rows Row314CompFiveGraph.part21 :=
  (join (join (join (join (leaf valid504 (by decide +kernel)) (join (leaf valid505 (by decide +kernel)) (leaf valid506 (by decide +kernel)))) (join (leaf valid507 (by decide +kernel)) (join (leaf valid508 (by decide +kernel)) (leaf valid509 (by decide +kernel))))) (join (join (leaf valid510 (by decide +kernel)) (join (leaf valid511 (by decide +kernel)) (leaf valid512 (by decide +kernel)))) (join (leaf valid513 (by decide +kernel)) (join (leaf valid514 (by decide +kernel)) (leaf valid515 (by decide +kernel)))))) (join (join (join (leaf valid516 (by decide +kernel)) (join (leaf valid517 (by decide +kernel)) (leaf valid518 (by decide +kernel)))) (join (leaf valid519 (by decide +kernel)) (join (leaf valid520 (by decide +kernel)) (leaf valid521 (by decide +kernel))))) (join (join (leaf valid522 (by decide +kernel)) (join (leaf valid523 (by decide +kernel)) (leaf valid524 (by decide +kernel)))) (join (leaf valid525 (by decide +kernel)) (join (leaf valid526 (by decide +kernel)) (leaf valid527 (by decide +kernel)))))))

theorem safe22 : Safe charts rows Row314CompFiveGraph.part22 :=
  (join (join (join (join (leaf valid528 (by decide +kernel)) (join (leaf valid529 (by decide +kernel)) (leaf valid530 (by decide +kernel)))) (join (leaf valid531 (by decide +kernel)) (join (leaf valid532 (by decide +kernel)) (leaf valid533 (by decide +kernel))))) (join (join (leaf valid534 (by decide +kernel)) (join (leaf valid535 (by decide +kernel)) (leaf valid536 (by decide +kernel)))) (join (leaf valid537 (by decide +kernel)) (join (leaf valid538 (by decide +kernel)) (leaf valid539 (by decide +kernel)))))) (join (join (join (leaf valid540 (by decide +kernel)) (join (leaf valid541 (by decide +kernel)) (leaf valid542 (by decide +kernel)))) (join (leaf valid543 (by decide +kernel)) (join (leaf valid544 (by decide +kernel)) (leaf valid545 (by decide +kernel))))) (join (join (leaf valid546 (by decide +kernel)) (join (leaf valid547 (by decide +kernel)) (leaf valid548 (by decide +kernel)))) (join (leaf valid549 (by decide +kernel)) (join (leaf valid550 (by decide +kernel)) (leaf valid551 (by decide +kernel)))))))

theorem safe23 : Safe charts rows Row314CompFiveGraph.part23 :=
  (join (join (join (join (leaf valid552 (by decide +kernel)) (join (leaf valid553 (by decide +kernel)) (leaf valid554 (by decide +kernel)))) (join (leaf valid555 (by decide +kernel)) (join (leaf valid556 (by decide +kernel)) (leaf valid557 (by decide +kernel))))) (join (join (leaf valid558 (by decide +kernel)) (join (leaf valid559 (by decide +kernel)) (leaf valid560 (by decide +kernel)))) (join (leaf valid561 (by decide +kernel)) (join (leaf valid562 (by decide +kernel)) (leaf valid563 (by decide +kernel)))))) (join (join (join (leaf valid564 (by decide +kernel)) (join (leaf valid565 (by decide +kernel)) (leaf valid566 (by decide +kernel)))) (join (leaf valid567 (by decide +kernel)) (join (leaf valid568 (by decide +kernel)) (leaf valid569 (by decide +kernel))))) (join (join (leaf valid570 (by decide +kernel)) (join (leaf valid571 (by decide +kernel)) (leaf valid572 (by decide +kernel)))) (join (leaf valid573 (by decide +kernel)) (join (leaf valid574 (by decide +kernel)) (leaf valid575 (by decide +kernel)))))))

theorem safe24 : Safe charts rows Row314CompFiveGraph.part24 :=
  (join (join (join (join (leaf valid576 (by decide +kernel)) (join (leaf valid577 (by decide +kernel)) (leaf valid578 (by decide +kernel)))) (join (leaf valid579 (by decide +kernel)) (join (leaf valid580 (by decide +kernel)) (leaf valid581 (by decide +kernel))))) (join (join (leaf valid582 (by decide +kernel)) (join (leaf valid583 (by decide +kernel)) (leaf valid584 (by decide +kernel)))) (join (leaf valid585 (by decide +kernel)) (join (leaf valid586 (by decide +kernel)) (leaf valid587 (by decide +kernel)))))) (join (join (join (leaf valid588 (by decide +kernel)) (join (leaf valid589 (by decide +kernel)) (leaf valid590 (by decide +kernel)))) (join (leaf valid591 (by decide +kernel)) (join (leaf valid592 (by decide +kernel)) (leaf valid593 (by decide +kernel))))) (join (join (leaf valid594 (by decide +kernel)) (join (leaf valid595 (by decide +kernel)) (leaf valid596 (by decide +kernel)))) (join (leaf valid597 (by decide +kernel)) (join (leaf valid598 (by decide +kernel)) (leaf valid599 (by decide +kernel)))))))

theorem safe25 : Safe charts rows Row314CompFiveGraph.part25 :=
  (join (join (join (join (leaf valid600 (by decide +kernel)) (leaf valid601 (by decide +kernel))) (join (leaf valid602 (by decide +kernel)) (join (leaf valid603 (by decide +kernel)) (leaf valid604 (by decide +kernel))))) (join (join (leaf valid605 (by decide +kernel)) (leaf valid606 (by decide +kernel))) (join (leaf valid607 (by decide +kernel)) (join (leaf valid608 (by decide +kernel)) (leaf valid609 (by decide +kernel)))))) (join (join (join (leaf valid610 (by decide +kernel)) (leaf valid611 (by decide +kernel))) (join (leaf valid612 (by decide +kernel)) (join (leaf valid613 (by decide +kernel)) (leaf valid614 (by decide +kernel))))) (join (join (leaf valid615 (by decide +kernel)) (join (leaf valid616 (by decide +kernel)) (leaf valid617 (by decide +kernel)))) (join (leaf valid618 (by decide +kernel)) (join (leaf valid619 (by decide +kernel)) (leaf valid620 (by decide +kernel)))))))

theorem safe : Safe charts rows Row314CompFiveGraph.book :=
  (join (join (join (join safe0 (join safe1 safe2)) (join safe3 (join safe4 safe5))) (join (join safe6 (join safe7 safe8)) (join (join safe9 safe10) (join safe11 safe12)))) (join (join (join safe13 (join safe14 safe15)) (join safe16 (join safe17 safe18))) (join (join safe19 (join safe20 safe21)) (join (join safe22 safe23) (join safe24 safe25)))))

theorem clear4 (n : ℕ) : ¬Marked (5086988434+4831838208*n) :=
  PowerDirectPullback.unmarked (m:=4831838208) (r:=255150226) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear5 (n : ℕ) : ¬Marked (5144340754+2579890176*n) :=
  PowerDirectPullback.unmarked (m:=2579890176) (r:=2564450578) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear9 (n : ℕ) : ¬Marked (136744552594+77309411328*n) :=
  PowerDirectPullback.unmarked (m:=77309411328) (r:=59435141266) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear10 (n : ℕ) : ¬Marked (154156157074+77309411328*n) :=
  PowerDirectPullback.unmarked (m:=77309411328) (r:=76846745746) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear12 (n : ℕ) : ¬Marked (173067324562+97844723712*n) :=
  PowerDirectPullback.unmarked (m:=97844723712) (r:=75222600850) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear13 (n : ℕ) : ¬Marked (200822465746+173946175488*n) :=
  PowerDirectPullback.unmarked (m:=173946175488) (r:=26876290258) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear14 (n : ℕ) : ¬Marked (280554874066+173946175488*n) :=
  PowerDirectPullback.unmarked (m:=173946175488) (r:=106608698578) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear15 (n : ℕ) : ¬Marked (357017716882+309237645312*n) :=
  PowerDirectPullback.unmarked (m:=309237645312) (r:=47780071570) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear16 (n : ℕ) : ¬Marked (498764220562+309237645312*n) :=
  PowerDirectPullback.unmarked (m:=309237645312) (r:=189526575250) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear17 (n : ℕ) : ¬Marked (1112012375698+660451885056*n) :=
  PowerDirectPullback.unmarked (m:=660451885056) (r:=451560490642) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear19 (n : ℕ) : ¬Marked (1451960903314+1391569403904*n) :=
  PowerDirectPullback.unmarked (m:=1391569403904) (r:=60391499410) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear20 (n : ℕ) : ¬Marked (1471344879250+1391569403904*n) :=
  PowerDirectPullback.unmarked (m:=1391569403904) (r:=79775475346) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear21 (n : ℕ) : ¬Marked (1625963701906+1391569403904*n) :=
  PowerDirectPullback.unmarked (m:=1391569403904) (r:=234394298002) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear22 (n : ℕ) : ¬Marked (1761198548626+1391569403904*n) :=
  PowerDirectPullback.unmarked (m:=1391569403904) (r:=369629144722) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear25 (n : ℕ) : ¬Marked (2089820169874+1391569403904*n) :=
  PowerDirectPullback.unmarked (m:=1391569403904) (r:=698250765970) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear26 (n : ℕ) : ¬Marked (2225055016594+1391569403904*n) :=
  PowerDirectPullback.unmarked (m:=1391569403904) (r:=833485612690) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear27 (n : ℕ) : ¬Marked (2379673839250+1391569403904*n) :=
  PowerDirectPullback.unmarked (m:=1391569403904) (r:=988104435346) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear29 (n : ℕ) : ¬Marked (5004055690642+2972033482752*n) :=
  PowerDirectPullback.unmarked (m:=2972033482752) (r:=2032022207890) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear32 (n : ℕ) : ¬Marked (6728384849554+4174708211712*n) :=
  PowerDirectPullback.unmarked (m:=4174708211712) (r:=2553676637842) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear33 (n : ℕ) : ¬Marked (7346860140178+4174708211712*n) :=
  PowerDirectPullback.unmarked (m:=4174708211712) (r:=3172151928466) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear34 (n : ℕ) : ¬Marked (7482094986898+4174708211712*n) :=
  PowerDirectPullback.unmarked (m:=4174708211712) (r:=3307386775186) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear36 (n : ℕ) : ¬Marked (8100570277522+4174708211712*n) :=
  PowerDirectPullback.unmarked (m:=4174708211712) (r:=3925862065810) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear37 (n : ℕ) : ¬Marked (8896099005586+5283615080448*n) :=
  PowerDirectPullback.unmarked (m:=5283615080448) (r:=3612483925138) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear40 (n : ℕ) : ¬Marked (27023769890578+21134460321792*n) :=
  PowerDirectPullback.unmarked (m:=21134460321792) (r:=5889309568786) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear41 (n : ℕ) : ¬Marked (189640977565330+95105071448064*n) :=
  PowerDirectPullback.unmarked (m:=95105071448064) (r:=94535906117266) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear42 (n : ℕ) : ¬Marked (853384399043986+427972821516288*n) :=
  PowerDirectPullback.unmarked (m:=427972821516288) (r:=425411577527698) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

theorem clear43 (n : ℕ) : ¬Marked (1517127820522642+760840571584512*n) :=
  PowerDirectPullback.unmarked (m:=760840571584512) (r:=756287248938130) safe outside (by decide +kernel)
    (by rw [Nat.add_mul_mod_self_left])

#print axioms outside
#print axioms safe
#print axioms clear4
#print axioms clear5
#print axioms clear9
#print axioms clear10
#print axioms clear12
#print axioms clear13
#print axioms clear14
#print axioms clear15
#print axioms clear16
#print axioms clear17
#print axioms clear19
#print axioms clear20
#print axioms clear21
#print axioms clear22
#print axioms clear25
#print axioms clear26
#print axioms clear27
#print axioms clear29
#print axioms clear32
#print axioms clear33
#print axioms clear34
#print axioms clear36
#print axioms clear37
#print axioms clear40
#print axioms clear41
#print axioms clear42
#print axioms clear43
end CollatzConjecture.PowerDirectMask
