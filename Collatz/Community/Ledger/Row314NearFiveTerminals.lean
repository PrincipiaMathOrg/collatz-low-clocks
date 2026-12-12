import Collatz.Community.Ledger.Row314FivePhysicalBounds
import Collatz.Community.Ledger.Row314GraphModularAvoid

namespace CollatzConjecture.Row314NearFiveTerminals
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node)
open Row314CheckedSegments (Segment ofList append)
open Row314GraphModularAvoid (Ray In disjoint disjoint_sound pull pull_sound)
open Row314CompFiveGraph
open Row314CompFiveData
open private matches_eq from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
open private ref_value validNode from Collatz.Community.Ledger.Row314FivePhysicalBounds
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

abbrev Pair := Form × Form
def On (r : Pair) (b g : ℕ) : Prop := ∃ t, b = value r.1 t ∧ g = value r.2 t

def inputs : List Pair := [
  (⟨11688121234,24794911296⟩,⟨92246427442,195689447424⟩),
  (⟨2721071314,2754990144⟩,⟨24160020274,24461180928⟩),
  (⟨12394104274,24794911296⟩,⟨97818273586,195689447424⟩),
  (⟨23152589650,24794911296⟩,⟨182727714610,195689447424⟩),
  (⟨41180343634,74384733888⟩,⟨216672380722,391378894848⟩),
  (⟨4520624914,24794911296⟩,⟨8919557938,48922361856⟩),
  (⟨1292169682,2754990144⟩,⟨5736498994,12230590464⟩),
  (⟨39188381842,74384733888⟩,⟨206191576882,391378894848⟩),
  (⟨13724019154,24794911296⟩,⟨6769649458,12230590464⟩),
  (⟨946340434,24794911296⟩,⟨4425969970,115964116992⟩),
  (⟨19168666066,24794911296⟩,⟨151285303090,195689447424⟩),
  (⟨18008674642,24794911296⟩,⟨142130276146,195689447424⟩),
  (⟨3062393938,24794911296⟩,⟨12084700978,97844723712⟩),
  (⟨4327347538,8264970432⟩,⟨12807309106,24461180928⟩),
  (⟨13820879314,24794911296⟩,⟨54539421490,97844723712⟩),
  (⟨10135195282,24794911296⟩,⟨19997558578,48922361856⟩),
  (⟨66953260882,74384733888⟩,⟨44034729778,48922361856⟩),
  (⟨20177634898,74384733888⟩,⟨125825904946,463856467968⟩),
  (⟨24579364690,24794911296⟩,⟨96994142002,97844723712⟩),
  (⟨22305646738,24794911296⟩,⟨44010841906,48922361856⟩),
  (⟨4040211538,8264970432⟩,⟨373671730,764411904⟩),
  (⟨378228754,2754990144⟩,⟨1492551730,10871635968⟩),
  (⟨2214888850,2754990144⟩,⟨8740309042,10871635968⟩),
  (⟨7205027986,8264970432⟩,⟨50546140210,57982058496⟩),
  (⟨244279378,306110016⟩,⟨2168923186,2717908992⟩),
  (⟨754462738,918330048⟩,⟨6698771506,8153726976⟩),
  (⟨4599523666,8264970432⟩,⟨43023319858,77309411328⟩),
  (⟨4040211538,8264970432⟩,⟨37791590194,77309411328⟩),
  (⟨12110346514,24794911296⟩,⟨11947345714,24461180928⟩),
  (⟨5721507154,24794911296⟩,⟨53518201138,231928233984⟩),
  (⟨1400291218,24794911296⟩,⟨11051550514,195689447424⟩),
  (⟨10542938770,24794911296⟩,⟨41604138802,97844723712⟩),
  (⟨873809362,2754990144⟩,⟨3879216946,12230590464⟩),
  (⟨4954888018,8264970432⟩,⟨14664591154,24461180928⟩),
  (⟨12158776594,24794911296⟩,⟨95960991538,195689447424⟩),
  (⟨22713390226,24794911296⟩,⟨89630705458,97844723712⟩),
  (⟨23623245010,24794911296⟩,⟨186442278706,195689447424⟩),
  (⟨3579314194,24794911296⟩,⟨7062275890,48922361856⟩),
  (⟨175261330,2754990144⟩,⟨1556121394,24461180928⟩),
  (⟨42160514770,74384733888⟩,⟨110914799410,195689447424⟩),
  (⟨19639321426,24794911296⟩,⟨154999867186,195689447424⟩),
  (⟨200115154,918330048⟩,⟨666298162,3057647616⟩),
  (⟨16157509138,24794911296⟩,⟨63760140082,97844723712⟩),
  (⟨1917211474,74384733888⟩,⟨5043750706,195689447424⟩),
  (⟨5602895506,24794911296⟩,⟨44219860786,195689447424⟩),
  (⟨12471825106,24794911296⟩,⟨24607917874,48922361856⟩),
  (⟨856129618,8264970432⟩,⟨5067638578,48922361856⟩),
  (⟨1749731986,8264970432⟩,⟨2589271858,12230590464⟩),
  (⟨4761610642,8264970432⟩,⟨28185126706,48922361856⟩),
  (⟨21364336018,24794911296⟩,⟨42153559858,48922361856⟩),
  (⟨14495406418,24794911296⟩,⟨114402428722,195689447424⟩),
  (⟨458980498,24794911296⟩,⟨3622422322,195689447424⟩),
  (⟨6470699986,8264970432⟩,⟨38301640498,48922361856⟩),
  (⟨9147619666,24794911296⟩,⟨36097984306,97844723712⟩),
  (⟨2111210578,8264970432⟩,⟨12496766770,48922361856⟩),
  (⟨9351491410,24794911296⟩,⟨73804990258,195689447424⟩),
  (⟨4086361810,8264970432⟩,⟨6047041330,12230590464⟩),
  (⟨3604390354,8264970432⟩,⟨2666907442,6115295232⟩),
  (⟨3350908306,8264970432⟩,⟨23507956018,57982058496⟩),
  (⟨46377600850,74384733888⟩,⟨30502250290,48922361856⟩),
  (⟨73986708754,74384733888⟩,⟨461374419250,463856467968⟩),
  (⟨23700965842,24794911296⟩,⟨46763919154,48922361856⟩),
  (⟨2689265746,2754990144⟩,⟨5969405746,6115295232⟩),
  (⟨13350223954,24794911296⟩,⟨52682139442,97844723712⟩),
  (⟨725764114,24794911296⟩,⟨2863982386,97844723712⟩),
  (⟨17084010898,24794911296⟩,⟨134832531250,195689447424⟩),
  (⟨45038279890,74384733888⟩,⟨236971099954,391378894848⟩),
  (⟨11484249490,24794911296⟩,⟨45318702898,97844723712⟩),
  (⟨4447840402,8264970432⟩,⟨26327844658,48922361856⟩),
  (⟨223652818,24794911296⟩,⟨1765140274,195689447424⟩),
  (⟨1990717714,8264970432⟩,⟨5891770162,24461180928⟩),
  (⟨20580632146,24794911296⟩,⟨162428995378,195689447424⟩),
  (⟨29907639442,223154201664⟩,⟨104906999602,782757789696⟩),
  (⟨653708592658,669462604992⟩,⟨764337678130,782757789696⟩)
]

def nearTerminals : List Pair := [
  (⟨149715808210,669462604992⟩,⟨276626438290,1236950581248⟩),
  (⟨149715808210,669462604992⟩,⟨155602371538,695784701952⟩),
  (⟨1061563909330,2008387814976⟩,⟨1471070323666,2783138807808⟩),
  (⟨5721507154,669462604992⟩,⟨11892933586,1391569403904⟩),
  (⟨44675760466,223154201664⟩,⟨69648499666,347892350976⟩),
  (⟨297140910418,2008387814976⟩,⟨411765294034,2783138807808⟩)
]

private def buckets : List (ℕ × List Pair) := [
  (2098,[
  (⟨378228754,2754990144⟩,⟨1492551730,10871635968⟩),
  (⟨2214888850,2754990144⟩,⟨8740309042,10871635968⟩)
]),
  (4402,[
  (⟨946340434,24794911296⟩,⟨4425969970,115964116992⟩),
  (⟨20177634898,74384733888⟩,⟨125825904946,463856467968⟩),
  (⟨5721507154,24794911296⟩,⟨53518201138,231928233984⟩),
  (⟨3350908306,8264970432⟩,⟨23507956018,57982058496⟩),
  (⟨73986708754,74384733888⟩,⟨461374419250,463856467968⟩)
]),
  (9010,[
  (⟨4599523666,8264970432⟩,⟨43023319858,77309411328⟩)
]),
  (18226,[
  (⟨11688121234,24794911296⟩,⟨92246427442,195689447424⟩),
  (⟨2721071314,2754990144⟩,⟨24160020274,24461180928⟩),
  (⟨12394104274,24794911296⟩,⟨97818273586,195689447424⟩),
  (⟨23152589650,24794911296⟩,⟨182727714610,195689447424⟩),
  (⟨41180343634,74384733888⟩,⟨216672380722,391378894848⟩),
  (⟨4520624914,24794911296⟩,⟨8919557938,48922361856⟩),
  (⟨1292169682,2754990144⟩,⟨5736498994,12230590464⟩),
  (⟨39188381842,74384733888⟩,⟨206191576882,391378894848⟩),
  (⟨13724019154,24794911296⟩,⟨6769649458,12230590464⟩),
  (⟨19168666066,24794911296⟩,⟨151285303090,195689447424⟩),
  (⟨18008674642,24794911296⟩,⟨142130276146,195689447424⟩),
  (⟨3062393938,24794911296⟩,⟨12084700978,97844723712⟩),
  (⟨4327347538,8264970432⟩,⟨12807309106,24461180928⟩),
  (⟨13820879314,24794911296⟩,⟨54539421490,97844723712⟩),
  (⟨10135195282,24794911296⟩,⟨19997558578,48922361856⟩),
  (⟨66953260882,74384733888⟩,⟨44034729778,48922361856⟩),
  (⟨24579364690,24794911296⟩,⟨96994142002,97844723712⟩),
  (⟨22305646738,24794911296⟩,⟨44010841906,48922361856⟩),
  (⟨4040211538,8264970432⟩,⟨373671730,764411904⟩),
  (⟨4040211538,8264970432⟩,⟨37791590194,77309411328⟩),
  (⟨12110346514,24794911296⟩,⟨11947345714,24461180928⟩),
  (⟨1400291218,24794911296⟩,⟨11051550514,195689447424⟩),
  (⟨10542938770,24794911296⟩,⟨41604138802,97844723712⟩),
  (⟨873809362,2754990144⟩,⟨3879216946,12230590464⟩),
  (⟨4954888018,8264970432⟩,⟨14664591154,24461180928⟩),
  (⟨12158776594,24794911296⟩,⟨95960991538,195689447424⟩),
  (⟨22713390226,24794911296⟩,⟨89630705458,97844723712⟩),
  (⟨23623245010,24794911296⟩,⟨186442278706,195689447424⟩),
  (⟨3579314194,24794911296⟩,⟨7062275890,48922361856⟩),
  (⟨175261330,2754990144⟩,⟨1556121394,24461180928⟩),
  (⟨42160514770,74384733888⟩,⟨110914799410,195689447424⟩),
  (⟨19639321426,24794911296⟩,⟨154999867186,195689447424⟩),
  (⟨200115154,918330048⟩,⟨666298162,3057647616⟩),
  (⟨16157509138,24794911296⟩,⟨63760140082,97844723712⟩),
  (⟨1917211474,74384733888⟩,⟨5043750706,195689447424⟩),
  (⟨5602895506,24794911296⟩,⟨44219860786,195689447424⟩),
  (⟨12471825106,24794911296⟩,⟨24607917874,48922361856⟩),
  (⟨856129618,8264970432⟩,⟨5067638578,48922361856⟩),
  (⟨1749731986,8264970432⟩,⟨2589271858,12230590464⟩),
  (⟨4761610642,8264970432⟩,⟨28185126706,48922361856⟩),
  (⟨21364336018,24794911296⟩,⟨42153559858,48922361856⟩),
  (⟨14495406418,24794911296⟩,⟨114402428722,195689447424⟩),
  (⟨458980498,24794911296⟩,⟨3622422322,195689447424⟩),
  (⟨6470699986,8264970432⟩,⟨38301640498,48922361856⟩),
  (⟨9147619666,24794911296⟩,⟨36097984306,97844723712⟩),
  (⟨2111210578,8264970432⟩,⟨12496766770,48922361856⟩),
  (⟨9351491410,24794911296⟩,⟨73804990258,195689447424⟩),
  (⟨4086361810,8264970432⟩,⟨6047041330,12230590464⟩),
  (⟨3604390354,8264970432⟩,⟨2666907442,6115295232⟩),
  (⟨46377600850,74384733888⟩,⟨30502250290,48922361856⟩),
  (⟨23700965842,24794911296⟩,⟨46763919154,48922361856⟩),
  (⟨2689265746,2754990144⟩,⟨5969405746,6115295232⟩),
  (⟨13350223954,24794911296⟩,⟨52682139442,97844723712⟩),
  (⟨725764114,24794911296⟩,⟨2863982386,97844723712⟩),
  (⟨17084010898,24794911296⟩,⟨134832531250,195689447424⟩),
  (⟨45038279890,74384733888⟩,⟨236971099954,391378894848⟩),
  (⟨11484249490,24794911296⟩,⟨45318702898,97844723712⟩),
  (⟨4447840402,8264970432⟩,⟨26327844658,48922361856⟩),
  (⟨223652818,24794911296⟩,⟨1765140274,195689447424⟩),
  (⟨1990717714,8264970432⟩,⟨5891770162,24461180928⟩),
  (⟨20580632146,24794911296⟩,⟨162428995378,195689447424⟩),
  (⟨29907639442,223154201664⟩,⟨104906999602,782757789696⟩),
  (⟨653708592658,669462604992⟩,⟨764337678130,782757789696⟩)
]),
  (66610,[
  (⟨7205027986,8264970432⟩,⟨50546140210,57982058496⟩),
  (⟨244279378,306110016⟩,⟨2168923186,2717908992⟩),
  (⟨754462738,918330048⟩,⟨6698771506,8153726976⟩)
])
]

private def strictBound (q p : ℕ) (r : Pair) (n e : Form) : Bool :=
  decide (p*n.slope*r.1.constant + q*e.slope*n.constant <
            q*n.slope*e.constant + q*e.slope*r.2.constant ∧
          p*n.slope*r.1.slope ≤ q*e.slope*r.2.slope)

private theorem strict_at {q p t u : ℕ} {r : Pair} {n e : Form}
    (ok : strictBound q p r n e = true) (meet : value r.2 t = value n u) :
    p*value r.1 t < q*value e u := by
  obtain ⟨base,rate⟩ := of_decide_eq_true ok
  have h := Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right t rate)
  have link := congrArg (fun z => q*e.slope*z) meet
  by_contra fail
  have opposite := Nat.mul_le_mul_left n.slope (Nat.le_of_not_gt fail)
  unfold value at link opposite
  nlinarith only [h,link,opposite]

private def special (r : Pair) (n e : Form) : Bool :=
  decide ((r=(⟨946340434,24794911296⟩,⟨4425969970,115964116992⟩) ∧ n=⟨409906,746496⟩ ∧ e=⟨161938,294912⟩) ∨
    (r=(⟨946340434,24794911296⟩,⟨4425969970,115964116992⟩) ∧ n=⟨409906,746496⟩ ∧ e=⟨91090,165888⟩) ∨
    (r=(⟨20177634898,74384733888⟩,⟨125825904946,463856467968⟩) ∧ n=⟨409906,746496⟩ ∧ e=⟨91090,165888⟩) ∨
    (r=(⟨5721507154,24794911296⟩,⟨53518201138,231928233984⟩) ∧ n=⟨409906,746496⟩ ∧ e=⟨91090,165888⟩) ∨
    (r=(⟨3350908306,8264970432⟩,⟨23507956018,57982058496⟩) ∧ n=⟨409906,746496⟩ ∧ e=⟨91090,165888⟩) ∨
    (r=(⟨73986708754,74384733888⟩,⟨461374419250,463856467968⟩) ∧ n=⟨409906,746496⟩ ∧ e=⟨91090,165888⟩))

private theorem residue {a d x y u t k : ℕ} (eq : a+d*t=x+y*u)
    (ok : pull a d (x,y) [(k,27)]=true) (small : k<27) : t%27=k := by
  have hit : In (x,y) (a+d*t) := by
    rw [eq]
    change (x+y*u)%y=x%y
    simp [Nat.add_mod,Nat.mul_mod]
  obtain ⟨s,mem,h⟩ := pull_sound ok hit
  simp only [List.mem_singleton] at mem
  subst s
  exact h.trans (Nat.mod_eq_of_lt small)

private theorem special_at {r : Pair} {n e : Form} (ok : special r n e=true)
    {t u : ℕ} (meet : value r.2 t = value n u) :
    ∃ v∈nearTerminals, On v (value r.1 t) (value e u) := by
  have cases' := of_decide_eq_true ok
  rcases cases' with one | one | one | one | one | one
  · rcases one with ⟨rfl,rfl,rfl⟩
    change 4425969970+115964116992*t=409906+746496*u at meet
    have mod := residue (k:=6) meet (by decide +kernel) (by decide)
    refine ⟨(⟨149715808210,669462604992⟩,⟨276626438290,1236950581248⟩),by decide +kernel,t/27,?_,?_⟩
    · change 946340434+24794911296*t=149715808210+669462604992*(t/27)
      omega
    · change 161938+294912*u=276626438290+1236950581248*(t/27)
      omega
  · rcases one with ⟨rfl,rfl,rfl⟩
    change 4425969970+115964116992*t=409906+746496*u at meet
    have mod := residue (k:=6) meet (by decide +kernel) (by decide)
    refine ⟨(⟨149715808210,669462604992⟩,⟨155602371538,695784701952⟩),by decide +kernel,t/27,?_,?_⟩
    · change 946340434+24794911296*t=149715808210+669462604992*(t/27)
      omega
    · change 91090+165888*u=155602371538+695784701952*(t/27)
      omega
  · rcases one with ⟨rfl,rfl,rfl⟩
    change 125825904946+463856467968*t=409906+746496*u at meet
    have mod := residue (k:=14) meet (by decide +kernel) (by decide)
    refine ⟨(⟨1061563909330,2008387814976⟩,⟨1471070323666,2783138807808⟩),by decide +kernel,t/27,?_,?_⟩
    · change 20177634898+74384733888*t=1061563909330+2008387814976*(t/27)
      omega
    · change 91090+165888*u=1471070323666+2783138807808*(t/27)
      omega
  · rcases one with ⟨rfl,rfl,rfl⟩
    change 53518201138+231928233984*t=409906+746496*u at meet
    have mod := residue (k:=0) meet (by decide +kernel) (by decide)
    refine ⟨(⟨5721507154,669462604992⟩,⟨11892933586,1391569403904⟩),by decide +kernel,t/27,?_,?_⟩
    · change 5721507154+24794911296*t=5721507154+669462604992*(t/27)
      omega
    · change 91090+165888*u=11892933586+1391569403904*(t/27)
      omega
  · rcases one with ⟨rfl,rfl,rfl⟩
    change 23507956018+57982058496*t=409906+746496*u at meet
    have mod := residue (k:=5) meet (by decide +kernel) (by decide)
    refine ⟨(⟨44675760466,223154201664⟩,⟨69648499666,347892350976⟩),by decide +kernel,t/27,?_,?_⟩
    · change 3350908306+8264970432*t=44675760466+223154201664*(t/27)
      omega
    · change 91090+165888*u=69648499666+347892350976*(t/27)
      omega
  · rcases one with ⟨rfl,rfl,rfl⟩
    change 461374419250+463856467968*t=409906+746496*u at meet
    have mod := residue (k:=3) meet (by decide +kernel) (by decide)
    refine ⟨(⟨297140910418,2008387814976⟩,⟨411765294034,2783138807808⟩),by decide +kernel,t/27,?_,?_⟩
    · change 73986708754+74384733888*t=297140910418+2008387814976*(t/27)
      omega
    · change 91090+165888*u=411765294034+2783138807808*(t/27)
      omega

private def edgeCheck (r : Pair) (n : Node) (e : Edge) : Bool :=
  match e.prior with
  | none => strictBound 10 21 r n.claim.form e.gate.form || special r n.claim.form e.gate.form
  | some _ => strictBound 455450 4304013 r n.claim.form e.gate.form

private def pairCheck (n : Node) (r : Pair) : Bool :=
  disjoint n.claim.form.constant n.claim.form.slope (r.2.constant,r.2.slope) ||
    n.edges.all (edgeCheck r n)

private def nodeCheck (_ : ℕ) (n : Node) : Bool :=
  buckets.all (fun v => disjoint n.claim.form.constant n.claim.form.slope (v.1,73728) ||
    v.2.all (pairCheck n))

private theorem bucketCover : inputs.all (fun r => buckets.any (fun v =>
    decide (r ∈ v.2 ∧ r.2.constant%73728=v.1%73728 ∧ r.2.slope%73728=0)))=true := by
  decide +kernel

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
private theorem part0_audit : Checks part0 := by
  change Checks ((append (append (append (append (ofList valid0) (append (ofList valid1) (ofList valid2))) (append (ofList valid3) (append (ofList valid4) (ofList valid5)))) (append (append (ofList valid6) (append (ofList valid7) (ofList valid8))) (append (ofList valid9) (append (ofList valid10) (ofList valid11))))) (append (append (append (ofList valid12) (append (ofList valid13) (ofList valid14))) (append (ofList valid15) (append (ofList valid16) (ofList valid17)))) (append (append (ofList valid18) (append (ofList valid19) (ofList valid20))) (append (ofList valid21) (append (ofList valid22) (ofList valid23)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part1_audit : Checks part1 := by
  change Checks ((append (append (append (append (ofList valid24) (append (ofList valid25) (ofList valid26))) (append (ofList valid27) (append (ofList valid28) (ofList valid29)))) (append (append (ofList valid30) (append (ofList valid31) (ofList valid32))) (append (ofList valid33) (append (ofList valid34) (ofList valid35))))) (append (append (append (ofList valid36) (append (ofList valid37) (ofList valid38))) (append (ofList valid39) (append (ofList valid40) (ofList valid41)))) (append (append (ofList valid42) (append (ofList valid43) (ofList valid44))) (append (ofList valid45) (append (ofList valid46) (ofList valid47)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part2_audit : Checks part2 := by
  change Checks ((append (append (append (append (ofList valid48) (append (ofList valid49) (ofList valid50))) (append (ofList valid51) (append (ofList valid52) (ofList valid53)))) (append (append (ofList valid54) (append (ofList valid55) (ofList valid56))) (append (ofList valid57) (append (ofList valid58) (ofList valid59))))) (append (append (append (ofList valid60) (append (ofList valid61) (ofList valid62))) (append (ofList valid63) (append (ofList valid64) (ofList valid65)))) (append (append (ofList valid66) (append (ofList valid67) (ofList valid68))) (append (ofList valid69) (append (ofList valid70) (ofList valid71)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part3_audit : Checks part3 := by
  change Checks ((append (append (append (append (ofList valid72) (append (ofList valid73) (ofList valid74))) (append (ofList valid75) (append (ofList valid76) (ofList valid77)))) (append (append (ofList valid78) (append (ofList valid79) (ofList valid80))) (append (ofList valid81) (append (ofList valid82) (ofList valid83))))) (append (append (append (ofList valid84) (append (ofList valid85) (ofList valid86))) (append (ofList valid87) (append (ofList valid88) (ofList valid89)))) (append (append (ofList valid90) (append (ofList valid91) (ofList valid92))) (append (ofList valid93) (append (ofList valid94) (ofList valid95)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part4_audit : Checks part4 := by
  change Checks ((append (append (append (append (ofList valid96) (append (ofList valid97) (ofList valid98))) (append (ofList valid99) (append (ofList valid100) (ofList valid101)))) (append (append (ofList valid102) (append (ofList valid103) (ofList valid104))) (append (ofList valid105) (append (ofList valid106) (ofList valid107))))) (append (append (append (ofList valid108) (append (ofList valid109) (ofList valid110))) (append (ofList valid111) (append (ofList valid112) (ofList valid113)))) (append (append (ofList valid114) (append (ofList valid115) (ofList valid116))) (append (ofList valid117) (append (ofList valid118) (ofList valid119)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part5_audit : Checks part5 := by
  change Checks ((append (append (append (append (ofList valid120) (append (ofList valid121) (ofList valid122))) (append (ofList valid123) (append (ofList valid124) (ofList valid125)))) (append (append (ofList valid126) (append (ofList valid127) (ofList valid128))) (append (ofList valid129) (append (ofList valid130) (ofList valid131))))) (append (append (append (ofList valid132) (append (ofList valid133) (ofList valid134))) (append (ofList valid135) (append (ofList valid136) (ofList valid137)))) (append (append (ofList valid138) (append (ofList valid139) (ofList valid140))) (append (ofList valid141) (append (ofList valid142) (ofList valid143)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part6_audit : Checks part6 := by
  change Checks ((append (append (append (append (ofList valid144) (append (ofList valid145) (ofList valid146))) (append (ofList valid147) (append (ofList valid148) (ofList valid149)))) (append (append (ofList valid150) (append (ofList valid151) (ofList valid152))) (append (ofList valid153) (append (ofList valid154) (ofList valid155))))) (append (append (append (ofList valid156) (append (ofList valid157) (ofList valid158))) (append (ofList valid159) (append (ofList valid160) (ofList valid161)))) (append (append (ofList valid162) (append (ofList valid163) (ofList valid164))) (append (ofList valid165) (append (ofList valid166) (ofList valid167)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part7_audit : Checks part7 := by
  change Checks ((append (append (append (append (ofList valid168) (append (ofList valid169) (ofList valid170))) (append (ofList valid171) (append (ofList valid172) (ofList valid173)))) (append (append (ofList valid174) (append (ofList valid175) (ofList valid176))) (append (ofList valid177) (append (ofList valid178) (ofList valid179))))) (append (append (append (ofList valid180) (append (ofList valid181) (ofList valid182))) (append (ofList valid183) (append (ofList valid184) (ofList valid185)))) (append (append (ofList valid186) (append (ofList valid187) (ofList valid188))) (append (ofList valid189) (append (ofList valid190) (ofList valid191)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part8_audit : Checks part8 := by
  change Checks ((append (append (append (append (ofList valid192) (append (ofList valid193) (ofList valid194))) (append (ofList valid195) (append (ofList valid196) (ofList valid197)))) (append (append (ofList valid198) (append (ofList valid199) (ofList valid200))) (append (ofList valid201) (append (ofList valid202) (ofList valid203))))) (append (append (append (ofList valid204) (append (ofList valid205) (ofList valid206))) (append (ofList valid207) (append (ofList valid208) (ofList valid209)))) (append (append (ofList valid210) (append (ofList valid211) (ofList valid212))) (append (ofList valid213) (append (ofList valid214) (ofList valid215)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part9_audit : Checks part9 := by
  change Checks ((append (append (append (append (ofList valid216) (append (ofList valid217) (ofList valid218))) (append (ofList valid219) (append (ofList valid220) (ofList valid221)))) (append (append (ofList valid222) (append (ofList valid223) (ofList valid224))) (append (ofList valid225) (append (ofList valid226) (ofList valid227))))) (append (append (append (ofList valid228) (append (ofList valid229) (ofList valid230))) (append (ofList valid231) (append (ofList valid232) (ofList valid233)))) (append (append (ofList valid234) (append (ofList valid235) (ofList valid236))) (append (ofList valid237) (append (ofList valid238) (ofList valid239)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part10_audit : Checks part10 := by
  change Checks ((append (append (append (append (ofList valid240) (append (ofList valid241) (ofList valid242))) (append (ofList valid243) (append (ofList valid244) (ofList valid245)))) (append (append (ofList valid246) (append (ofList valid247) (ofList valid248))) (append (ofList valid249) (append (ofList valid250) (ofList valid251))))) (append (append (append (ofList valid252) (append (ofList valid253) (ofList valid254))) (append (ofList valid255) (append (ofList valid256) (ofList valid257)))) (append (append (ofList valid258) (append (ofList valid259) (ofList valid260))) (append (ofList valid261) (append (ofList valid262) (ofList valid263)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part11_audit : Checks part11 := by
  change Checks ((append (append (append (append (ofList valid264) (append (ofList valid265) (ofList valid266))) (append (ofList valid267) (append (ofList valid268) (ofList valid269)))) (append (append (ofList valid270) (append (ofList valid271) (ofList valid272))) (append (ofList valid273) (append (ofList valid274) (ofList valid275))))) (append (append (append (ofList valid276) (append (ofList valid277) (ofList valid278))) (append (ofList valid279) (append (ofList valid280) (ofList valid281)))) (append (append (ofList valid282) (append (ofList valid283) (ofList valid284))) (append (ofList valid285) (append (ofList valid286) (ofList valid287)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part12_audit : Checks part12 := by
  change Checks ((append (append (append (append (ofList valid288) (append (ofList valid289) (ofList valid290))) (append (ofList valid291) (append (ofList valid292) (ofList valid293)))) (append (append (ofList valid294) (append (ofList valid295) (ofList valid296))) (append (ofList valid297) (append (ofList valid298) (ofList valid299))))) (append (append (append (ofList valid300) (append (ofList valid301) (ofList valid302))) (append (ofList valid303) (append (ofList valid304) (ofList valid305)))) (append (append (ofList valid306) (append (ofList valid307) (ofList valid308))) (append (ofList valid309) (append (ofList valid310) (ofList valid311)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part13_audit : Checks part13 := by
  change Checks ((append (append (append (append (ofList valid312) (append (ofList valid313) (ofList valid314))) (append (ofList valid315) (append (ofList valid316) (ofList valid317)))) (append (append (ofList valid318) (append (ofList valid319) (ofList valid320))) (append (ofList valid321) (append (ofList valid322) (ofList valid323))))) (append (append (append (ofList valid324) (append (ofList valid325) (ofList valid326))) (append (ofList valid327) (append (ofList valid328) (ofList valid329)))) (append (append (ofList valid330) (append (ofList valid331) (ofList valid332))) (append (ofList valid333) (append (ofList valid334) (ofList valid335)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part14_audit : Checks part14 := by
  change Checks ((append (append (append (append (ofList valid336) (append (ofList valid337) (ofList valid338))) (append (ofList valid339) (append (ofList valid340) (ofList valid341)))) (append (append (ofList valid342) (append (ofList valid343) (ofList valid344))) (append (ofList valid345) (append (ofList valid346) (ofList valid347))))) (append (append (append (ofList valid348) (append (ofList valid349) (ofList valid350))) (append (ofList valid351) (append (ofList valid352) (ofList valid353)))) (append (append (ofList valid354) (append (ofList valid355) (ofList valid356))) (append (ofList valid357) (append (ofList valid358) (ofList valid359)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part15_audit : Checks part15 := by
  change Checks ((append (append (append (append (ofList valid360) (append (ofList valid361) (ofList valid362))) (append (ofList valid363) (append (ofList valid364) (ofList valid365)))) (append (append (ofList valid366) (append (ofList valid367) (ofList valid368))) (append (ofList valid369) (append (ofList valid370) (ofList valid371))))) (append (append (append (ofList valid372) (append (ofList valid373) (ofList valid374))) (append (ofList valid375) (append (ofList valid376) (ofList valid377)))) (append (append (ofList valid378) (append (ofList valid379) (ofList valid380))) (append (ofList valid381) (append (ofList valid382) (ofList valid383)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part16_audit : Checks part16 := by
  change Checks ((append (append (append (append (ofList valid384) (append (ofList valid385) (ofList valid386))) (append (ofList valid387) (append (ofList valid388) (ofList valid389)))) (append (append (ofList valid390) (append (ofList valid391) (ofList valid392))) (append (ofList valid393) (append (ofList valid394) (ofList valid395))))) (append (append (append (ofList valid396) (append (ofList valid397) (ofList valid398))) (append (ofList valid399) (append (ofList valid400) (ofList valid401)))) (append (append (ofList valid402) (append (ofList valid403) (ofList valid404))) (append (ofList valid405) (append (ofList valid406) (ofList valid407)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part17_audit : Checks part17 := by
  change Checks ((append (append (append (append (ofList valid408) (append (ofList valid409) (ofList valid410))) (append (ofList valid411) (append (ofList valid412) (ofList valid413)))) (append (append (ofList valid414) (append (ofList valid415) (ofList valid416))) (append (ofList valid417) (append (ofList valid418) (ofList valid419))))) (append (append (append (ofList valid420) (append (ofList valid421) (ofList valid422))) (append (ofList valid423) (append (ofList valid424) (ofList valid425)))) (append (append (ofList valid426) (append (ofList valid427) (ofList valid428))) (append (ofList valid429) (append (ofList valid430) (ofList valid431)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part18_audit : Checks part18 := by
  change Checks ((append (append (append (append (ofList valid432) (append (ofList valid433) (ofList valid434))) (append (ofList valid435) (append (ofList valid436) (ofList valid437)))) (append (append (ofList valid438) (append (ofList valid439) (ofList valid440))) (append (ofList valid441) (append (ofList valid442) (ofList valid443))))) (append (append (append (ofList valid444) (append (ofList valid445) (ofList valid446))) (append (ofList valid447) (append (ofList valid448) (ofList valid449)))) (append (append (ofList valid450) (append (ofList valid451) (ofList valid452))) (append (ofList valid453) (append (ofList valid454) (ofList valid455)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part19_audit : Checks part19 := by
  change Checks ((append (append (append (append (ofList valid456) (append (ofList valid457) (ofList valid458))) (append (ofList valid459) (append (ofList valid460) (ofList valid461)))) (append (append (ofList valid462) (append (ofList valid463) (ofList valid464))) (append (ofList valid465) (append (ofList valid466) (ofList valid467))))) (append (append (append (ofList valid468) (append (ofList valid469) (ofList valid470))) (append (ofList valid471) (append (ofList valid472) (ofList valid473)))) (append (append (ofList valid474) (append (ofList valid475) (ofList valid476))) (append (ofList valid477) (append (ofList valid478) (ofList valid479)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part20_audit : Checks part20 := by
  change Checks ((append (append (append (append (ofList valid480) (append (ofList valid481) (ofList valid482))) (append (ofList valid483) (append (ofList valid484) (ofList valid485)))) (append (append (ofList valid486) (append (ofList valid487) (ofList valid488))) (append (ofList valid489) (append (ofList valid490) (ofList valid491))))) (append (append (append (ofList valid492) (append (ofList valid493) (ofList valid494))) (append (ofList valid495) (append (ofList valid496) (ofList valid497)))) (append (append (ofList valid498) (append (ofList valid499) (ofList valid500))) (append (ofList valid501) (append (ofList valid502) (ofList valid503)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part21_audit : Checks part21 := by
  change Checks ((append (append (append (append (ofList valid504) (append (ofList valid505) (ofList valid506))) (append (ofList valid507) (append (ofList valid508) (ofList valid509)))) (append (append (ofList valid510) (append (ofList valid511) (ofList valid512))) (append (ofList valid513) (append (ofList valid514) (ofList valid515))))) (append (append (append (ofList valid516) (append (ofList valid517) (ofList valid518))) (append (ofList valid519) (append (ofList valid520) (ofList valid521)))) (append (append (ofList valid522) (append (ofList valid523) (ofList valid524))) (append (ofList valid525) (append (ofList valid526) (ofList valid527)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part22_audit : Checks part22 := by
  change Checks ((append (append (append (append (ofList valid528) (append (ofList valid529) (ofList valid530))) (append (ofList valid531) (append (ofList valid532) (ofList valid533)))) (append (append (ofList valid534) (append (ofList valid535) (ofList valid536))) (append (ofList valid537) (append (ofList valid538) (ofList valid539))))) (append (append (append (ofList valid540) (append (ofList valid541) (ofList valid542))) (append (ofList valid543) (append (ofList valid544) (ofList valid545)))) (append (append (ofList valid546) (append (ofList valid547) (ofList valid548))) (append (ofList valid549) (append (ofList valid550) (ofList valid551)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part23_audit : Checks part23 := by
  change Checks ((append (append (append (append (ofList valid552) (append (ofList valid553) (ofList valid554))) (append (ofList valid555) (append (ofList valid556) (ofList valid557)))) (append (append (ofList valid558) (append (ofList valid559) (ofList valid560))) (append (ofList valid561) (append (ofList valid562) (ofList valid563))))) (append (append (append (ofList valid564) (append (ofList valid565) (ofList valid566))) (append (ofList valid567) (append (ofList valid568) (ofList valid569)))) (append (append (ofList valid570) (append (ofList valid571) (ofList valid572))) (append (ofList valid573) (append (ofList valid574) (ofList valid575)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part24_audit : Checks part24 := by
  change Checks ((append (append (append (append (ofList valid576) (append (ofList valid577) (ofList valid578))) (append (ofList valid579) (append (ofList valid580) (ofList valid581)))) (append (append (ofList valid582) (append (ofList valid583) (ofList valid584))) (append (ofList valid585) (append (ofList valid586) (ofList valid587))))) (append (append (append (ofList valid588) (append (ofList valid589) (ofList valid590))) (append (ofList valid591) (append (ofList valid592) (ofList valid593)))) (append (append (ofList valid594) (append (ofList valid595) (ofList valid596))) (append (ofList valid597) (append (ofList valid598) (ofList valid599)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part25_audit : Checks part25 := by
  change Checks ((append (append (append (append (ofList valid600) (ofList valid601)) (append (ofList valid602) (append (ofList valid603) (ofList valid604)))) (append (append (ofList valid605) (ofList valid606)) (append (ofList valid607) (append (ofList valid608) (ofList valid609))))) (append (append (append (ofList valid610) (ofList valid611)) (append (ofList valid612) (append (ofList valid613) (ofList valid614)))) (append (append (ofList valid615) (append (ofList valid616) (ofList valid617))) (append (ofList valid618) (append (ofList valid619) (ofList valid620)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem audit : ∀ i n, book.get i=some n → nodeCheck i n=true := by
  have assembled : Checks book :=
    (append_checks (append_checks (append_checks (append_checks part0_audit (append_checks part1_audit part2_audit)) (append_checks part3_audit (append_checks part4_audit part5_audit))) (append_checks (append_checks part6_audit (append_checks part7_audit part8_audit)) (append_checks (append_checks part9_audit part10_audit) (append_checks part11_audit part12_audit)))) (append_checks (append_checks (append_checks part13_audit (append_checks part14_audit part15_audit)) (append_checks part16_audit (append_checks part17_audit part18_audit))) (append_checks (append_checks part19_audit (append_checks part20_audit part21_audit)) (append_checks (append_checks part22_audit part23_audit) (append_checks part24_audit part25_audit)))))
  change ∀ i n, book.get i=some n → nodeCheck (0+i) n=true at assembled
  simpa only [Nat.zero_add] using assembled






private theorem checked {i u t : ℕ} {n : Node} {r : Pair} (hit : book.get i=some n)
    (member : r∈inputs) (eq : value r.2 t=value n.claim.form u) :
    ∀ e∈n.edges, edgeCheck r n e=true := by
  obtain ⟨v,vMem,tag⟩ := List.any_eq_true.mp (List.all_eq_true.mp bucketCover r member)
  obtain ⟨inside,hc,hs⟩ := of_decide_eq_true tag
  have tagged : In (v.1,73728) (value n.claim.form u) := by
    rw [← eq]
    change (r.2.constant+r.2.slope*t)%73728=v.1%73728
    simp [Nat.add_mod,Nat.mul_mod,hs,hc]
  have exactTag : In (r.2.constant,r.2.slope) (value n.claim.form u) := by
    rw [← eq]
    change (r.2.constant+r.2.slope*t)%r.2.slope=r.2.constant%r.2.slope
    simp [Nat.add_mod,Nat.mul_mod]
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (audit i n hit) v vMem) with out | perPair
  · exact False.elim (disjoint_sound out u tagged)
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp perPair r inside) with out | perEdge
  · exact False.elim (disjoint_sound out u exactTag)
  exact List.all_eq_true.mp perEdge

/-- Each small terminal of an actual selected five certificate lies on one of
six complete source/terminal input progressions with a common natural parameter. -/
theorem near_terminal {b g i u c : ℕ} {q : Claim}
    (input : ∃ r∈inputs, On r b g) (hdr : header i=some q)
    (source : value q.form u=g) (term : Used i u c) (near : 10*c≤21*b) :
    ∃ v∈nearTerminals, On v b c := by
  obtain ⟨r,member,t,hb,hg⟩ := input
  subst b
  cases term with
  | @primitive i u n e hit mem bare =>
    have eq : q=n.claim := matches_eq (validNode hit).1 hdr
    subst q
    have meet := hg.symm.trans source.symm
    have chk := checked hit member meet e mem
    simp only [edgeCheck,bare,Bool.or_eq_true_iff] at chk
    rcases chk with high | specialCase
    · have growth := strict_at high meet
      omega
    · exact special_at specialCase meet
  | @via i u n e k d j c hit mem ref dep member' index next =>
    have eq : q=n.claim := matches_eq (validNode hit).1 hdr
    subst q
    have meet := hg.symm.trans source.symm
    have chk := checked hit member meet e mem
    simp only [edgeCheck,ref] at chk
    have growth := strict_at chk meet
    have low := Row314FivePhysicalBounds.terminal_lower next index
    rw [ref_value hit mem ref dep] at low
    omega

#print axioms near_terminal
end CollatzConjecture.Row314NearFiveTerminals
