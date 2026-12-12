import Collatz.Community.Ledger.Row314Owner60WholePayment

namespace CollatzConjecture.Row314Bridge65Boundary
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node)
open Row314CompFiveData (header)
open Row314CompFiveGraph (Used)
open Row314AffineTerminals (Terminal)
open Row314CommonRank (parent Guard Below)
open Row314OwnTwoLift (OwnOne)
open Row314BatchPointed (Residual weight)
open Row314BatchSiblingCircuits (Bounds)
open AffineHelperChain (Chain)
open ThreeLowPairRank (Q)
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096
private def originalClaim : Claim :=
  ⟨⟨24855346,26873856⟩,11963091641095531612990885141314414153⟩
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private lower from Collatz.Community.Ledger.Row314BatchSiblingCircuits
private def n126 : Node := ⟨⟨⟨549298,1119744⟩,147576175988041580544⟩,9,[49, 70, 25],[⟨⟨⟨18962319826,38654705664⟩,32,false⟩,none⟩,⟨⟨⟨143995116178,293534171136⟩,27,false⟩,none⟩,⟨⟨⟨85330439506,173946175488⟩,31,true⟩,none⟩,⟨⟨⟨589803998064562,1202315964973056⟩,39,false⟩,some 0⟩,⟨⟨⟨63997829650,130459631616⟩,29,true⟩,none⟩,⟨⟨⟨21332609938,43486543872⟩,29,true⟩,none⟩,⟨⟨⟨6911765794738,14089640214528⟩,31,false⟩,some 1⟩,⟨⟨⟨36862750905490,75144747810816⟩,35,false⟩,none⟩,⟨⟨⟨18431375450770,37572373905408⟩,34,false⟩,none⟩,⟨⟨⟨383986988434,782757789696⟩,30,true⟩,none⟩,⟨⟨⟨18431375464882,37572373905408⟩,34,false⟩,some 2⟩,⟨⟨⟨499983058,1019215872⟩,22,true⟩,none⟩,⟨⟨⟨9481161106,19327352832⟩,31,true⟩,none⟩,⟨⟨⟨1333288594,2717908992⟩,25,false⟩,none⟩,⟨⟨⟨10666308754,21743271936⟩,28,true⟩,none⟩]⟩
private theorem lookup126 : Row314CompFiveGraph.book.get 126=some n126 := by rfl
private def n384 : Node := ⟨⟨⟨1197874,1492992⟩,102680037370152751596709323114025⟩,11,[153, 126, 127],[⟨⟨⟨496222634386,618475290624⟩,36,false⟩,none⟩,⟨⟨⟨1627858352115730,2028908190892032⟩,35,false⟩,none⟩,⟨⟨⟨964656801253810,1202315964973056⟩,39,true⟩,some 0⟩,⟨⟨⟨180873150263218,225434243432448⟩,35,true⟩,some 1⟩,⟨⟨⟨88316967826,110075314176⟩,24,false⟩,none⟩,⟨⟨⟨11304571882258,14089640214528⟩,31,true⟩,none⟩,⟨⟨⟨992445268114,1236950581248⟩,37,false⟩,none⟩,⟨⟨⟨129370546,161243136⟩,13,false⟩,some 2⟩,⟨⟨⟨484592338,603979776⟩,26,false⟩,none⟩,⟨⟨⟨3876738706,4831838208⟩,29,true⟩,none⟩,⟨⟨⟨17036434,21233664⟩,18,false⟩,none⟩]⟩
private theorem lookup384 : Row314CompFiveGraph.book.get 384=some n384 := by rfl
private def n1453 : Node := ⟨⟨⟨24855346,26873856⟩,11963091641095531612990885141314414153⟩,12,[384],[⟨⟨⟨17875665298,19327352832⟩,31,false⟩,none⟩,⟨⟨⟨143005322386,154618822656⟩,34,true⟩,none⟩,⟨⟨⟨80440493842,86973087744⟩,30,false⟩,none⟩,⟨⟨⟨160880987026,173946175488⟩,31,false⟩,none⟩,⟨⟨⟨7722287378578,8349416423424⟩,35,false⟩,none⟩,⟨⟨⟨4343786623378,4696546738176⟩,31,false⟩,none⟩,⟨⟨⟨34750292987026,37572373905408⟩,34,true⟩,none⟩,⟨⟨⟨241321479058,260919263232⟩,30,true⟩,none⟩,⟨⟨⟨2895857749810,3131031158784⟩,32,false⟩,some 0⟩,⟨⟨⟨50903749522,55037657088⟩,23,true⟩,none⟩]⟩
private theorem lookup1453 : Row314CompFiveGraph.book.get 1453=some n1453 := by rfl
private def e384_3 : Edge := ⟨⟨⟨180873150263218,225434243432448⟩,35,true⟩,some 1⟩
private def d384_3 : Claim := ⟨⟨549298,1119744⟩,147576175988041580544⟩
private theorem via384_3 (u c : ℕ)
    (hit : Used 126 (161530805+201326592*u) c) : Used 384 u c := by
  apply Terminal.via lookup384 (show e384_3 ∈ n384.edges by simp [e384_3,n384])
    (k:=1) (d:=d384_3) (j:=126) (by rfl) (by rfl) (by simp [n384]) (by rfl)
  exact hit
private def e1453_8 : Edge := ⟨⟨⟨2895857749810,3131031158784⟩,32,false⟩,some 0⟩
private def d1453_8 : Claim := ⟨⟨1197874,1492992⟩,102680037370152751596709323114025⟩
private theorem via1453_8 (u c : ℕ)
    (hit : Used 384 (1939633+2097152*u) c) : Used 1453 u c := by
  apply Terminal.via lookup1453 (show e1453_8 ∈ n1453.edges by simp [e1453_8,n1453])
    (k:=0) (d:=d1453_8) (j:=384) (by rfl) (by rfl) (by simp [n1453]) (by rfl)
  exact hit
private def f65 : Form := ⟨15094657271955115745348050,16320498564797493858533376⟩
private def f104 : Form := ⟨27328742422797470482,29548117155177824256⟩
private def f100 : Form := ⟨7547328635977557872675218,8160249282398746929266688⟩
private def f102 : Form := ⟨8490744715474752606762130,9180280442698590295425024⟩
private def leaf104 : Edge := ⟨⟨⟨11304571882258,14089640214528⟩,31,true⟩,none⟩
private theorem used104 (t : ℕ) : Used 1453 t (value f104 t) := by
  apply via1453_8
  have hit := Terminal.primitive (header:=header) lookup384
    (show leaf104 ∈ n384.edges by simp [leaf104,n384])
    (show leaf104.prior=none by rfl) (u:=(1939633+2097152*t))
  convert hit using 1 <;> (try dsimp [f104,leaf104,value]) <;> ring
private def leaf100 : Edge := ⟨⟨⟨9481161106,19327352832⟩,31,true⟩,none⟩
private theorem used100 (t : ℕ) : Used 1453 t (value f100 t) := by
  apply via1453_8
  apply via384_3
  have hit := Terminal.primitive (header:=header) lookup126
    (show leaf100 ∈ n126.edges by simp [leaf100,n126])
    (show leaf100.prior=none by rfl) (u:=(390499863151541+422212465065984*t))
  convert hit using 1 <;> (try dsimp [f100,leaf100,value]) <;> ring
private def leaf102 : Edge := ⟨⟨⟨10666308754,21743271936⟩,28,true⟩,none⟩
private theorem used102 (t : ℕ) : Used 1453 t (value f102 t) := by
  apply via1453_8
  apply via384_3
  have hit := Terminal.primitive (header:=header) lookup126
    (show leaf102 ∈ n126.edges by simp [leaf102,n126])
    (show leaf102.prior=none by rfl) (u:=(390499863151541+422212465065984*t))
  convert hit using 1 <;> (try dsimp [f102,leaf102,value]) <;> ring
private def xf : Form := ⟨5141516582538140,5559060566555523⟩
private def yf : Form := ⟨15424549747614424,16677181699666569⟩
private def zf : Form := ⟨15424549747614431,16677181699666569⟩
private theorem links :
    endpoint f65 79=endpoint (upper f104) 52 ∧
    endpoint (upper f65) 79=endpoint f100 78 ∧
    endpoint f104 52=xf ∧ endpoint (upper f100) 78=yf ∧
    endpoint f102 75=zf ∧ endpoint (upper f102) 75=yf := by decide +kernel
private theorem labels {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (q104 : Q P (value f104 t)) (q100 : Q P (value f100 t)) :
    Q P (value f65 t) ↔ (P (value xf t) ↔ P (value yf t)) := by
  obtain ⟨cl,cu⟩ := endpoints_labels inv (f:=f65) (j:=79) (k:=t) (by decide) (by decide)
  obtain ⟨al,au⟩ := endpoints_labels inv (f:=f104) (j:=52) (k:=t) (by decide) (by decide)
  obtain ⟨bl,bu⟩ := endpoints_labels inv (f:=f100) (j:=78) (k:=t) (by decide) (by decide)
  rw [links.1] at cl
  rw [links.2.1] at cu
  rw [links.2.2.1] at al
  rw [links.2.2.2.1] at bu
  have left := cl.trans (au.symm.trans (q104.symm.trans al))
  have right := cu.trans (bl.symm.trans (q100.trans bu))
  constructor
  · intro q
    exact left.symm.trans (q.trans right)
  · intro q
    exact left.trans (q.trans right.symm)
private theorem alternate {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (q102 : Q P (value f102 t)) : P (value yf t) ↔ P (value zf t) := by
  obtain ⟨lo,hi⟩ := endpoints_labels inv (f:=f102) (j:=75) (k:=t) (by decide) (by decide)
  rw [links.2.2.2.2.1] at lo
  rw [links.2.2.2.2.2] at hi
  exact (lo.symm.trans (q102.trans hi)).symm
private def helpers : List Form := [f104,f100,f102]
private theorem numerical {f : Form} (known : f ∈ helpers) (t : ℕ) :
    Bounds originalClaim f ∧ 0<value f t ∧ value f t%9=1 ∧ value f t<value f65 t := by
  simp only [helpers,List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl | rfl | rfl
  all_goals
    constructor
    · decide +kernel
    · dsimp [value,f104,f100,f102,f65]
      omega
private theorem all_used {f : Form} (known : f ∈ helpers) (t : ℕ) : Used 1453 t (value f t) := by
  simp only [helpers,List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl | rfl | rfl
  · exact used104 t
  · exact used100 t
  · exact used102 t
private theorem helpers_paid {P : ℕ → Prop} {h t : ℕ}
    (guard : Guard h) (residual : Residual h) (five : h%8=7)
    (chosen : Row314CompFiveLocate.pick (h/8)=some ⟨1453,originalClaim,t⟩)
    (below : Below weight P (value f65 t)) : ∀ f ∈ helpers,Q P (value f t) := by
  obtain ⟨contact,selected,_,address,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [chosen] at selected
  cases Option.some.inj selected
  have physical : value originalClaim.form t=parent h := address.trans (by unfold parent; omega)
  have caller_one : value f65 t%576=82 := by dsimp [value,f65]; omega
  intro f known
  obtain ⟨⟨own,flat,ca,sa,cc,sc⟩,pos,unit,small⟩ := numerical known t
  have phase : value f t%147456=f.constant%147456 := by
    unfold value; simp [Nat.add_mod,Nat.mul_mod,flat]
  have safe : OwnOne (value f t) := by
    obtain ⟨residue,other⟩ := own
    constructor <;> omega
  have cap : value f t≤originalClaim.fee*parent h := by
    rw [←physical]; unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add cc (Nat.mul_le_mul_right t sc)
  have large : 2^35*parent h≤value f t := by
    rw [←physical]; unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add ca (Nat.mul_le_mul_right t sa)
  have terminal : Row314CostedPointed.terminal h (value f t) :=
    ⟨⟨1453,originalClaim,t⟩,chosen,all_used known t,cap⟩
  apply below _ pos unit
  rw [Row314BatchSiblingCircuits.sibling_unit guard residual five safe terminal large]
  exact small.trans_le (lower caller_one)

theorem comparison_iff {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (h t : ℕ)
    (guard : Row314CommonRank.Guard h) (residual : Row314BatchPointed.Residual h)
    (five : h%8=7)
    (chosen : Row314CompFiveLocate.pick (h/8)=some
      ⟨1453,⟨⟨24855346,26873856⟩,11963091641095531612990885141314414153⟩,t⟩)
    (below : Row314CommonRank.Below Row314BatchPointed.weight P (15094657271955115745348050+16320498564797493858533376*t)) :
    (ThreeLowPairRank.Q P (15094657271955115745348050+16320498564797493858533376*t) ↔ (P (5141516582538140+5559060566555523*t) ↔ P (3*(5141516582538140+5559060566555523*t)+4))) ∧
    (ThreeLowPairRank.Q P (15094657271955115745348050+16320498564797493858533376*t) ↔ (P (5141516582538140+5559060566555523*t) ↔ P (3*(5141516582538140+5559060566555523*t)+11))) := by
  have paid := helpers_paid guard residual five chosen below
  have main := labels inv t (paid f104 (by simp [helpers])) (paid f100 (by simp [helpers]))
  have extra := alternate inv t (paid f102 (by simp [helpers]))
  have yvalue : value yf t=3*value xf t+4 := by dsimp [value,yf,xf]; ring
  have zvalue : value zf t=3*value xf t+11 := by dsimp [value,zf,xf]; ring
  have second : Q P (value f65 t) ↔ (P (value xf t) ↔ P (value zf t)) := by
    constructor
    · intro q
      exact (main.mp q).trans extra
    · intro q
      exact main.mpr (q.trans extra.symm)
  rw [yvalue] at main
  rw [zvalue] at second
  exact ⟨main,second⟩

#print axioms comparison_iff
private theorem positive_gap {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%8=0 ∨ t%512=121) :
    P (value xf t) ↔ P (3*value xf t+4) := by
  rcases phase with zero | named
  · let a : Form := ⟨4,8⟩
    let b : Form := ⟨16,24⟩
    let u := value xf t/8
    have residue : value xf t%8=4 := by dsimp [value,xf]; omega
    have first : value a u=value xf t := by
      change 4+8*(value xf t/8)=value xf t
      omega
    have second : value b u=3*value xf t+4 := by
      change 16+24*(value xf t/8)=3*value xf t+4
      omega
    have meet : endpoint a 3=endpoint b 3 := by decide +kernel
    have left := (endpoints_labels inv (f:=a) (j:=3) (k:=u) (by decide) (by decide)).1
    have right := (endpoints_labels inv (f:=b) (j:=3) (k:=u) (by decide) (by decide)).1
    rw [meet] at left
    simpa only [first,second] using left.trans right.symm
  · let a : Form := ⟨135,512⟩
    let b : Form := ⟨409,1536⟩
    let u := value xf t/512
    have residue : value xf t%512=135 := by dsimp [value,xf]; omega
    have first : value a u=value xf t := by
      change 135+512*(value xf t/512)=value xf t
      omega
    have second : value b u=3*value xf t+4 := by
      change 409+1536*(value xf t/512)=3*value xf t+4
      omega
    have meet : endpoint a 9=endpoint b 9 := by decide +kernel
    have left := (endpoints_labels inv (f:=a) (j:=9) (k:=u) (by decide) (by decide)).1
    have right := (endpoints_labels inv (f:=b) (j:=9) (k:=u) (by decide) (by decide)).1
    rw [meet] at left
    simpa only [first,second] using left.trans right.symm

theorem selected_paid {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (h t : ℕ)
    (guard : Row314CommonRank.Guard h) (residual : Row314BatchPointed.Residual h)
    (five : h%8=7)
    (chosen : Row314CompFiveLocate.pick (h/8)=some
      ⟨1453,⟨⟨24855346,26873856⟩,11963091641095531612990885141314414153⟩,t⟩)
    (below : Row314CommonRank.Below Row314BatchPointed.weight P (15094657271955115745348050+16320498564797493858533376*t)) (phase : t%8=0 ∨ t%512=121) :
    ThreeLowPairRank.Q P (15094657271955115745348050+16320498564797493858533376*t) := by
  apply (comparison_iff inv h t guard residual five chosen below).1.mpr
  exact positive_gap inv t phase
#print axioms selected_paid
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

theorem open_steps_iff_remaining : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ h : ℕ,Row314CommonRank.Guard h → Row314BatchPointed.Callback h →
      ¬Row314CommonRank.Paid Row314BatchPointed.weight h →
      ¬Row314BatchSeedCriterion.Covered h →
      (¬∃ u : ℕ,Row314CommonRank.parent h=
        3897238274136643644007641497808658+4158527794048706551609934865235968*u) →
      (¬∃ t : ℕ,Row314CommonRank.parent h=
        2225797782693413404164454470034+2406555436370779254403897491456*t) →
      (¬∃ source t : ℕ,Row314CommonRank.Guard source ∧
        Row314BatchPointed.Residual source ∧ source%8=7 ∧
        Row314CompFiveLocate.pick (source/8)=some
          ⟨1453,⟨⟨24855346,26873856⟩,11963091641095531612990885141314414153⟩,t⟩ ∧
        (t%8=0 ∨ t%512=121) ∧ Row314CommonRank.parent h=15094657271955115745348050+16320498564797493858533376*t) →
      Row314CommonRank.Below Row314BatchPointed.weight ReachesOne (Row314CommonRank.parent h) →
      ThreeLowPairRank.Q ReachesOne (Row314CommonRank.parent h) := by
  apply Row314Owner60WholePayment.open_steps_iff_remaining.trans
  constructor
  · intro prior h guard callback unpaid uncovered priorCut prior60 _ below
    exact prior h guard callback unpaid uncovered priorCut prior60 below
  · intro remaining h guard callback unpaid uncovered priorCut prior60 below
    classical
    by_cases hit : ∃ source t : ℕ,Row314CommonRank.Guard source ∧
        Row314BatchPointed.Residual source ∧ source%8=7 ∧
        Row314CompFiveLocate.pick (source/8)=some
          ⟨1453,⟨⟨24855346,26873856⟩,11963091641095531612990885141314414153⟩,t⟩ ∧
        (t%8=0 ∨ t%512=121) ∧ Row314CommonRank.parent h=15094657271955115745348050+16320498564797493858533376*t
    · obtain ⟨source,t,sourceGuard,residual,five,chosen,phase,address⟩ := hit
      change Q ReachesOne (parent h)
      rw [address]
      apply selected_paid invariant source t sourceGuard residual five chosen _ phase
      simpa only [address] using below
    · exact remaining h guard callback unpaid uncovered priorCut prior60 hit below
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314Bridge65Boundary
