import Collatz.Community.Ledger.Row314BatchSiblingCircuits
namespace CollatzConjecture.Row314CrossBranch1823Payment
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node)
open Row314CompFiveData (header)
private abbrev bookGet := Row314CompFiveGraph.book.get
open Row314AffineTerminals (Terminal)
open ThreeHeightSixGateCertificates (value)
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096
private abbrev Used := Terminal bookGet header
private def caller (t : ℕ) := 20815214085670546+615585774066204672*t
private def helper (t : ℕ) := 4111647226799122+121597189939003392*t
private def n1823 : Node := ⟨⟨⟨50482,1492992⟩,12835850175134855936476767683307⟩,11,[1045, 89, 99, 218],[⟨⟨⟨490146706,14495514624⟩,29,false⟩,none⟩,⟨⟨⟨27103152359314,801543976648704⟩,40,true⟩,none⟩,⟨⟨⟨2540920534066,75144747810816⟩,35,true⟩,some 0⟩,⟨⟨⟨105871690162,3131031158784⟩,32,true⟩,some 1⟩,⟨⟨⟨6616978354,195689447424⟩,28,false⟩,some 2⟩,⟨⟨⟨3011460573970,89060441849856⟩,40,true⟩,none⟩,⟨⟨⟨1505730284434,44530220924928⟩,39,true⟩,none⟩,⟨⟨⟨20912939218,618475290624⟩,36,true⟩,none⟩,⟨⟨⟨376432912018,11132555231232⟩,37,true⟩,none⟩,⟨⟨⟨26467939378,782757789696⟩,30,true⟩,some 3⟩,⟨⟨⟨697885138,20639121408⟩,20,true⟩,none⟩,⟨⟨⟨5228235154,154618822656⟩,34,true⟩,none⟩,⟨⟨⟨163377874,4831838208⟩,29,false⟩,none⟩,⟨⟨⟨70579241362,2087354105856⟩,33,true⟩,none⟩,⟨⟨⟨31368552850,927712935936⟩,35,true⟩,none⟩]⟩
private theorem lookup1823 : bookGet 1823=some n1823 := by rfl
private def n99 : Node := ⟨⟨⟨37810,746496⟩,97926780756272336052018493⟩,10,[89, 95, 94],[⟨⟨⟨31326306706,618475290624⟩,36,false⟩,none⟩,⟨⟨⟨2408576934034,47552535724032⟩,28,false⟩,none⟩,⟨⟨⟨140968380178,2783138807808⟩,35,false⟩,none⟩,⟨⟨⟨20299446587314,400771988324352⟩,39,true⟩,some 0⟩,⟨⟨⟨66904916914,1320903770112⟩,26,false⟩,some 1⟩,⟨⟨⟨23494730770,463856467968⟩,34,true⟩,none⟩,⟨⟨⟨7831577746,154618822656⟩,34,true⟩,none⟩,⟨⟨⟨158589449650,3131031158784⟩,32,true⟩,some 2⟩,⟨⟨⟨122368402,2415919104⟩,28,true⟩,none⟩]⟩
private theorem lookup99 : bookGet 99=some n99 := by rfl
private def n95 : Node := ⟨⟨⟨461746,497664⟩,21233694⟩,11,[],[⟨⟨⟨820882,884736⟩,15,false⟩,none⟩,⟨⟨⟨573838747282,618475290624⟩,36,true⟩,none⟩,⟨⟨⟨290833890706,313456656384⟩,16,false⟩,none⟩,⟨⟨⟨64629753490,69657034752⟩,17,true⟩,none⟩,⟨⟨⟨25532742034,27518828544⟩,22,false⟩,none⟩,⟨⟨⟨9804572949394,10567230160896⟩,29,true⟩,none⟩,⟨⟨⟨15130513810,16307453952⟩,26,true⟩,none⟩,⟨⟨⟨35024338,37748736⟩,22,true⟩,none⟩]⟩
private theorem lookup95 : bookGet 95=some n95 := by rfl
private def e1823 : Edge := ⟨⟨⟨6616978354,195689447424⟩,28,false⟩,some 2⟩
private def d99 : Claim := ⟨⟨37810,746496⟩,97926780756272336052018493⟩
private theorem via1823 (u c : ℕ)
    (hit : Used 99 (8864+262144*u) c) : Used 1823 u c := by
  apply Terminal.via lookup1823 (show e1823 ∈ n1823.edges by simp [e1823,n1823])
    (k:=2) (d:=d99) (j:=99) (by rfl) (by rfl) (by simp [n1823]) (by rfl)
  exact hit
private def e99 : Edge := ⟨⟨⟨66904916914,1320903770112⟩,26,false⟩,some 1⟩
private def d95 : Claim := ⟨⟨461746,497664⟩,21233694⟩
private theorem via99 (u c : ℕ)
    (hit : Used 95 (134437+2654208*u) c) : Used 99 u c := by
  apply Terminal.via lookup99 (show e99 ∈ n99.edges by simp [e99,n99])
    (k:=1) (d:=d95) (j:=95) (by rfl) (by rfl) (by simp [n99]) (by rfl)
  exact hit
private def target : Edge := ⟨⟨⟨820882,884736⟩,15,false⟩,none⟩
private def donor : Edge := ⟨⟨⟨23494730770,463856467968⟩,34,true⟩,none⟩
private theorem caller_used (t : ℕ) : Used 1823 t (caller t) := by
  apply via1823
  apply via99
  have h := Terminal.primitive (header:=header) lookup95
    (show target ∈ n95.edges by simp [target,n95]) (show target.prior=none by rfl)
    (u:=(134437+2654208*(8864+262144*t)))
  convert h using 1 <;> dsimp [caller,target,value] <;> ring
private theorem helper_used (t : ℕ) : Used 1823 t (helper t) := by
  apply via1823
  have h := Terminal.primitive (header:=header) lookup99
    (show donor ∈ n99.edges by simp [donor,n99]) (show donor.prior=none by rfl)
    (u:=8864+262144*t)
  convert h using 1 <;> dsimp [helper,donor,value] <;> ring


open ThreeHeightSixGateCertificates (Form)
open AffineHelperChain (Chain)
open Row314CommonRank (Guard Below parent)
open Row314BatchSiblingCircuits (Bounds stock)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314OwnTwoLift (OwnOne)
open ThreeLowPairRank (Q)
open private oneLower from Collatz.Community.Ledger.Row314BatchSiblingCircuits

private def callerForm : Form := ⟨20815214085670546,615585774066204672⟩
private def helperForm : Form := ⟨4111647226799122,121597189939003392⟩
private def circuit : Chain := ⟨callerForm,43,[⟨helperForm,false,47,47⟩],43⟩
private theorem verified : circuit.Valid ∧ circuit.Small ∧
    Bounds n1823.claim callerForm ∧ Bounds n1823.claim helperForm := by decide +kernel

private theorem qualifies {extra : ℕ → Prop}
    (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    {h z : ℕ} (guard : Guard h)
    (res : Row314CostedPointed.Residual Row314FootRank.high fee Shield Keep extra h)
    (five : h%8=7)
    (selected : Row314CompFiveLocate.pick (h/8)=some ⟨1823,n1823.claim,z⟩)
    {f : Form} (used : Row314CompFiveGraph.Used 1823 z (value f z))
    (bounds : Bounds n1823.claim f) :
    Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra (value f z) := by
  obtain ⟨chosen,hit,_,address,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [selected] at hit
  cases Option.some.inj hit
  have same : value n1823.claim.form z=parent h := address.trans (by unfold parent; omega)
  obtain ⟨one,flat,ca,sa,cc,sc⟩ := bounds
  have phase : value f z%147456=f.constant%147456 := by
    unfold value
    simp [Nat.add_mod,Nat.mul_mod,flat]
  have own : OwnOne (value f z) := by
    obtain ⟨row,safe⟩ := one
    constructor <;> omega
  have cap : value f z≤n1823.claim.fee*parent h := by
    rw [←same]
    change f.constant+f.slope*z≤n1823.claim.fee*(n1823.claim.form.constant+n1823.claim.form.slope*z)
    calc
      _ ≤ n1823.claim.fee*n1823.claim.form.constant +
          (n1823.claim.fee*n1823.claim.form.slope)*z :=
        Nat.add_le_add cc (Nat.mul_le_mul_right z sc)
      _ = _ := by ring
  have large : 2^35*parent h≤value f z := by
    rw [←same]
    change 2^35*(n1823.claim.form.constant+n1823.claim.form.slope*z)≤f.constant+f.slope*z
    calc
      _ = 2^35*n1823.claim.form.constant+(2^35*n1823.claim.form.slope)*z := by ring
      _ ≤ _ := Nat.add_le_add ca (Nat.mul_le_mul_right z sa)
  have old : Row314BatchPointed.Residual h :=
    ⟨res.1,res.2.1,res.2.2.1,res.2.2.2.1,fun p => res.2.2.2.2 (inc h p)⟩
  have upper := Row314BatchSiblingCircuits.fiveUpper guard old five
  have lower := oneLower (value f z) own.1
  refine ⟨own,h,guard,res,five,⟨⟨1823,n1823.claim,z⟩,selected,used,cap⟩,?_⟩
  change stock (parent h)≤ stock (value f z)
  calc
    _ ≤ 2^65*parent h := upper
    _ = 2^30*(2^35*parent h) := by norm_num [← Nat.mul_assoc]
    _ ≤ 2^30*value f z := Nat.mul_le_mul_left _ large
    _ ≤ _ := lower

/-- The selected source and both recursive terminals share the original caller budget. -/
theorem selected1823_pay {extra P : ℕ → Prop}
    (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (h z : ℕ) (guard : Guard h)
    (res : Row314CostedPointed.Residual Row314FootRank.high
      Row314TwoFamilyIndependentPointed.fee Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep extra h)
    (five : h%8=7)
    (selected : Row314CompFiveLocate.pick (h/8)=some
      ⟨1823,⟨⟨50482,1492992⟩,12835850175134855936476767683307⟩,z⟩)
    (below : Below (Row314CostedPointed.weight Row314FootRank.high
      Row314TwoFamilyIndependentPointed.fee Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep extra) P
      (20815214085670546+615585774066204672*z)) :
    Q P (20815214085670546+615585774066204672*z) := by
  classical
  let W := Row314CostedPointed.weight Row314FootRank.high fee Shield Keep extra
  have callerMark := qualifies inc guard res five selected (f := callerForm) (caller_used z) verified.2.2.1
  have helperMark := qualifies inc guard res five selected (f := helperForm) (helper_used z) verified.2.2.2
  have cl : W (value callerForm z)=value callerForm z :=
    Row314CostlyTerminalLift.at_discount callerMark
  have hl : W (value helperForm z)=value helperForm z :=
    Row314CostlyTerminalLift.at_discount helperMark
  refine AffineHelperChain.Chain.pay (C := circuit) (W := W) inv verified.1 z ?_ below
  intro g member
  have same : g=⟨helperForm,false,47,47⟩ := by simpa [circuit] using member
  subst g
  have facts := AffineHelperChain.Chain.small_values verified.2.1 z
    ⟨helperForm,false,47,47⟩ (by simp [circuit])
  exact ⟨facts.1,facts.2.2,hl.trans_lt (facts.2.1.trans_eq cl.symm)⟩

#print axioms selected1823_pay
end CollatzConjecture.Row314CrossBranch1823Payment
