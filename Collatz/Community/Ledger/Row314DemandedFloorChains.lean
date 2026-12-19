import Collatz.Community.Ledger.Row314TransferComponents
import Collatz.Community.Ledger.AffineHelperChain

namespace CollatzConjecture.Row314DemandedFloorChains

open ThreeHeightSixGateCertificates (Form value)
open Row314Cell28FloorCover (head increment Ready)
open AffineHelperChain (Chain)
open Row314TariffBottom (parent)
open private live member from Collatz.Community.Ledger.Row314Cell28FloorCover
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

/-- A tested affine form stays in one registered unit-price progression. -/
def Ticket (f : Form) : Prop := Ready f ∧ ∃ i : Fin 13,
    head i ≤ f.constant ∧ (f.constant-head i)%increment i=0 ∧ f.slope%increment i=0

instance (f : Form) : Decidable (Ticket f) := by unfold Ticket; infer_instance

theorem donor {f : Form} (ticket : Ticket f) (z : ℕ) : Row314DirectSupport.Donors (value f z) := by
  obtain ⟨_,i,le,modc,mods⟩ := ticket
  obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero modc
  obtain ⟨s,hs⟩ := Nat.dvd_of_mod_eq_zero mods
  have eq : value f z=head i+increment i*(a+s*z) := by
    unfold value
    rw [hs,Nat.mul_add,←Nat.mul_assoc]
    omega
  exact eq ▸ member i _

def Registered (C : Chain) : Prop := Ready C.caller ∧ C.hops.all (fun h => decide (Ticket h.form))=true

instance (C : Chain) : Decidable (Registered C) := by unfold Registered; infer_instance

theorem pay {C : Chain} (geometry : C.Valid) (size : C.Small) (reg : Registered C)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L z : ℕ)
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight E L) P (value C.caller z)) :
    ThreeLowPairRank.Q P (value C.caller z) := by
  apply C.pay_small inv geometry size z _ below
  intro h hm
  have ticket : Ticket h.form := of_decide_eq_true (List.all_eq_true.mp reg.2 h hm)
  rw [Row314MiddleThreeFloorCuts.direct_key L (live ticket.1 z) (donor ticket z)]
  exact ((C.small_values size z h hm).2.1).trans_le
    (Row314MiddleThreeFloorCuts.caller_lower L (live reg.1 z) (mod_val C.caller z _ _ reg.1.2.1 reg.1.2.2))


/-- A certificate can use any finite number of registered Floor helpers. -/
def Covered (h : ℕ) : Prop := ∃ (C : Chain) (z : ℕ),
  parent h=value C.caller z ∧ C.Valid ∧ C.Small ∧ Registered C

theorem covered_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (hit : Covered h) : Row314TariffBottom.Goal (Row314BuyerFootprints.weight L) P h := by
  obtain ⟨C,z,eq,geometry,size,reg⟩ := hit
  intro below
  rw [eq] at below ⊢
  exact pay geometry size reg inv _ L z below

private theorem off_cover {h : ℕ} (off : ∀ i : Fin 10, ∀ u, parent h ≠ TwoHelperCatalog.B i u) :
    ¬Row314Cell28FloorCover.Covered h := by
  rintro ⟨c,v,z,eq⟩
  apply off 4 (c.param z)
  rw [eq]
  unfold Row314Cell28FloorCover.Cover.param Row314Cell28FloorCover.Cover.b TwoHelperCatalog.B value
  dsimp
  ring

namespace Ray101

def chain : Chain := ⟨⟨34514528067813682, 2^601*3^8⟩, 601, [⟨⟨50456678194, 2^298*3^199⟩, false, 298, 298⟩, ⟨⟨3593431470898, 2^247*3^212⟩, true, 247, 125⟩, ⟨⟨972687725362, 2^585*3^18⟩, true, 463, 241⟩], 257⟩
abbrev ix (z : ℕ) := 119842111346575+189062303107140241672221583289428529943004581456546031256052137084030368720000627420336652417652416627256016208727392207122879070873449012465595734629317470491725095917481277672914944*z
abbrev gateIndex (z : ℕ) := 156775+247330401473104534060502521019647190035131349101211839914063056092897225106531867170316401061243044989597671426016139339351365034306751209967546155101893167916606772148699136*z
abbrev buyer (z : ℕ) := 2102194+1119744*gateIndex z

theorem source_eq (z : ℕ) : parent (ix z)=value chain.caller z := by
  change 82+288*ix z = 34514528067813682+54449943294856389601599815987355416623585319459485257001743015480200746191360180697056955896283895988649732668113488955651389172411553315590091571573243431501616827624234607969799503872*z
  unfold ix; omega

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L z : ℕ) :
    Row314TariffBottom.Goal (Row314BuyerFootprints.weight L) P (ix z) := by
  intro below
  change TriplingAgreementBelowWith (Row314BuyerFootprints.weight L) P (parent (ix z)) at below
  rw [source_eq] at below ⊢
  exact pay (C:=chain) (by decide +kernel) (by decide +kernel) (by decide +kernel) inv _ L z below

private theorem edge (z : ℕ) : Row314CarrySix.Edge (buyer z) (parent (ix z)) := by
  let gs := Row314FootRank.b243_213
  refine ⟨⟨2102194,1119744⟩,gs,.b243_213,gs[9]'(by decide),List.getElem_mem (by decide),gateIndex z,rfl,?_⟩
  change parent (ix z)=413307928882+220150628352*gateIndex z
  unfold parent ix gateIndex; omega

private theorem cheap (z : ℕ) : Row314TwoFamilyIndependentFootprints.CheapSix (buyer z) := by
  apply Or.inl
  constructor
  · unfold buyer gateIndex; omega
  let rs := Row314IndependentOwnOne.replace243_119
  refine ⟨rs,.breplace243_119,rs[0]'(by decide),List.getElem_mem (by decide),132279+208685026242931950613549002110327316592142075804147489927490703578382033683636262924954463395423819209973035265701117567577714247696321333410117068367222360429636964000464896*z,?_⟩
  change buyer z=1977778+1327104*_
  unfold buyer gateIndex; omega

theorem kept (L z : ℕ) : Row314BuyerFootprints.Kept L (parent (ix z)) := by
  have foot : Row314FootRank.Foot (parent (ix z)) := by
    let gs := Row314FootRank.b243_213
    refine ⟨gs,.of243_213,gs[9]'(by decide),List.getElem_mem (by decide),?_⟩
    change (parent (ix z))%220150628352=413307928882%220150628352
    unfold parent ix; omega
  have old : Row314MiddleFootprints.SixDonor (parent (ix z)) := ⟨_,Or.inl (cheap z),edge z⟩
  have newDonor : Row314BuyerFootprints.SixDonor (parent (ix z)) := ⟨_,Or.inl (cheap z),edge z⟩
  refine ⟨(Row314TwoFamilyIndependentFootprints.protected_five_iff _).2 (Or.inr (Or.inl foot)),?_⟩
  intro raised
  rcases raised.2.2.2.2 with allowed|clear
  · exact allowed (Or.inl old)
  · exact clear (Or.inl newDonor)

theorem explicit (L z : ℕ) : Row314BuyerFootprints.Explicit L (ix z) := by
  refine ⟨Or.inr ⟨by unfold ix; omega,kept L z⟩,by unfold ix; omega,?_,?_⟩
  · rintro ⟨t,eq⟩
    unfold ix at eq
    rcases eq with q|q|q|q|q|q <;> omega
  have odd : ix z%2=1 := by unfold ix; omega
  rintro (cheap|splice|inside|⟨v,eq,direct|virt⟩)
  · have := cheap_even cheap; omega
  · have := splice_even splice; omega
  · have := interior_even inside; omega
  · unfold ix at eq; rcases direct with first|second
    · cases first <;> omega
    · cases second <;> omega
  · unfold ix at eq; cases virt <;> omega

theorem separates (z : ℕ) : ∀ i : Fin 10, ∀ u, parent (ix z) ≠ TwoHelperCatalog.B i u := by
  have sep : ∀ i : Fin 10, RebookedCrossedCuts.separated 34514528067813682 54449943294856389601599815987355416623585319459485257001743015480200746191360180697056955896283895988649732668113488955651389172411553315590091571573243431501616827624234607969799503872
      (TwoHelperCatalog.baseB i) (TwoHelperCatalog.stepB i) := by decide +kernel
  intro i u eq
  apply TwoHelperLedgerCuts.different (sep i) z u
  exact (source_eq z).symm.trans eq

#print axioms explicit
#print axioms paid
#print axioms separates

theorem covered (z : ℕ) : Covered (ix z) := ⟨chain,z,source_eq z,by decide +kernel,
  by decide +kernel,by decide +kernel⟩

theorem outside_earlier (z : ℕ) : ¬Row314H2Port.Replayed (ix z) ∧
    ¬Row314Cell28FloorCover.Covered (ix z) ∧ ¬Row314TwoDonorCuts.Cut (ix z) := by
  refine ⟨?_,off_cover (separates z),?_⟩
  · rintro ⟨k,e,_⟩
    unfold ix at e; omega
  · rintro ⟨i,_,u,e⟩
    exact separates z i u e

theorem outside_book (z : ℕ) (i : Fin 46) (u : ℕ) :
    parent (ix z) ≠ TwoHelperBook.B i u ∧ parent (ix z) ≠ TwoHelperBook.D i u ∧
    parent (ix z) ≠ TwoHelperBook.E i u := by
  have sep : ∀ i : Fin 46, let r := TwoHelperBook.row i
      RebookedCrossedCuts.separated 34514528067813682 54449943294856389601599815987355416623585319459485257001743015480200746191360180697056955896283895988649732668113488955651389172411553315590091571573243431501616827624234607969799503872 r.b r.bs ∧
      RebookedCrossedCuts.separated 34514528067813682 54449943294856389601599815987355416623585319459485257001743015480200746191360180697056955896283895988649732668113488955651389172411553315590091571573243431501616827624234607969799503872 r.d r.ds ∧
      RebookedCrossedCuts.separated 34514528067813682 54449943294856389601599815987355416623585319459485257001743015480200746191360180697056955896283895988649732668113488955651389172411553315590091571573243431501616827624234607969799503872 r.e r.es := by decide +kernel
  rw [source_eq]
  exact ⟨TwoHelperLedgerCuts.different (sep i).1 z u,
    TwoHelperLedgerCuts.different (sep i).2.1 z u,TwoHelperLedgerCuts.different (sep i).2.2 z u⟩

#print axioms outside_earlier
#print axioms outside_book
#print axioms covered
end Ray101

namespace Ray188

def chain : Chain := ⟨⟨94029890459040179506, 2^530*3^8⟩, 187, [⟨⟨810292663090, 2^511*3^3⟩, true, 168, 183⟩, ⟨⟨5317453992754, 2^534*3^3⟩, false, 206, 273⟩, ⟨⟨5317453992754, 2^387*3^98⟩, false, 126, 387⟩], 530⟩
abbrev ix (z : ℕ) := 326492675205000623+80070999907763431715548890920485370486230693340871514295177021787940175691150260191957535648675205929255184176070232728144990868028694933429863465987566026620928*z
abbrev gateIndex (z : ℕ) := 720758514+176763092826391660980712243628690354219698670486325498632097733877191225005852425963696584985598824486147880942888243834497731853477811224879740489826304*z
abbrev buyer (z : ℕ) := 165815218+90699264*gateIndex z

theorem source_eq (z : ℕ) : parent (ix z)=value chain.caller z := by
  change 82+288*ix z = 94029890459040179506+23060447973435868334078080585099786700034439682170996117010982274926770599051274935283770266818459307625493042708227025705757369992264140827800678204419015666827264*z
  unfold ix; omega

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L z : ℕ) :
    Row314TariffBottom.Goal (Row314BuyerFootprints.weight L) P (ix z) := by
  intro below
  change TriplingAgreementBelowWith (Row314BuyerFootprints.weight L) P (parent (ix z)) at below
  rw [source_eq] at below ⊢
  exact pay (C:=chain) (by decide +kernel) (by decide +kernel) (by decide +kernel) inv _ L z below

private theorem edge (z : ℕ) : Row314CarrySix.Edge (buyer z) (parent (ix z)) := by
  let gs := Row314FootRank.b19683_16301
  refine ⟨⟨165815218,90699264⟩,gs,.b19683_16301,gs[10]'(by decide),List.getElem_mem (by decide),gateIndex z,rfl,?_⟩
  change parent (ix z)=238504600882+130459631616*gateIndex z
  unfold parent ix gateIndex; omega

private theorem cheap (z : ℕ) : Row314TwoFamilyIndependentFootprints.CheapSix (buyer z) := by
  apply Or.inl
  constructor
  · unfold buyer gateIndex; omega
  let rs := Row314IndependentOwnOne.replace729_32
  refine ⟨rs,.breplace729_32,rs[4]'(by decide),List.getElem_mem (by decide),54117926+13272201370627849819501339307188080757546725964288119467069929870242137458000920487378844765745321893161196672816731656625438141143813165051681259388928*z,?_⟩
  change buyer z=1261219762+1207959552*_
  unfold buyer gateIndex; omega

theorem kept (L z : ℕ) : Row314BuyerFootprints.Kept L (parent (ix z)) := by
  have foot : Row314FootRank.Foot (parent (ix z)) := by
    let gs := Row314FootRank.b19683_16301
    refine ⟨gs,.of19683_16301,gs[10]'(by decide),List.getElem_mem (by decide),?_⟩
    change (parent (ix z))%130459631616=238504600882%130459631616
    unfold parent ix; omega
  have old : Row314MiddleFootprints.SixDonor (parent (ix z)) := ⟨_,Or.inl (cheap z),edge z⟩
  have newDonor : Row314BuyerFootprints.SixDonor (parent (ix z)) := ⟨_,Or.inl (cheap z),edge z⟩
  refine ⟨(Row314TwoFamilyIndependentFootprints.protected_five_iff _).2 (Or.inr (Or.inl foot)),?_⟩
  intro raised
  rcases raised.2.2.2.2 with allowed|clear
  · exact allowed (Or.inl old)
  · exact clear (Or.inl newDonor)

theorem explicit (L z : ℕ) : Row314BuyerFootprints.Explicit L (ix z) := by
  refine ⟨Or.inr ⟨by unfold ix; omega,kept L z⟩,by unfold ix; omega,?_,?_⟩
  · rintro ⟨t,eq⟩
    unfold ix at eq
    rcases eq with q|q|q|q|q|q <;> omega
  have odd : ix z%2=1 := by unfold ix; omega
  rintro (cheap|splice|inside|⟨v,eq,direct|virt⟩)
  · have := cheap_even cheap; omega
  · have := splice_even splice; omega
  · have := interior_even inside; omega
  · unfold ix at eq; rcases direct with first|second
    · cases first <;> omega
    · cases second <;> omega
  · unfold ix at eq; cases virt <;> omega

theorem separates (z : ℕ) : ∀ i : Fin 10, ∀ u, parent (ix z) ≠ TwoHelperCatalog.B i u := by
  have sep : ∀ i : Fin 10, RebookedCrossedCuts.separated 94029890459040179506 23060447973435868334078080585099786700034439682170996117010982274926770599051274935283770266818459307625493042708227025705757369992264140827800678204419015666827264
      (TwoHelperCatalog.baseB i) (TwoHelperCatalog.stepB i) := by decide +kernel
  intro i u eq
  apply TwoHelperLedgerCuts.different (sep i) z u
  exact (source_eq z).symm.trans eq

#print axioms explicit
#print axioms paid
#print axioms separates

theorem covered (z : ℕ) : Covered (ix z) := ⟨chain,z,source_eq z,by decide +kernel,
  by decide +kernel,by decide +kernel⟩

theorem outside_earlier (z : ℕ) : ¬Row314H2Port.Replayed (ix z) ∧
    ¬Row314Cell28FloorCover.Covered (ix z) ∧ ¬Row314TwoDonorCuts.Cut (ix z) := by
  refine ⟨?_,off_cover (separates z),?_⟩
  · rintro ⟨k,e,_⟩
    unfold ix at e; omega
  · rintro ⟨i,_,u,e⟩
    exact separates z i u e

theorem outside_book (z : ℕ) (i : Fin 46) (u : ℕ) :
    parent (ix z) ≠ TwoHelperBook.B i u ∧ parent (ix z) ≠ TwoHelperBook.D i u ∧
    parent (ix z) ≠ TwoHelperBook.E i u := by
  have sep : ∀ i : Fin 46, let r := TwoHelperBook.row i
      RebookedCrossedCuts.separated 94029890459040179506 23060447973435868334078080585099786700034439682170996117010982274926770599051274935283770266818459307625493042708227025705757369992264140827800678204419015666827264 r.b r.bs ∧
      RebookedCrossedCuts.separated 94029890459040179506 23060447973435868334078080585099786700034439682170996117010982274926770599051274935283770266818459307625493042708227025705757369992264140827800678204419015666827264 r.d r.ds ∧
      RebookedCrossedCuts.separated 94029890459040179506 23060447973435868334078080585099786700034439682170996117010982274926770599051274935283770266818459307625493042708227025705757369992264140827800678204419015666827264 r.e r.es := by decide +kernel
  rw [source_eq]
  exact ⟨TwoHelperLedgerCuts.different (sep i).1 z u,
    TwoHelperLedgerCuts.different (sep i).2.1 z u,TwoHelperLedgerCuts.different (sep i).2.2 z u⟩

#print axioms outside_earlier
#print axioms outside_book
#print axioms covered
end Ray188

#print axioms covered_pay
end CollatzConjecture.Row314DemandedFloorChains
