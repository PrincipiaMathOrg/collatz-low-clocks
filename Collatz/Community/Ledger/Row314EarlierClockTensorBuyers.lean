import Collatz.Community.Ledger.Row314Shared54Source
import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient
import Collatz.Community.Ledger.Row314CofactorCharge

namespace CollatzConjecture.Row314EarlierClockTensorBuyers
open Row314DirectAffineCoupons
open Row314Shared54Coupons (carry_price)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

inductive Slot where | upperA | upperB | bothA | bothB

abbrev native : Form := (364545938020976434,519400496868360192)
abbrev offset (s : Slot) : ℕ := match s with
  | .upperA => 4216287604
  | .upperB => 6254719348
  | .bothA => 186085888843
  | .bothB => 23011349323
abbrev bits (s : Slot) : ℕ := match s with
  | .upperA => 20
  | .upperB => 20
  | .bothA => 25
  | .bothB => 25
abbrev width (s : Slot) := 2^(bits s)*19683
abbrev w (s : Slot) (k : ℕ) := offset s+width s*k
abbrev sourceIndex (v : ℕ) := 367976+524288*v
abbrev tubeIndex (v : ℕ) := 321148848+1162261467*sourceIndex v
abbrev buyer (v : ℕ) := 82+576*(14923+16384*tubeIndex v)
abbrev base : ℕ := 4036138705162619529490
abbrev degree (v : ℕ) := base+Row314CofactorCharge.stride 39 21*v
private theorem ticket {a m n h : ℕ} {d : Form} {sw : Bool}
    (wallet : ∀ k, stock (val d k)=2^30*val d k)
    (physical : valid (cut native a m) d n h (2^30) sw = true) (k : ℕ) :
    Bought (val native (a+m*k)) := by
  rw [←val_cut]; exact grant (fun j => (wallet j).le) physical k

private theorem carry0 (k : ℕ) : stock (15290575408018 + 39582418599936 * k) = 2^30 * (15290575408018 + 39582418599936 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (10630444978 + 27518828544 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace729_445,.breplace729_445,Row314IndependentOwnOne.replace729_445[12]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(280 + 729 * k),?_⟩
    change (10630444978 + 27518828544 * k) = 60798898 + 37748736 * (280 + 729 * k)
    omega
  have edge : Row314CarrySix.Edge (10630444978 + 27518828544 * k) (15290575408018 + 39582418599936 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b729_398,Row314FootRank.b729_398[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(3163 + 8192 * k),?_,?_⟩
    · change (10630444978 + 27518828544 * k) = 5194162 + 3359232 * (3163 + 8192 * k)
      omega
    · change (15290575408018 + 39582418599936 * k) = 7471156114 + 4831838208 * (3163 + 8192 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b729_398,.of729_398,by decide +kernel,Row314FootRank.b729_398[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (15290575408018 + 39582418599936 * k) % 4831838208 = 7471156114 % 4831838208
    omega
  · exact Or.inr ⟨(10630444978 + 27518828544 * k), Or.inl unit, edge⟩

private theorem bought0 (k : ℕ) : Bought (val native (w .upperA k)) := by
  apply ticket (a:=4216287604) (m:=20639121408) (d:=(305485797487148790539644413089467282,1495381495258030357016782942815387648)) (n:=63) (h:=117) (sw:=false)
  · intro v
    change stock (305485797487148790539644413089467282+1495381495258030357016782942815387648*v) = 2^30*(305485797487148790539644413089467282+1495381495258030357016782942815387648*v)
    rw [show 305485797487148790539644413089467282+1495381495258030357016782942815387648*v=15290575408018+39582418599936*(7717714285595542770949+37778931862957161709568*v) by omega]
    exact carry0 (7717714285595542770949+37778931862957161709568*v)
  · decide +kernel

private theorem carry1 (k : ℕ) : stock (3783242578834 + 7421703487488 * k) = 2^30 * (3783242578834 + 7421703487488 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (14027831218 + 27518828544 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace729_445,.breplace729_445,Row314IndependentOwnOne.replace729_445[12]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(370 + 729 * k),?_⟩
    change (14027831218 + 27518828544 * k) = 60798898 + 37748736 * (370 + 729 * k)
    omega
  have edge : Row314CarrySix.Edge (14027831218 + 27518828544 * k) (3783242578834 + 7421703487488 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b729_659,Row314FootRank.b729_659[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(4174 + 8192 * k),?_,?_⟩
    · change (14027831218 + 27518828544 * k) = 6396850 + 3359232 * (4174 + 8192 * k)
      omega
    · change (3783242578834 + 7421703487488 * k) = 1725201298 + 905969664 * (4174 + 8192 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b729_659,.of729_659,by decide +kernel,Row314FootRank.b729_659[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (3783242578834 + 7421703487488 * k) % 905969664 = 1725201298 % 905969664
    omega
  · exact Or.inr ⟨(14027831218 + 27518828544 * k), Or.inl unit, edge⟩

private theorem bought1 (k : ℕ) : Bought (val native (w .upperB k)) := by
  apply ticket (a:=6254719348) (m:=20639121408) (d:=(84970836941026145578345974543448978,280384030360880691940646801777885184)) (n:=63) (h:=113) (sw:=false)
  · intro v
    change stock (84970836941026145578345974543448978+280384030360880691940646801777885184*v) = 2^30*(84970836941026145578345974543448978+280384030360880691940646801777885184*v)
    rw [show 84970836941026145578345974543448978+280384030360880691940646801777885184*v=3783242578834+7421703487488*(11448966815270324174363+37778931862957161709568*v) by omega]
    exact carry1 (11448966815270324174363+37778931862957161709568*v)
  · decide +kernel

private theorem carry2 (k : ℕ) : stock (15290575408018 + 39582418599936 * k) = 2^30 * (15290575408018 + 39582418599936 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (10630444978 + 27518828544 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace729_445,.breplace729_445,Row314IndependentOwnOne.replace729_445[12]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(280 + 729 * k),?_⟩
    change (10630444978 + 27518828544 * k) = 60798898 + 37748736 * (280 + 729 * k)
    omega
  have edge : Row314CarrySix.Edge (10630444978 + 27518828544 * k) (15290575408018 + 39582418599936 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b729_398,Row314FootRank.b729_398[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(3163 + 8192 * k),?_,?_⟩
    · change (10630444978 + 27518828544 * k) = 5194162 + 3359232 * (3163 + 8192 * k)
      omega
    · change (15290575408018 + 39582418599936 * k) = 7471156114 + 4831838208 * (3163 + 8192 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b729_398,.of729_398,by decide +kernel,Row314FootRank.b729_398[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (15290575408018 + 39582418599936 * k) % 4831838208 = 7471156114 % 4831838208
    omega
  · exact Or.inr ⟨(10630444978 + 27518828544 * k), Or.inl unit, edge⟩

private theorem bought2 (k : ℕ) : Bought (val native (w .bothA k)) := by
  apply ticket (a:=186085888843) (m:=660451885056) (d:=(13482618237695601216306736418968882066,47852207848256971424537054170092404736)) (n:=68) (h:=122) (sw:=false)
  · intro v
    change stock (13482618237695601216306736418968882066+47852207848256971424537054170092404736*v) = 2^30*(13482618237695601216306736418968882066+47852207848256971424537054170092404736*v)
    rw [show 13482618237695601216306736418968882066+47852207848256971424537054170092404736*v=15290575408018+39582418599936*(340621384811422336505093+1208925819614629174706176*v) by omega]
    exact carry2 (340621384811422336505093+1208925819614629174706176*v)
  · decide +kernel

private theorem carry3 (k : ℕ) : stock (3783242578834 + 7421703487488 * k) = 2^30 * (3783242578834 + 7421703487488 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (14027831218 + 27518828544 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace729_445,.breplace729_445,Row314IndependentOwnOne.replace729_445[12]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(370 + 729 * k),?_⟩
    change (14027831218 + 27518828544 * k) = 60798898 + 37748736 * (370 + 729 * k)
    omega
  have edge : Row314CarrySix.Edge (14027831218 + 27518828544 * k) (3783242578834 + 7421703487488 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b729_659,Row314FootRank.b729_659[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(4174 + 8192 * k),?_,?_⟩
    · change (14027831218 + 27518828544 * k) = 6396850 + 3359232 * (4174 + 8192 * k)
      omega
    · change (3783242578834 + 7421703487488 * k) = 1725201298 + 905969664 * (4174 + 8192 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b729_659,.of729_659,by decide +kernel,Row314FootRank.b729_659[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (3783242578834 + 7421703487488 * k) % 905969664 = 1725201298 % 905969664
    omega
  · exact Or.inr ⟨(14027831218 + 27518828544 * k), Or.inl unit, edge⟩

private theorem bought3 (k : ℕ) : Bought (val native (w .bothB k)) := by
  apply ticket (a:=23011349323) (m:=660451885056) (d:=(312610926593065439884501311422757778,8972288971548182142100697656892325888)) (n:=68) (h:=118) (sw:=false)
  · intro v
    change stock (312610926593065439884501311422757778+8972288971548182142100697656892325888*v) = 2^30*(312610926593065439884501311422757778+8972288971548182142100697656892325888*v)
    rw [show 312610926593065439884501311422757778+8972288971548182142100697656892325888*v=3783242578834+7421703487488*(42121182437439824231963+1208925819614629174706176*v) by omega]
    exact carry3 (42121182437439824231963+1208925819614629174706176*v)
  · decide +kernel
theorem funded (s : Slot) (k : ℕ) : Bought (val native (w s k)) := by
  cases s
  · exact bought0 k
  · exact bought1 k
  · exact bought2 k
  · exact bought3 k

theorem original (s : Slot) (k : ℕ) {P : ℕ → Prop} (inv : ∀ u, P u ↔ P (shortcutStep u))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (w s k))) :
    ThreeLowPairRank.Q P (buyer (w s k)) := by
  apply Row314RunOneSourceOriginalClient.consume (tubeIndex (w s k)) _ inv prior
  intro h v at_source marked
  have hv : v=sourceIndex (w s k) := by dsimp [tubeIndex] at marked; omega
  subst v
  have hs : 273737926450+990677827584*sourceIndex (w s k)=val native (w s k) := by
    dsimp [sourceIndex,val,native]; omega
  rw [hs] at at_source
  apply Row314RunOneSourceOriginalClient.funded_of_witness at_source _ (funded s k)
  rw [←hs]; exact Row314RunOneSourceOriginalClient.selected_stock _

theorem selected_original (s : Slot) (v : ℕ) {P : ℕ → Prop} (inv : ∀ u, P u ↔ P (shortcutStep u))
    (read : Row314CofactorCharge.reading base 39 21 (offset s) (bits s) 9 (degree v))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (degree v)) :
    ThreeLowPairRank.Q P (degree v) := by
  obtain ⟨k,rt⟩ := (Row314CofactorCharge.decode base 39 21 v (offset s) (bits s) 9).mp read
  change v=w s k at rt
  subst v
  have h : degree (w s k)=buyer (w s k) := by
    dsimp [degree,base,Row314CofactorCharge.stride,buyer,tubeIndex,sourceIndex]; ring
  rw [h] at prior ⊢
  exact original s k inv prior

#print axioms funded
#print axioms original
#print axioms selected_original
end
end CollatzConjecture.Row314EarlierClockTensorBuyers
