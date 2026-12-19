import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

namespace CollatzConjecture.Row224HeightThreeChartFive
open TriplingNineStackedThree
open ThreeCompanionSevenRank (Cheap7)
open ThreeHeightSixGateCertificates (Form Gate value upper endpoint Safe connects)
open private endpoints_labels mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

abbrev cap : ℕ := 2^39

abbrev Buyer (P : ℕ → Prop) (B : ℕ) :=
  ∀ c, Cheap7 c → c%288=82 → 0<c → c%9=1 → c≤cap*B →
    (P c ↔ P (9*c-1))

private def gateValid (source : Form) (g : Gate) : Prop :=
  0<g.form.constant ∧ 2^g.clocks∣g.form.slope ∧ Safe g.form ∧
  g.form.constant%288=82 ∧ g.form.slope%288=0 ∧
  g.form.constant≤cap*source.constant ∧ g.form.slope≤cap*source.slope

private instance (source : Form) (g : Gate) : Decidable (gateValid source g) := by
  unfold gateValid
  infer_instance

private theorem gate_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {g : Gate} (ok : gateValid source g) (k : ℕ)
    (buy : Buyer P (value source k)) :
    P (value g.entry k) ↔ P (value g.exit k) := by
  obtain ⟨pos,precise,safe,row,phase,base,stride⟩ := ok
  obtain ⟨cheap,_,unit⟩ := ThreeHeightSixGateCertificates.safe_at safe k
  have budget : value g.form k ≤ cap * value source k := calc
    _ ≤ cap * source.constant + (cap * source.slope) * k :=
      Nat.add_le_add base (Nat.mul_le_mul_right k stride)
    _ = _ := by unfold value; ring
  have paid := buy (value g.form k) cheap (mod_val _ _ _ _ row phase)
    (by unfold value; omega) unit budget
  obtain ⟨lo,hi⟩ := endpoints_labels inv (k:=k) pos precise
  have same := lo.symm.trans (paid.trans hi)
  cases h : g.backwards
  · simpa [ThreeHeightSixGateCertificates.Gate.entry,
      ThreeHeightSixGateCertificates.Gate.exit,h] using same
  · simpa [ThreeHeightSixGateCertificates.Gate.entry,
      ThreeHeightSixGateCertificates.Gate.exit,h] using same.symm

private theorem path_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {gs : List Gate} {x y : Form}
    (safe : gs.all (fun g => decide (gateValid source g)) = true)
    (path : connects x gs y = true) (k : ℕ) (buy : Buyer P (value source k)) :
    P (value x k) ↔ P (value y k) := by
  induction gs generalizing x with
  | nil =>
    have same : x=y := of_decide_eq_true path
    rw [same]
  | cons g gs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨entry,next⟩ := Bool.and_eq_true_iff.mp path
    have eq : x=g.entry := of_decide_eq_true entry
    rw [eq]
    exact (gate_sound inv (of_decide_eq_true first) k buy).trans (ih rest next)

private structure Leaf where
  seed : ℕ
  period : ℕ
  clocks : ℕ
  gates : List Gate

private def Leaf.source (l : Leaf) : Form := ⟨3124+5184*l.seed,5184*l.period⟩

private def Leaf.Valid (l : Leaf) : Prop :=
  0<l.period ∧ l.seed<l.period ∧ 2^l.clocks∣l.source.slope ∧
  (l.gates.all fun g => decide (gateValid l.source g)) = true ∧
  connects (endpoint l.source l.clocks) l.gates (endpoint (upper l.source) l.clocks) = true

private instance (l : Leaf) : Decidable (l.Valid) := by
  unfold Leaf.Valid
  infer_instance

private def book : List Leaf := [
  ⟨1, 2, 7, [⟨⟨14770, 18432⟩, 11, false⟩, ⟨⟨15124402, 18874368⟩, 21, false⟩, ⟨⟨120995218, 150994944⟩, 24, false⟩, ⟨⟨11343250, 14155776⟩, 19, false⟩, ⟨⟨362984050, 452984832⟩, 24, true⟩, ⟨⟨408357298, 509607936⟩, 21, true⟩, ⟨⟨544476466, 679477248⟩, 23, false⟩, ⟨⟨2903874418, 3623878656⟩, 27, true⟩, ⟨⟨19601165746, 24461180928⟩, 25, true⟩, ⟨⟨17423258482, 21743271936⟩, 28, true⟩, ⟨⟨26134887826, 32614907904⟩, 27, true⟩, ⟨⟨3266860978, 4076863488⟩, 24, true⟩]⟩,
  ⟨2, 4, 8, [⟨⟨23986, 36864⟩, 12, false⟩, ⟨⟨24561586, 37748736⟩, 22, false⟩, ⟨⟨2652651442, 4076863488⟩, 24, false⟩, ⟨⟨63663634738, 97844723712⟩, 27, false⟩, ⟨⟨7073737138, 10871635968⟩, 27, false⟩, ⟨⟨2185714, 3359232⟩, 9, false⟩, ⟨⟨49123090, 75497472⟩, 23, false⟩]⟩,
  ⟨4, 24, 9, [⟨⟨42418, 221184⟩, 13, false⟩, ⟨⟨43435954, 226492416⟩, 23, false⟩, ⟨⟨347487634, 1811939328⟩, 26, false⟩, ⟨⟨231658354, 1207959552⟩, 27, false⟩, ⟨⟨3865330, 20155392⟩, 10, false⟩, ⟨⟨86871826, 452984832⟩, 24, false⟩]⟩,
  ⟨12, 24, 9, [⟨⟨116146, 221184⟩, 13, false⟩, ⟨⟨118933426, 226492416⟩, 23, false⟩, ⟨⟨12844810162, 24461180928⟩, 25, false⟩, ⟨⟨308275444018, 587068342272⟩, 28, false⟩, ⟨⟨34252827058, 65229815808⟩, 28, false⟩, ⟨⟨10583794, 20155392⟩, 10, false⟩, ⟨⟨237866770, 452984832⟩, 24, false⟩]⟩,
  ⟨20, 24, 9, [⟨⟨189874, 221184⟩, 13, false⟩, ⟨⟨194430898, 226492416⟩, 23, false⟩, ⟨⟨20998537138, 24461180928⟩, 25, false⟩, ⟨⟨503964891442, 587068342272⟩, 28, false⟩, ⟨⟨55996098994, 65229815808⟩, 28, false⟩, ⟨⟨17302258, 20155392⟩, 10, false⟩, ⟨⟨388861714, 452984832⟩, 24, false⟩]⟩,
  ⟨8, 48, 10, [⟨⟨79282, 442368⟩, 14, false⟩, ⟨⟨81184690, 452984832⟩, 24, false⟩, ⟨⟨649477522, 3623878656⟩, 27, false⟩]⟩,
  ⟨24, 48, 10, [⟨⟨226738, 442368⟩, 14, false⟩, ⟨⟨232179634, 452984832⟩, 24, false⟩, ⟨⟨1857437074, 3623878656⟩, 27, false⟩]⟩,
  ⟨40, 48, 10, [⟨⟨374194, 442368⟩, 14, false⟩, ⟨⟨383174578, 452984832⟩, 24, false⟩, ⟨⟨3065396626, 3623878656⟩, 27, false⟩]⟩,
  ⟨0, 144, 10, [⟨⟨9874, 2359296⟩, 18, false⟩, ⟨⟨10110898, 2415919104⟩, 28, false⟩, ⟨⟨25593202, 6115295232⟩, 23, false⟩, ⟨⟨22749490, 5435817984⟩, 26, true⟩, ⟨⟨121329586, 28991029248⟩, 30, false⟩, ⟨⟨727977394, 173946175488⟩, 31, false⟩, ⟨⟨545983282, 130459631616⟩, 29, false⟩, ⟨⟨15165874, 3623878656⟩, 27, true⟩]⟩,
  ⟨16, 144, 10, [⟨⟨17409970, 150994944⟩, 24, false⟩, ⟨⟨39172402, 339738624⟩, 22, false⟩, ⟨⟨8704882, 75497472⟩, 23, true⟩, ⟨⟨129106, 1119744⟩, 9, false⟩, ⟨⟨6685310386, 57982058496⟩, 31, true⟩, ⟨⟨26114482, 226492416⟩, 23, true⟩, ⟨⟨156682162, 1358954496⟩, 24, false⟩, ⟨⟨1253457298, 10871635968⟩, 27, false⟩]⟩,
  ⟨32, 144, 10, [⟨⟨68374450, 301989888⟩, 25, false⟩, ⟨⟨531679768498, 2348273369088⟩, 30, false⟩, ⟨⟨4037443242418, 17832200896512⟩, 25, false⟩, ⟨⟨29537764786, 130459631616⟩, 29, true⟩, ⟨⟨4375965106, 19327352832⟩, 31, false⟩, ⟨⟨25640434, 113246208⟩, 22, false⟩, ⟨⟨253522, 1119744⟩, 9, false⟩, ⟨⟨2769136498, 12230590464⟩, 24, false⟩, ⟨⟨2187959698, 9663676416⟩, 30, true⟩, ⟨⟨273494962, 1207959552⟩, 27, true⟩, ⟨⟨307677106, 1358954496⟩, 24, false⟩, ⟨⟨2461416850, 10871635968⟩, 27, false⟩]⟩,
  ⟨64, 144, 10, [⟨⟨6503206834, 14495514624⟩, 29, false⟩, ⟨⟨609675634, 1358954496⟩, 24, false⟩, ⟨⟨541933426, 1207959552⟩, 27, false⟩, ⟨⟨24691841938, 55037657088⟩, 23, false⟩, ⟨⟨71032298639122, 158329674399744⟩, 44, true⟩, ⟨⟨3160555768306, 7044820107264⟩, 30, true⟩, ⟨⟨10228651004045746, 22799473113563136⟩, 48, true⟩, ⟨⟨92057859036412210, 205195258022068224⟩, 48, true⟩, ⟨⟨3835744126517170, 8549802417586176⟩, 45, true⟩, ⟨⟨35516149319602, 79164837199872⟩, 43, true⟩, ⟨⟨34683739570, 77309411328⟩, 33, true⟩, ⟨⟨3086480242, 6879707136⟩, 20, true⟩, ⟨⟨4335467410, 9663676416⟩, 30, false⟩, ⟨⟨502354, 1119744⟩, 9, false⟩, ⟨⟨26012663218, 57982058496⟩, 31, true⟩, ⟨⟨8670887794, 19327352832⟩, 31, true⟩, ⟨⟨609666994, 1358954496⟩, 24, false⟩, ⟨⟨4877335954, 10871635968⟩, 27, false⟩]⟩,
  ⟨96, 288, 11, [⟨⟨890290, 2654208⟩, 15, false⟩, ⟨⟨911656882, 2717908992⟩, 25, false⟩, ⟨⟨7293255058, 21743271936⟩, 28, false⟩]⟩,
  ⟨128, 288, 11, [⟨⟨1185202, 2654208⟩, 15, false⟩, ⟨⟨1213646770, 2717908992⟩, 25, false⟩, ⟨⟨9709174162, 21743271936⟩, 28, false⟩]⟩,
  ⟨192, 288, 11, [⟨⟨1775026, 2654208⟩, 15, false⟩, ⟨⟨1817626546, 2717908992⟩, 25, false⟩, ⟨⟨14541012370, 21743271936⟩, 28, false⟩]⟩,
  ⟨224, 288, 11, [⟨⟨2069938, 2654208⟩, 15, false⟩, ⟨⟨2119616434, 2717908992⟩, 25, false⟩, ⟨⟨16956931474, 21743271936⟩, 28, false⟩]⟩,
  ⟨256, 288, 11, [⟨⟨2364850, 2654208⟩, 15, false⟩, ⟨⟨2421606322, 2717908992⟩, 25, false⟩, ⟨⟨19372850578, 21743271936⟩, 28, false⟩]⟩,
  ⟨48, 288, 11, [⟨⟨407715634, 2415919104⟩, 28, false⟩, ⟨⟨39140684722, 231928233984⟩, 33, false⟩, ⟨⟨114669874, 679477248⟩, 23, false⟩, ⟨⟨458672050, 2717908992⟩, 25, false⟩, ⟨⟨3669376402, 21743271936⟩, 28, false⟩]⟩,
  ⟨80, 288, 11, [⟨⟨42259474, 150994944⟩, 24, false⟩, ⟨⟨54768279250, 195689447424⟩, 28, true⟩, ⟨⟨126778258, 452984832⟩, 24, false⟩, ⟨⟨190167346, 679477248⟩, 23, false⟩, ⟨⟨760661938, 2717908992⟩, 25, false⟩, ⟨⟨6085295506, 21743271936⟩, 28, false⟩]⟩,
  ⟨240, 288, 11, [⟨⟨4541240242, 5435817984⟩, 26, false⟩, ⟨⟨653938595794, 782757789696⟩, 30, false⟩, ⟨⟨79826482, 95551488⟩, 17, false⟩, ⟨⟨45980054578, 55037657088⟩, 23, true⟩, ⟨⟨163484638930, 195689447424⟩, 28, true⟩, ⟨⟨7884082, 9437184⟩, 20, false⟩, ⟨⟨2270611378, 2717908992⟩, 25, false⟩, ⟨⟨18164891026, 21743271936⟩, 28, false⟩]⟩,
  ⟨272, 288, 11, [⟨⟨5145220018, 5435817984⟩, 26, false⟩, ⟨⟨740911683538, 782757789696⟩, 30, false⟩, ⟨⟨90443314, 95551488⟩, 17, false⟩, ⟨⟨4573528498, 4831838208⟩, 29, false⟩, ⟨⟨740911621042, 782757789696⟩, 30, true⟩, ⟨⟨428768146, 452984832⟩, 24, false⟩, ⟨⟨643152178, 679477248⟩, 23, false⟩, ⟨⟨2572601266, 2717908992⟩, 25, false⟩, ⟨⟨20580810130, 21743271936⟩, 28, false⟩]⟩,
  ⟨112, 288, 11, [⟨⟨7556650930, 19327352832⟩, 31, false⟩, ⟨⟨76511090098, 195689447424⟩, 28, false⟩, ⟨⟨11334975922, 28991029248⟩, 30, false⟩, ⟨⟨11607015344050, 29686813949952⟩, 40, false⟩, ⟨⟨92856122752402, 237494511599616⟩, 43, false⟩, ⟨⟨8705261507986, 22265110462464⟩, 38, false⟩, ⟨⟨278568368255602, 712483534798848⟩, 43, true⟩, ⟨⟨313389414287794, 801543976648704⟩, 40, true⟩, ⟨⟨835705104767794, 2137450604396544⟩, 43, true⟩, ⟨⟨1980930618708850, 5066549580791808⟩, 49, true⟩, ⟨⟨123808163669362, 316659348799488⟩, 45, true⟩, ⟨⟨2125307314, 5435817984⟩, 26, false⟩, ⟨⟨15476016794482, 39582418599936⟩, 42, false⟩, ⟨⟨371424403067698, 949978046398464⟩, 45, true⟩, ⟨⟨185712201534322, 474989023199232⟩, 44, true⟩, ⟨⟨4896708438898, 12524124635136⟩, 34, true⟩, ⟨⟨2901753148978, 7421703487488⟩, 38, true⟩, ⟨⟨4457092836840850, 11399736556781568⟩, 47, false⟩, ⟨⟨247616268713362, 633318697598976⟩, 46, true⟩, ⟨⟨30952033589170, 79164837199872⟩, 43, true⟩, ⟨⟨8301970, 21233664⟩, 18, false⟩, ⟨⟨56038258, 143327232⟩, 16, false⟩, ⟨⟨1513033138, 3869835264⟩, 16, true⟩, ⟨⟨597741490, 1528823808⟩, 21, true⟩]⟩
]

private def review (l : Leaf) : Prop := l.Valid ∧ l.period∣288

private instance (l : Leaf) : Decidable (review l) := by
  unfold review
  infer_instance

private theorem checked (l : Leaf) (h : l∈book) : review l := by
  have all : book.all (fun l => decide (review l)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all _ h)

private def accepts (q : ℕ) : Bool := book.any fun l => decide (q%l.period=l.seed)

private theorem periodic (q : ℕ) : accepts (q%288)=accepts q := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    obtain ⟨l,h,hit⟩ := List.any_eq_true.mp yes
    exact List.any_eq_true.mpr ⟨l,h,by simpa only [Nat.mod_mod_of_dvd _ (checked l h).2] using hit⟩
  · intro yes
    obtain ⟨l,h,hit⟩ := List.any_eq_true.mp yes
    exact List.any_eq_true.mpr ⟨l,h,by simpa only [Nat.mod_mod_of_dvd _ (checked l h).2] using hit⟩

private theorem coverage (q : ℕ) : accepts q = true := by
  have all : (List.range 288).all accepts = true := by decide +kernel
  rw [←periodic]
  exact List.all_eq_true.mp all _ (List.mem_range.mpr (Nat.mod_lt _ (by decide)))

/-- Every row-224 height-three caller with index 5 modulo 9 is paid entirely by
cheap row-314 gates. The coefficient k ranges over all natural numbers. -/
theorem pay_all {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (buy : Buyer P (3124+5184*k)) :
    P (3124+5184*k) ↔ P (9*(3124+5184*k)-1) := by
  obtain ⟨l,h,yes⟩ := List.any_eq_true.mp (coverage k)
  have phase : k%l.period=l.seed := of_decide_eq_true yes
  have eq : k=l.seed+l.period*(k/l.period) := by
    rw [←phase,Nat.mod_add_div]
  have form : value l.source (k/l.period) = 3124+5184*k := by
    unfold value Leaf.source
    dsimp only
    conv_rhs => rw [eq]
    ring
  rw [←form] at buy ⊢
  obtain ⟨_,_,precise,safe,path⟩ := (checked l h).1
  have src : 0<l.source.constant := by
    change 0<3124+5184*l.seed
    omega
  obtain ⟨lo,hi⟩ := endpoints_labels inv (k:=k/l.period) src precise
  exact lo.trans ((path_sound inv safe path _ buy).trans hi.symm)

#print axioms pay_all
end CollatzConjecture.Row224HeightThreeChartFive
