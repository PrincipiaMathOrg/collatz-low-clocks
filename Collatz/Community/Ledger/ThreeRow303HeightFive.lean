import Collatz.Community.Ledger.ThreeHeightSixFullRank

/-! # Row 303 height 5: 146 dyadic leaves at a `K`-lift of `ThreeHeightSixRank`

Row 303 height 5 is `B = 523 + 576 k` (`2^5 ∥ 3B − 1`). The 146 leaves of findings n-7b128aac51
(139 gated, 7 gate-free) cover every `k` except 11 residues mod `2^15`. Each gate is a `Cheap7`
helper outside heights 5 and 6 and at most `2^34 B`. The rank `W` lifts all of row 303 height 5
(and everything `ThreeHeightSixRank` already lifted) by `K = 2^108`; every lifted caller keeps its
earlier payment through `earlier_below5`, including the height-six leaves whose gates lie in
height 5. The criterion is `ThreeHeightSixRank.residue_agreement_iff_remaining` with the row-303
clause restricted at height 5 to the 11 open cells.
-/

namespace CollatzConjecture.ThreeRow303HeightFive

open TriplingNineStackedThree
open ThreeHeightFourNineRank (Nine)
open ThreeCompanionSevenRank (Cheap7 K)
open ThreeHeightSixGateCertificates
open private endpoints_labels avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private full prior_below cheap7_imp_cheap w_cheap7_le from Collatz.Community.Ledger.ThreeCompanionSevenRank
open private full_mark full_nine full314_of_ns nine_full_mark nine_full314 nine_prior_below
  from Collatz.Community.Ledger.ThreeAllRowsDropRank
open private all_prior_below nc_mark nc_nine nc_seed from Collatz.Community.Ledger.ThreeDeepDropRank
open private nine_paid from Collatz.Community.Ledger.ThreeHeightFourNineRank
open private scale314 original_below selected_paid from Collatz.Community.Ledger.ThreeHeightFourTransferRank
open private seed_paid from Collatz.Community.Ledger.ThreeSharedEndpointRank
open private cap cap_bound off_price earlier_floor from Collatz.Community.Ledger.ThreeHeightSixFullRank

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-! ## Gates and leaves that also avoid height five -/

def Gate5Valid (source : Form) (g : Gate) : Prop :=
  g.Valid source ∧ Avoids g.form.constant g.form.slope 576 523

instance (source : Form) (g : Gate) : Decidable (Gate5Valid source g) := by
  unfold Gate5Valid
  infer_instance

private theorem gate5_sound {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {g : Gate} (ok : Gate5Valid source g) (k : ℕ)
    (buy : ∀ n, Cheap7 n → ¬Height6 n → n%576≠523 → 0<n → n%9=1 →
      n≤2^34*value source k → (P n ↔ P (9*n-1))) :
    P (value g.entry k) ↔ P (value g.exit k) := by
  obtain ⟨⟨pos,precise,safe,base,step⟩,avoid⟩ := ok
  obtain ⟨cheap,away,unit⟩ := safe_at safe k
  have off5 : value g.form k%576≠523 := avoids_at avoid k
  have bound : value g.form k≤2^34*value source k := calc
    _ ≤ 2^34*source.constant+(2^34*source.slope)*k :=
      Nat.add_le_add base (Nat.mul_le_mul_right k step)
    _ = _ := by unfold value;ring
  have pay := buy (value g.form k) cheap away off5 (by unfold value;omega) unit bound
  obtain ⟨low,high⟩ := endpoints_labels inv (k:=k) pos precise
  have same := low.symm.trans (pay.trans high)
  cases h : g.backwards
  · simpa [Gate.entry,Gate.exit,h] using same
  · simpa [Gate.entry,Gate.exit,h] using same.symm

private theorem connects5_sound {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {gs : List Gate} {x y : Form}
    (safe : gs.all (fun g => decide (Gate5Valid source g))=true) (path : connects x gs y=true)
    (k : ℕ) (buy : ∀ n, Cheap7 n → ¬Height6 n → n%576≠523 → 0<n → n%9=1 →
      n≤2^34*value source k → (P n ↔ P (9*n-1))) :
    P (value x k) ↔ P (value y k) := by
  induction gs generalizing x with
  | nil =>
    have same : x=y := of_decide_eq_true path
    rw [same]
  | cons g gs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨e,next⟩ := Bool.and_eq_true_iff.mp path
    have eq : x=g.entry := of_decide_eq_true e
    rw [eq]
    exact (gate5_sound inv (of_decide_eq_true first) k buy).trans (ih rest next)

structure Leaf5 where
  seed : ℕ
  period : ℕ
  clocks : ℕ
  gates : List Gate

def Leaf5.source (l : Leaf5) : Form := ⟨523+576*l.seed,576*l.period⟩

def Leaf5.Valid (l : Leaf5) : Prop :=
  2^l.clocks∣l.source.slope ∧
  (l.gates.all fun g => decide (Gate5Valid l.source g))=true ∧
  connects (endpoint l.source l.clocks) l.gates (endpoint (upper l.source) l.clocks)=true

instance (l : Leaf5) : Decidable (l.Valid) := by
  unfold Leaf5.Valid
  infer_instance

theorem Leaf5.sound {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {l : Leaf5} (valid : l.Valid) (k : ℕ)
    (buy : ∀ n, Cheap7 n → ¬Height6 n → n%576≠523 → 0<n → n%9=1 →
      n≤2^34*value l.source k → (P n ↔ P (9*n-1))) :
    P (value l.source k) ↔ P (9*value l.source k-1) := by
  obtain ⟨precise,checked,path⟩ := valid
  obtain ⟨left,right⟩ := endpoints_labels inv (k:=k)
    (show 0<l.source.constant by change 0<523+576*l.seed;omega) precise
  exact left.trans ((connects5_sound inv checked path k buy).trans right.symm)

/-! ## The 146 leaves (findings n-7b128aac51) and the 11 open cells -/

def leaves : List Leaf5 := [
  ⟨1, 8, 9, [⟨⟨2252116, 9437184⟩, 20, false⟩, ⟨⟨55348008724, 231928233984⟩, 33, true⟩, ⟨⟨36032212, 150994944⟩, 24, false⟩, ⟨⟨5188638484, 21743271936⟩, 28, true⟩]⟩,
  ⟨2, 16, 10, []⟩,
  ⟨3, 16, 10, [⟨⟨4611412, 18874368⟩, 21, false⟩, ⟨⟨3984259924, 16307453952⟩, 26, false⟩, ⟨⟨93381076, 382205952⟩, 19, true⟩, ⟨⟨1180525780, 4831838208⟩, 29, true⟩]⟩,
  ⟨6, 16, 10, [⟨⟨859924, 1990656⟩, 13, false⟩, ⟨⟨130442068, 301989888⟩, 25, false⟩, ⟨⟨4695914548, 10871635968⟩, 27, true⟩, ⟨⟨120916, 279936⟩, 7, true⟩]⟩,
  ⟨12, 16, 10, [⟨⟨29746, 36864⟩, 12, false⟩, ⟨⟨974687572, 1207959552⟩, 27, false⟩, ⟨⟨2924062642, 3623878656⟩, 27, true⟩, ⟨⟨1462033684, 1811939328⟩, 26, true⟩]⟩,
  ⟨7, 32, 11, [⟨⟨18226, 73728⟩, 13, false⟩, ⟨⟨62991730, 254803968⟩, 20, false⟩, ⟨⟨223970644, 905969664⟩, 25, true⟩]⟩,
  ⟨15, 32, 11, [⟨⟨7732, 15552⟩, 6, false⟩, ⟨⟨4691899, 9437184⟩, 20, true⟩, ⟨⟨439867, 884736⟩, 15, true⟩, ⟨⟨56303380, 113246208⟩, 22, true⟩]⟩,
  ⟨27, 32, 11, [⟨⟨131690836, 150994944⟩, 24, false⟩, ⟨⟨62501716, 71663616⟩, 15, true⟩, ⟨⟨1028827, 1179648⟩, 17, true⟩, ⟨⟨4115314, 4718592⟩, 19, true⟩]⟩,
  ⟨30, 32, 11, []⟩,
  ⟨31, 32, 11, [⟨⟨73522, 73728⟩, 13, false⟩, ⟨⟨127045972, 127401984⟩, 19, false⟩, ⟨⟨451719028, 452984832⟩, 24, true⟩]⟩,
  ⟨4, 64, 12, [⟨⟨724402, 9437184⟩, 20, true⟩, ⟨⟨352081684, 4586471424⟩, 21, false⟩, ⟨⟨64468, 839808⟩, 7, true⟩]⟩,
  ⟨5, 64, 12, [⟨⟨122644, 1327104⟩, 14, false⟩, ⟨⟨13618, 147456⟩, 14, false⟩, ⟨⟨3485908, 37748736⟩, 22, false⟩, ⟨⟨20913940, 226492416⟩, 23, false⟩]⟩,
  ⟨11, 64, 12, [⟨⟨82324, 442368⟩, 14, false⟩, ⟨⟨2222740, 11943936⟩, 14, false⟩, ⟨⟨878068, 4718592⟩, 19, false⟩]⟩,
  ⟨14, 64, 12, [⟨⟨13194676, 56623104⟩, 21, false⟩, ⟨⟨76951344916, 330225942528⟩, 24, false⟩, ⟨⟨2251891252, 9663676416⟩, 30, true⟩, ⟨⟨4398292, 18874368⟩, 21, true⟩]⟩,
  ⟨20, 64, 12, []⟩,
  ⟨21, 64, 12, [⟨⟨232550740, 679477248⟩, 23, false⟩, ⟨⟨3307388347, 9663676416⟩, 30, true⟩, ⟨⟨403732, 1179648⟩, 17, true⟩]⟩,
  ⟨24, 64, 12, [⟨⟨86068, 221184⟩, 13, false⟩, ⟨⟨470046484, 1207959552⟩, 27, true⟩, ⟨⟨7344946, 18874368⟩, 21, true⟩, ⟨⟨1836244, 4718592⟩, 19, true⟩]⟩,
  ⟨36, 64, 12, [⟨⟨8164180, 14155776⟩, 19, false⟩, ⟨⟨43541938, 75497472⟩, 23, false⟩, ⟨⟨18369298, 31850496⟩, 17, true⟩, ⟨⟨4082068, 7077888⟩, 18, true⟩]⟩,
  ⟨43, 64, 12, [⟨⟨25899220, 37748736⟩, 22, false⟩, ⟨⟨36876052, 53747712⟩, 13, true⟩, ⟨⟨3237364, 4718592⟩, 19, false⟩]⟩,
  ⟨45, 64, 12, [⟨⟨433247572, 603979776⟩, 26, false⟩, ⟨⟨162467803, 226492416⟩, 23, true⟩, ⟨⟨3465978868, 4831838208⟩, 29, true⟩, ⟨⟨91388116, 127401984⟩, 19, true⟩]⟩,
  ⟨56, 64, 12, [⟨⟨1048978, 1179648⟩, 17, false⟩, ⟨⟨127450900, 143327232⟩, 16, true⟩, ⟨⟨402806548, 452984832⟩, 24, false⟩]⟩,
  ⟨8, 128, 13, [⟨⟨164242, 2359296⟩, 18, false⟩, ⟨⟨19955476, 286654464⟩, 17, true⟩, ⟨⟨63067924, 905969664⟩, 25, false⟩]⟩,
  ⟨13, 128, 13, [⟨⟨16407892, 150994944⟩, 24, false⟩, ⟨⟨765526628116, 7044820107264⟩, 30, false⟩, ⟨⟨3544104754, 32614907904⟩, 27, true⟩, ⟨⟨1946836, 17915904⟩, 13, true⟩]⟩,
  ⟨16, 128, 13, [⟨⟨2494036, 18874368⟩, 21, false⟩, ⟨⟨159618322, 1207959552⟩, 27, true⟩, ⟨⟨263026, 1990656⟩, 13, false⟩, ⟨⟨65755, 497664⟩, 11, false⟩]⟩,
  ⟨23, 128, 13, []⟩,
  ⟨26, 128, 13, [⟨⟨7937812, 37748736⟩, 22, true⟩, ⟨⟨285781780, 1358954496⟩, 24, false⟩, ⟨⟨26164, 124416⟩, 9, true⟩]⟩,
  ⟨29, 128, 13, [⟨⟨141128020, 603979776⟩, 26, false⟩, ⟨⟨39692251, 169869312⟩, 21, false⟩, ⟨⟨12558907, 53747712⟩, 13, false⟩, ⟨⟨238154068, 1019215872⟩, 22, true⟩]⟩,
  ⟨32, 128, 13, [⟨⟨698889556, 2717908992⟩, 25, false⟩, ⟨⟨6290006068, 24461180928⟩, 25, true⟩, ⟨⟨227476, 884736⟩, 15, false⟩, ⟨⟨18425620, 71663616⟩, 15, true⟩]⟩,
  ⟨37, 128, 13, [⟨⟨786196, 2654208⟩, 15, false⟩, ⟨⟨262036, 884736⟩, 15, false⟩, ⟨⟨134162740, 452984832⟩, 24, true⟩, ⟨⟨50311090, 169869312⟩, 21, true⟩]⟩,
  ⟨42, 128, 13, [⟨⟨256279636, 764411904⟩, 20, false⟩, ⟨⟨6919550164, 20639121408⟩, 20, true⟩, ⟨⟨6327892, 18874368⟩, 21, true⟩, ⟨⟨98875, 294912⟩, 15, true⟩]⟩,
  ⟨52, 128, 13, [⟨⟨249655636, 603979776⟩, 26, false⟩, ⟨⟨8331220, 20155392⟩, 10, false⟩, ⟨⟨3291346, 7962624⟩, 15, true⟩, ⟨⟨7801714, 18874368⟩, 21, true⟩]⟩,
  ⟨61, 128, 13, [⟨⟨292122964, 603979776⟩, 26, false⟩, ⟨⟨328638331, 679477248⟩, 23, false⟩, ⟨⟨82159579, 169869312⟩, 21, false⟩, ⟨⟨492958036, 1019215872⟩, 22, true⟩]⟩,
  ⟨72, 128, 13, [⟨⟨86007124, 150994944⟩, 24, false⟩, ⟨⟨5224932820, 9172942848⟩, 22, true⟩, ⟨⟨3401650, 5971968⟩, 13, true⟩]⟩,
  ⟨74, 128, 13, [⟨⟨12725704756, 21743271936⟩, 28, false⟩, ⟨⟨1590712084, 2717908992⟩, 25, true⟩, ⟨⟨31457044, 53747712⟩, 13, true⟩, ⟨⟨172603, 294912⟩, 15, true⟩]⟩,
  ⟨101, 128, 13, [⟨⟨2113300, 2654208⟩, 15, false⟩, ⟨⟨234802, 294912⟩, 15, false⟩, ⟨⟨540981460, 679477248⟩, 23, false⟩, ⟨⟨360652564, 452984832⟩, 24, false⟩]⟩,
  ⟨106, 128, 13, [⟨⟨246331, 294912⟩, 15, true⟩]⟩,
  ⟨112, 128, 13, [⟨⟨2081170, 2359296⟩, 18, false⟩, ⟨⟨252862228, 286654464⟩, 17, true⟩, ⟨⟨260146, 294912⟩, 15, true⟩, ⟨⟨16649650, 18874368⟩, 21, true⟩]⟩,
  ⟨119, 128, 13, [⟨⟨35364628, 37748736⟩, 22, true⟩, ⟨⟨9946324, 10616832⟩, 17, false⟩, ⟨⟨4196116, 4478976⟩, 11, true⟩]⟩,
  ⟨125, 128, 13, [⟨⟨2610964, 2654208⟩, 15, false⟩, ⟨⟨870292, 884736⟩, 15, false⟩]⟩,
  ⟨10, 256, 14, [⟨⟨25147, 589824⟩, 16, true⟩]⟩,
  ⟨40, 256, 14, [⟨⟨6177101140, 38654705664⟩, 32, false⟩, ⟨⟨60791940876340, 380420285792256⟩, 31, true⟩, ⟨⟨651491092, 4076863488⟩, 24, true⟩, ⟨⟨1131067, 7077888⟩, 18, true⟩]⟩,
  ⟨48, 256, 14, [⟨⟨14425876, 75497472⟩, 23, false⟩]⟩,
  ⟨55, 256, 14, [⟨⟨128818, 589824⟩, 16, false⟩, ⟨⟨1030546, 4718592⟩, 19, true⟩, ⟨⟨9275284, 42467328⟩, 19, true⟩, ⟨⟨27825940, 127401984⟩, 19, true⟩]⟩,
  ⟨64, 256, 14, [⟨⟨76569940, 301989888⟩, 25, false⟩, ⟨⟨6977435860, 27518828544⟩, 22, true⟩, ⟨⟨7350731092, 28991029248⟩, 30, true⟩, ⟨⟨1794619, 7077888⟩, 18, true⟩]⟩,
  ⟨77, 256, 14, [⟨⟨367620436, 1207959552⟩, 27, false⟩, ⟨⟨100498242043, 330225942528⟩, 24, false⟩, ⟨⟨22332942676, 73383542784⟩, 25, true⟩, ⟨⟨174476116, 573308928⟩, 18, true⟩]⟩,
  ⟨80, 256, 14, [⟨⟨279604, 884736⟩, 15, false⟩, ⟨⟨1527011092, 4831838208⟩, 29, true⟩]⟩,
  ⟨104, 256, 14, [⟨⟨123755860, 301989888⟩, 25, false⟩, ⟨⟨20321975764, 49589822592⟩, 7, false⟩, ⟨⟨53462531890, 130459631616⟩, 29, true⟩, ⟨⟨4894642, 11943936⟩, 14, true⟩]⟩,
  ⟨116, 256, 14, [⟨⟨551645524, 1207959552⟩, 27, false⟩, ⟨⟨392724244, 859963392⟩, 17, true⟩, ⟨⟨68955634, 150994944⟩, 24, false⟩, ⟨⟨17238898, 37748736⟩, 22, true⟩]⟩,
  ⟨117, 256, 14, [⟨⟨278192980, 603979776⟩, 26, false⟩, ⟨⟨8902176148, 19327352832⟩, 31, true⟩, ⟨⟨2225518804, 4831838208⟩, 29, false⟩, ⟨⟨3481300, 7558272⟩, 7, true⟩]⟩,
  ⟨138, 256, 14, [⟨⟨2488774996, 4586471424⟩, 21, false⟩, ⟨⟨26546933170, 48922361856⟩, 26, false⟩, ⟨⟨368707348, 679477248⟩, 23, true⟩, ⟨⟨320059, 589824⟩, 16, true⟩]⟩,
  ⟨168, 256, 14, [⟨⟨9340084, 14155776⟩, 19, false⟩, ⟨⟨6808921588, 10319560704⟩, 19, false⟩, ⟨⟨44883028, 68024448⟩, 7, true⟩]⟩,
  ⟨174, 256, 14, [⟨⟨12896146, 18874368⟩, 21, false⟩, ⟨⟨4836052, 7077888⟩, 18, true⟩]⟩,
  ⟨176, 256, 14, [⟨⟨10747, 15552⟩, 6, false⟩, ⟨⟨14673268, 21233664⟩, 18, false⟩, ⟨⟨6677967412, 9663676416⟩, 30, true⟩, ⟨⟨13042900, 18874368⟩, 21, true⟩]⟩,
  ⟨181, 256, 14, [⟨⟨13412116, 18874368⟩, 21, false⟩, ⟨⟨362127124, 509607936⟩, 21, false⟩, ⟨⟨6866971732, 9663676416⟩, 30, false⟩, ⟨⟨34764044500, 48922361856⟩, 26, true⟩]⟩,
  ⟨183, 256, 14, []⟩,
  ⟨192, 256, 14, [⟨⟨5333716, 7077888⟩, 18, false⟩, ⟨⟨1265716, 1679616⟩, 8, true⟩, ⟨⟨1333396, 1769472⟩, 16, false⟩, ⟨⟨108005140, 143327232⟩, 16, true⟩]⟩,
  ⟨205, 256, 14, [⟨⟨34157908, 42467328⟩, 19, false⟩, ⟨⟨8744424850, 10871635968⟩, 27, true⟩, ⟨⟨34977699604, 43486543872⟩, 29, true⟩, ⟨⟨546526612, 679477248⟩, 23, true⟩]⟩,
  ⟨208, 256, 14, [⟨⟨3850642, 4718592⟩, 19, false⟩, ⟨⟨467853076, 573308928⟩, 18, true⟩, ⟨⟨481330, 589824⟩, 16, true⟩, ⟨⟨30805426, 37748736⟩, 22, true⟩]⟩,
  ⟨218, 256, 14, [⟨⟨653685076, 764411904⟩, 20, false⟩, ⟨⟨13945281652, 16307453952⟩, 26, true⟩, ⟨⟨980527636, 1146617856⟩, 19, true⟩, ⟨⟨64561492, 75497472⟩, 23, true⟩]⟩,
  ⟨221, 256, 14, [⟨⟨261774676, 301989888⟩, 25, false⟩, ⟨⟨5300937172, 6115295232⟩, 23, true⟩, ⟨⟨339259993876, 391378894848⟩, 29, false⟩, ⟨⟨31060180, 35831808⟩, 14, true⟩]⟩,
  ⟨224, 256, 14, [⟨⟨4775753044, 5435817984⟩, 26, false⟩, ⟨⟨42981777460, 48922361856⟩, 26, true⟩, ⟨⟨49746772, 56623104⟩, 21, false⟩, ⟨⟨265315762, 301989888⟩, 25, false⟩]⟩,
  ⟨232, 256, 14, [⟨⟨4293010, 4718592⟩, 19, false⟩, ⟨⟨521600788, 573308928⟩, 18, true⟩, ⟨⟨1648514836, 1811939328⟩, 26, false⟩]⟩,
  ⟨244, 256, 14, [⟨⟨365659570, 382205952⟩, 19, false⟩, ⟨⟨2311329556, 2415919104⟩, 28, true⟩, ⟨⟨15601552660, 16307453952⟩, 26, true⟩, ⟨⟨108344116, 113246208⟩, 22, true⟩]⟩,
  ⟨250, 256, 14, [⟨⟨578107, 589824⟩, 16, true⟩, ⟨⟨3996014356, 4076863488⟩, 24, false⟩, ⟨⟨2368008532, 2415919104⟩, 28, true⟩, ⟨⟨144532, 147456⟩, 14, true⟩]⟩,
  ⟨0, 512, 15, [⟨⟨16660, 9437184⟩, 20, false⟩, ⟨⟨3211732, 1811939328⟩, 26, true⟩, ⟨⟨133876, 75497472⟩, 23, false⟩, ⟨⟨602452, 339738624⟩, 22, true⟩]⟩,
  ⟨46, 512, 15, [⟨⟨13836052, 150994944⟩, 24, true⟩]⟩,
  ⟨53, 512, 15, [⟨⟨1117972, 10616832⟩, 17, false⟩]⟩,
  ⟨87, 512, 15, [⟨⟨87508756, 509607936⟩, 21, false⟩, ⟨⟨155571058, 905969664⟩, 25, false⟩, ⟨⟨1620532, 9437184⟩, 20, true⟩]⟩,
  ⟨96, 512, 15, [⟨⟨1786258, 9437184⟩, 20, false⟩, ⟨⟨223282, 1179648⟩, 17, true⟩, ⟨⟨385849108, 2038431744⟩, 23, true⟩, ⟨⟨2260756, 11943936⟩, 14, false⟩]⟩,
  ⟨128, 512, 15, [⟨⟨38018260, 150994944⟩, 24, false⟩, ⟨⟨1903060, 7558272⟩, 7, true⟩]⟩,
  ⟨186, 512, 15, [⟨⟨7570, 20736⟩, 8, true⟩]⟩,
  ⟨215, 512, 15, [⟨⟨63678898, 150994944⟩, 24, true⟩, ⟨⟨71638804, 169869312⟩, 21, true⟩, ⟨⟨2579017492, 6115295232⟩, 23, false⟩, ⟨⟨236116, 559872⟩, 8, true⟩]⟩,
  ⟨245, 512, 15, [⟨⟨2320684372, 4831838208⟩, 29, false⟩, ⟨⟨93987717364, 195689447424⟩, 28, true⟩, ⟨⟨435128212, 905969664⟩, 25, true⟩, ⟨⟨489519316, 1019215872⟩, 22, true⟩]⟩,
  ⟨256, 512, 15, [⟨⟨4735378, 9437184⟩, 20, false⟩, ⟨⟨575348500, 1146617856⟩, 19, true⟩, ⟨⟨591922, 1179648⟩, 17, true⟩]⟩,
  ⟨302, 512, 15, [⟨⟨535964500, 905969664⟩, 25, false⟩, ⟨⟨602959924, 1019215872⟩, 22, false⟩, ⟨⟨3215786203, 5435817984⟩, 26, true⟩, ⟨⟨16748884, 28311552⟩, 20, true⟩]⟩,
  ⟨309, 512, 15, [⟨⟨274188052, 452984832⟩, 24, false⟩, ⟨⟨52644110482, 86973087744⟩, 30, false⟩, ⟨⟨274187476, 452984832⟩, 24, false⟩, ⟨⟨115672852, 191102976⟩, 18, true⟩]⟩,
  ⟨343, 512, 15, [⟨⟨2377108, 3538944⟩, 17, false⟩, ⟨⟨202845268, 301989888⟩, 25, false⟩, ⟨⟨513451954, 764411904⟩, 20, false⟩, ⟨⟨77892565204, 115964116992⟩, 32, true⟩]⟩,
  ⟨349, 512, 15, [⟨⟨7255828, 10616832⟩, 17, false⟩, ⟨⟨185959252, 272097792⟩, 9, false⟩, ⟨⟨19813281364, 28991029248⟩, 30, true⟩, ⟨⟨2418580, 3538944⟩, 17, false⟩]⟩,
  ⟨352, 512, 15, [⟨⟨6504724, 9437184⟩, 20, false⟩, ⟨⟨26019028, 37748736⟩, 22, true⟩, ⟨⟨8232724, 11943936⟩, 14, false⟩]⟩,
  ⟨366, 512, 15, [⟨⟨845362, 1179648⟩, 17, false⟩, ⟨⟨1731298132, 2415919104⟩, 28, false⟩, ⟨⟨35058787156, 48922361856⟩, 26, true⟩, ⟨⟨31163367988, 43486543872⟩, 29, true⟩]⟩,
  ⟨442, 512, 15, [⟨⟨17938, 20736⟩, 8, true⟩, ⟨⟨8164180, 9437184⟩, 20, false⟩, ⟨⟨24492466, 28311552⟩, 20, false⟩, ⟨⟨195939892, 226492416⟩, 23, true⟩]⟩,
  ⟨501, 512, 15, [⟨⟨37005076, 37748736⟩, 22, false⟩, ⟨⟨18502516, 18874368⟩, 21, false⟩, ⟨⟨28419870484, 28991029248⟩, 30, true⟩, ⟨⟨29637460, 30233088⟩, 9, true⟩]⟩,
  ⟨58, 1024, 16, [⟨⟨135739, 2359296⟩, 18, true⟩, ⟨⟨48340, 839808⟩, 7, false⟩, ⟨⟨1222228, 21233664⟩, 18, true⟩, ⟨⟨343828, 5971968⟩, 13, true⟩]⟩,
  ⟨90, 1024, 16, []⟩,
  ⟨93, 1024, 16, [⟨⟨5193172, 56623104⟩, 21, false⟩, ⟨⟨221575348, 2415919104⟩, 28, true⟩, ⟨⟨221561812, 2415919104⟩, 28, false⟩, ⟨⟨315465940, 3439853568⟩, 19, true⟩]⟩,
  ⟨110, 1024, 16, [⟨⟨766612, 7077888⟩, 18, false⟩, ⟨⟨1177448788, 10871635968⟩, 27, false⟩, ⟨⟨36795250, 339738624⟩, 22, true⟩, ⟨⟨383284, 3538944⟩, 17, true⟩]⟩,
  ⟨122, 1024, 16, [⟨⟨4978, 41472⟩, 9, true⟩, ⟨⟨15300820, 127401984⟩, 19, false⟩, ⟨⟨290149012, 2415919104⟩, 28, false⟩, ⟨⟨283348, 2359296⟩, 18, true⟩]⟩,
  ⟨314, 1024, 16, [⟨⟨12754, 41472⟩, 9, true⟩, ⟨⟨5804884, 18874368⟩, 21, false⟩, ⟨⟨17414578, 56623104⟩, 21, false⟩, ⟨⟨139316788, 452984832⟩, 24, true⟩]⟩,
  ⟨346, 1024, 16, [⟨⟨799282, 2359296⟩, 18, false⟩, ⟨⟨6547592980, 19327352832⟩, 31, false⟩, ⟨⟨1198900, 3538944⟩, 17, true⟩]⟩,
  ⟨384, 1024, 16, [⟨⟨7094548, 18874368⟩, 21, false⟩]⟩,
  ⟨471, 1024, 16, [⟨⟨13933396, 30233088⟩, 9, false⟩, ⟨⟨76094920468, 165112971264⟩, 23, true⟩, ⟨⟨39143476, 84934656⟩, 20, true⟩]⟩,
  ⟨605, 1024, 16, [⟨⟨392626, 663552⟩, 13, false⟩, ⟨⟨993844, 1679616⟩, 8, false⟩, ⟨⟨2144280340, 3623878656⟩, 27, false⟩]⟩,
  ⟨826, 1024, 16, [⟨⟨33490, 41472⟩, 9, true⟩]⟩,
  ⟨896, 1024, 16, [⟨⟨16531858, 18874368⟩, 21, false⟩, ⟨⟨2008620820, 2293235712⟩, 20, true⟩, ⟨⟨2066482, 2359296⟩, 18, true⟩]⟩,
  ⟨1006, 1024, 16, [⟨⟨2319922, 2359296⟩, 18, false⟩, ⟨⟨4751197012, 4831838208⟩, 29, false⟩, ⟨⟨96211739476, 97844723712⟩, 27, true⟩, ⟨⟨85521547828, 86973087744⟩, 30, true⟩]⟩,
  ⟨238, 2048, 17, [⟨⟨317071540, 2717908992⟩, 25, false⟩, ⟨⟨71421652, 612220032⟩, 7, true⟩, ⟨⟨4403764, 37748736⟩, 22, true⟩]⟩,
  ⟨494, 2048, 17, [⟨⟨3502939924, 14495514624⟩, 29, true⟩, ⟨⟨10508827924, 43486543872⟩, 29, false⟩, ⟨⟨6841684, 28311552⟩, 20, true⟩]⟩,
  ⟨570, 2048, 17, [⟨⟨23122, 82944⟩, 10, true⟩]⟩,
  ⟨602, 2048, 17, [⟨⟨520948, 1769472⟩, 16, false⟩, ⟨⟨5690144980, 19327352832⟩, 31, true⟩, ⟨⟨66681172, 226492416⟩, 23, false⟩, ⟨⟨5933908, 20155392⟩, 10, true⟩]⟩,
  ⟨750, 2048, 17, [⟨⟨8313940, 22674816⟩, 7, false⟩, ⟨⟨31142107, 84934656⟩, 20, false⟩, ⟨⟨13840948, 37748736⟩, 22, true⟩]⟩,
  ⟨890, 2048, 17, [⟨⟨36082, 82944⟩, 10, true⟩, ⟨⟨110852308, 254803968⟩, 20, false⟩, ⟨⟨2052820, 4718592⟩, 19, true⟩]⟩,
  ⟨983, 2048, 17, [⟨⟨89659, 186624⟩, 8, false⟩, ⟨⟨72541972, 150994944⟩, 24, true⟩]⟩,
  ⟨1262, 2048, 17, [⟨⟨471373588, 764411904⟩, 20, false⟩, ⟨⟨837997426, 1358954496⟩, 24, false⟩, ⟨⟨744886612, 1207959552⟩, 27, true⟩]⟩,
  ⟨1594, 2048, 17, [⟨⟨3674683, 4718592⟩, 19, true⟩]⟩,
  ⟨1646, 2048, 17, [⟨⟨182135602, 226492416⟩, 23, false⟩, ⟨⟨3794491, 4718592⟩, 19, true⟩, ⟨⟨614709460, 764411904⟩, 20, false⟩, ⟨⟨30356020, 37748736⟩, 22, true⟩]⟩,
  ⟨1882, 2048, 17, []⟩,
  ⟨1914, 2048, 17, [⟨⟨564729778, 603979776⟩, 26, false⟩, ⟨⟨238245364, 254803968⟩, 20, true⟩, ⟨⟨70590772, 75497472⟩, 23, false⟩, ⟨⟨232660, 248832⟩, 10, true⟩]⟩,
  ⟨378, 4096, 18, [⟨⟨15346, 165888⟩, 11, true⟩, ⟨⟨1131736276, 12230590464⟩, 24, false⟩, ⟨⟨144861801364, 1565515579392⟩, 31, false⟩, ⟨⟨27944020, 301989888⟩, 25, true⟩]⟩,
  ⟨622, 4096, 18, [⟨⟨551110420, 3623878656⟩, 27, false⟩, ⟨⟨605467, 3981312⟩, 14, true⟩, ⟨⟨178559883028, 1174136684544⟩, 29, false⟩, ⟨⟨7265620, 47775744⟩, 16, true⟩]⟩,
  ⟨858, 4096, 18, [⟨⟨3958066, 18874368⟩, 21, false⟩, ⟨⟨71245234, 339738624⟩, 22, true⟩, ⟨⟨63328852, 301989888⟩, 25, false⟩]⟩,
  ⟨1402, 4096, 18, [⟨⟨3232315, 9437184⟩, 20, true⟩, ⟨⟨7272370, 21233664⟩, 18, false⟩, ⟨⟨77571892, 226492416⟩, 23, false⟩, ⟨⟨404020, 1179648⟩, 17, true⟩]⟩,
  ⟨1626, 4096, 18, [⟨⟨25301332, 63700992⟩, 18, false⟩, ⟨⟨119947060, 301989888⟩, 25, true⟩, ⟨⟨25908805972, 65229815808⟩, 28, false⟩, ⟨⟨479792692, 1207959552⟩, 27, true⟩]⟩,
  ⟨1774, 4096, 18, [⟨⟨3140627284, 7247757312⟩, 28, false⟩, ⟨⟨98144596, 226492416⟩, 23, true⟩]⟩,
  ⟨2007, 4096, 18, [⟨⟨592158484, 1207959552⟩, 27, true⟩, ⟨⟨111027988, 226492416⟩, 23, false⟩, ⟨⟨5854996, 11943936⟩, 14, true⟩]⟩,
  ⟨2670, 4096, 18, [⟨⟨110768050, 169869312⟩, 21, false⟩, ⟨⟨1575368020, 2415919104⟩, 28, true⟩, ⟨⟨40564, 62208⟩, 8, false⟩, ⟨⟨25205643028, 38654705664⟩, 32, true⟩]⟩,
  ⟨2906, 4096, 18, [⟨⟨2571861268, 3623878656⟩, 27, false⟩, ⟨⟨6697531, 9437184⟩, 20, false⟩, ⟨⟨406875412, 573308928⟩, 18, true⟩, ⟨⟨2825524, 3981312⟩, 14, true⟩]⟩,
  ⟨3450, 4096, 18, [⟨⟨23852692, 28311552⟩, 20, false⟩, ⟨⟨127213876, 150994944⟩, 24, false⟩, ⟨⟨419284, 497664⟩, 11, true⟩]⟩,
  ⟨3674, 4096, 18, [⟨⟨1828862164, 2038431744⟩, 23, false⟩, ⟨⟨1872754881364, 2087354105856⟩, 33, true⟩, ⟨⟨1053424631602, 1174136684544⟩, 29, false⟩, ⟨⟨4335080788, 4831838208⟩, 29, true⟩]⟩,
  ⟨3822, 4096, 18, [⟨⟨422784370, 452984832⟩, 24, true⟩, ⟨⟨5073412564, 5435817984⟩, 26, false⟩, ⟨⟨70464052, 75497472⟩, 23, true⟩]⟩,
  ⟨4055, 4096, 18, [⟨⟨567699508, 573308928⟩, 18, false⟩, ⟨⟨2018487124, 2038431744⟩, 23, true⟩, ⟨⟨14353692148, 14495514624⟩, 29, true⟩, ⟨⟨4435156, 4478976⟩, 11, true⟩]⟩,
  ⟨2426, 8192, 19, [⟨⟨5591611, 18874368⟩, 21, true⟩, ⟨⟨77297811796, 260919263232⟩, 30, false⟩, ⟨⟨3521881551700, 11888133931008⟩, 26, true⟩, ⟨⟨134197588, 452984832⟩, 24, true⟩]⟩,
  ⟨3566, 8192, 19, [⟨⟨3155773204, 7247757312⟩, 28, false⟩, ⟨⟨681647017906, 1565515579392⟩, 31, true⟩, ⟨⟨8415395956, 19327352832⟩, 31, true⟩, ⟨⟨41604436, 95551488⟩, 17, true⟩]⟩,
  ⟨6522, 8192, 19, [⟨⟨264178, 331776⟩, 12, true⟩, ⟨⟨171190036, 214990848⟩, 15, false⟩, ⟨⟨2493135170452, 3131031158784⟩, 32, false⟩, ⟨⟨480928852, 603979776⟩, 26, true⟩]⟩,
  ⟨7662, 8192, 19, [⟨⟨6779651860, 7247757312⟩, 28, false⟩, ⟨⟨1464404807602, 1565515579392⟩, 31, true⟩, ⟨⟨169682644, 181398528⟩, 10, false⟩, ⟨⟨5084737876, 5435817984⟩, 26, true⟩]⟩,
  ⟨1518, 16384, 20, [⟨⟨1343833876, 14495514624⟩, 29, false⟩, ⟨⟨290268123058, 3131031158784⟩, 32, true⟩, ⟨⟨3583557748, 38654705664⟩, 32, true⟩, ⟨⟨17716564, 191102976⟩, 18, true⟩]⟩,
  ⟨3706, 16384, 20, [⟨⟨8540731, 37748736⟩, 22, true⟩, ⟨⟨3202516, 14155776⟩, 19, false⟩, ⟨⟨25619284, 113246208⟩, 22, false⟩, ⟨⟨4269844, 18874368⟩, 21, true⟩]⟩,
  ⟨5754, 16384, 20, [⟨⟨100687924, 286654464⟩, 17, false⟩, ⟨⟨27155077300, 77309411328⟩, 33, true⟩, ⟨⟨212148532, 603979776⟩, 26, false⟩, ⟨⟨699220, 1990656⟩, 13, true⟩]⟩,
  ⟨6778, 16384, 20, [⟨⟨8339284, 20155392⟩, 10, false⟩, ⟨⟨93711124, 226492416⟩, 23, true⟩, ⟨⟨20241684244, 48922361856⟩, 26, false⟩, ⟨⟨823636, 1990656⟩, 13, true⟩]⟩,
  ⟨9710, 16384, 20, [⟨⟨8591591188, 14495514624⟩, 29, false⟩, ⟨⟨1855783702450, 3131031158784⟩, 32, true⟩, ⟨⟨215032276, 362797056⟩, 11, false⟩, ⟨⟨6443692372, 10871635968⟩, 27, true⟩]⟩,
  ⟨10874, 16384, 20, [⟨⟨25055794, 37748736⟩, 22, false⟩, ⟨⟨7216059250, 10871635968⟩, 27, false⟩, ⟨⟨6414274900, 9663676416⟩, 30, true⟩]⟩,
  ⟨13806, 16384, 20, [⟨⟨4071823282, 4831838208⟩, 29, false⟩, ⟨⟨1172685106324, 1391569403904⟩, 34, true⟩, ⟨⟨11873436976603, 14089640214528⟩, 31, false⟩, ⟨⟨65149174036, 77309411328⟩, 33, true⟩]⟩,
  ⟨1658, 32768, 21, [⟨⟨3822130, 75497472⟩, 23, false⟩, ⟨⟨68798260, 1358954496⟩, 24, false⟩, ⟨⟨59441699188, 1174136684544⟩, 29, true⟩, ⟨⟨201556, 3981312⟩, 14, true⟩]⟩,
  ⟨2682, 32768, 21, [⟨⟨1545364, 18874368⟩, 21, true⟩, ⟨⟨12361492, 150994944⟩, 24, false⟩, ⟨⟨445029652, 5435817984⟩, 26, true⟩, ⟨⟨3090484, 37748736⟩, 22, true⟩]⟩,
  ⟨7802, 32768, 21, [⟨⟨53933716, 226492416⟩, 23, false⟩, ⟨⟨287646004, 1207959552⟩, 27, false⟩, ⟨⟨948052, 3981312⟩, 14, true⟩]⟩,
  ⟨11898, 32768, 21, [⟨⟨481906, 1327104⟩, 14, true⟩, ⟨⟨2220644116, 6115295232⟩, 23, false⟩, ⟨⟨406612, 1119744⟩, 9, true⟩]⟩,
  ⟨13946, 32768, 21, [⟨⟨32133682, 75497472⟩, 23, false⟩, ⟨⟨24678663508, 57982058496⟩, 31, false⟩, ⟨⟨222107967604, 521838526464⟩, 31, false⟩, ⟨⟨9254498644, 21743271936⟩, 28, true⟩]⟩,
  ⟨14970, 32768, 21, [⟨⟨34492978, 75497472⟩, 23, false⟩, ⟨⟨44702865172, 97844723712⟩, 27, false⟩, ⟨⟨1818964, 3981312⟩, 14, true⟩]⟩,
  ⟨17018, 32768, 21, [⟨⟨117634708, 226492416⟩, 23, false⟩, ⟨⟨21438907732, 41278242816⟩, 21, false⟩, ⟨⟨120457840852, 231928233984⟩, 33, true⟩, ⟨⟨2067796, 3981312⟩, 14, true⟩]⟩,
  ⟨18042, 32768, 21, [⟨⟨41570866, 75497472⟩, 23, false⟩, ⟨⟨21284283826, 38654705664⟩, 32, true⟩, ⟨⟨665133364, 1207959552⟩, 27, false⟩, ⟨⟨2192212, 3981312⟩, 14, true⟩]⟩,
  ⟨19066, 32768, 21, [⟨⟨12651877234, 21743271936⟩, 28, false⟩, ⟨⟨11246113108, 19327352832⟩, 31, true⟩]⟩,
  ⟨24186, 32768, 21, [⟨⟨4513860820, 6115295232⟩, 23, true⟩, ⟨⟨423173908, 573308928⟩, 18, false⟩, ⟨⟨2938708, 3981312⟩, 14, true⟩]⟩,
  ⟨25210, 32768, 21, [⟨⟨58085938, 75497472⟩, 23, false⟩, ⟨⟨44609996116, 57982058496⟩, 31, false⟩, ⟨⟨929374516, 1207959552⟩, 27, false⟩, ⟨⟨3063124, 3981312⟩, 14, true⟩]⟩,
  ⟨28282, 32768, 21, [⟨⟨73309330, 84934656⟩, 20, false⟩, ⟨⟨3127864690, 3623878656⟩, 27, true⟩, ⟨⟨494837524, 573308928⟩, 18, false⟩, ⟨⟨3436372, 3981312⟩, 14, true⟩]⟩,
  ⟨30330, 32768, 21, [⟨⟨69882418, 75497472⟩, 23, false⟩, ⟨⟨13417425748, 14495514624⟩, 29, true⟩, ⟨⟨1118118196, 1207959552⟩, 27, false⟩, ⟨⟨3685204, 3981312⟩, 14, true⟩]⟩,
  ⟨31354, 32768, 21, [⟨⟨216725140, 226492416⟩, 23, false⟩, ⟨⟨13870408276, 14495514624⟩, 29, false⟩, ⟨⟨1155866932, 1207959552⟩, 27, false⟩, ⟨⟨3809620, 3981312⟩, 14, true⟩]⟩,
  ⟨32378, 32768, 21, [⟨⟨74601010, 75497472⟩, 23, false⟩, ⟨⟨14323393684, 14495514624⟩, 29, false⟩, ⟨⟨1193615668, 1207959552⟩, 27, false⟩, ⟨⟨3934036, 3981312⟩, 14, true⟩]⟩
]

def open15 : List ℕ := [634, 4730, 5614, 8826, 9850, 12922, 15994, 21114, 21998, 26234, 29306]

private theorem checkLeaves :
    leaves.all (fun l => decide (l.Valid ∧ l.seed<l.period))=true := by
  decide +kernel

theorem leaf_ok {l : Leaf5} (mem : l∈leaves) : l.Valid ∧ l.seed<l.period :=
  of_decide_eq_true (List.all_eq_true.mp checkLeaves _ mem)

private theorem open15_lt : ∀ r∈open15, r<32768 := by decide

private inductive Partition where
  | leaf (index : ℕ)
  | hole
  | split (even odd : Partition)

private def Partition.valid : Partition → ℕ → ℕ → Bool
  | .leaf i, a, p =>
    match leaves[i]? with
    | some l => decide (l.seed=a ∧ l.period=p)
    | none => false
  | .hole, a, p => decide (p=32768 ∧ a∈open15)
  | .split even odd, a, p =>
    even.valid a (2*p) && odd.valid (a+p) (2*p)

private def partition : Partition :=
  (.split (.split (.split (.split (.split (.split (.split (.split (.split (.leaf 64) (.leaf 73)) (.split (.leaf 69) (.split (.leaf 89) (.leaf 93)))) (.split (.leaf 43) (.leaf 55))) (.split (.leaf 27) (.split (.split (.leaf 68) (.leaf 78)) (.leaf 60)))) (.split (.split (.leaf 23) (.split (.leaf 45) (.leaf 57))) (.split (.split (.leaf 41) (.leaf 52)) (.leaf 36)))) (.split (.split (.split (.leaf 21) (.leaf 32)) (.split (.split (.leaf 40) (.leaf 50)) (.split (.leaf 46) (.leaf 61)))) (.split (.leaf 16) (.leaf 20)))) (.split (.split (.split (.leaf 10) (.leaf 17)) (.split (.leaf 14) (.split (.leaf 30) (.split (.leaf 47) (.leaf 62))))) (.leaf 4))) (.split (.split (.leaf 1) (.split (.split (.split (.split (.leaf 39) (.leaf 49)) (.leaf 33)) (.split (.leaf 29) (.leaf 35))) (.split (.split (.leaf 25) (.split (.split (.split (.leaf 83) (.split (.leaf 98) (.split (.leaf 111) (.leaf 117)))) (.split (.leaf 88) (.split (.split (.leaf 109) (.leaf 115)) (.leaf 105)))) (.leaf 58))) (.split (.split (.split (.split (.leaf 82) (.split (.leaf 97) (.leaf 103))) (.split (.leaf 87) (.leaf 92))) (.split (.leaf 70) (.leaf 80))) (.split (.split (.split (.leaf 86) (.split (.split (.split (.split (.split .hole (.leaf 137)) (.split .hole (.leaf 141))) (.split (.split .hole .hole) (.split .hole .hole))) (.split (.split (.split (.leaf 132) (.leaf 139)) (.leaf 129)) (.split (.leaf 127) (.split (.leaf 136) (.leaf 144))))) (.split (.split (.split (.split (.leaf 131) (.leaf 138)) (.split .hole .hole)) (.split (.leaf 126) (.split (.leaf 135) (.leaf 143)))) (.split (.split (.leaf 125) (.split (.leaf 134) (.leaf 142))) (.split (.split (.leaf 133) (.leaf 140)) (.split .hole (.leaf 145))))))) (.split (.split (.split (.leaf 107) (.split (.leaf 120) (.leaf 122))) (.split (.leaf 110) (.leaf 116))) (.split (.leaf 100) (.leaf 106)))) (.leaf 63)))))) (.split (.leaf 3) (.split (.split (.leaf 13) (.split (.split (.split (.leaf 65) (.leaf 74)) (.leaf 51)) (.split (.split (.split (.leaf 85) (.split (.split (.leaf 108) (.leaf 114)) (.leaf 104))) (.leaf 79)) (.split (.split (.split (.leaf 95) (.leaf 102)) (.split (.leaf 99) (.split (.leaf 112) (.leaf 118)))) (.split (.split (.leaf 96) (.split (.split (.split (.leaf 124) (.leaf 128)) (.split (.split .hole .hole) (.leaf 130))) (.split (.leaf 121) (.leaf 123)))) (.leaf 94)))))) (.leaf 8))))) (.split (.split (.leaf 0) (.split (.split (.split (.leaf 11) (.split (.leaf 28) (.leaf 34))) (.split (.leaf 15) (.split (.split (.split (.leaf 66) (.leaf 75)) (.leaf 53)) (.split (.leaf 48) (.split (.leaf 72) (.leaf 81)))))) (.split (.split (.split (.leaf 22) (.split (.leaf 44) (.leaf 56))) (.leaf 19)) (.split (.split (.leaf 26) (.split (.split (.split (.leaf 84) (.leaf 91)) (.leaf 77)) (.leaf 59))) (.split (.leaf 31) (.leaf 38)))))) (.split (.split (.leaf 2) (.split (.split (.leaf 12) (.leaf 18)) (.leaf 7))) (.split (.split (.leaf 5) (.split (.split (.leaf 24) (.split (.split (.leaf 67) (.leaf 76)) (.split (.leaf 71) (.split (.leaf 90) (.split (.leaf 101) (.split (.leaf 113) (.leaf 119))))))) (.split (.split (.leaf 42) (.leaf 54)) (.leaf 37)))) (.split (.leaf 6) (.leaf 9))))))

private theorem checkedPartition : partition.valid 0 1=true := by
  decide +kernel

private theorem Partition.sound {tree : Partition} {a p k : ℕ}
    (ok : tree.valid a p=true) :
    (∃ l∈leaves, ∃ v : ℕ, a+p*k=l.seed+l.period*v) ∨
    (∃ r∈open15, ∃ v : ℕ, a+p*k=r+32768*v) := by
  induction tree generalizing a p k with
  | leaf i =>
    unfold Partition.valid at ok
    cases h : leaves[i]? with
    | none => simp [h] at ok
    | some l =>
      rw [h] at ok
      obtain ⟨s,t⟩ := of_decide_eq_true ok
      exact Or.inl ⟨l,List.mem_of_getElem? h,k,by rw [s,t]⟩
  | hole =>
    unfold Partition.valid at ok
    obtain ⟨hp,mem⟩ := of_decide_eq_true ok
    exact Or.inr ⟨a,mem,k,by rw [hp]⟩
  | split even odd ihE ihO =>
    obtain ⟨yesE,yesO⟩ := Bool.and_eq_true_iff.mp ok
    by_cases ev : k%2=0
    · have shape : k=2*(k/2) := by omega
      have e1 : a+p*k=a+(2*p)*(k/2) := by
        conv_lhs => rw [shape]
        ring
      rcases ihE (k:=k/2) yesE with ⟨l,mem,v,eq⟩|⟨r,mem,v,eq⟩
      · exact Or.inl ⟨l,mem,v,e1.trans eq⟩
      · exact Or.inr ⟨r,mem,v,e1.trans eq⟩
    · have shape : k=2*(k/2)+1 := by omega
      have e1 : a+p*k=(a+p)+(2*p)*(k/2) := by
        conv_lhs => rw [shape]
        ring
      rcases ihO (k:=k/2) yesO with ⟨l,mem,v,eq⟩|⟨r,mem,v,eq⟩
      · exact Or.inl ⟨l,mem,v,e1.trans eq⟩
      · exact Or.inr ⟨r,mem,v,e1.trans eq⟩

/-- Every cofactor of row 303 height 5 is in a leaf or in one of the 11 open cells. -/
theorem covered_or_open (k : ℕ) :
    (∃ l∈leaves, k%l.period=l.seed) ∨ k%32768∈open15 := by
  rcases Partition.sound (k:=k) checkedPartition with ⟨l,mem,v,e⟩|⟨r,mem,v,e⟩
  · left
    refine ⟨l,mem,?_⟩
    have eq : k=l.seed+l.period*v := by simpa only [one_mul,zero_add] using e
    rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (leaf_ok mem).2]
  · right
    have eq : k=r+32768*v := by simpa only [one_mul,zero_add] using e
    rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (open15_lt r mem)]
    exact mem

/-! ## The successor rank -/

private instance heightDecidable5 (b : ℕ) : Decidable (Height6 b) := by
  unfold Height6
  infer_instance

/-- Lift everything `ThreeHeightSixRank` lifted, and all of row 303 height 5. -/
def W (b : ℕ) : ℕ :=
  if Cheap7 b ∧ ¬Height6 b ∧ ¬ b%576=523 then ThreeHeightSixRank.W b
  else K*ThreeHeightSixRank.W b

private theorem raised5 {b : ℕ} (scope : ¬Cheap7 b ∨ Height6 b ∨ b%576=523) :
    W b=K*ThreeHeightSixRank.W b := by
  apply ite_eq_right
  intro stay
  rcases scope with bad|yes|five
  · exact bad stay.1
  · exact stay.2.1 yes
  · exact stay.2.2 five

private theorem bound5 (b : ℕ) : W b≤K*ThreeHeightSixRank.W b := by
  unfold W
  split
  · exact Nat.le_mul_of_pos_left _ (by decide)
  · exact le_rfl

theorem earlier_below5 {P : ℕ→Prop} {b : ℕ} (scope : ¬Cheap7 b ∨ Height6 b ∨ b%576=523)
    (below : TriplingAgreementBelowWith W P b) :
    TriplingAgreementBelowWith ThreeHeightSixRank.W P b := by
  intro c pos unit lt
  apply below c pos unit
  rw [raised5 scope]
  exact (bound5 c).trans_lt (Nat.mul_lt_mul_of_pos_left lt (by decide : 0<K))

private abbrev cap5 : ℕ := K*cap

private theorem cap_bound5 (b : ℕ) : W b ≤ cap5*rank b :=
  (bound5 b).trans ((Nat.mul_le_mul_left K (cap_bound b)).trans_eq (Nat.mul_assoc ..).symm)

private theorem off_price5 (b : ℕ) (off : ¬ Bottom b) : W b=cap5*rank b := by
  have no : ¬ Cheap7 b := by
    rintro (⟨row,_⟩|⟨row,_,_,_⟩|⟨row,_,_,_⟩)
    · exact off (Or.inl row)
    · exact off (Or.inr (Or.inl row))
    · exact off (Or.inr (Or.inr row))
  rw [raised5 (Or.inl no),off_price b off]
  exact (Nat.mul_assoc ..).symm

private theorem new_receipt5 {b c : ℕ} (hb : Bottom b) (pos : 0<b) (five : b%576=523)
    (cheap : Cheap7 c) (separate : ¬Height6 c) (off : c%576≠523) (size : c≤2^34*b) :
    W c<W b := by
  have f1 : W c=ThreeHeightSixRank.W c := ite_eq_left ⟨cheap,separate,off⟩
  have f2 : ThreeHeightSixRank.W c=ThreeCompanionSevenRank.W c := ite_eq_left ⟨cheap,separate⟩
  have up : ThreeCompanionSevenRank.W b≤ThreeHeightSixRank.W b := by
    unfold ThreeHeightSixRank.W
    split
    · exact le_rfl
    · exact Nat.le_mul_of_pos_left _ (by decide)
  have big : 81*K*b≤W b := by
    rw [raised5 (Or.inr (Or.inr five)),show 81*K*b=K*(81*b) by ring]
    exact Nat.mul_le_mul_left _ ((earlier_floor b hb).trans up)
  have factor : (2102928824402888884224:ℕ)*2^34<81*K := by decide +kernel
  calc
    _ = _ := f1.trans f2
    _ ≤ 2102928824402888884224*c := w_cheap7_le c cheap
    _ ≤ 2102928824402888884224*(2^34*b) := Nat.mul_le_mul_left _ size
    _ = (2102928824402888884224*2^34)*b := (Nat.mul_assoc ..).symm
    _ < 81*K*b := Nat.mul_lt_mul_of_pos_right factor pos
    _ ≤ _ := big

/-- Every covered cofactor of row 303 height 5 is paid at `W`. -/
theorem height5_paid {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {k : ℕ}
    (cov : ∃ l∈leaves, k%l.period=l.seed)
    (below : TriplingAgreementBelowWith W P (523+576*k)) :
    P (523+576*k) ↔ P (9*(523+576*k)-1) := by
  obtain ⟨l,mem,lc⟩ := cov
  have form : k=l.seed+l.period*(k/l.period) := by
    have h := Nat.mod_add_div k l.period
    rw [lc] at h
    exact h.symm
  have e : value l.source (k/l.period)=523+576*k := calc
    _ = 523+576*(l.seed+l.period*(k/l.period)) := by
      unfold value Leaf5.source
      dsimp only
      ring
    _ = 523+576*k := congrArg (fun u : ℕ => 523+576*u) form.symm
  have purchase := Leaf5.sound inv (leaf_ok mem).1 (k/l.period)
    (fun c cheap separate off pos unit size => by
      rw [e] at size
      exact below c pos unit (new_receipt5 (Or.inr (Or.inl (by omega))) (by omega)
        (by omega) cheap separate off size))
  rwa [e] at purchase

/-- Row 303 height 5 is removed except on 11 residues of `k` mod `2^15`. The previous row
224, row 314, height-six and base-interval payments are retained at the successor rank. -/
theorem residue_agreement_iff_remaining {P : ℕ→Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔
    ((∀ k, ¬2^8∣56+72*k →
      TriplingAgreementBelowWith W P (244+288*k) →
      (P (244+288*k) ↔ P (9*(244+288*k)-1))) ∧
    (∀ i, ¬2^6∣272+432*i → i%576≠76 → ¬Nine (91+144*i) →
      (2^5∣272+432*i → (i/4)%32768∈open15) →
      TriplingAgreementBelowWith W P (91+144*i) →
      (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
    (∀ h, ¬ (2^6∣46+162*h ∨ 2^7∣56+216*h ∨
      ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
      TriplingAgreementBelowWith W P (82+288*h) →
      (P (82+288*h) ↔ P (9*(82+288*h)-1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _ => all _ (by omega) (by omega),
      fun i _ _ _ _ _ => all _ (by omega) (by omega),
      fun h _ _ => all _ (by omega) (by omega)⟩
  rintro ⟨row224,row303,row314⟩ n positive unit
  apply agreement_of_rank_change inv (W:=W) (M:=cap5) (by decide +kernel)
    (fun c _ _ => cap_bound5 c) (fun b _ _ off => off_price5 b off) ?_ positive unit
  intro b _ _ _ bottom below
  have down : ¬Cheap7 b → TriplingAgreementBelowWith ThreeCompanionSevenRank.W P b :=
    fun outside => ThreeHeightSixRank.earlier_below (Or.inl outside)
      (earlier_below5 (Or.inl outside) below)
  rcases bottom with row|row|row
  · obtain ⟨k,rfl⟩ : ∃ k,b=244+288*k := ⟨b/288,by omega⟩
    by_cases high : 2^8∣56+72*k
    · have outside : ¬Cheap7 (244+288*k) := by
        rintro (⟨_,lo⟩|⟨bad,_,_,_⟩|⟨bad,_,_,_⟩)
        · apply lo
          simpa only [show (244+288*k)/288=k by omega] using high
        · omega
        · omega
      obtain ⟨m,e⟩ := high
      exact ThreeDeepDropRank.q224_from8 inv k 8 m le_rfl e
        (prior_below (full _ outside) (down outside))
    · exact row224 k high below
  · obtain ⟨i,rfl⟩ : ∃ i,b=91+144*i := ⟨b/144,by omega⟩
    by_cases top : 2^7∣272+432*i
    · have outside : ¬Cheap7 (91+144*i) := by
        rintro (⟨bad,_⟩|⟨_,lo,_,_⟩|⟨bad,_,_,_⟩)
        · omega
        · apply lo
          simpa only [show 3*(91+144*i)-1=272+432*i by omega] using top
        · omega
      obtain ⟨m,e⟩ := top
      exact ThreeDeepShiftRank.q303_from7 inv i 7 m le_rfl e
        (prior_below (full _ outside) (down outside))
    · by_cases mid : 2^6∣272+432*i
      · have shape : 3*(91+144*i)-1=272+432*i := by omega
        have h6 : Height6 (91+144*i) := ⟨by omega,by rwa [shape],by rwa [shape]⟩
        exact ThreeHeightSixRank.height6_paid inv h6 (earlier_below5 (Or.inr (Or.inl h6)) below)
      · by_cases mark : i%576=76
        · have outside := fun hc => nc_mark i mark (cheap7_imp_cheap _ hc)
          have bd := prior_below (full _ outside) (down outside)
          have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_mark i mark)) bd
          have b9 := all_prior_below (full_mark i mark) ba
          have bt := nine_prior_below (nine_full_mark i mark) b9
          obtain ⟨u,hu⟩ : ∃ u,i=76+576*u := ⟨i/576,by omega⟩
          have hb : 91+144*i=11035+82944*u := by omega
          rw [hb] at bt ⊢
          exact selected_paid inv u bt
        · by_cases nine : Nine (91+144*i)
          · have outside := fun hc => nc_nine i nine (cheap7_imp_cheap _ hc)
            have bd := prior_below (full _ outside) (down outside)
            have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_nine i nine)) bd
            have b9 := all_prior_below (full_nine i nine) ba
            exact nine_paid inv _ nine b9
          · by_cases five : 2^5∣272+432*i
            · have h32 : 32∣272+432*i := by simpa using five
              have h64 : ¬64∣272+432*i := by simpa using mid
              have hb : 91+144*i=523+576*(i/4) := by omega
              by_cases cov : ∃ l∈leaves, (i/4)%l.period=l.seed
              · rw [hb] at below ⊢
                exact height5_paid inv cov below
              · exact row303 i mid mark nine
                  (fun _ => (covered_or_open (i/4)).resolve_left cov) below
            · exact row303 i mid mark nine (fun f => absurd f five) below
  · obtain ⟨h,rfl⟩ : ∃ h,b=82+288*h := ⟨b/288,by omega⟩
    have cursor : (82+288*h)/288=h := by omega
    by_cases own : 2^6∣46+162*h
    · have outside : ¬Cheap7 (82+288*h) := by
        rintro (⟨bad,_⟩|⟨bad,_,_,_⟩|⟨_,lo,_,_⟩)
        · omega
        · omega
        · exact lo (by rwa [cursor])
      obtain ⟨m,e⟩ := own
      exact ThreeDeepShiftRank.q314_from6 inv h 6 m le_rfl e
        (prior_below (full _ outside) (down outside))
    · by_cases comp : 2^7∣56+216*h
      · have outside : ¬Cheap7 (82+288*h) := by
          rintro (⟨bad,_⟩|⟨bad,_,_,_⟩|⟨_,_,lo,_⟩)
          · omega
          · omega
          · exact lo (by rwa [cursor])
        obtain ⟨m,e⟩ := comp
        exact ThreeCompanionSevenRank.companion_from7 inv h 7 m le_rfl e (down outside)
      · by_cases seed : ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19
        · rcases seed with ⟨g,w,e,phase⟩
          have notSeed : (82+288*h)%9437184≠6010930 := by
            have div : 256∣4^(g+11) := by
              have d := Nat.pow_dvd_pow (4:ℕ) (by omega : 4≤g+11)
              norm_num at d
              exact d
            obtain ⟨z,hz⟩ := div
            rw [hz,Nat.mul_assoc] at e
            omega
          have outside := fun hc => nc_seed h g w e (cheap7_imp_cheap _ hc)
          have bd := prior_below (full _ outside) (down outside)
          have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_seed h g w e)) bd
          have b9 := all_prior_below (full314_of_ns h notSeed) ba
          have bt := nine_prior_below (nine_full314 h notSeed) b9
          have bs := original_below (scale314 h) bt
          exact seed_paid inv h g w e phase bs
        · exact row314 h (fun bad => bad.elim own (fun rest => rest.elim comp seed)) below

#print axioms height5_paid
#print axioms covered_or_open
#print axioms residue_agreement_iff_remaining
end CollatzConjecture.ThreeRow303HeightFive
