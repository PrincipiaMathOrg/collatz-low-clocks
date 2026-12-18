import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
import Collatz.Community.Ledger.ThreeFourLevelRank

/-!
Row 224 at exact height six, `2836+4608*t`, is paid for every `t` using row 224 alone.

186 dyadic classes of `t` (largest modulus 32768) cover all of ℕ.  On each class a chain of at most
6 helper gates joins the caller to its tripling partner, and every helper is an unraised cheap
caller of row 224 at heights 3, 4, 5 or 7.  No helper lies in row 303 or row 314, so the
payment survives any later ordering of those rows.
-/
namespace CollatzConjecture.Row224HeightSixOwnRow
open Function TriplingNineStackedThree
open ThreeCompanionSevenRank (Cheap7)
open ThreeHeightSixGateCertificates
open ThreeLowPairRank (Q)
open private mod_val avoids_at endpoints_labels
  from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 80000
set_option maxHeartbeats 12000000

/-- Helpers of the same row away from height six. -/
def Own (c : ℕ) : Prop := c%288=244 ∧ c%4608≠2836

def Mine (f : Form) : Prop :=
  f.constant%288=244 ∧ f.slope%288=0 ∧ Avoids f.constant f.slope 4608 2836

instance (f : Form) : Decidable (Mine f) := by
  unfold Mine
  infer_instance

theorem own_at {f : Form} (mine : Mine f) (k : ℕ) : Own (value f k) :=
  ⟨mod_val f k _ _ mine.1 mine.2.1, avoids_at mine.2.2 k⟩

abbrev Buy (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ c, Cheap7 c → Own c → 0<c → c%9=1 → c≤2^34*b → (P c ↔ P (9*c-1))

def GateOk (source : Form) (g : Gate) : Prop := g.Valid source ∧ Mine g.form

instance (source : Form) (g : Gate) : Decidable (GateOk source g) := by
  unfold GateOk
  infer_instance

private theorem gate_sound {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {g : Gate} (ok : GateOk source g) (k : ℕ)
    (buy : Buy P (value source k)) :
    P (value g.entry k) ↔ P (value g.exit k) := by
  obtain ⟨⟨pos,precise,safe,base,step⟩,mine⟩:=ok
  obtain ⟨cheap,_,unit⟩:=safe_at safe k
  have bound : value g.form k≤2^34*value source k := calc
    _ ≤ 2^34*source.constant+(2^34*source.slope)*k :=
      Nat.add_le_add base (Nat.mul_le_mul_right k step)
    _ = _ := by unfold value;ring
  have pay := buy (value g.form k) cheap (own_at mine k) (by unfold value;omega) unit bound
  obtain ⟨low,high⟩:=endpoints_labels inv (k:=k) pos precise
  have same := low.symm.trans (pay.trans high)
  cases h : g.backwards
  · simpa [Gate.entry,Gate.exit,h] using same
  · simpa [Gate.entry,Gate.exit,h] using same.symm

private theorem path_sound {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {gs : List Gate} {x y : Form}
    (safe : gs.all (fun g => decide (GateOk source g))=true) (path : connects x gs y=true)
    (k : ℕ) (buy : Buy P (value source k)) :
    P (value x k) ↔ P (value y k) := by
  induction gs generalizing x with
  | nil =>
    have same : x=y := of_decide_eq_true path
    rw [same]
  | cons g gs ih =>
    obtain ⟨first,rest⟩:=Bool.and_eq_true_iff.mp safe
    obtain ⟨e,next⟩:=Bool.and_eq_true_iff.mp path
    have eq : x=g.entry := of_decide_eq_true e
    rw [eq]
    exact (gate_sound inv (of_decide_eq_true first) k buy).trans (ih rest next)

structure Leaf where
  seed : ℕ
  period : ℕ
  clocks : ℕ
  gates : List Gate

def Leaf.source (l : Leaf) : Form := ⟨2836+4608*l.seed,4608*l.period⟩

def Leaf.Valid (l : Leaf) : Prop :=
  2^l.clocks∣l.source.slope ∧
  (l.gates.all fun g => decide (GateOk l.source g))=true ∧
  connects (endpoint l.source l.clocks) l.gates (endpoint (upper l.source) l.clocks)=true

instance (l : Leaf) : Decidable (l.Valid) := by
  unfold Leaf.Valid
  infer_instance

private theorem Leaf.sound {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {l : Leaf} (valid : l.Valid) (k : ℕ) (buy : Buy P (value l.source k)) :
    P (value l.source k) ↔ P (9*value l.source k-1) := by
  obtain ⟨precise,checked,path⟩:=valid
  obtain ⟨left,right⟩:=endpoints_labels inv (k:=k)
    (show 0<l.source.constant by change 0<2836+4608*l.seed;omega) precise
  exact left.trans ((path_sound inv checked path k buy).trans right.symm)

private theorem Leaf.pays {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {l : Leaf} (valid : l.Valid) (k : ℕ)
    (buy : Buy P (2836+4608*(l.seed+l.period*k))) :
    P (2836+4608*(l.seed+l.period*k)) ↔ P (9*(2836+4608*(l.seed+l.period*k))-1) := by
  have shape : value l.source k = 2836+4608*(l.seed+l.period*k) := by
    unfold value Leaf.source
    ring
  have h := Leaf.sound inv valid k (by rw [shape]; exact buy)
  rwa [shape] at h


private def l0 : Leaf := ⟨0,64,15,[⟨⟨532,55296⟩,11,false⟩]⟩
private theorem v0 : l0.Valid := by decide +kernel
private def l1 : Leaf := ⟨1,64,15,[⟨⟨1396,55296⟩,11,false⟩,⟨⟨1145044,45349632⟩,8,false⟩,⟨⟨122000212,4831838208⟩,29,true⟩]⟩
private theorem v1 : l1.Valid := by decide +kernel
private def l2 : Leaf := ⟨2,64,15,[⟨⟨2260,55296⟩,11,false⟩,⟨⟨394981588,9663676416⟩,30,false⟩,⟨⟨333263188,8153726976⟩,25,false⟩,⟨⟨24686164,603979776⟩,26,true⟩,⟨⟨9257428,226492416⟩,23,false⟩,⟨⟨6943060,169869312⟩,21,true⟩]⟩
private theorem v2 : l2.Valid := by decide +kernel
private def l3 : Leaf := ⟨4,64,15,[⟨⟨3988,55296⟩,11,false⟩]⟩
private theorem v3 : l3.Valid := by decide +kernel
private def l4 : Leaf := ⟨5,64,15,[⟨⟨4852,55296⟩,11,false⟩]⟩
private theorem v4 : l4.Valid := by decide +kernel
private def l5 : Leaf := ⟨6,64,15,[⟨⟨975700,9437184⟩,20,false⟩,⟨⟨31222324,301989888⟩,25,false⟩,⟨⟨316126036,3057647616⟩,22,true⟩]⟩
private theorem v5 : l5.Valid := by decide +kernel
private def l6 : Leaf := ⟨8,64,15,[⟨⟨1396,10368⟩,7,false⟩,⟨⟨30488788,226492416⟩,23,false⟩,⟨⟨7622164,56623104⟩,21,false⟩,⟨⟨102898900,764411904⟩,20,false⟩,⟨⟨115761268,859963392⟩,17,true⟩,⟨⟨5081428,37748736⟩,22,true⟩]⟩
private theorem v6 : l6.Valid := by decide +kernel
private def l7 : Leaf := ⟨9,64,15,[⟨⟨1418068,9437184⟩,20,false⟩,⟨⟨1452110644,9663676416⟩,30,true⟩]⟩
private theorem v7 : l7.Valid := by decide +kernel
private def l8 : Leaf := ⟨11,64,15,[⟨⟨10036,55296⟩,11,false⟩]⟩
private theorem v8 : l8.Valid := by decide +kernel
private def l9 : Leaf := ⟨12,64,15,[⟨⟨10900,55296⟩,11,false⟩]⟩
private theorem v9 : l9.Valid := by decide +kernel
private def l10 : Leaf := ⟨13,64,15,[⟨⟨11764,55296⟩,11,false⟩]⟩
private theorem v10 : l10.Valid := by decide +kernel
private def l11 : Leaf := ⟨15,64,15,[⟨⟨13492,55296⟩,11,false⟩]⟩
private theorem v11 : l11.Valid := by decide +kernel
private def l12 : Leaf := ⟨17,64,15,[⟨⟨15220,55296⟩,11,false⟩,⟨⟨8766676,31850496⟩,17,false⟩,⟨⟨1994911444,7247757312⟩,28,true⟩,⟨⟨210385108,764411904⟩,20,false⟩,⟨⟨3896020,14155776⟩,19,true⟩]⟩
private theorem v12 : l12.Valid := by decide +kernel
private def l13 : Leaf := ⟨18,64,15,[⟨⟨16084,55296⟩,11,false⟩,⟨⟨15633748,53747712⟩,13,false⟩,⟨⟨667039924,2293235712⟩,20,true⟩,⟨⟨32940244,113246208⟩,22,true⟩]⟩
private theorem v13 : l13.Valid := by decide +kernel
private def l14 : Leaf := ⟨20,64,15,[⟨⟨17812,55296⟩,11,false⟩]⟩
private theorem v14 : l14.Valid := by decide +kernel
private def l15 : Leaf := ⟨21,64,15,[⟨⟨18676,55296⟩,11,false⟩]⟩
private theorem v15 : l15.Valid := by decide +kernel
private def l16 : Leaf := ⟨23,64,15,[⟨⟨20404,55296⟩,11,false⟩,⟨⟨334295380,905969664⟩,25,false⟩,⟨⟨158659732,429981696⟩,16,false⟩,⟨⟨668590804,1811939328⟩,26,true⟩,⟨⟨20893492,56623104⟩,21,true⟩,⟨⟨55716148,150994944⟩,24,true⟩]⟩
private theorem v16 : l16.Valid := by decide +kernel
private def l17 : Leaf := ⟨27,64,15,[⟨⟨23860,55296⟩,11,false⟩]⟩
private theorem v17 : l17.Valid := by decide +kernel
private def l18 : Leaf := ⟨28,64,15,[⟨⟨24724,55296⟩,11,false⟩]⟩
private theorem v18 : l18.Valid := by decide +kernel
private def l19 : Leaf := ⟨29,64,15,[⟨⟨25588,55296⟩,11,false⟩]⟩
private theorem v19 : l19.Valid := by decide +kernel
private def l20 : Leaf := ⟨31,64,15,[⟨⟨27316,55296⟩,11,false⟩,⟨⟨15733972,31850496⟩,17,false⟩,⟨⟨74590516,150994944⟩,24,true⟩]⟩
private theorem v20 : l20.Valid := by decide +kernel
private def l21 : Leaf := ⟨32,64,15,[⟨⟨28180,55296⟩,11,false⟩]⟩
private theorem v21 : l21.Valid := by decide +kernel
private def l22 : Leaf := ⟨33,64,15,[⟨⟨29044,55296⟩,11,false⟩,⟨⟨23819860,45349632⟩,8,false⟩,⟨⟨2537919316,4831838208⟩,29,true⟩]⟩
private theorem v22 : l22.Valid := by decide +kernel
private def l23 : Leaf := ⟨34,64,15,[⟨⟨5104468,9437184⟩,20,false⟩,⟨⟨81671572,150994944⟩,24,true⟩,⟨⟨326682964,603979776⟩,26,false⟩,⟨⟨6615330004,12230590464⟩,24,true⟩,⟨⟨326683828,603979776⟩,26,true⟩]⟩
private theorem v23 : l23.Valid := by decide +kernel
private def l24 : Leaf := ⟨36,64,15,[⟨⟨31636,55296⟩,11,false⟩]⟩
private theorem v24 : l24.Valid := by decide +kernel
private def l25 : Leaf := ⟨37,64,15,[⟨⟨32500,55296⟩,11,false⟩]⟩
private theorem v25 : l25.Valid := by decide +kernel
private def l26 : Leaf := ⟨38,64,15,[⟨⟨5694292,9437184⟩,20,false⟩,⟨⟨182217268,301989888⟩,25,false⟩,⟨⟨1844949844,3057647616⟩,22,true⟩]⟩
private theorem v26 : l26.Valid := by decide +kernel
private def l27 : Leaf := ⟨39,64,15,[⟨⟨34228,55296⟩,11,false⟩]⟩
private theorem v27 : l27.Valid := by decide +kernel
private def l28 : Leaf := ⟨40,64,15,[⟨⟨6580,10368⟩,7,false⟩,⟨⟨143734996,226492416⟩,23,false⟩,⟨⟨35933716,56623104⟩,21,false⟩,⟨⟨485104852,764411904⟩,20,false⟩,⟨⟨545742964,859963392⟩,17,true⟩,⟨⟨23955796,37748736⟩,22,true⟩]⟩
private theorem v28 : l28.Valid := by decide +kernel
private def l29 : Leaf := ⟨41,64,15,[⟨⟨35956,55296⟩,11,false⟩,⟨⟨392731732,603979776⟩,26,false⟩,⟨⟨745576660,1146617856⟩,19,true⟩,⟨⟨372788884,573308928⟩,18,false⟩,⟨⟨785464660,1207959552⟩,27,true⟩]⟩
private theorem v29 : l29.Valid := by decide +kernel
private def l30 : Leaf := ⟨42,64,15,[⟨⟨36820,55296⟩,11,false⟩,⟨⟨1570996,2359296⟩,18,true⟩,⟨⟨95441428,143327232⟩,16,false⟩,⟨⟨1608757588,2415919104⟩,28,true⟩]⟩
private theorem v30 : l30.Valid := by decide +kernel
private def l31 : Leaf := ⟨43,64,15,[⟨⟨37684,55296⟩,11,false⟩]⟩
private theorem v31 : l31.Valid := by decide +kernel
private def l32 : Leaf := ⟨44,64,15,[⟨⟨38548,55296⟩,11,false⟩]⟩
private theorem v32 : l32.Valid := by decide +kernel
private def l33 : Leaf := ⟨45,64,15,[⟨⟨39412,55296⟩,11,false⟩]⟩
private theorem v33 : l33.Valid := by decide +kernel
private def l34 : Leaf := ⟨46,64,15,[⟨⟨6873940,9437184⟩,20,false⟩,⟨⟨835184116,1146617856⟩,19,false⟩,⟨⟨5505364,7558272⟩,7,true⟩]⟩
private theorem v34 : l34.Valid := by decide +kernel
private def l35 : Leaf := ⟨47,64,15,[⟨⟨41140,55296⟩,11,false⟩]⟩
private theorem v35 : l35.Valid := by decide +kernel
private def l36 : Leaf := ⟨49,64,15,[⟨⟨42868,55296⟩,11,false⟩,⟨⟨29264212,37748736⟩,22,false⟩,⟨⟨468226900,603979776⟩,26,true⟩,⟨⟨592591060,764411904⟩,20,false⟩,⟨⟨444443284,573308928⟩,18,true⟩,⟨⟨10973908,14155776⟩,19,true⟩]⟩
private theorem v36 : l36.Valid := by decide +kernel
private def l37 : Leaf := ⟨50,64,15,[⟨⟨7463764,9437184⟩,20,false⟩,⟨⟨11464283476,14495514624⟩,29,false⟩,⟨⟨53799508,68024448⟩,7,true⟩,⟨⟨35866324,45349632⟩,8,false⟩,⟨⟨2866069684,3623878656⟩,27,true⟩,⟨⟨477678772,603979776⟩,26,true⟩]⟩
private theorem v37 : l37.Valid := by decide +kernel
private def l38 : Leaf := ⟨51,64,15,[⟨⟨44596,55296⟩,11,false⟩,⟨⟨1040339476,1289945088⟩,16,false⟩,⟨⟨2191990996,2717908992⟩,25,true⟩]⟩
private theorem v38 : l38.Valid := by decide +kernel
private def l39 : Leaf := ⟨52,64,15,[⟨⟨45460,55296⟩,11,false⟩]⟩
private theorem v39 : l39.Valid := by decide +kernel
private def l40 : Leaf := ⟨53,64,15,[⟨⟨46324,55296⟩,11,false⟩]⟩
private theorem v40 : l40.Valid := by decide +kernel
private def l41 : Leaf := ⟨55,64,15,[⟨⟨48052,55296⟩,11,false⟩,⟨⟨13838932,15925248⟩,16,false⟩,⟨⟨747302356,859963392⟩,17,true⟩,⟨⟨787281364,905969664⟩,25,false⟩,⟨⟨9447376276,10871635968⟩,27,true⟩,⟨⟨131213620,150994944⟩,24,true⟩]⟩
private theorem v41 : l41.Valid := by decide +kernel
private def l42 : Leaf := ⟨56,64,15,[⟨⟨9172,10368⟩,7,false⟩,⟨⟨66786004,75497472⟩,23,false⟩,⟨⟨676207828,764411904⟩,20,false⟩,⟨⟨760733812,859963392⟩,17,true⟩,⟨⟨33392980,37748736⟩,22,true⟩]⟩
private theorem v42 : l42.Valid := by decide +kernel
private def l43 : Leaf := ⟨59,64,15,[⟨⟨51508,55296⟩,11,false⟩]⟩
private theorem v43 : l43.Valid := by decide +kernel
private def l44 : Leaf := ⟨60,64,15,[⟨⟨52372,55296⟩,11,false⟩]⟩
private theorem v44 : l44.Valid := by decide +kernel
private def l45 : Leaf := ⟨61,64,15,[⟨⟨53236,55296⟩,11,false⟩]⟩
private theorem v45 : l45.Valid := by decide +kernel
private def l46 : Leaf := ⟨62,64,15,[⟨⟨9233236,9437184⟩,20,false⟩,⟨⟨295463476,301989888⟩,25,false⟩,⟨⟨2991567700,3057647616⟩,22,true⟩]⟩
private theorem v46 : l46.Valid := by decide +kernel
private def l47 : Leaf := ⟨63,64,15,[⟨⟨54964,55296⟩,11,false⟩,⟨⟨900526420,905969664⟩,25,false⟩,⟨⟨300175156,301989888⟩,25,false⟩,⟨⟨3039273460,3057647616⟩,22,true⟩,⟨⟨1484020,1492992⟩,11,true⟩]⟩
private theorem v47 : l47.Valid := by decide +kernel
private def l48 : Leaf := ⟨7,128,16,[⟨⟨6580,110592⟩,12,false⟩,⟨⟨143734996,2415919104⟩,28,false⟩,⟨⟨17966836,301989888⟩,25,false⟩,⟨⟨80850772,1358954496⟩,24,true⟩,⟨⟨862435540,14495514624⟩,29,true⟩]⟩
private theorem v48 : l48.Valid := by decide +kernel
private def l49 : Leaf := ⟨14,128,16,[⟨⟨12628,110592⟩,12,false⟩,⟨⟨2206882900,19327352832⟩,31,false⟩,⟨⟨3142221940,27518828544⟩,22,true⟩,⟨⟨383572,3359232⟩,9,true⟩]⟩
private theorem v49 : l49.Valid := by decide +kernel
private def l50 : Leaf := ⟨19,128,16,[⟨⟨16948,110592⟩,12,false⟩,⟨⟨370227412,2415919104⟩,28,false⟩,⟨⟨312378580,2038431744⟩,23,false⟩,⟨⟨5923623412,38654705664⟩,32,true⟩,⟨⟨277669396,1811939328⟩,26,false⟩,⟨⟨1110677716,7247757312⟩,28,true⟩]⟩
private theorem v50 : l50.Valid := by decide +kernel
private def l51 : Leaf := ⟨22,128,16,[⟨⟨19540,110592⟩,12,false⟩,⟨⟨810366292,4586471424⟩,21,false⟩,⟨⟨20009044,113246208⟩,22,true⟩,⟨⟨833716,4718592⟩,19,false⟩,⟨⟨853727284,4831838208⟩,29,true⟩]⟩
private theorem v51 : l51.Valid := by decide +kernel
private def l52 : Leaf := ⟨24,128,16,[⟨⟨3988,20736⟩,8,false⟩]⟩
private theorem v52 : l52.Valid := by decide +kernel
private def l53 : Leaf := ⟨35,128,16,[⟨⟨30772,110592⟩,12,false⟩,⟨⟨336110644,1207959552⟩,27,false⟩,⟨⟨4307073364,15479341056⟩,18,false⟩,⟨⟨3024995284,10871635968⟩,27,true⟩,⟨⟨70898356,254803968⟩,20,true⟩,⟨⟨84027700,301989888⟩,25,true⟩]⟩
private theorem v53 : l53.Valid := by decide +kernel
private def l54 : Leaf := ⟨48,128,16,[⟨⟨7168852,18874368⟩,21,false⟩,⟨⟨871015636,2293235712⟩,20,false⟩,⟨⟨25837012,68024448⟩,7,true⟩,⟨⟨21506356,56623104⟩,21,false⟩]⟩
private theorem v54 : l54.Valid := by decide +kernel
private def l55 : Leaf := ⟨57,128,16,[⟨⟨8495956,18874368⟩,21,false⟩,⟨⟨2174965876,4831838208⟩,29,false⟩,⟨⟨14681019988,32614907904⟩,27,true⟩,⟨⟨135935380,301989888⟩,25,true⟩]⟩
private theorem v55 : l55.Valid := by decide +kernel
private def l56 : Leaf := ⟨71,128,16,[⟨⟨61876,110592⟩,12,false⟩,⟨⟨337924180,603979776⟩,26,false⟩,⟨⟨9123952852,16307453952⟩,26,true⟩,⟨⟨63360820,113246208⟩,22,true⟩,⟨⟨8110192852,14495514624⟩,29,true⟩]⟩
private theorem v56 : l56.Valid := by decide +kernel
private def l57 : Leaf := ⟨74,128,16,[⟨⟨64468,110592⟩,12,false⟩,⟨⟨2750644,4718592⟩,19,true⟩,⟨⟨17624404,30233088⟩,9,false⟩,⟨⟨5633448148,9663676416⟩,30,true⟩]⟩
private theorem v57 : l57.Valid := by decide +kernel
private def l58 : Leaf := ⟨78,128,16,[⟨⟨67924,110592⟩,12,false⟩,⟨⟨2816947540,4586471424⟩,21,false⟩,⟨⟨69554260,113246208⟩,22,true⟩]⟩
private theorem v58 : l58.Valid := by decide +kernel
private def l59 : Leaf := ⟨90,128,16,[⟨⟨78292,110592⟩,12,false⟩,⟨⟨2565461332,3623878656⟩,27,false⟩,⟨⟨17316863956,24461180928⟩,25,true⟩,⟨⟨1282730644,1811939328⟩,26,false⟩,⟨⟨1282731220,1811939328⟩,26,true⟩]⟩
private theorem v59 : l59.Valid := by decide +kernel
private def l60 : Leaf := ⟨94,128,16,[⟨⟨81748,110592⟩,12,false⟩,⟨⟨2678728276,3623878656⟩,27,false⟩,⟨⟨2542698964,3439853568⟩,19,false⟩,⟨⟨150848596,204073344⟩,7,true⟩,⟨⟨3571636276,4831838208⟩,29,true⟩]⟩
private theorem v60 : l60.Valid := by decide +kernel
private def l61 : Leaf := ⟨99,128,16,[⟨⟨86068,110592⟩,12,false⟩,⟨⟨198301204,254803968⟩,20,true⟩,⟨⟨3760379956,4831838208⟩,29,true⟩]⟩
private theorem v61 : l61.Valid := by decide +kernel
private def l62 : Leaf := ⟨121,128,16,[⟨⟨17933140,18874368⟩,21,false⟩,⟨⟨5810336596,6115295232⟩,23,false⟩,⟨⟨573860404,603979776⟩,26,true⟩,⟨⟨286930324,301989888⟩,25,true⟩]⟩
private theorem v62 : l62.Valid := by decide +kernel
private def l63 : Leaf := ⟨3,256,17,[⟨⟨3124,221184⟩,13,false⟩,⟨⟨34118740,2415919104⟩,28,false⟩,⟨⟨307068436,21743271936⟩,28,false⟩,⟨⟨614136916,43486543872⟩,29,true⟩,⟨⟨14394196,1019215872⟩,22,true⟩]⟩
private theorem v63 : l63.Valid := by decide +kernel
private def l64 : Leaf := ⟨10,256,17,[⟨⟨10324,248832⟩,10,false⟩,⟨⟨880948,21233664⟩,18,false⟩,⟨⟨451045684,10871635968⟩,27,true⟩,⟨⟨18793684,452984832⟩,24,true⟩]⟩
private theorem v64 : l64.Valid := by decide +kernel
private def l65 : Leaf := ⟨30,256,17,[⟨⟨26452,221184⟩,13,false⟩,⟨⟨2311437844,19327352832⟩,31,false⟩,⟨⟨1155717172,9663676416⟩,30,true⟩]⟩
private theorem v65 : l65.Valid := by decide +kernel
private def l66 : Leaf := ⟨58,256,17,[⟨⟨50644,221184⟩,13,false⟩,⟨⟨1106327764,4831838208⟩,29,false⟩,⟨⟨17701243732,77309411328⟩,33,false⟩,⟨⟨13275932788,57982058496⟩,31,true⟩,⟨⟨829746388,3623878656⟩,27,true⟩]⟩
private theorem v66 : l66.Valid := by decide +kernel
private def l67 : Leaf := ⟨83,256,17,[⟨⟨72244,221184⟩,13,false⟩,⟨⟨20806228,63700992⟩,18,false⟩,⟨⟨3156382036,9663676416⟩,30,true⟩]⟩
private theorem v67 : l67.Valid := by decide +kernel
private def l68 : Leaf := ⟨86,256,17,[⟨⟨74836,221184⟩,13,false⟩,⟨⟨1634810068,4831838208⟩,29,false⟩,⟨⟨26156960596,77309411328⟩,33,false⟩,⟨⟨19617720436,57982058496⟩,31,true⟩,⟨⟨2020564,5971968⟩,13,true⟩]⟩
private theorem v68 : l68.Valid := by decide +kernel
private def l69 : Leaf := ⟨88,256,17,[⟨⟨13067092,37748736⟩,22,false⟩,⟨⟨9800308,28311552⟩,20,false⟩,⟨⟨20930932,60466176⟩,10,true⟩,⟨⟨8269012,23887872⟩,15,true⟩]⟩
private theorem v69 : l69.Valid := by decide +kernel
private def l70 : Leaf := ⟨89,256,17,[⟨⟨77428,221184⟩,13,false⟩,⟨⟨50173588,143327232⟩,16,false⟩,⟨⟨105715540,301989888⟩,25,true⟩]⟩
private theorem v70 : l70.Valid := by decide +kernel
private def l71 : Leaf := ⟨118,256,17,[⟨⟨102484,221184⟩,13,false⟩,⟨⟨2518653268,5435817984⟩,26,true⟩]⟩
private theorem v71 : l71.Valid := by decide +kernel
private def l72 : Leaf := ⟨131,256,17,[⟨⟨113716,221184⟩,13,false⟩,⟨⟨1242078292,2415919104⟩,28,false⟩,⟨⟨1863117460,3623878656⟩,27,false⟩,⟨⟨524002132,1019215872⟩,22,true⟩]⟩
private theorem v72 : l72.Valid := by decide +kernel
private def l73 : Leaf := ⟨154,256,17,[⟨⟨133588,221184⟩,13,false⟩,⟨⟨1459134676,2415919104⟩,28,false⟩,⟨⟨11673077140,19327352832⟩,31,true⟩,⟨⟨2188700884,3623878656⟩,27,true⟩]⟩
private theorem v73 : l73.Valid := by decide +kernel
private def l74 : Leaf := ⟨158,256,17,[⟨⟨137044,221184⟩,13,false⟩,⟨⟨11975114260,19327352832⟩,31,false⟩,⟨⟨118406260,191102976⟩,18,false⟩,⟨⟨2245333492,3623878656⟩,27,true⟩,⟨⟨5987555380,9663676416⟩,30,true⟩]⟩
private theorem v74 : l74.Valid := by decide +kernel
private def l75 : Leaf := ⟨182,256,17,[⟨⟨157780,221184⟩,13,false⟩,⟨⟨19630386388,27518828544⟩,22,false⟩,⟨⟨727051348,1019215872⟩,22,true⟩]⟩
private theorem v75 : l75.Valid := by decide +kernel
private def l76 : Leaf := ⟨195,256,17,[⟨⟨169012,221184⟩,13,false⟩,⟨⟨3692116180,4831838208⟩,29,false⟩,⟨⟨923029012,1207959552⟩,27,false⟩,⟨⟨2336405716,3057647616⟩,22,false⟩,⟨⟨43266772,56623104⟩,21,true⟩]⟩
private theorem v76 : l76.Valid := by decide +kernel
private def l77 : Leaf := ⟨208,256,17,[⟨⟨30761812,37748736⟩,22,false⟩,⟨⟨23625070804,28991029248⟩,30,false⟩,⟨⟨98548948,120932352⟩,11,true⟩,⟨⟨92285236,113246208⟩,22,false⟩]⟩
private theorem v77 : l77.Valid := by decide +kernel
private def l78 : Leaf := ⟨211,256,17,[⟨⟨182836,221184⟩,13,false⟩,⟨⟨3994106068,4831838208⟩,29,false⟩,⟨⟨63905700052,77309411328⟩,33,true⟩,⟨⟨1388404,1679616⟩,8,false⟩,⟨⟨1997046964,2415919104⟩,28,true⟩]⟩
private theorem v78 : l78.Valid := by decide +kernel
private def l79 : Leaf := ⟨214,256,17,[⟨⟨185428,221184⟩,13,false⟩,⟨⟨23070239956,27518828544⟩,22,false⟩,⟨⟨854453332,1019215872⟩,22,true⟩]⟩
private theorem v79 : l79.Valid := by decide +kernel
private def l80 : Leaf := ⟨216,256,17,[⟨⟨31941460,37748736⟩,22,false⟩,⟨⟨7579828,8957952⟩,12,false⟩,⟨⟨431207956,509607936⟩,21,false⟩,⟨⟨7985332,9437184⟩,20,true⟩]⟩
private theorem v80 : l80.Valid := by decide +kernel
private def l81 : Leaf := ⟨217,256,17,[⟨⟨158644,186624⟩,8,false⟩,⟨⟨1026848980,1207959552⟩,27,false⟩,⟨⟨324901396,382205952⟩,19,false⟩,⟨⟨24644370772,28991029248⟩,30,true⟩]⟩
private theorem v81 : l81.Valid := by decide +kernel
private def l82 : Leaf := ⟨246,256,17,[⟨⟨213076,221184⟩,13,false⟩,⟨⟨393185620,408146688⟩,8,false⟩,⟨⟨59647714804,61917364224⟩,20,true⟩,⟨⟨27928331092,28991029248⟩,30,true⟩]⟩
private theorem v82 : l82.Valid := by decide +kernel
private def l83 : Leaf := ⟨25,512,18,[⟨⟨22132,442368⟩,14,false⟩,⟨⟨6373972,127401984⟩,19,false⟩,⟨⟨735110740,14693280768⟩,10,false⟩,⟨⟨4895210836,97844723712⟩,27,true⟩,⟨⟨966955348,19327352832⟩,31,true⟩]⟩
private theorem v83 : l83.Valid := by decide +kernel
private def l84 : Leaf := ⟨26,512,18,[⟨⟨22996,442368⟩,14,false⟩,⟨⟨125573428,2415919104⟩,28,false⟩,⟨⟨1695242548,32614907904⟩,27,true⟩,⟨⟨62785108,1207959552⟩,27,false⟩,⟨⟨1506842452,28991029248⟩,30,true⟩]⟩
private theorem v84 : l84.Valid := by decide +kernel
private def l85 : Leaf := ⟨54,512,18,[⟨⟨47188,442368⟩,14,false⟩,⟨⟨4638786004,43486543872⟩,29,false⟩,⟨⟨12370096468,115964116992⟩,32,true⟩,⟨⟨2061686836,19327352832⟩,31,true⟩]⟩
private theorem v85 : l85.Valid := by decide +kernel
private def l86 : Leaf := ⟨67,512,18,[⟨⟨58420,442368⟩,14,false⟩,⟨⟨319049812,2415919104⟩,28,false⟩,⟨⟨75711988,573308928⟩,18,false⟩,⟨⟨269198164,2038431744⟩,23,true⟩]⟩
private theorem v86 : l86.Valid := by decide +kernel
private def l87 : Leaf := ⟨153,512,18,[⟨⟨132724,442368⟩,14,false⟩,⟨⟨543636820,1811939328⟩,26,false⟩,⟨⟨23195168884,77309411328⟩,33,false⟩,⟨⟨458693524,1528823808⟩,21,true⟩,⟨⟨2899397332,9663676416⟩,30,true⟩]⟩
private theorem v87 : l87.Valid := by decide +kernel
private def l88 : Leaf := ⟨240,512,18,[⟨⟨2217556,4718592⟩,19,false⟩,⟨⟨18166218868,38654705664⟩,32,false⟩,⟨⟨6812332084,14495514624⟩,29,true⟩,⟨⟨638644564,1358954496⟩,24,false⟩,⟨⟨22991204692,48922361856⟩,26,true⟩]⟩
private theorem v88 : l88.Valid := by decide +kernel
private def l89 : Leaf := ⟨281,512,18,[⟨⟨243316,442368⟩,14,false⟩,⟨⟨996621652,1811939328⟩,26,false⟩,⟨⟨8969594932,16307453952⟩,26,true⟩,⟨⟨664414516,1207959552⟩,27,true⟩]⟩
private theorem v89 : l89.Valid := by decide +kernel
private def l90 : Leaf := ⟨310,512,18,[⟨⟨45802324,75497472⟩,23,false⟩,⟨⟨5862697300,9663676416⟩,30,false⟩,⟨⟨2931348052,4831838208⟩,29,true⟩,⟨⟨11450548,18874368⟩,21,false⟩,⟨⟨11725363252,19327352832⟩,31,true⟩]⟩
private theorem v90 : l90.Valid := by decide +kernel
private def l91 : Leaf := ⟨323,512,18,[⟨⟨279604,442368⟩,14,false⟩,⟨⟨15460994260,24461180928⟩,25,false⟩,⟨⟨4777300,7558272⟩,7,true⟩,⟨⟨3865229524,6115295232⟩,23,false⟩,⟨⟨71578324,113246208⟩,22,true⟩]⟩
private theorem v91 : l91.Valid := by decide +kernel
private def l92 : Leaf := ⟨394,512,18,[⟨⟨383572,497664⟩,11,false⟩,⟨⟨89378760916,115964116992⟩,32,false⟩,⟨⟨14896460116,19327352832⟩,31,true⟩,⟨⟨8182900,10616832⟩,17,true⟩]⟩
private theorem v92 : l92.Valid := by decide +kernel
private def l93 : Leaf := ⟨496,512,18,[⟨⟨73229140,75497472⟩,23,false⟩,⟨⟨2343332404,2415919104⟩,28,false⟩,⟨⟨52132852,53747712⟩,13,true⟩,⟨⟨74986649812,77309411328⟩,33,true⟩]⟩
private theorem v93 : l93.Valid := by decide +kernel
private def l94 : Leaf := ⟨16,1024,19,[⟨⟨153172,9437184⟩,20,false⟩,⟨⟨156848788,9663676416⟩,30,true⟩,⟨⟨3764383444,231928233984⟩,33,true⟩,⟨⟨14700628,905969664⟩,25,false⟩,⟨⟨396916948,24461180928⟩,25,true⟩]⟩
private theorem v94 : l94.Valid := by decide +kernel
private def l95 : Leaf := ⟨112,1024,19,[⟨⟨16606036,150994944⟩,24,false⟩,⟨⟨2125572436,19327352832⟩,31,false⟩,⟨⟨53199316,483729408⟩,13,true⟩,⟨⟨17004591316,154618822656⟩,34,true⟩]⟩
private theorem v95 : l95.Valid := by decide +kernel
private def l96 : Leaf := ⟨122,1024,19,[⟨⟨105940,884736⟩,15,false⟩,⟨⟨289263700,2415919104⟩,28,false⟩,⟨⟨7810119892,65229815808⟩,28,true⟩,⟨⟨282484,2359296⟩,18,true⟩]⟩
private theorem v96 : l96.Valid := by decide +kernel
private def l97 : Leaf := ⟨378,1024,19,[⟨⟨327124,884736⟩,15,false⟩,⟨⟨13957300,37748736⟩,22,true⟩,⟨⟨35328340,95551488⟩,17,false⟩,⟨⟨1786480084,4831838208⟩,29,true⟩,⟨⟨872308,2359296⟩,18,true⟩]⟩
private theorem v97 : l97.Valid := by decide +kernel
private def l98 : Leaf := ⟨409,1024,19,[⟨⟨353908,884736⟩,15,false⟩,⟨⟨3865615444,9663676416⟩,30,false⟩,⟨⟨7338629332,18345885696⟩,23,true⟩,⟨⟨46387389268,115964116992⟩,32,true⟩]⟩
private theorem v98 : l98.Valid := by decide +kernel
private def l99 : Leaf := ⟨506,1024,19,[⟨⟨437716,884736⟩,15,false⟩,⟨⟨298813780,603979776⟩,26,false⟩,⟨⟨5378647924,10871635968⟩,27,true⟩,⟨⟨7171534036,14495514624⟩,29,true⟩]⟩
private theorem v99 : l99.Valid := by decide +kernel
private def l100 : Leaf := ⟨592,1024,19,[⟨⟨10923220,18874368⟩,21,false⟩,⟨⟨21846196,37748736⟩,22,false⟩,⟨⟨1179694612,2038431744⟩,23,true⟩,⟨⟨20736820,35831808⟩,14,true⟩]⟩
private theorem v100 : l100.Valid := by decide +kernel
private def l101 : Leaf := ⟨634,1024,19,[⟨⟨822484,1327104⟩,14,false⟩,⟨⟨17967486772,28991029248⟩,30,false⟩,⟨⟨93580660,150994944⟩,24,true⟩]⟩
private theorem v101 : l101.Valid := by decide +kernel
private def l102 : Leaf := ⟨650,1024,19,[⟨⟨562132,884736⟩,15,false⟩,⟨⟨12279953620,19327352832⟩,31,false⟩,⟨⟨196479259156,309237645312⟩,35,true⟩,⟨⟨15177556,23887872⟩,15,true⟩]⟩
private theorem v102 : l102.Valid := by decide +kernel
private def l103 : Leaf := ⟨698,1024,19,[⟨⟨603604,884736⟩,15,false⟩,⟨⟨13185923284,19327352832⟩,31,false⟩,⟨⟨89004982996,130459631616⟩,29,true⟩,⟨⟨9889443028,14495514624⟩,29,true⟩]⟩
private theorem v103 : l103.Valid := by decide +kernel
private def l104 : Leaf := ⟨794,1024,19,[⟨⟨686548,884736⟩,15,false⟩,⟨⟨395451604,509607936⟩,21,false⟩,⟨⟨11248397524,14495514624⟩,29,true⟩]⟩
private theorem v104 : l104.Valid := by decide +kernel
private def l105 : Leaf := ⟨880,1024,19,[⟨⟨129852244,150994944⟩,24,false⟩,⟨⟨5916393172,6879707136⟩,20,false⟩,⟨⟨2077635988,2415919104⟩,28,true⟩,⟨⟨36520948,42467328⟩,19,false⟩]⟩
private theorem v105 : l105.Valid := by decide +kernel
private def l106 : Leaf := ⟨890,1024,19,[⟨⟨769492,884736⟩,15,false⟩,⟨⟨8404900948,9663676416⟩,30,false⟩,⟨⟨201717622900,231928233984⟩,33,true⟩,⟨⟨12607352020,14495514624⟩,29,true⟩]⟩
private theorem v106 : l106.Valid := by decide +kernel
private def l107 : Leaf := ⟨921,1024,19,[⟨⟨796276,884736⟩,15,false⟩,⟨⟨13046182228,14495514624⟩,29,false⟩,⟨⟨917309620,1019215872⟩,22,false⟩,⟨⟨21499444,23887872⟩,15,true⟩]⟩
private theorem v107 : l107.Valid := by decide +kernel
private def l108 : Leaf := ⟨1018,1024,19,[]⟩
private theorem v108 : l108.Valid := by decide +kernel
private def l109 : Leaf := ⟨80,2048,20,[⟨⟨5945140,150994944⟩,24,false⟩,⟨⟨1672084,42467328⟩,19,true⟩,⟨⟨557236,14155776⟩,19,false⟩,⟨⟨1141221268,28991029248⟩,30,true⟩]⟩
private theorem v109 : l109.Valid := by decide +kernel
private def l110 : Leaf := ⟨138,2048,20,[⟨⟨1308195028,19327352832⟩,31,false⟩,⟨⟨245286100,3623878656⟩,27,true⟩,⟨⟨7665364,113246208⟩,22,true⟩]⟩
private theorem v110 : l110.Valid := by decide +kernel
private def l111 : Leaf := ⟨186,2048,20,[⟨⟨27520084,301989888⟩,25,false⟩,⟨⟨2641927636,28991029248⟩,30,true⟩,⟨⟨41280724,452984832⟩,24,true⟩,⟨⟨165125332,1811939328⟩,26,true⟩]⟩
private theorem v111 : l111.Valid := by decide +kernel
private def l112 : Leaf := ⟨272,2048,20,[⟨⟨2512468,18874368⟩,21,false⟩,⟨⟨2572767892,19327352832⟩,31,true⟩,⟨⟨61746441940,463856467968⟩,34,true⟩,⟨⟨3859081876,28991029248⟩,30,true⟩,⟨⟨5145442516,38654705664⟩,32,true⟩]⟩
private theorem v112 : l112.Valid := by decide +kernel
private def l113 : Leaf := ⟨336,2048,20,[⟨⟨6204628,37748736⟩,22,false⟩,⟨⟨1191286612,7247757312⟩,28,false⟩,⟨⟨565395796,3439853568⟩,19,true⟩]⟩
private theorem v113 : l113.Valid := by decide +kernel
private def l114 : Leaf := ⟨368,2048,20,[⟨⟨54354772,301989888⟩,25,false⟩,⟨⟨25797268,143327232⟩,16,false⟩,⟨⟨35221873492,195689447424⟩,28,true⟩]⟩
private theorem v114 : l114.Valid := by decide +kernel
private def l115 : Leaf := ⟨400,2048,20,[⟨⟨59073364,301989888⟩,25,false⟩,⟨⟨76559083732,391378894848⟩,29,true⟩,⟨⟨3780697204,19327352832⟩,31,true⟩]⟩
private theorem v115 : l115.Valid := by decide +kernel
private def l116 : Leaf := ⟨528,2048,20,[⟨⟨77947732,301989888⟩,25,false⟩,⟨⟨2494327348,9663676416⟩,30,false⟩,⟨⟨25255064404,97844723712⟩,27,true⟩,⟨⟨79818498388,309237645312⟩,35,true⟩]⟩
private theorem v116 : l116.Valid := by decide +kernel
private def l117 : Leaf := ⟨784,2048,20,[⟨⟨14462164,37748736⟩,22,false⟩,⟨⟨14057093332,36691771392⟩,24,false⟩,⟨⟨3702279700,9663676416⟩,30,true⟩,⟨⟨14809118932,38654705664⟩,32,true⟩]⟩
private theorem v117 : l117.Valid := by decide +kernel
private def l118 : Leaf := ⟨954,2048,20,[⟨⟨824788,1769472⟩,16,false⟩,⟨⟨13513322836,28991029248⟩,30,false⟩,⟨⟨81079937236,173946175488⟩,31,true⟩,⟨⟨13513321684,28991029248⟩,30,true⟩]⟩
private theorem v118 : l118.Valid := by decide +kernel
private def l119 : Leaf := ⟨1162,2048,20,[⟨⟨1506772,2654208⟩,15,false⟩,⟨⟨2742996628,4831838208⟩,29,true⟩]⟩
private theorem v119 : l119.Valid := by decide +kernel
private def l120 : Leaf := ⟨1274,2048,20,[]⟩
private theorem v120 : l120.Valid := by decide +kernel
private def l121 : Leaf := ⟨1296,2048,20,[⟨⟨2987380,4718592⟩,19,false⟩,⟨⟨4355600212,6879707136⟩,20,false⟩,⟨⟨6118154452,9663676416⟩,30,true⟩,⟨⟨1147162708,1811939328⟩,26,false⟩,⟨⟨30973393108,48922361856⟩,26,true⟩]⟩
private theorem v121 : l121.Valid := by decide +kernel
private def l122 : Leaf := ⟨1306,2048,20,[⟨⟨1128916,1769472⟩,16,false⟩,⟨⟨650255572,1019215872⟩,22,false⟩,⟨⟨731537524,1146617856⟩,19,true⟩,⟨⟨18496154836,28991029248⟩,30,true⟩]⟩
private theorem v122 : l122.Valid := by decide +kernel
private def l123 : Leaf := ⟨1360,2048,20,[⟨⟨25078996,37748736⟩,22,false⟩,⟨⟨4815141076,7247757312⟩,28,false⟩,⟨⟨3611355796,5435817984⟩,26,false⟩,⟨⟨1673812,2519424⟩,7,true⟩]⟩
private theorem v123 : l123.Valid := by decide +kernel
private def l124 : Leaf := ⟨1392,2048,20,[⟨⟨205349716,301989888⟩,25,false⟩,⟨⟨231018292,339738624⟩,22,false⟩,⟨⟨32486932,47775744⟩,16,true⟩]⟩
private theorem v124 : l124.Valid := by decide +kernel
private def l125 : Leaf := ⟨1786,2048,20,[⟨⟨263447380,301989888⟩,25,false⟩,⟨⟨65861524,75497472⟩,23,false⟩,⟨⟨197584372,226492416⟩,23,false⟩,⟨⟨4116340,4718592⟩,19,true⟩]⟩
private theorem v125 : l125.Valid := by decide +kernel
private def l126 : Leaf := ⟨1808,2048,20,[⟨⟨1600140628,1811939328⟩,26,false⟩,⟨⟨1200105460,1358954496⟩,24,false⟩,⟨⟨8534083636,9663676416⟩,30,true⟩,⟨⟨2400223348,2717908992⟩,25,false⟩]⟩
private theorem v126 : l126.Valid := by decide +kernel
private def l127 : Leaf := ⟨1872,2048,20,[⟨⟨17258068,18874368⟩,21,false⟩,⟨⟨9940647124,10871635968⟩,27,false⟩,⟨⟨7455485332,8153726976⟩,25,true⟩,⟨⟨276128308,301989888⟩,25,false⟩,⟨⟨212066547508,231928233984⟩,33,true⟩]⟩
private theorem v127 : l127.Valid := by decide +kernel
private def l128 : Leaf := ⟨1978,2048,20,[⟨⟨1709524,1769472⟩,16,false⟩,⟨⟨37345114324,38654705664⟩,32,false⟩,⟨⟨252079522516,260919263232⟩,30,true⟩,⟨⟨28008836308,28991029248⟩,30,true⟩]⟩
private theorem v128 : l128.Valid := by decide +kernel
private def l129 : Leaf := ⟨144,4096,21,[⟨⟨1332820,37748736⟩,22,false⟩,⟨⟨107958484,3057647616⟩,22,true⟩]⟩
private theorem v129 : l129.Valid := by decide +kernel
private def l130 : Leaf := ⟨250,4096,21,[⟨⟨216532,3538944⟩,17,false⟩,⟨⟨4730206420,77309411328⟩,33,false⟩,⟨⟨1182551572,19327352832⟩,31,false⟩,⟨⟨5846356,95551488⟩,17,true⟩]⟩
private theorem v130 : l130.Valid := by decide +kernel
private def l131 : Leaf := ⟨442,4096,21,[⟨⟨382420,3538944⟩,17,false⟩,⟨⟨8354085076,77309411328⟩,33,false⟩,⟨⟨2088521236,19327352832⟩,31,false⟩,⟨⟨6265564372,57982058496⟩,31,true⟩]⟩
private theorem v131 : l131.Valid := by decide +kernel
private def l132 : Leaf := ⟨624,4096,21,[⟨⟨92103508,603979776⟩,26,false⟩,⟨⟨69077620,452984832⟩,24,false⟩,⟨⟨147531988,967458816⟩,14,true⟩]⟩
private theorem v132 : l132.Valid := by decide +kernel
private def l133 : Leaf := ⟨656,4096,21,[⟨⟨96822100,603979776⟩,26,false⟩,⟨⟨49572915508,309237645312⟩,35,false⟩,⟨⟨24786455284,154618822656⟩,34,true⟩,⟨⟨435699316,2717908992⟩,25,true⟩]⟩
private theorem v133 : l133.Valid := by decide +kernel
private def l134 : Leaf := ⟨762,4096,21,[⟨⟨3514420,18874368⟩,21,false⟩,⟨⟨1799383348,9663676416⟩,30,true⟩,⟨⟨625492,3359232⟩,9,true⟩]⟩
private theorem v134 : l134.Valid := by decide +kernel
private def l135 : Leaf := ⟨848,4096,21,[⟨⟨15641812,75497472⟩,23,false⟩,⟨⟨36038727892,173946175488⟩,31,false⟩,⟨⟨27029045908,130459631616⟩,29,true⟩,⟨⟨14093524,68024448⟩,7,true⟩]⟩
private theorem v135 : l135.Valid := by decide +kernel
private def l136 : Leaf := ⟨912,4096,21,[⟨⟨134570836,603979776⟩,26,false⟩,⟨⟨4306266676,19327352832⟩,31,false⟩,⟨⟨43600950100,195689447424⟩,28,true⟩,⟨⟨8612535412,38654705664⟩,32,true⟩]⟩
private theorem v136 : l136.Valid := by decide +kernel
private def l137 : Leaf := ⟨1168,4096,21,[⟨⟨172319572,603979776⟩,26,false⟩,⟨⟨99256064212,347892350976⟩,32,false⟩,⟨⟨37221024052,130459631616⟩,29,true⟩,⟨⟨176455227124,618475290624⟩,36,true⟩]⟩
private theorem v137 : l137.Valid := by decide +kernel
private def l138 : Leaf := ⟨1210,4096,21,[⟨⟨1045972,3538944⟩,17,false⟩,⟨⟨44628148,150994944⟩,24,true⟩,⟨⟨2142160084,7247757312⟩,28,true⟩,⟨⟨1176724,3981312⟩,14,true⟩]⟩
private theorem v138 : l138.Valid := by decide +kernel
private def l139 : Leaf := ⟨1466,4096,21,[⟨⟨1267156,3538944⟩,17,false⟩,⟨⟨20761080148,57982058496⟩,31,false⟩,⟨⟨17517160756,48922361856⟩,26,false⟩,⟨⟨166088635732,463856467968⟩,34,true⟩]⟩
private theorem v139 : l139.Valid := by decide +kernel
private def l140 : Leaf := ⟨1680,4096,21,[⟨⟨1486894420,3623878656⟩,27,false⟩,⟨⟨1115170804,2717908992⟩,25,false⟩,⟨⟨7930103860,19327352832⟩,31,true⟩]⟩
private theorem v140 : l140.Valid := by decide +kernel
private def l141 : Leaf := ⟨2298,4096,21,[⟨⟨2979028,5308416⟩,16,false⟩,⟨⟨190657972,339738624⟩,22,false⟩,⟨⟨86770561492,154618822656⟩,34,true⟩,⟨⟨3050550100,5435817984⟩,26,true⟩]⟩
private theorem v141 : l141.Valid := by decide +kernel
private def l142 : Leaf := ⟨2490,4096,21,[⟨⟨2151892,3538944⟩,17,false⟩,⟨⟨11752198228,19327352832⟩,31,false⟩,⟨⟨8366555188,13759414272⟩,21,true⟩,⟨⟨35256593620,57982058496⟩,31,true⟩]⟩
private theorem v142 : l142.Valid := by decide +kernel
private def l143 : Leaf := ⟨2810,4096,21,[]⟩
private theorem v143 : l143.Valid := by decide +kernel
private def l144 : Leaf := ⟨3216,4096,21,[⟨⟨474309460,603979776⟩,26,false⟩,⟨⟨7588951444,9663676416⟩,30,true⟩,⟨⟨11383428628,14495514624⟩,29,true⟩,⟨⟨31656340,40310784⟩,11,true⟩]⟩
private theorem v144 : l144.Valid := by decide +kernel
private def l145 : Leaf := ⟨3258,4096,21,[⟨⟨4223188,5308416⟩,16,false⟩,⟨⟨480505204,603979776⟩,26,true⟩]⟩
private theorem v145 : l145.Valid := by decide +kernel
private def l146 : Leaf := ⟨3514,4096,21,[⟨⟨3036628,3538944⟩,17,false⟩,⟨⟨66336143572,77309411328⟩,33,false⟩,⟨⟨447768969940,521838526464⟩,31,true⟩,⟨⟨49752108244,57982058496⟩,31,true⟩]⟩
private theorem v146 : l146.Valid := by decide +kernel
private def l147 : Leaf := ⟨3600,4096,21,[⟨⟨530932564,603979776⟩,26,false⟩,⟨⟨19113572404,21743271936⟩,28,true⟩,⟨⟨398199412,452984832⟩,24,false⟩,⟨⟨850451284,967458816⟩,14,true⟩]⟩
private theorem v147 : l147.Valid := by decide +kernel
private def l148 : Leaf := ⟨3696,4096,21,[⟨⟨545088340,603979776⟩,26,false⟩,⟨⟨8721413524,9663676416⟩,30,true⟩]⟩
private theorem v148 : l148.Valid := by decide +kernel
private def l149 : Leaf := ⟨3728,4096,21,[⟨⟨25772212,28311552⟩,20,false⟩,⟨⟨35187660532,38654705664⟩,32,true⟩]⟩
private theorem v149 : l149.Valid := by decide +kernel
private def l150 : Leaf := ⟨3984,4096,21,[⟨⟨36722260,37748736⟩,22,false⟩,⟨⟨9400892212,9663676416⟩,30,false⟩,⟨⟨9400890196,9663676416⟩,30,false⟩,⟨⟨2644000372,2717908992⟩,25,true⟩]⟩
private theorem v150 : l150.Valid := by decide +kernel
private def l151 : Leaf := ⟨282,8192,22,[⟨⟨244180,7077888⟩,18,false⟩,⟨⟨42673565908,1236950581248⟩,37,false⟩,⟨⟨21336783220,618475290624⟩,36,true⟩,⟨⟨4000640212,115964116992⟩,32,true⟩]⟩
private theorem v151 : l151.Valid := by decide +kernel
private def l152 : Leaf := ⟨1424,8192,22,[⟨⟨105035572,603979776⟩,26,false⟩,⟨⟨797602132,4586471424⟩,21,false⟩,⟨⟨840272212,4831838208⟩,29,true⟩]⟩
private theorem v152 : l152.Valid := by decide +kernel
private def l153 : Leaf := ⟨1552,8192,22,[⟨⟨228942676,1207959552⟩,27,false⟩,⟨⟨1466887636,7739670528⟩,17,true⟩,⟨⟨108658324,573308928⟩,18,false⟩,⟨⟨175827946708,927712935936⟩,35,true⟩]⟩
private theorem v153 : l153.Valid := by decide +kernel
private def l154 : Leaf := ⟨1648,8192,22,[⟨⟨243098452,1207959552⟩,27,false⟩,⟨⟨182323828,905969664⟩,25,false⟩,⟨⟨389396692,1934917632⟩,15,true⟩]⟩
private theorem v154 : l154.Valid := by decide +kernel
private def l155 : Leaf := ⟨1936,8192,22,[⟨⟨285565780,1207959552⟩,27,false⟩,⟨⟨3252772756,13759414272⟩,21,true⟩,⟨⟨109657261396,463856467968⟩,34,true⟩,⟨⟨4569054004,19327352832⟩,31,true⟩]⟩
private theorem v155 : l155.Valid := by decide +kernel
private def l156 : Leaf := ⟨2192,8192,22,[⟨⟨323314516,1207959552⟩,27,false⟩,⟨⟨496611075412,1855425871872⟩,36,false⟩,⟨⟨13094237332,48922361856⟩,26,true⟩]⟩
private theorem v156 : l156.Valid := by decide +kernel
private def l157 : Leaf := ⟨2330,8192,22,[⟨⟨9061588,31850496⟩,17,false⟩]⟩
private theorem v157 : l157.Valid := by decide +kernel
private def l158 : Leaf := ⟨2672,8192,22,[⟨⟨394093396,1207959552⟩,27,false⟩,⟨⟨6305494420,19327352832⟩,31,true⟩]⟩
private theorem v158 : l158.Valid := by decide +kernel
private def l159 : Leaf := ⟨2704,8192,22,[⟨⟨398811988,1207959552⟩,27,false⟩,⟨⟨48455656660,146767085568⟩,26,false⟩,⟨⟨1437344308,4353564672⟩,13,true⟩,⟨⟨1794653812,5435817984⟩,26,true⟩]⟩
private theorem v159 : l159.Valid := by decide +kernel
private def l160 : Leaf := ⟨2896,8192,22,[⟨⟨427123540,1207959552⟩,27,false⟩,⟨⟨15376447540,43486543872⟩,29,true⟩,⟨⟨1281370420,3623878656⟩,27,false⟩]⟩
private theorem v160 : l160.Valid := by decide +kernel
private def l161 : Leaf := ⟨2960,8192,22,[⟨⟨1657565524,4586471424⟩,21,false⟩,⟨⟨894075837652,2473901162496⟩,38,true⟩,⟨⟨1746241876,4831838208⟩,29,true⟩]⟩
private theorem v161 : l161.Valid := by decide +kernel
private def l162 : Leaf := ⟨3472,8192,22,[⟨⟨512058196,1207959552⟩,27,false⟩,⟨⟨262173796660,618475290624⟩,36,false⟩,⟨⟨13825569844,32614907904⟩,27,false⟩,⟨⟨12289395412,28991029248⟩,30,true⟩]⟩
private theorem v162 : l162.Valid := by decide +kernel
private def l163 : Leaf := ⟨4378,8192,22,[⟨⟨17024212,31850496⟩,17,false⟩,⟨⟨23243721940,43486543872⟩,29,false⟩,⟨⟨1936975060,3623878656⟩,27,false⟩]⟩
private theorem v163 : l163.Valid := by decide +kernel
private def l164 : Leaf := ⟨5648,8192,22,[⟨⟨832922452,1207959552⟩,27,false⟩,⟨⟨26653518388,38654705664⟩,32,false⟩,⟨⟨269866873684,391378894848⟩,29,true⟩,⟨⟨852912618580,1236950581248⟩,37,true⟩]⟩
private theorem v164 : l164.Valid := by decide +kernel
private def l165 : Leaf := ⟨5744,8192,22,[⟨⟨52942420,75497472⟩,23,false⟩,⟨⟨847078516,1207959552⟩,27,false⟩,⟨⟨13553256340,19327352832⟩,31,true⟩,⟨⟨108426057364,154618822656⟩,34,true⟩]⟩
private theorem v165 : l165.Valid := by decide +kernel
private def l166 : Leaf := ⟨6032,8192,22,[⟨⟨13899124,18874368⟩,21,false⟩,⟨⟨227723243860,309237645312⟩,35,false⟩,⟨⟨64047162196,86973087744⟩,30,true⟩]⟩
private theorem v166 : l166.Valid := by decide +kernel
private def l167 : Leaf := ⟨6288,8192,22,[⟨⟨115911892,150994944⟩,24,false⟩,⟨⟨44510165812,57982058496⟩,31,false⟩,⟨⟨237387551284,309237645312⟩,35,true⟩]⟩
private theorem v167 : l167.Valid := by decide +kernel
private def l168 : Leaf := ⟨6426,8192,22,[⟨⟨5552596,7077888⟩,18,false⟩,⟨⟨2698557652,3439853568⟩,19,false⟩,⟨⟨14806900,18874368⟩,21,true⟩]⟩
private theorem v168 : l168.Valid := by decide +kernel
private def l169 : Leaf := ⟨6768,8192,22,[⟨⟨998073172,1207959552⟩,27,false⟩,⟨⟨11976876532,14495514624⟩,29,false⟩,⟨⟨236847412,286654464⟩,17,true⟩]⟩
private theorem v169 : l169.Valid := by decide +kernel
private def l170 : Leaf := ⟨6992,8192,22,[⟨⟨128888020,150994944⟩,24,false⟩,⟨⟨24746497876,28991029248⟩,30,false⟩,⟨⟨11744919892,13759414272⟩,21,true⟩]⟩
private theorem v170 : l170.Valid := by decide +kernel
private def l171 : Leaf := ⟨7056,8192,22,[⟨⟨48775348,56623104⟩,21,false⟩,⟨⟨14047300468,16307453952⟩,26,true⟩]⟩
private theorem v171 : l171.Valid := by decide +kernel
private def l172 : Leaf := ⟨7248,8192,22,[⟨⟨66803284,75497472⟩,23,false⟩,⟨⟨73049391316,82556485632⟩,22,false⟩,⟨⟨307829533780,347892350976⟩,32,true⟩,⟨⟨1803688660,2038431744⟩,23,false⟩]⟩
private theorem v172 : l172.Valid := by decide +kernel
private def l173 : Leaf := ⟨7568,8192,22,[⟨⟨1116037972,1207959552⟩,27,false⟩,⟨⟨35713215028,38654705664⟩,32,false⟩,⟨⟨361596302164,391378894848⟩,29,true⟩]⟩
private theorem v173 : l173.Valid := by decide +kernel
private def l174 : Leaf := ⟨1104,16384,23,[⟨⟨10180180,150994944⟩,24,false⟩,⟨⟨83396034676,1236950581248⟩,37,false⟩,⟨⟨59370810580,880602513408⟩,27,true⟩,⟨⟨83396041876,1236950581248⟩,37,true⟩]⟩
private theorem v174 : l174.Valid := by decide +kernel
private def l175 : Leaf := ⟨3152,16384,23,[⟨⟨464872276,2415919104⟩,28,false⟩,⟨⟨169445945044,880602513408⟩,27,false⟩,⟨⟨1489270996,7739670528⟩,17,true⟩]⟩
private theorem v175 : l175.Valid := by decide +kernel
private def l176 : Leaf := ⟨5200,16384,23,[⟨⟨766862164,2415919104⟩,28,false⟩,⟨⟨588950141140,1855425871872⟩,36,false⟩,⟨⟨2456729812,7739670528⟩,17,true⟩]⟩
private theorem v176 : l176.Valid := by decide +kernel
private def l177 : Leaf := ⟨5520,16384,23,[⟨⟨50878036,150994944⟩,24,false⟩,⟨⟨8242241716,24461180928⟩,25,false⟩,⟨⟨833585731156,2473901162496⟩,38,true⟩,⟨⟨4884289588,14495514624⟩,29,false⟩]⟩
private theorem v177 : l177.Valid := by decide +kernel
private def l178 : Leaf := ⟨6800,16384,23,[⟨⟨62674516,150994944⟩,24,false⟩,⟨⟨128357405524,309237645312⟩,35,false⟩,⟨⟨216603121780,521838526464⟩,31,true⟩]⟩
private theorem v178 : l178.Valid := by decide +kernel
private def l179 : Leaf := ⟨9296,16384,23,[⟨⟨85677652,150994944⟩,24,false⟩,⟨⟨789605245108,1391569403904⟩,34,false⟩,⟨⟨1579210487668,2783138807808⟩,35,true⟩,⟨⟨701871332500,1236950581248⟩,37,true⟩]⟩
private theorem v179 : l179.Valid := by decide +kernel
private def l180 : Leaf := ⟨11344,16384,23,[⟨⟨104552020,150994944⟩,24,false⟩,⟨⟨90332945524,130459631616⟩,29,false⟩,⟨⟨1083995346772,1565515579392⟩,31,true⟩,⟨⟨16937427412,24461180928⟩,25,false⟩]⟩
private theorem v180 : l180.Valid := by decide +kernel
private def l181 : Leaf := ⟨13392,16384,23,[⟨⟨370279252,452984832⟩,24,false⟩,⟨⟨63194313556,77309411328⟩,33,false⟩]⟩
private theorem v181 : l181.Valid := by decide +kernel
private def l182 : Leaf := ⟨13712,32768,24,[⟨⟨2022007636,4831838208⟩,29,false⟩,⟨⟨64704244276,154618822656⟩,34,false⟩,⟨⟨655130473300,1565515579392⟩,31,true⟩]⟩
private theorem v182 : l182.Valid := by decide +kernel
private def l183 : Leaf := ⟨14992,32768,24,[⟨⟨2210751316,4831838208⟩,29,false⟩,⟨⟨19896761908,43486543872⟩,29,true⟩,⟨⟨26529018004,57982058496⟩,31,true⟩,⟨⟨1131904784980,2473901162496⟩,38,true⟩]⟩
private theorem v183 : l183.Valid := by decide +kernel
private def l184 : Leaf := ⟨30096,32768,24,[⟨⟨4437926740,4831838208⟩,29,false⟩,⟨⟨2272218491188,2473901162496⟩,38,false⟩,⟨⟨284027311540,309237645312⟩,35,true⟩,⟨⟨14978002132,16307453952⟩,26,true⟩]⟩
private theorem v184 : l184.Valid := by decide +kernel
private def l185 : Leaf := ⟨31376,32768,24,[⟨⟨289166932,301989888⟩,25,false⟩,⟨⟨999360914644,1043677052928⟩,32,false⟩,⟨⟨592213875796,618475290624⟩,36,true⟩]⟩
private theorem v185 : l185.Valid := by decide +kernel

private def ls : List Leaf := [l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11,l12,l13,l14,l15,l16,l17,l18,l19,l20,l21,l22,l23,l24,l25,l26,l27,l28,l29,l30,l31,l32,l33,l34,l35,l36,l37,l38,l39,l40,l41,l42,l43,l44,l45,l46,l47,l48,l49,l50,l51,l52,l53,l54,l55,l56,l57,l58,l59,l60,l61,l62,l63,l64,l65,l66,l67,l68,l69,l70,l71,l72,l73,l74,l75,l76,l77,l78,l79,l80,l81,l82,l83,l84,l85,l86,l87,l88,l89,l90,l91,l92,l93,l94,l95,l96,l97,l98,l99,l100,l101,l102,l103,l104,l105,l106,l107,l108,l109,l110,l111,l112,l113,l114,l115,l116,l117,l118,l119,l120,l121,l122,l123,l124,l125,l126,l127,l128,l129,l130,l131,l132,l133,l134,l135,l136,l137,l138,l139,l140,l141,l142,l143,l144,l145,l146,l147,l148,l149,l150,l151,l152,l153,l154,l155,l156,l157,l158,l159,l160,l161,l162,l163,l164,l165,l166,l167,l168,l169,l170,l171,l172,l173,l174,l175,l176,l177,l178,l179,l180,l181,l182,l183,l184,l185]

private theorem valid : ∀ l ∈ ls, l.Valid := by
  intro l mem
  simp only [ls, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24,v25,v26,v27,v28,v29,v30,v31,v32,v33,v34,v35,v36,v37,v38,v39,v40,v41,v42,v43,v44,v45,v46,v47,v48,v49,v50,v51,v52,v53,v54,v55,v56,v57,v58,v59,v60,v61,v62,v63,v64,v65,v66,v67,v68,v69,v70,v71,v72,v73,v74,v75,v76,v77,v78,v79,v80,v81,v82,v83,v84,v85,v86,v87,v88,v89,v90,v91,v92,v93,v94,v95,v96,v97,v98,v99,v100,v101,v102,v103,v104,v105,v106,v107,v108,v109,v110,v111,v112,v113,v114,v115,v116,v117,v118,v119,v120,v121,v122,v123,v124,v125,v126,v127,v128,v129,v130,v131,v132,v133,v134,v135,v136,v137,v138,v139,v140,v141,v142,v143,v144,v145,v146,v147,v148,v149,v150,v151,v152,v153,v154,v155,v156,v157,v158,v159,v160,v161,v162,v163,v164,v165,v166,v167,v168,v169,v170,v171,v172,v173,v174,v175,v176,v177,v178,v179,v180,v181,v182,v183,v184,v185]

private def hit (r : ℕ) (l : Leaf) : Bool := decide (32768 % l.period = 0) && decide (r % l.period = l.seed)

private theorem all : (List.range 32768).all (fun r => ls.any (hit r)) = true := by decide +kernel

/-- Every row-224 height-six caller is paid by a buyer of cheap row-224 helpers away from
height six. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (buy : Buy P (2836+4608*t)) : P (2836+4608*t) ↔ P (9*(2836+4608*t)-1) := by
  obtain ⟨l, mem, h⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp all _ (List.mem_range.mpr (Nat.mod_lt t (by decide : 0 < 32768))))
  unfold hit at h
  obtain ⟨d, e⟩ := Bool.and_eq_true_iff.mp h
  have dv : l.period ∣ 32768 := Nat.dvd_of_mod_eq_zero (of_decide_eq_true d)
  have e' : t % 32768 % l.period = l.seed := of_decide_eq_true e
  rw [Nat.mod_mod_of_dvd _ dv] at e'
  have shape : t = l.seed+l.period*(t/l.period) := by
    rw [← e']
    exact (Nat.mod_add_div t l.period).symm
  have paid := Leaf.pays inv (valid l mem) (t/l.period) (by rw [← shape]; exact buy)
  rwa [← shape] at paid

/-- The whole height-six family of row 224 at the four-level rank. -/
theorem six {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith ThreeFourLevelRank.weight P (2836+4608*t)) :
    Q P (2836+4608*t) :=
  pay inv t (fun c cheap own pos unit size =>
    ThreeFourLevelRank.six_gate t below c cheap (Or.inl own) pos unit size)

/-- What is left: row 224 at heights 3, 4, 5 and 7, and the low guards of row 314. -/
def Remaining (P : ℕ → Prop) : Prop :=
  (∀ k, ¬2^8∣56+72*k → k%16≠9 → TriplingAgreementBelowWith ThreeFourLevelRank.weight P (244+288*k) →
    Q P (244+288*k)) ∧
  (∀ h, ¬(2^6∣46+162*h ∨ 2^7∣56+216*h ∨
    ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
    TriplingAgreementBelowWith ThreeFourLevelRank.weight P (82+288*h) → Q P (82+288*h))

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ThreeFourLevelRank.Remaining P ↔ Remaining P := by
  constructor
  · intro h
    exact ⟨fun k a _ b => h.1 k a b, h.2⟩
  · intro h
    refine ⟨fun k a below => ?_, h.2⟩
    by_cases s : k%16=9
    · obtain ⟨t,rfl⟩ : ∃ t, k=9+16*t := ⟨k/16, by omega⟩
      have e : 244+288*(9+16*t)=2836+4608*t := by omega
      rw [e] at below ⊢
      exact six inv t below
    · exact h.1 k a s below

private theorem invariant (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) :=
  (reachesOne_iff_shortcut n).trans
    ((shortcutReachesOne_step_iff n).symm.trans (reachesOne_iff_shortcut _).symm)

theorem collatz_iff_remaining : (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining ReachesOne :=
  ThreeFourLevelRank.collatz_iff_remaining.trans (remaining_iff invariant)

theorem open_steps_iff_remaining : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  ThreeFourLevelRank.open_steps_iff_remaining.trans (remaining_iff invariant)

#print axioms pay
#print axioms six
#print axioms collatz_iff_remaining
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row224HeightSixOwnRow
