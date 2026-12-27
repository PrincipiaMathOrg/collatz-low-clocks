import Collatz.Community.Ledger.Row224HeightThreeSignedTransfer

/-!
A kernel-checked chain certificate for B(Y) = 9 * 2^51 * Y - 908, Y positive.
The signed centres come from the construction of @kelvinleung (n-0cab5db41a)
and the chain method of @tcejvan19 (n-5248640565, n-a6134b358c).
This is the smaller independently generated tree of n-fe93d5d193.
Its 148 unit leaves use 307 helper comparisons. The third root branch
is the existing multiple-of-three trade. Each path uses at most five
helpers. No assertion about the callers outside this ball is assumed.
-/

namespace CollatzConjecture.Row224SignedChainCover

open ThreeHeightSixGateCertificates (Form value upper endpoint)
open ThreeLowPairRank (Q)
open CollatzSingleHeightReduction (SingleHeight weight)
open Row224HeightThreeSignedTransfer (caller)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private new_weight original_weight from Collatz.Community.Ledger.Row224HeightThreeSignedTransfer
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxHeartbeats 16000000
set_option maxRecDepth 60000

structure ChainHelper where
  helper : Form
  clock : ℕ
  flip : Bool

def ChainHelper.entry (g : ChainHelper) :=
  endpoint (if g.flip then upper g.helper else g.helper) g.clock

def ChainHelper.exitForm (g : ChainHelper) :=
  endpoint (if g.flip then g.helper else upper g.helper) g.clock

def ChainHelper.Valid (g : ChainHelper) (f : Form) : Prop :=
  0 < g.helper.constant ∧ g.helper.constant % 576 = 244 ∧
  576 ∣ g.helper.slope ∧ g.helper.constant < f.constant ∧
  g.helper.slope ≤ f.slope ∧ 2^g.clock ∣ g.helper.slope

instance (g : ChainHelper) (f : Form) : Decidable (g.Valid f) := by
  unfold ChainHelper.Valid
  infer_instance

def connects (f : Form) : Form → Form → List ChainHelper → Bool
  | x, y, [] => decide (x = y)
  | x, y, g :: gs => decide (g.Valid f ∧ x = g.entry) && connects f g.exitForm y gs

structure Chain where
  source : Form
  helpers : List ChainHelper

def Chain.Valid (c : Chain) : Prop :=
  0 < c.source.constant ∧ c.source.constant % 576 = 244 ∧ 576 ∣ c.source.slope ∧
  2^51 ∣ c.source.slope ∧
  connects c.source (endpoint c.source 51) (endpoint (upper c.source) 51) c.helpers = true

instance (c : Chain) : Decidable c.Valid := by
  unfold Chain.Valid
  infer_instance

variable {P : ℕ → Prop} {W : ℕ → ℕ}

private theorem row {f : Form} (u : ℕ) (base : f.constant % 576 = 244)
    (modulus : 576 ∣ f.slope) : value f u % 576 = 244 := by
  obtain ⟨a,ha⟩ := modulus
  unfold value
  rw [ha,Nat.mul_assoc,Nat.add_mul_mod_self_left,base]

private theorem walk (inv : ∀ n, P n ↔ P (shortcutStep n))
    (scale : ℕ) (sp : 0 < scale)
    (tariff : ∀ b, b % 576 = 244 → W b = scale * b) {f : Form} (u : ℕ)
    (fr : value f u % 576 = 244)
    (below : TriplingAgreementBelowWith W P (value f u))
    (x y : Form) (gs : List ChainHelper) (ok : connects f x y gs = true) :
    P (value x u) ↔ P (value y u) := by
  induction gs generalizing x with
  | nil =>
    have eq : x = y := of_decide_eq_true ok
    rw [eq]
  | cons g gs ih =>
    simp only [connects, Bool.and_eq_true] at ok
    obtain ⟨valid,hx⟩ : g.Valid f ∧ x = g.entry := of_decide_eq_true ok.1
    obtain ⟨pos,res,dvd,cheaper,slope,precise⟩ := valid
    have gr := row (f:=g.helper) u res dvd
    have pay : Q P (value g.helper u) := by
      apply below _ (by unfold value; omega) (by omega)
      rw [tariff _ gr, tariff _ fr]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.add_lt_add_of_lt_of_le cheaper (Nat.mul_le_mul_right u slope)) sp
    obtain ⟨lo,hi⟩ := endpoints_labels inv (f:=g.helper) (j:=g.clock) (k:=u) pos precise
    have joined := lo.symm.trans (pay.trans hi)
    rw [hx]
    refine Iff.trans ?_ (ih g.exitForm ok.2)
    cases rev : g.flip with
    | false => simpa [ChainHelper.entry,ChainHelper.exitForm,rev] using joined
    | true => simpa [ChainHelper.entry,ChainHelper.exitForm,rev] using joined.symm

theorem Chain.paid {c : Chain} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (valid : c.Valid) (scale : ℕ) (sp : 0 < scale)
    (tariff : ∀ b, b % 576 = 244 → W b = scale * b) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (value c.source u)) :
    Q P (value c.source u) := by
  obtain ⟨pos,res,dvd,precise,path⟩ := valid
  obtain ⟨lo,hi⟩ := endpoints_labels inv (f:=c.source) (j:=51) (k:=u) pos precise
  have hit := walk inv scale sp tariff u (row u res dvd) below _ _ _ path
  exact lo.trans (hit.trans hi.symm)

theorem Chain.current_paid {c : Chain} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (valid : c.Valid) (L u : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (value c.source u)) :
    Q P (value c.source u) := by
  apply Chain.paid inv valid 1 (by decide) _ u below
  intro b h
  rw [new_weight L b h,Nat.one_mul]

theorem Chain.original_paid {c : Chain} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (valid : c.Valid) (u : ℕ)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (value c.source u)) :
    Q P (value c.source u) :=
  Chain.paid inv valid 81000 (by decide) original_weight u below

def B (y : ℕ) := 20266198323167232*y-908
def source (r m : ℕ) : Form := ⟨B r,20266198323167232*m⟩

theorem value_source {r : ℕ} (rp : 0 < r) (m u : ℕ) :
    value (source r m) u = B (r+m*u) := by
  change 20266198323167232*r-908+20266198323167232*m*u =
    20266198323167232*(r+m*u)-908
  rw [Nat.mul_add,← Nat.mul_assoc]
  omega

def Fine (y : ℕ) : Prop :=
  y%6561 ∈ ([557,1772,1925,2162,2545,3566,5633,6536] : List ℕ)

instance (y : ℕ) : Decidable (Fine y) := by unfold Fine; infer_instance

/-- No refinement beyond modulus 6561 is needed outside these eight classes. -/
def Witness (y : ℕ) : Prop :=
  ∃ r m u gs, 0 < r ∧ 0 < m ∧ y = r+m*u ∧ m ∣ 59049 ∧
    (m ∣ 6561 ∨ Fine y) ∧ List.length gs ≤ 5 ∧ (Chain.mk (source r m) gs).Valid

private inductive Tree where
  | leaf (gs : List ChainHelper)
  | fork (left middle right : Tree)

private def admissible (r m : ℕ) (gs : List ChainHelper) : Prop :=
  0 < r ∧ 0 < m ∧ m ∣ 59049 ∧ (m ∣ 6561 ∨ (6561 ∣ m ∧ Fine r)) ∧
  gs.length ≤ 5 ∧ (Chain.mk (source r m) gs).Valid

private instance (r m : ℕ) (gs : List ChainHelper) : Decidable (admissible r m gs) := by
  unfold admissible
  infer_instance

private def check : Tree → ℕ → ℕ → Bool
  | .leaf gs, r, m => decide (admissible r m gs)
  | .fork a b c, r, m =>
    check a r (3*m) && (check b (r+m) (3*m) && check c (r+2*m) (3*m))

private theorem sound (t : Tree) (r m : ℕ) (ok : check t r m = true) (u : ℕ) :
    Witness (r+m*u) := by
  induction t generalizing r m u with
  | leaf gs =>
    have good : admissible r m gs := of_decide_eq_true ok
    obtain ⟨rp,mp,dm,split,sz,valid⟩ := good
    refine ⟨r,m,u,gs,rp,mp,rfl,dm,?_,sz,valid⟩
    rcases split with small | ⟨divides,refineClass⟩
    · exact Or.inl small
    right
    unfold Fine at refineClass ⊢
    obtain ⟨z,hz⟩ := divides
    rwa [hz,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  | fork a b c ia ib ic =>
    simp only [check,Bool.and_eq_true] at ok
    obtain ⟨v,hv⟩ : ∃ v : ℕ, u=3*v ∨ u=3*v+1 ∨ u=3*v+2 := ⟨u/3,by omega⟩
    rcases hv with eq | eq | eq
    · rw [show r+m*u = r+3*m*v by
        rw [eq,← Nat.mul_assoc,Nat.mul_comm m 3]]
      exact ia r (3*m) ok.1 v
    · rw [show r+m*u = r+m+3*m*v by
        rw [eq,Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm m 3]
        omega]
      exact ib (r+m) (3*m) ok.2.1 v
    · rw [show r+m*u = r+2*m+3*m*v by
        rw [eq,Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm m 3]
        omega]
      exact ic (r+2*m) (3*m) ok.2.2 v

private def book : Tree :=
  (.fork
    (.fork
      (.leaf [⟨⟨18014398509479284,162129586585337856⟩,54,false⟩])
      (.fork
        (.leaf [⟨⟨72057594037923892,486388759756013568⟩,54,false⟩,
                ⟨⟨48038396025264436,324259173170675712⟩,55,false⟩])
        (.leaf [⟨⟨234187180623261748,486388759756013568⟩,54,false⟩,
                ⟨⟨4878899596315828,10133099161583616⟩,50,false⟩])
        (.leaf [⟨⟨132105589069533940,162129586585337856⟩,54,false⟩]))
      (.fork
        (.fork
          (.leaf [⟨⟨56044795362831028,648518346341351424⟩,56,false⟩])
          (.fork
            (.leaf [⟨⟨181478384984398132,1297036692682702848⟩,57,false⟩,
                    ⟨⟨544435154953227892,3891110078048108544⟩,57,false⟩])
            (.fork
              (.fork
                (.leaf [⟨⟨1091242576376846452,20752587082923245568⟩,61,true⟩,
                        ⟨⟨545621288188424500,10376293541461622784⟩,60,false⟩,
                        ⟨⟨1841471847635930740,35019990702432976896⟩,57,false⟩])
                (.leaf [⟨⟨1001096450502237748,2594073385365405696⟩,58,false⟩,
                        ⟨⟨59391220085944372,153896443516551168⟩,46,false⟩,
                        ⟨⟨4833269863732,12524124635136⟩,34,false⟩,
                        ⟨⟨13198048907962420,34199209670344704⟩,47,true⟩])
                (.leaf [⟨⟨29852601263317983412,41505174165846491136⟩,62,false⟩,
                        ⟨⟨25188132315924582004,35019990702432976896⟩,57,false⟩]))
              (.fork
                (.fork
                  (.leaf [⟨⟨4423288522904308,81064793292668928⟩,53,false⟩,
                          ⟨⟨5732581925684039284,105059972107298930688⟩,57,false⟩])
                  (.fork
                    (.leaf [⟨⟨10733187852672784948,83010348331692982272⟩,63,false⟩])
                    (.leaf [⟨⟨153613215852948445492,332041393326771929088⟩,65,false⟩,
                            ⟨⟨20504889103417859188,44322175732766736384⟩,51,true⟩])
                    (.fork
                      (.leaf [⟨⟨176195786863470503284,664082786653543858176⟩,66,false⟩,
                              ⟨⟨94077193816017958708,354577405862133891072⟩,54,true⟩])
                      (.leaf [⟨⟨397556715747985135156,664082786653543858176⟩,66,false⟩])
                      (.leaf [⟨⟨618917644632499765300,664082786653543858176⟩,66,false⟩])))
                  (.leaf [⟨⟨59869679668582708468,83010348331692982272⟩,63,false⟩,
                          ⟨⟨75772563330549993076,105059972107298930688⟩,57,false⟩]))
                (.leaf [⟨⟨5157307306615809844,10376293541461622784⟩,60,false⟩,
                        ⟨⟨17405912159828364916,35019990702432976896⟩,57,false⟩])
                (.fork
                  (.leaf [⟨⟨22976191521163602100,83010348331692982272⟩,63,false⟩,
                          ⟨⟨29079242393972690548,105059972107298930688⟩,57,false⟩])
                  (.leaf [⟨⟨50646307631727934900,83010348331692982272⟩,63,false⟩,
                          ⟨⟨64099233096405667444,105059972107298930688⟩,57,false⟩])
                  (.leaf [⟨⟨19579105935573056308,20752587082923245568⟩,61,false⟩,
                          ⟨⟨344163971523705652,364791569817010176⟩,52,false⟩,
                          ⟨⟨149376723751540,158329674399744⟩,44,true⟩])))
              (.leaf [⟨⟨1069299111525791860,1297036692682702848⟩,57,false⟩,
                      ⟨⟨9623692003732147828,11673330234144325632⟩,57,false⟩]))
            (.leaf [⟨⟨1046169513439537204,1297036692682702848⟩,57,false⟩]))
          (.leaf [⟨⟨15262198737199732,20266198323167232⟩,51,false⟩,
                  ⟨⟨7631099368591924,10133099161583616⟩,50,false⟩]))
        (.leaf [⟨⟨12009599006320756,20266198323167232⟩,51,false⟩,
                ⟨⟨18014398509434932,30399297484750848⟩,50,false⟩,
                ⟨⟨9007199254716724,15199648742375424⟩,49,false⟩])
        (.fork
          (.leaf [⟨⟨200159983438686964,648518346341351424⟩,56,false⟩,
                  ⟨⟨3127499741228788,10133099161583616⟩,50,false⟩])
          (.fork
            (.leaf [⟨⟨4336799641171444,20266198323167232⟩,51,false⟩,
                    ⟨⟨19515598385270644,91197892454252544⟩,50,false⟩])
            (.leaf [⟨⟨1419801482525094964,2594073385365405696⟩,58,false⟩])
            (.leaf [⟨⟨1142246305490115700,1297036692682702848⟩,57,false⟩]))
          (.leaf [⟨⟨39531596729140468,40532396646334464⟩,52,false⟩,
                  ⟨⟨88946092640520244,91197892454252544⟩,50,false⟩,
                  ⟨⟨44473046320259380,45598946227126272⟩,49,false⟩]))))
    (.fork
      (.fork
        (.fork
          (.fork
            (.leaf [⟨⟨2668799779182388,324259173170675712⟩,55,true⟩,
                    ⟨⟨6004799503160500,729583139634020352⟩,53,false⟩,
                    ⟨⟨1000799917189876,121597189939003392⟩,52,false⟩,
                    ⟨⟨10180663156,1236950581248⟩,37,false⟩,
                    ⟨⟨281474976663604,34199209670344704⟩,47,true⟩])
            (.leaf [⟨⟨443020763344288564,1297036692682702848⟩,57,false⟩])
            (.fork
              (.leaf [⟨⟨583577551714563892,2594073385365405696⟩,58,false⟩,
                      ⟨⟨875366327571763060,3891110078048108544⟩,57,false⟩])
              (.leaf [⟨⟨181033585021212724,324259173170675712⟩,55,false⟩,
                      ⟨⟨114560315521227892,205195258022068224⟩,48,true⟩,
                      ⟨⟨6364461973393972,11399736556781568⟩,47,true⟩])
              (.fork
                (.leaf [⟨⟨770986602874948852,2594073385365405696⟩,58,true⟩,
                        ⟨⟨3903119677054429300,13132496513412366336⟩,54,false⟩,
                        ⟨⟨770986602874944820,2594073385365405696⟩,58,false⟩,
                        ⟨⟨27104997757313332,91197892454252544⟩,50,false⟩])
                (.fork
                  (.leaf [⟨⟨8723614567093760116,41505174165846491136⟩,62,false⟩,
                          ⟨⟨57504295242064180,273593677362757632⟩,50,false⟩])
                  (.fork
                    (.leaf [⟨⟨60156460326335829364,332041393326771929088⟩,65,false⟩])
                    (.leaf [⟨⟨170836924768593159412,332041393326771929088⟩,65,false⟩])
                    (.leaf [⟨⟨35189673651356301172,41505174165846491136⟩,62,false⟩,
                            ⟨⟨260958578408182324,307792887033102336⟩,47,true⟩]))
                  (.leaf [⟨⟨72787461355316207476,83010348331692982272⟩,63,false⟩,
                          ⟨⟨30707210259273928564,35019990702432976896⟩,57,false⟩]))
                (.fork
                  (.leaf [⟨⟨1666912573190144116,5188146770730811392⟩,59,false⟩,
                          ⟨⟨39068263434143476,121597189939003392⟩,52,true⟩])
                  (.leaf [⟨⟨54340717281606666676,83010348331692982272⟩,63,false⟩])
                  (.leaf [⟨⟨41005416696085473652,41505174165846491136⟩,62,false⟩])))))
          (.leaf [⟨⟨464371161577731892,1297036692682702848⟩,57,false⟩,
                  ⟨⟨522417556774968436,1459166279268040704⟩,54,false⟩,
                  ⟨⟨522417556774956340,1459166279268040704⟩,54,false⟩])
          (.fork
            (.leaf [⟨⟨149452787634212404,648518346341351424⟩,56,false⟩,
                    ⟨⟨41048434102132,178120883699712⟩,41,false⟩,
                    ⟨⟨109462490939188,474989023199232⟩,44,true⟩,
                    ⟨⟨42033596522002228,182395784908505088⟩,51,true⟩,
                    ⟨⟨149452787634210100,648518346341351424⟩,56,true⟩])
            (.leaf [⟨⟨182812784874002164,324259173170675712⟩,55,true⟩,
                    ⟨⟨822657531933010036,1459166279268040704⟩,54,false⟩,
                    ⟨⟨182812784873997556,324259173170675712⟩,55,false⟩,
                    ⟨⟨401688248003380,712483534798848⟩,43,false⟩,
                    ⟨⟨19281035904632884,34199209670344704⟩,47,true⟩])
            (.fork
              (.fork
                (.leaf [⟨⟨258577045271901748,2594073385365405696⟩,58,false⟩,
                        ⟨⟨145449587965427956,1459166279268040704⟩,54,false⟩])
                (.leaf [⟨⟨4493072694908164276,10376293541461622784⟩,60,true⟩,
                        ⟨⟨17972290779632655796,41505174165846491136⟩,62,false⟩,
                        ⟨⟨631838347721441524,1459166279268040704⟩,54,false⟩])
                (.leaf [⟨⟨15903674417457381556,20752587082923245568⟩,61,false⟩,
                        ⟨⟨1228520992100212,1603087953297408⟩,41,false⟩,
                        ⟨⟨3276055978934068,4274901208793088⟩,44,true⟩,
                        ⟨⟨546009329822068,712483534798848⟩,43,true⟩]))
              (.leaf [⟨⟨3280844528541704116,5188146770730811392⟩,59,false⟩])
              (.fork
                (.leaf [⟨⟨3340151190301309876,10376293541461622784⟩,60,false⟩])
                (.leaf [⟨⟨13597831408243701556,20752587082923245568⟩,61,false⟩])
                (.fork
                  (.fork
                    (.fork
                      (.leaf [⟨⟨3039312657168116020,83010348331692982272⟩,63,false⟩,
                              ⟨⟨38947129577500028212,1063732217586401673216⟩,54,false⟩])
                      (.leaf [⟨⟨245675430141859564660,664082786653543858176⟩,66,true⟩,
                              ⟨⟨131174845146544646260,354577405862133891072⟩,54,false⟩,
                              ⟨⟨5758017893949822004,15564440312192434176⟩,59,false⟩])
                      (.leaf [⟨⟨116759089756593543412,166020696663385964544⟩,64,false⟩]))
                    (.leaf [⟨⟨18394027041034332532,41505174165846491136⟩,62,false⟩,
                            ⟨⟨2182494419419584628,4924686192529637376⟩,51,false⟩,
                            ⟨⟨3879990078968160820,8754997675608244224⟩,55,true⟩])
                    (.leaf [⟨⟨16114542548158248436,20752587082923245568⟩,61,false⟩,
                            ⟨⟨32229085096316496628,41505174165846491136⟩,62,false⟩]))
                  (.leaf [⟨⟨27511965012538686196,41505174165846491136⟩,62,false⟩])
                  (.fork
                    (.leaf [⟨⟨27564682045213902196,83010348331692982272⟩,63,false⟩])
                    (.leaf [⟨⟨863043721184034676,1297036692682702848⟩,57,false⟩,
                            ⟨⟨6904349769472256116,10376293541461622784⟩,60,false⟩])
                    (.leaf [⟨⟨10363114283292818164,10376293541461622784⟩,60,false⟩])))))))
        (.fork
          (.leaf [⟨⟨176140785426028660,1297036692682702848⟩,57,false⟩,
                  ⟨⟨8063085270196,59373627899904⟩,41,false⟩,
                  ⟨⟨1548112371861556,11399736556781568⟩,47,true⟩])
          (.leaf [⟨⟨304243174826800948,648518346341351424⟩,56,false⟩,
                  ⟨⟨27854294570164,59373627899904⟩,41,false⟩,
                  ⟨⟨297112475410804,633318697598976⟩,46,true⟩])
          (.fork
            (.leaf [⟨⟨5420999551464244,20266198323167232⟩,51,false⟩,
                    ⟨⟨43367996411701300,162129586585337856⟩,54,true⟩,
                    ⟨⟨4065749663597812,15199648742375424⟩,49,false⟩])
            (.leaf [⟨⟨1558579071042588340,2594073385365405696⟩,58,false⟩])
            (.fork
              (.leaf [⟨⟨1615513466331804916,5188146770730811392⟩,59,false⟩,
                      ⟨⟨50484795822847540,162129586585337856⟩,54,false⟩])
              (.leaf [⟨⟨6532999459457140,10133099161583616⟩,50,false⟩,
                      ⟨⟨132293239053999220,205195258022068224⟩,48,true⟩,
                      ⟨⟨78395993513481268,121597189939003392⟩,52,true⟩])
              (.leaf [⟨⟨634284747519044212,648518346341351424⟩,56,false⟩,
                      ⟨⟨44598146309932276,45598946227126272⟩,49,false⟩]))))
        (.leaf [⟨⟨60047995031605108,81064793292668928⟩,53,false⟩,
                ⟨⟨120095990063098228,162129586585337856⟩,54,false⟩]))
      (.fork
        (.leaf [⟨⟨58640620148020,316659348799488⟩,45,false⟩,
                ⟨⟨11258999068422196,60798594969501696⟩,51,true⟩,
                ⟨⟨117281240295796,633318697598976⟩,46,false⟩])
        (.fork
          (.leaf [⟨⟨28022397681414196,162129586585337856⟩,54,false⟩,
                  ⟨⟨15762598695775540,91197892454252544⟩,50,false⟩,
                  ⟨⟨109462490939188,633318697598976⟩,46,false⟩,
                  ⟨⟨41048434102132,237494511599616⟩,43,true⟩])
          (.leaf [⟨⟨41032796604930676,81064793292668928⟩,53,false⟩])
          (.leaf [⟨⟨1088870309906464180,1297036692682702848⟩,57,false⟩]))
        (.leaf [⟨⟨34527597143172148,40532396646334464⟩,52,false⟩,
                ⟨⟨134873426339956,158329674399744⟩,44,false⟩,
                ⟨⟨138110388572580148,162129586585337856⟩,54,false⟩]))
      (.fork
        (.fork
          (.leaf [⟨⟨31274997412276,316659348799488⟩,45,false⟩,
                  ⟨⟨750599937894772,7599824371187712⟩,48,true⟩,
                  ⟨⟨72057594037923892,729583139634020352⟩,53,false⟩,
                  ⟨⟨500399958596212,5066549580791808⟩,49,false⟩,
                  ⟨⟨6004799503087924,60798594969501696⟩,51,false⟩])
          (.leaf [⟨⟨560447953628324788,1297036692682702848⟩,57,false⟩])
          (.fork
            (.fork
              (.fork
                (.fork
                  (.leaf [⟨⟨98053680775885876,10376293541461622784⟩,60,false⟩,
                          ⟨⟨1149066571579444,121597189939003392⟩,52,false⟩,
                          ⟨⟨46537196149422388,4924686192529637376⟩,51,false⟩])
                  (.leaf [⟨⟨28454545556771432500,83010348331692982272⟩,63,false⟩])
                  (.leaf [⟨⟨14031165416833937908,20752587082923245568⟩,61,true⟩,
                          ⟨⟨624311498344230964,923378661099307008⟩,47,false⟩]))
                (.leaf [⟨⟨938231389037047348,2594073385365405696⟩,58,false⟩,
                        ⟨⟨32211618428404,89060441849856⟩,40,false⟩,
                        ⟨⟨593724550874937652,1641562064176545792⟩,51,false⟩])
                (.leaf [⟨⟨450730629373046068,648518346341351424⟩,56,false⟩,
                        ⟨⟨213920982300094516,307792887033102336⟩,47,false⟩]))
              (.fork
                (.leaf [⟨⟨2894165093869034932,20752587082923245568⟩,61,false⟩])
                (.leaf [⟨⟨1226461765188759796,2594073385365405696⟩,58,false⟩,
                        ⟨⟨3593149702690996,7599824371187712⟩,48,false⟩,
                        ⟨⟨757930015402804,1603087953297408⟩,41,true⟩,
                        ⟨⟨7186299405383476,15199648742375424⟩,49,true⟩])
                (.leaf [⟨⟨130697055852743476,162129586585337856⟩,54,false⟩,
                        ⟨⟨36758546958583540,45598946227126272⟩,49,true⟩]))
              (.leaf [⟨⟨30468797479000180,40532396646334464⟩,52,false⟩,
                      ⟨⟨77124143618715700,102597629011034112⟩,47,false⟩]))
            (.fork
              (.leaf [⟨⟨254425578948731188,1297036692682702848⟩,57,false⟩,
                      ⟨⟨20125460834807860,102597629011034112⟩,47,false⟩])
              (.leaf [⟨⟨10730799112129588,20266198323167232⟩,51,false⟩])
              (.leaf [⟨⟨2238233414807728180,2594073385365405696⟩,58,false⟩,
                      ⟨⟨88523880175497268,102597629011034112⟩,47,false⟩]))
            (.fork
              (.fork
                (.leaf [⟨⟨4251101514928928884,41505174165846491136⟩,62,false⟩])
                (.leaf [⟨⟨9043079785105521844,20752587082923245568⟩,61,false⟩,
                        ⟨⟨715321740813941044,1641562064176545792⟩,51,false⟩])
                (.leaf [⟨⟨31921217625493256500,41505174165846491136⟩,62,false⟩,
                        ⟨⟨236720455413657652,307792887033102336⟩,47,false⟩]))
              (.fork
                (.leaf [⟨⟨830886331252156660,3891110078048108544⟩,57,true⟩,
                        ⟨⟨8862787533356337844,41505174165846491136⟩,62,false⟩,
                        ⟨⟨1622824865726644,7599824371187712⟩,48,false⟩,
                        ⟨⟨350530170996930868,1641562064176545792⟩,51,false⟩])
                (.leaf [⟨⟨22697845588638480628,41505174165846491136⟩,62,false⟩,
                        ⟨⟨168322036072968244,307792887033102336⟩,47,false⟩])
                (.fork
                  (.fork
                    (.leaf [⟨⟨16236846063964737460,166020696663385964544⟩,64,false⟩,
                            ⟨⟨270919665084002356,2770135983297921024⟩,47,false⟩])
                    (.leaf [⟨⟨143154156570186777652,332041393326771929088⟩,65,false⟩,
                            ⟨⟨1194298326183309364,2770135983297921024⟩,47,false⟩])
                    (.leaf [⟨⟨63458655253111008820,83010348331692982272⟩,63,false⟩]))
                  (.leaf [⟨⟨52025385206511415540,83010348331692982272⟩,63,false⟩])
                  (.leaf [⟨⟨39847750658537871412,41505174165846491136⟩,62,false⟩,
                          ⟨⟨9961937664634464436,10376293541461622784⟩,60,false⟩])))
              (.leaf [⟨⟨10105855163837778484,10376293541461622784⟩,60,false⟩,
                      ⟨⟨99923616732278836,102597629011034112⟩,47,false⟩]))))
        (.fork
          (.fork
            (.leaf [⟨⟨22684798123046452,324259173170675712⟩,55,false⟩,
                    ⟨⟨9570149208159220,136796838681378816⟩,49,true⟩,
                    ⟨⟨2392537302036532,34199209670344704⟩,47,false⟩])
            (.leaf [⟨⟨1046169513439545844,2594073385365405696⟩,58,false⟩,
                    ⟨⟨147117587827427380,364791569817010176⟩,52,false⟩])
            (.leaf [⟨⟨477715160473667380,648518346341351424⟩,56,false⟩,
                    ⟨⟨25192010415599668,34199209670344704⟩,47,false⟩]))
          (.fork
            (.fork
              (.fork
                (.leaf [⟨⟨417518898787664308,20752587082923245568⟩,61,false⟩])
                (.leaf [⟨⟨916880990803587892,2594073385365405696⟩,58,false⟩,
                        ⟨⟨2750642972410695220,7782220156096217088⟩,58,true⟩,
                        ⟨⟨1160427503985788980,3283124128353091584⟩,52,false⟩])
                (.leaf [⟨⟨14252576954069805364,20752587082923245568⟩,61,false⟩,
                        ⟨⟨211387707509698612,307792887033102336⟩,47,false⟩]))
              (.fork
                (.leaf [⟨⟨5446723816002685492,41505174165846491136⟩,62,false⟩,
                        ⟨⟨40391659157975092,307792887033102336⟩,47,false⟩])
                (.leaf [⟨⟨9640890935642438452,20752587082923245568⟩,61,true⟩,
                        ⟨⟨4575657221408423476,9849372385059274752⟩,52,false⟩])
                (.leaf [⟨⟨2069802495410438260,2594073385365405696⟩,58,false⟩]))
              (.fork
                (.leaf [⟨⟨10058409834430071988,41505174165846491136⟩,62,false⟩])
                (.fork
                  (.leaf [⟨⟨7964489296570738996,41505174165846491136⟩,62,false⟩,
                          ⟨⟨140000788416274804,729583139634020352⟩,53,false⟩,
                          ⟨⟨59062832613108532,307792887033102336⟩,47,true⟩])
                  (.leaf [⟨⟨43599094703705819188,83010348331692982272⟩,63,false⟩,
                          ⟨⟨484981384872456244,923378661099307008⟩,47,false⟩])
                  (.fork
                    (.leaf [⟨⟨371193806324323252,1297036692682702848⟩,57,false⟩,
                            ⟨⟨88086030211727668,307792887033102336⟩,47,true⟩,
                            ⟨⟨792774271905558580,2770135983297921024⟩,47,false⟩])
                    (.leaf [⟨⟨12856629928830256180,20752587082923245568⟩,61,false⟩])
                    (.leaf [⟨⟨158193271651770734068,166020696663385964544⟩,64,false⟩,
                            ⟨⟨2639531594104172596,2770135983297921024⟩,47,false⟩])))
                (.leaf [⟨⟨4716065743124300020,5188146770730811392⟩,59,false⟩])))
            (.leaf [⟨⟨1334399889591250228,2594073385365405696⟩,58,false⟩,
                    ⟨⟨17592186044411956,34199209670344704⟩,47,false⟩])
            (.fork
              (.leaf [⟨⟨2932121357395186420,10376293541461622784⟩,60,false⟩,
                      ⟨⟨28991922601193524,102597629011034112⟩,47,false⟩])
              (.leaf [⟨⟨798860733901963444,1297036692682702848⟩,57,false⟩])
              (.leaf [⟨⟨1231206298129528372,1297036692682702848⟩,57,false⟩,
                      ⟨⟨1385107085395721332,1459166279268040704⟩,54,false⟩,
                      ⟨⟨923404723597149940,972777519512027136⟩,55,false⟩,
                      ⟨⟨97390341941882932,102597629011034112⟩,47,false⟩])))
          (.fork
            (.fork
              (.leaf [⟨⟨505292758191872308,5188146770730811392⟩,59,false⟩,
                      ⟨⟨9992361673224244,102597629011034112⟩,47,false⟩])
              (.fork
                (.leaf [⟨⟨5959133373605756212,41505174165846491136⟩,62,false⟩])
                (.leaf [⟨⟨19794191428887918004,41505174165846491136⟩,62,false⟩,
                        ⟨⟨146789200354603060,307792887033102336⟩,47,false⟩])
                (.fork
                  (.fork
                    (.leaf [⟨⟨3736583276018885812,41505174165846491136⟩,62,false⟩,
                            ⟨⟨83128943121869620,923378661099307008⟩,47,true⟩])
                    (.leaf [⟨⟨70286565325204218484,166020696663385964544⟩,64,false⟩,
                            ⟨⟨1647341374809468916,3891110078048108544⟩,57,false⟩])
                    (.leaf [⟨⟨251253595092665713204,332041393326771929088⟩,65,false⟩,
                            ⟨⟨2944378067492171764,3891110078048108544⟩,57,false⟩]))
                  (.leaf [⟨⟨6261201970834709044,10376293541461622784⟩,60,false⟩,
                          ⟨⟨50089615766677557748,83010348331692982272⟩,63,true⟩])
                  (.leaf [⟨⟨9719966484655246900,10376293541461622784⟩,60,false⟩,
                          ⟨⟨8009005587331636,8549802417586176⟩,45,true⟩,
                          ⟨⟨4100610860713926964,4377498837804122112⟩,54,true⟩])))
              (.fork
                (.fork
                  (.fork
                    (.leaf [⟨⟨36704234000114740,1297036692682702848⟩,57,false⟩,
                            ⟨⟨725840564943412,25649407252758528⟩,45,true⟩,
                            ⟨⟨371630369251156276,13132496513412366336⟩,54,true⟩])
                    (.leaf [⟨⟨15009593543285843188,41505174165846491136⟩,62,false⟩])
                    (.leaf [⟨⟨57689303197136014324,83010348331692982272⟩,63,false⟩,
                            ⟨⟨1925148103212527668,2770135983297921024⟩,47,false⟩]))
                  (.leaf [⟨⟨34717329038586419956,83010348331692982272⟩,63,false⟩])
                  (.leaf [⟨⟨62387445149150707252,83010348331692982272⟩,63,false⟩,
                          ⟨⟨6425708843334196,8549802417586176⟩,45,true⟩,
                          ⟨⟨3289962927787237684,4377498837804122112⟩,54,true⟩]))
                (.leaf [⟨⟨24405877447315298164,41505174165846491136⟩,62,false⟩,
                        ⟨⟨180988410024947764,307792887033102336⟩,47,false⟩])
                (.leaf [⟨⟨2390058468912336436,2594073385365405696⟩,58,false⟩,
                        ⟨⟨16132894665158306548,17509995351216488448⟩,56,true⟩,
                        ⟨⟨672203944381594420,729583139634020352⟩,53,false⟩,
                        ⟨⟨283586039035981876,307792887033102336⟩,47,false⟩])))
            (.fork
              (.fork
                (.leaf [⟨⟨2884676027987449396,41505174165846491136⟩,62,false⟩,
                        ⟨⟨2817066433571956,40532396646334464⟩,52,true⟩])
                (.leaf [⟨⟨1044983380204353844,2594073385365405696⟩,58,true⟩,
                        ⟨⟨3967671271713406516,9849372385059274752⟩,52,false⟩])
                (.leaf [⟨⟨15277396069275891508,20752587082923245568⟩,61,false⟩,
                        ⟨⟨226587356252074036,307792887033102336⟩,47,false⟩]))
              (.leaf [⟨⟨5622271534811162548,10376293541461622784⟩,60,false⟩])
              (.fork
                (.leaf [⟨⟨6054024032421128308,20752587082923245568⟩,61,false⟩,
                        ⟨⟨89790517570695220,307792887033102336⟩,47,false⟩])
                (.leaf [⟨⟨1621444132507772980,2594073385365405696⟩,58,false⟩])
                (.leaf [⟨⟨2486135260962911476,2594073385365405696⟩,58,false⟩,
                        ⟨⟨294985775592763444,307792887033102336⟩,47,false⟩])))
            (.leaf [⟨⟨621830348549523316,648518346341351424⟩,56,false⟩,
                    ⟨⟨32791834786787380,34199209670344704⟩,47,false⟩])))
        (.fork
          (.fork
            (.leaf [⟨⟨34694397129370420,324259173170675712⟩,55,false⟩])
            (.leaf [⟨⟨35695197046565236,81064793292668928⟩,53,false⟩,
                    ⟨⟨8923799261632564,20266198323167232⟩,51,false⟩,
                    ⟨⟨17847598523244724,40532396646334464⟩,52,true⟩])
            (.fork
              (.leaf [⟨⟨83622393081050932,324259173170675712⟩,55,false⟩,
                      ⟨⟨7839599351346676,30399297484750848⟩,50,false⟩,
                      ⟨⟨31358397405377332,121597189939003392⟩,52,true⟩])
              (.leaf [⟨⟨766835136551771956,1297036692682702848⟩,57,false⟩,
                      ⟨⟨60657857481142324,102597629011034112⟩,47,false⟩])
              (.leaf [⟨⟨2398361401558683892,2594073385365405696⟩,58,false⟩,
                      ⟨⟨94857067151487028,102597629011034112⟩,47,false⟩])))
          (.leaf [⟨⟨848678329780032052,1297036692682702848⟩,57,false⟩,
                  ⟨⟨212169582445002868,324259173170675712⟩,55,false⟩])
          (.leaf [⟨⟨320255973501898996,324259173170675712⟩,55,false⟩,
                  ⟨⟨11258999068422196,11399736556781568⟩,47,false⟩]))))
    (.leaf [⟨⟨40532396646333556,40532396646334464⟩,52,false⟩]))

private theorem verified : check book 1 1 = true := by decide +kernel

theorem chain_exists {y : ℕ} (yp : 0 < y) : Witness y := by
  have hit := sound book 1 1 verified (y-1)
  rwa [show 1 + 1 * (y-1) = y by omega] at hit

private theorem all_paid (inv : ∀ n, P n ↔ P (shortcutStep n))
    (scale : ℕ) (sp : 0 < scale) (tariff : ∀ b, b % 576 = 244 → W b = scale * b)
    {y : ℕ} (yp : 0 < y) (below : TriplingAgreementBelowWith W P (B y)) :
    Q P (B y) := by
  obtain ⟨r,m,u,gs,rp,_,eq,_,_,_,valid⟩ := chain_exists yp
  have eq' : value (source r m) u = B y := (value_source rp m u).trans (congrArg B eq.symm)
  rw [← eq'] at below ⊢
  exact Chain.paid inv valid scale sp tariff u below

theorem current_paid (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L : ℕ) {y : ℕ} (yp : 0 < y)
    (below : TriplingAgreementBelowWith (weight L) P (B y)) : Q P (B y) := by
  apply all_paid inv 1 (by decide) _ yp below
  intro b h
  rw [new_weight L b h,Nat.one_mul]

theorem original_paid (inv : ∀ n, P n ↔ P (shortcutStep n))
    {y : ℕ} (yp : 0 < y)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B y)) : Q P (B y) :=
  all_paid inv 81000 (by decide) original_weight yp below

/-- The deeper fibres are subsets, by exact equality of callers. -/
theorem all_depths (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ)
    {K y : ℕ} (deep : 51 ≤ K) (yp : 0 < y)
    (below : TriplingAgreementBelowWith (weight L) P (9*2^K*y-908)) :
    Q P (9*2^K*y-908) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le deep
  have eq : 9*2^K*y-908 = B (2^d*y) := by
    rw [hd,pow_add]
    change 9*(2^51*2^d)*y-908 = 9*2^51*(2^d*y)-908
    simp only [Nat.mul_assoc]
  rw [eq] at below ⊢
  exact current_paid inv L (Nat.mul_pos (Nat.two_pow_pos _) yp) below

def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ t : ℕ, ¬ 2^45 ∣ t+2 → TriplingAgreementBelowWith (weight L) P (caller t) → Q P (caller t)

theorem single_height_iff_remaining (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    SingleHeight L P ↔ Remaining L P := by
  constructor
  · exact fun all t _ below => all t below
  intro rest t below
  by_cases hit : 2^45 ∣ t+2
  · obtain ⟨y,hy⟩ := hit
    change t+2 = 35184372088832*y at hy
    have yp : 0 < y := by omega
    have eq : 244+576*t = B y := by unfold B; omega
    rw [eq] at below ⊢
    exact current_paid inv L yp below
  exact rest t hit below

theorem open_steps_iff_remaining {L : ℕ} (big : 2^31 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (CollatzSingleHeightReduction.open_steps_iff_single_height big).trans
    (single_height_iff_remaining invariant L)

#print axioms Chain.current_paid
#print axioms Chain.original_paid
#print axioms chain_exists
#print axioms current_paid
#print axioms original_paid
#print axioms all_depths
#print axioms single_height_iff_remaining
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row224SignedChainCover
