import Collatz.Community.Ledger.SuffixSafeDelayedGateSupport
import Collatz.Community.Ledger.SuffixSafeOrdinaryClockSeparation
import Collatz.Community.Ledger.SuffixSafeAffineOrdinaryWalks
import Collatz.Community.Ledger.SuffixSafeCofinalBandRemoval
import Collatz.Community.Ledger.SuffixSafeBandIsolation
import Collatz.Community.Ledger.SuffixSafeBand61151

namespace CollatzConjecture.SuffixSafeWallet.DelayedGate
open Function AffineWalks FiniteCore CompressedRuns BandGate
open OriginalWalletCappedContact (CappedMeet)
open private cheap_walk_meets from Collatz.Community.Ledger.SuffixSafeBandIsolation
open private peak_join_zero from Collatz.Community.Ledger.SuffixSafeCompressedRuns
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def m (v : ℕ) := Lift10897.small (index v)
def w (v : ℕ) := Lift10897.landing (index v)
private def headRows : List Line := [
  ⟨1679819323461677843716,2875319994335606341632⟩,
  ⟨3359638646923355687432,5750639988671212683264⟩,
  ⟨2239759097948903791621,3833759992447475122176⟩,
  ⟨4479518195897807583242,7667519984894950244352⟩,
  ⟨2986345463931871722161,5111679989929966829568⟩,
  ⟨5972690927863743444322,10223359979859933659136⟩,
  ⟨11945381855727486888644,20446719959719867318272⟩,
  ⟨23890763711454973777288,40893439919439734636544⟩,
  ⟨47781527422909947554576,81786879838879469273088⟩,
  ⟨95563054845819895109152,163573759677758938546176⟩,
  ⟨191126109691639790218304,327147519355517877092352⟩,
  ⟨127417406461093193478869,218098346237011918061568⟩,
  ⟨84944937640728795652579,145398897491341278707712⟩,
  ⟨169889875281457591305158,290797794982682557415424⟩,
  ⟨113259916854305060870105,193865196655121704943616⟩,
  ⟨226519833708610121740210,387730393310243409887232⟩,
  ⟨453039667417220243480420,775460786620486819774464⟩,
  ⟨906079334834440486960840,1550921573240973639548928⟩,
  ⟨1812158669668880973921680,3101843146481947279097856⟩,
  ⟨1208105779779253982614453,2067895430987964852731904⟩,
  ⟨2416211559558507965228906,4135790861975929705463808⟩,
  ⟨4832423119117015930457812,8271581723951859410927616⟩,
  ⟨9664846238234031860915624,16543163447903718821855232⟩,
  ⟨6443230825489354573943749,11028775631935812547903488⟩,
  ⟨12886461650978709147887498,22057551263871625095806976⟩,
  ⟨8590974433985806098591665,14705034175914416730537984⟩,
  ⟨5727316289323870732394443,9803356117276277820358656⟩,
  ⟨11454632578647741464788886,19606712234552555640717312⟩,
  ⟨7636421719098494309859257,13071141489701703760478208⟩,
  ⟨5090947812732329539906171,8714094326467802506985472⟩,
  ⟨10181895625464659079812342,17428188652935605013970944⟩,
  ⟨6787930416976439386541561,11618792435290403342647296⟩,
  ⟨13575860833952878773083122,23237584870580806685294592⟩,
  ⟨27151721667905757546166244,46475169741161613370589184⟩,
  ⟨54303443335811515092332488,92950339482323226741178368⟩,
  ⟨108606886671623030184664976,185900678964646453482356736⟩,
  ⟨217213773343246060369329952,371801357929292906964713472⟩,
  ⟨434427546686492120738659904,743602715858585813929426944⟩,
  ⟨868855093372984241477319808,1487205431717171627858853888⟩,
  ⟨1737710186745968482954639616,2974410863434343255717707776⟩,
  ⟨1158473457830645655303093077,1982940575622895503811805184⟩,
  ⟨772315638553763770202062051,1321960383748597002541203456⟩,
  ⟨1544631277107527540404124102,2643920767497194005082406912⟩,
  ⟨1029754184738351693602749401,1762613844998129336721604608⟩,
  ⟨686502789825567795735166267,1175075896665419557814403072⟩,
  ⟨1373005579651135591470332534,2350151793330839115628806144⟩,
  ⟨915337053100757060980221689,1566767862220559410419204096⟩]
private theorem headOK : checked ⟨839909661730838921858,1437659997167803170816⟩ ⟨915337053100757060980221689,1566767862220559410419204096⟩ ⟨839909661730838921858,1437659997167803170816⟩ headRows=true := by decide +kernel

private def tailRows : List Line := [
  ⟨50852058505597614498901205,87042659012253300578844672⟩,
  ⟨76278087758396421748351808,130563988518379950868267008⟩,
  ⟨38139043879198210874175904,65281994259189975434133504⟩,
  ⟨19069521939599105437087952,32640997129594987717066752⟩,
  ⟨9534760969799552718543976,16320498564797493858533376⟩,
  ⟨4767380484899776359271988,8160249282398746929266688⟩,
  ⟨2383690242449888179635994,4080124641199373464633344⟩,
  ⟨1191845121224944089817997,2040062320599686732316672⟩,
  ⟨1787767681837416134726996,3060093480899530098475008⟩,
  ⟨893883840918708067363498,1530046740449765049237504⟩,
  ⟨446941920459354033681749,765023370224882524618752⟩,
  ⟨670412880689031050522624,1147535055337323786928128⟩,
  ⟨335206440344515525261312,573767527668661893464064⟩,
  ⟨167603220172257762630656,286883763834330946732032⟩,
  ⟨83801610086128881315328,143441881917165473366016⟩,
  ⟨41900805043064440657664,71720940958582736683008⟩,
  ⟨20950402521532220328832,35860470479291368341504⟩,
  ⟨10475201260766110164416,17930235239645684170752⟩,
  ⟨5237600630383055082208,8965117619822842085376⟩,
  ⟨2618800315191527541104,4482558809911421042688⟩,
  ⟨1309400157595763770552,2241279404955710521344⟩,
  ⟨654700078797881885276,1120639702477855260672⟩,
  ⟨327350039398940942638,560319851238927630336⟩,
  ⟨163675019699470471319,280159925619463815168⟩,
  ⟨245512529549205706979,420239888429195722752⟩,
  ⟨368268794323808560469,630359832643793584128⟩,
  ⟨552403191485712840704,945539748965690376192⟩,
  ⟨276201595742856420352,472769874482845188096⟩,
  ⟨138100797871428210176,236384937241422594048⟩,
  ⟨69050398935714105088,118192468620711297024⟩,
  ⟨34525199467857052544,59096234310355648512⟩,
  ⟨17262599733928526272,29548117155177824256⟩,
  ⟨8631299866964263136,14774058577588912128⟩,
  ⟨4315649933482131568,7387029288794456064⟩,
  ⟨2157824966741065784,3693514644397228032⟩,
  ⟨1078912483370532892,1846757322198614016⟩,
  ⟨539456241685266446,923378661099307008⟩,
  ⟨269728120842633223,461689330549653504⟩,
  ⟨404592181263949835,692533995824480256⟩,
  ⟨606888271895924753,1038800993736720384⟩,
  ⟨910332407843887130,1558201490605080576⟩,
  ⟨455166203921943565,779100745302540288⟩,
  ⟨682749305882915348,1168651117953810432⟩,
  ⟨341374652941457674,584325558976905216⟩,
  ⟨170687326470728837,292162779488452608⟩,
  ⟨256030989706093256,438244169232678912⟩,
  ⟨128015494853046628,219122084616339456⟩,
  ⟨64007747426523314,109561042308169728⟩,
  ⟨32003873713261657,54780521154084864⟩]
private theorem tailOK : checked ⟨32003873713261657,54780521154084864⟩ ⟨32003873713261657,54780521154084864⟩ ⟨101704117011195228997802410,174085318024506601157689344⟩ tailRows=true := by decide +kernel

private theorem small_entry (v : ℕ) : shortcutStep^[36] (m v)=1+19683*displacement v := by
  have run := shortcutIterate_add_pow 36 419954830865419460929 (10460353203*v)
  have start : 419954830865419460929+2^36*(10460353203*v)=m v := by
    simp only [m,w,price,index,Lift10897.price,Lift10897.small,Lift10897.landing];norm_num <;> omega
  have fixed : shortcutStep^[36] 419954830865419460929=789194532416843872 ∧ shortcutSlope 36 419954830865419460929=129140163 := by decide +kernel
  rw [start,fixed.1,fixed.2] at run
  unfold displacement
  omega

private theorem landing_entry (v : ℕ) : shortcutStep^[35] (w v)=1+1*displacement v := by
  have run := shortcutIterate_add_pow 35 32003873713261657 (1594323*v)
  have start : 32003873713261657+2^35*(1594323*v)=w v := by
    simp only [m,w,price,index,Lift10897.price,Lift10897.small,Lift10897.landing];norm_num <;> omega
  have fixed : shortcutStep^[35] 32003873713261657=40095236113238 ∧ shortcutSlope 35 32003873713261657=43046721 := by decide +kernel
  rw [start,fixed.1,fixed.2] at run
  unfold displacement
  omega

private theorem gate_entry (v : ℕ) : shortcutStep^[84] (price v)=1+1*displacement v := by
  have run := shortcutIterate_add_pow 84 101704117011195228997802410 (9*v)
  have start : 101704117011195228997802410+2^84*(9*v)=price v := by
    simp only [m,w,price,index,Lift10897.price,Lift10897.small,Lift10897.landing];norm_num <;> omega
  have fixed : shortcutStep^[84] 101704117011195228997802410=40095236113238 ∧ shortcutSlope 84 101704117011195228997802410=7625597484987 := by decide +kernel
  rw [start,fixed.1,fixed.2] at run
  unfold displacement
  omega

private theorem upper_entry (v : ℕ) : shortcutStep^[84] (9*price v-1)=1+19683*displacement v := by
  have run := shortcutIterate_add_pow 84 915337053100757060980221689 (81*v)
  have start : 915337053100757060980221689+2^84*(81*v)=9*price v-1 := by
    simp only [m,w,price,index,Lift10897.price,Lift10897.small,Lift10897.landing];norm_num <;> omega
  have fixed : shortcutStep^[84] 915337053100757060980221689=789194532416843872 ∧ shortcutSlope 84 915337053100757060980221689=16677181699666569 := by decide +kernel
  rw [start,fixed.1,fixed.2] at run
  unfold displacement
  omega

private theorem cycle_pair (h : ℕ) :
    shortcutStep^[2*h] 1=1 ∧ shortcutSlope (2*h) 1=3^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    have split : 2*(h+1)=2*h+2 := by omega
    rw [split,iterate_add_apply,show shortcutStep^[2] 1=1 by decide,ih.1,shortcutSlope_add,
      ih.1,ih.2,show shortcutSlope 2 1=3 by decide,pow_succ]
    exact ⟨rfl,rfl⟩

private theorem unit_laps (h a : ℕ) :
    shortcutStep^[2*h] (1+2^(2*h)*a)=1+3^h*a := by
  have run := shortcutIterate_add_pow (2*h) 1 a
  rwa [(cycle_pair h).1,(cycle_pair h).2] at run

private theorem invariant_iter (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) (x j : ℕ) :
    P x ↔ P (shortcutStep^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)

/-- At any funded precision the original comparison is exactly a gap-nine
comparison around the positive unit cycle, reached after 84+2h ordinary steps. -/
theorem original_tower (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) (v h a : ℕ)
    (precision : displacement v=2^(2*h)*a) :
    (P (price v) ↔ P (9*price v-1)) ↔ (P (1+3^h*a) ↔ P (1+3^(h+9)*a)) := by
  have lp := (invariant_iter P inv (price v) 84).trans (invariant_iter P inv _ (2*h))
  have rp := (invariant_iter P inv (9*price v-1) 84).trans (invariant_iter P inv _ (2*h))
  rw [gate_entry,precision,one_mul,unit_laps] at lp
  rw [upper_entry,precision,show 19683*(2^(2*h)*a)=2^(2*h)*(19683*a) by ring,unit_laps] at rp
  have same : 3^h*(19683*a)=3^(h+9)*a := by rw [pow_add];ring
  rw [same] at rp
  exact iff_congr lp rp

private theorem commute (a b x : ℕ) :
    shortcutStep^[a] (shortcutStep^[b] x)=shortcutStep^[b] (shortcutStep^[a] x) := by
  rw [←iterate_add_apply,←iterate_add_apply,Nat.add_comm]

theorem gate_delay (v H : ℕ) (depth : 2^(H+1)∣displacement v) : ¬CappedMeet H (price v) (9*price v-1) := by
  rintro ⟨i,hi,j,hj,eq⟩
  obtain ⟨k,hk⟩ := depth
  have pos : 0<k := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.mul_zero] at hk
    have positive : 0<displacement v := by unfold displacement;omega
    omega
  have hit := congrArg (shortcutStep^[84]) eq
  rw [commute 84 i,commute 84 j,gate_entry,upper_entry,hk,one_mul] at hit
  exact ClockSeparation.no_join H k i j pos hi hj hit

theorem landing_delay (v H : ℕ) (depth : 2^((H+1)+1)∣displacement v) : ¬CappedMeet H (m v) (w v) := by
  rintro ⟨i,hi,j,hj,eq⟩
  obtain ⟨k,hk⟩ := depth
  have pos : 0<k := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.mul_zero] at hk
    have positive : 0<displacement v := by unfold displacement;omega
    omega
  have hit := congrArg (shortcutStep^[36]) eq
  rw [commute 36 i,commute 36 j,small_entry] at hit
  have re : shortcutStep^[36] (w v)=shortcutStep (shortcutStep^[35] (w v)) := Function.iterate_succ_apply' shortcutStep 35 (w v)
  rw [re,←Function.iterate_succ_apply shortcutStep j (shortcutStep^[35] (w v)),landing_entry,hk,one_mul] at hit
  exact ClockSeparation.no_join (H+1) k (j+1) i pos (by omega) (by omega) hit.symm

theorem band_walk (v : ℕ) (real : TriplingMersenneSupport.S (price v)) :
    ∃ p : Walk (2*m v) (w v), p.length=97 ∧ p.safe ∧ peak p=price v ∧
      cutoff (m v) ≤ price v ∧ price v<cutoff (2*m v) := by
  have he := realize _ _ _ _ headOK v
  have te := realize _ _ _ _ tailOK v
  have start : value ⟨839909661730838921858,1437659997167803170816⟩ v=2*m v := by
    simp only [m,Lift10897.small,index,value] <;> omega
  have high : value ⟨915337053100757060980221689,1566767862220559410419204096⟩ v=9*price v-1 := by
    simp only [price,Lift10897.price,index,value] <;> omega
  have gate : value ⟨101704117011195228997802410,174085318024506601157689344⟩ v=price v := by
    simp only [price,Lift10897.price,index,value] <;> omega
  have last : value ⟨32003873713261657,54780521154084864⟩ v=w v := by
    simp only [w,Lift10897.landing,index,value] <;> omega
  rw [start,high] at he
  rw [gate,last] at te
  obtain ⟨h,hl,hf,hm⟩ := he
  obtain ⟨t,tl,tf,tm⟩ := te
  have pp : 0<price v := by simp only [price,Lift10897.price];omega
  have pos : 0<w v := by simp only [w,Lift10897.landing];omega
  have low : cutoff (m v) ≤ price v := by simp only [price,m,Lift10897.small,Lift10897.price,index,cutoff];omega
  have affordable : price v<cutoff (2*m v) := by simp only [price,m,Lift10897.small,Lift10897.price,index,cutoff];omega
  have big : 2*m v ≤ 9*price v-1 := by simp only [m,price,Lift10897.small,Lift10897.price,index];omega
  have pzero : peak t=0 := by have e := (allBelow_iff_peak t (by decide : 0<1)).mp tf;omega
  have safe : t.safe := by
    have joint := (free_run t (.nil (w v)) pos tf).mpr ⟨trivial,show 0<cutoff (minimum t) from Nat.mul_pos (by decide) (pos.trans_le tm)⟩
    have id (x y : ℕ) (a : Walk x y) : join a (.nil y)=a := by
      induction a with
      | nil => rfl
      | cons d tail ih => simp only [join,ih]
    simpa only [id] using joint
  let d : Dart (9*price v-1) (price v) := .backward (.gate _ pp real)
  have mx : max d.col.price (peak t)=price v := by change max (price v) (peak t)=price v;rw [pzero,Nat.max_zero]
  have ds := (safe_prepend_iff d t).mpr ⟨safe,by rw [mx];exact affordable.trans_le (Nat.mul_le_mul_left _ big)⟩
  have hp : peak (.cons d t)=price v := mx
  have hs := (free_run h (.cons d t) (by omega) hf).mpr ⟨ds,by rw [hp];exact affordable.trans_le (Nat.mul_le_mul_left _ hm)⟩
  refine ⟨join h (.cons d t),?_,hs,?_,low,affordable⟩
  · simp only [join_length,Walk.length,hl,tl] <;> decide
  · rw [peak_join_zero _ _ hf,hp]

/-- A fixed 97-dart genuine band route can have no bounded ordinary
replacement from the half-source to its landing, even with independent clocks. -/
theorem unbounded_ordinary_detour (H K : ℕ) :
    ∃ v, K<v ∧ TriplingMersenneSupport.S (price v) ∧
      (∃ p : Walk (2*m v) (w v), p.length=97 ∧ p.safe ∧ peak p=price v ∧
        cutoff (m v) ≤ price v ∧ price v<cutoff (2*m v)) ∧
      (∀ q : Walk (m v) (w v), q.allBelow 1 → H<q.length) ∧
      ¬CappedMeet H (price v) (9*price v-1) := by
  obtain ⟨v,far,real,depth⟩ := cofinal_deep ((H+1)+1) K
  refine ⟨v,far,real,band_walk v real,?_,gate_delay v H ((pow_dvd_pow 2 (by omega)).trans depth)⟩
  intro q free
  by_contra! short
  have start : CappedMeet 0 (m v) (m v) := ⟨0,le_rfl,0,le_rfl,rfl⟩
  apply landing_delay v H depth
  exact cheap_walk_meets (L:=1) (fun c _ pos tiny _ _ => by omega) q free (by omega) start

end CollatzConjecture.SuffixSafeWallet.DelayedGate
