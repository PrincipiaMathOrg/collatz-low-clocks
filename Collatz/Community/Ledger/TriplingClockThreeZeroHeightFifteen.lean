import Collatz.Community.Ledger.TriplingClockThreeZeroHeightFifteenPhase
import Collatz.Community.Ledger.TriplingTowerDiscountRank

/-! A complete internal-height15 band of external303 H1. The parent,
selected235-only rank, Below assumption and38interval never change.
The literal M9 list is used only as a class list; no theorem about the
separate tower-discount rank or its unresolved retention is invoked. -/
namespace CollatzConjecture.TriplingClockThreeZeroHeightFifteen
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingSelectiveValuationRank (weight)
open TriplingTowerDiscountRank (m9)
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private def smallF (f : ℕ) (x B : Form) : Bool :=
  decide (f*x.1<B.1 ∧ f*x.2≤B.2)
private theorem smallF_sound {f : ℕ} {x B : Form} (h : smallF f x B=true) (k : ℕ) :
    f*value x k<value B k := by
  have h' : f*x.1<B.1 ∧ f*x.2≤B.2 := of_decide_eq_true h
  calc f*value x k = f*x.1+(f*x.2)*k := by simp only [value]; ring
    _ < B.1+B.2*k := Nat.add_lt_add_of_lt_of_le h'.1 (Nat.mul_le_mul_right k h'.2)
    _ = value B k := rfl

private inductive Fee where
  | ordinary (c : Form)
  | deep (c : Form) (a b : ℕ) (q : Form)
private def Fee.form : Fee → Form
  | .ordinary c => c
  | .deep c _ _ _ => c
private def Fee.ok (bl : List (ℕ × ℕ)) (B : Form) : Fee → Bool
  | .ordinary c => permit bl c && smallF 1 c B
  | .deep c a b q => decide (6≤a ∧ 2≤b ∧ 0<q.1 ∧
      c.1+8=2^a*3^b*q.1 ∧ c.2=2^a*3^b*q.2) &&
      smallF 1 ((a+2*b)*q.1,(a+2*b)*q.2) B
private theorem Fee.paid {bl : List (ℕ × ℕ)} {B : Form} {f : Fee}
    (h : f.ok bl B=true) (k : ℕ) : weight bl (value f.form k)<value B k := by
  cases f with
  | ordinary c =>
    have h' : permit bl c=true ∧ smallF 1 c B=true := by
      simpa only [Fee.ok,Bool.and_eq_true] using h
    have price := TriplingSelectiveValuationRank.prices bl c k h'.1
    have small := smallF_sound h'.2 k
    simp only [one_mul] at small
    exact lt_of_le_of_lt price small
  | deep c a b q =>
    have h' : (6≤a ∧ 2≤b ∧ 0<q.1 ∧ c.1+8=2^a*3^b*q.1 ∧
        c.2=2^a*3^b*q.2) ∧ smallF 1 ((a+2*b)*q.1,(a+2*b)*q.2) B=true := by
      simpa only [Fee.ok,Bool.and_eq_true,decide_eq_true_eq] using h
    have positive : 0<value q k := by dsimp [value]; omega
    have shape : value c k+8=2^a*3^b*value q k := by
      dsimp [value]
      calc c.1+c.2*k+8=(c.1+8)+c.2*k := by omega
        _=2^a*3^b*q.1+(2^a*3^b*q.2)*k := by rw [h'.1.2.2.2.1,h'.1.2.2.2.2]
        _=2^a*3^b*(q.1+q.2*k) := by ring
    have price := TriplingSelectiveValuationRank.minus_eight_price
      (bl:=bl) (n:=value c k) (a:=a) (b:=b) (q:=value q k)
      h'.1.1 h'.1.2.1 positive shape
    have small := smallF_sound h'.2 k
    have eq : value ((a+2*b)*q.1,(a+2*b)*q.2) k=(a+2*b)*value q k := by
      simp only [value]; ring
    rw [one_mul,eq] at small
    exact lt_of_le_of_lt price small

private def allow (fs : List Fee) (c : Form) : Bool :=
  fs.any (fun f => decide (f.form=c))
private structure Certificate where
  parent : Form
  upper : Form
  low : Form
  high : Form
  fees : List Fee
  word : String
private def Certificate.ok (bl : List (ℕ × ℕ)) (c : Certificate) : Bool :=
  decide (c.parent.1%2=1 ∧ c.parent.2%2=0 ∧
    c.fees.all (Fee.ok bl c.parent)=true ∧
    follow (allow c.fees) c.upper (digits c.word)=some c.high ∧
    follow (fun _ => false) c.parent (digits "OOHOHHHHHHHHHHHHHHHH")=some c.low ∧
    0<c.low.1 ∧ 0<c.high.1 ∧ smallF 38 c.low c.parent=true ∧
    smallF 38 c.high c.parent=true)
private theorem Certificate.sound {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (c : Certificate)
    (checked : c.ok bl=true) (k : ℕ)
    (below : TriplingAgreementBelowWith (weight bl) P (value c.parent k))
    (interval : ∀ n : ℕ, 0<n → 38*n<value c.parent k → (P n ↔ P 1)) :
    P (value c.parent k) ↔ P (value c.upper k) := by
  have h := of_decide_eq_true checked
  change c.parent.1%2=1 ∧ c.parent.2%2=0 ∧
    c.fees.all (Fee.ok bl c.parent)=true ∧
    follow (allow c.fees) c.upper (digits c.word)=some c.high ∧
    follow (fun _ => false) c.parent (digits "OOHOHHHHHHHHHHHHHHHH")=some c.low ∧
    0<c.low.1 ∧ 0<c.high.1 ∧ smallF 38 c.low c.parent=true ∧
    smallF 38 c.high c.parent=true at h
  rcases h with ⟨odd,even,fees,high,low,lowpos,highpos,lowsmall,highsmall⟩
  have parentodd : value c.parent k%2=1 := by
    simp only [value,Nat.add_mod,Nat.mul_mod,odd,even,zero_mul,Nat.zero_mod,
      Nat.add_zero,Nat.one_mod]
  have outside : value c.parent k%576≠568 := by omega
  have floor : value c.parent k≤weight bl (value c.parent k) := by
    rw [weight,if_neg outside]
    unfold TriplingChargedClassRank.rank
    split <;> omega
  have gate : ∀ f : Form, 0<value f k → value f k%9=1 → allow c.fees f=true →
      (P (value f k) ↔ P (9*value f k-1)) := by
    intro f pos adm allowed
    obtain ⟨fee,mem,eq⟩ := List.any_eq_true.mp allowed
    have e : fee.form=f := of_decide_eq_true eq
    have paid := Fee.paid (List.all_eq_true.mp fees fee mem) k
    rw [e] at paid
    exact below _ pos adm (lt_of_lt_of_le paid floor)
  have upper := walk_label hp gate (digits c.word) c.upper c.high high
  have lower := walk_label hp (afford:=fun _ => false) (k:=k)
    (by intros; contradiction) (digits "OOHOHHHHHHHHHHHHHHHH") c.parent c.low low
  have lp : 0<value c.low k := by dsimp [value]; omega
  have up : 0<value c.high k := by dsimp [value]; omega
  exact lower.trans ((interval _ lp (smallF_sound lowsmall k)).trans
    ((interval _ up (smallF_sound highsmall k)).symm.trans upper.symm))

private def leaf0 : Certificate :=
  ⟨(12544075,603979776),(42336253,2038431744),(323,15552),(165375,7962624),
   [.deep (95256568,4586471424) 15 2 (323,15552),.deep (107163640,5159780352) 12 4 (323,15552),.ordinary (5292028,254803968),.ordinary (11907064,573308928),.ordinary (1984510,95551488),.ordinary (3969019,191102976),.ordinary (6697720,322486272)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHHHHHODDIDDIIDDDIIIDIIIIOOOOHODDIIIRHHHOOOOOOOOOHHIDIIIIIIIIIIIIDDGOOHOOOHHHOOOOHHHHOHODDIIDDIIDDDIIIDIIIIOOOOHODDIIIRHHHIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked0 : leaf0.ok m9=true := by decide +kernel
private theorem leaf0_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (12544075+603979776*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(12544075+603979776*k) → (P n ↔ P 1)) :
    P (12544075+603979776*k) ↔ P (42336253+2038431744*k) :=
  Certificate.sound hp leaf0 checked0 k below interval

private def leaf1 : Certificate :=
  ⟨(314533963,603979776),(1061552125,2038431744),(8099,15552),(4146687,7962624),
   [.deep (2388492280,4586471424) 15 2 (8099,15552),.deep (2687053816,5159780352) 12 4 (8099,15552),.ordinary (132694012,254803968),.ordinary (235900459,452984832),.ordinary (117950230,226492416),.ordinary (49760254,95551488),.ordinary (99520507,191102976),.ordinary (167940856,322486272)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHHHHHODDIDDIIDDDIIIDIIIIOOOOHODDIIIRHHHOOOOOOOOOHHIDIIIIIIIIIIIIDDGOOHOOOHHHOOOOHHHHOHHIDIDIDIDIIDIDDIIDDIDIDIDROOHODDIRHOOHOHHIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked1 : leaf1.ok m9=true := by decide +kernel
private theorem leaf1_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (314533963+603979776*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(314533963+603979776*k) → (P n ↔ P 1)) :
    P (314533963+603979776*k) ↔ P (1061552125+2038431744*k) :=
  Certificate.sound hp leaf1 checked1 k below interval

private def leaf2 : Certificate :=
  ⟨(163539019,603979776),(551944189,2038431744),(4211,15552),(2156031,7962624),
   [.deep (1241874424,4586471424) 15 2 (4211,15552),.deep (1768215736,6530347008) 6 8 (4211,15552),.ordinary (25872382,95551488),.ordinary (51744763,191102976),.ordinary (87319288,322486272)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHHHHHHODDDDDDIIDIIIIOOOOHODDIIIRHHHIIIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked2 : leaf2.ok m9=true := by decide +kernel
private theorem leaf2_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (163539019+603979776*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(163539019+603979776*k) → (P n ↔ P 1)) :
    P (163539019+603979776*k) ↔ P (551944189+2038431744*k) :=
  Certificate.sound hp leaf2 checked2 k below interval

private def leaf3 : Certificate :=
  ⟨(465528907,2415919104),(1571160061,8153726976),(11987,62208),(6137343,31850496),
   [.deep (3535110136,18345885696) 15 2 (11987,62208),.deep (5965498360,30958682112) 11 5 (11987,62208),.ordinary (196395004,1019215872),.ordinary (349146667,1811939328),.ordinary (174573334,905969664),.ordinary (73648126,382205952),.ordinary (147296251,764411904),.ordinary (248562424,1289945088)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHHHHHHHODDIDDDDIDDDIIIDIIIIOOOOHODDIIIRHHHOOOOOOOOHHIDIIIIIIIIIIIIDDGOOHOOOHHHOOOOHHHHOOOHHIDIIIDIDIDIIDIDDIIDDIDIDIDROOHODDIRHOOHOHHIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked3 : leaf3.ok m9=true := by decide +kernel
private theorem leaf3_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (465528907+2415919104*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(465528907+2415919104*k) → (P n ↔ P 1)) :
    P (465528907+2415919104*k) ↔ P (1571160061+8153726976*k) :=
  Certificate.sound hp leaf3 checked3 k below interval

private def leaf4 : Certificate :=
  ⟨(1673488459,2415919104),(5648023549,8153726976),(43091,62208),(22062591,31850496),
   [.deep (12708052984,18345885696) 15 2 (43091,62208),.deep (21444839416,30958682112) 11 5 (43091,62208),.ordinary (706002940,1019215872),.ordinary (1588506616,2293235712),.ordinary (264751102,382205952),.ordinary (529502203,764411904),.ordinary (893534968,1289945088)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHHHHHHHODDIDDDDIDDDIIIDIIIIOOOOHODDIIIRHHHOOOOOOOOHHIDIIIIIIIIIIIIDDGOOHOOOHHHOOOOHHHHOOOHODDIIIIDDIIDDDIIIDIIIIOOOOHODDIIIRHHHIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked4 : leaf4.ok m9=true := by decide +kernel
private theorem leaf4_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (1673488459+2415919104*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(1673488459+2415919104*k) → (P n ↔ P 1)) :
    P (1673488459+2415919104*k) ↔ P (5648023549+8153726976*k) :=
  Certificate.sound hp leaf4 checked4 k below interval

private def leaf5 : Certificate :=
  ⟨(1069508683,1207959552),(3609591805,4076863488),(27539,31104),(23793695,26873856),
   [.deep (8121581560,9172942848) 15 2 (27539,31104),.ordinary (67756267,76527504)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHHHHHHHHIDIDRDIDIIIII"⟩
private theorem checked5 : leaf5.ok m9=true := by decide +kernel
private theorem leaf5_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (1069508683+1207959552*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(1069508683+1207959552*k) → (P n ↔ P 1)) :
    P (1069508683+1207959552*k) ↔ P (3609591805+4076863488*k) :=
  Certificate.sound hp leaf5 checked5 k below interval

private def leaf6 : Certificate :=
  ⟨(88041547,2415919104),(297140221,8153726976),(2267,62208),(1160703,31850496),
   [.deep (668565496,18345885696) 15 2 (2267,62208),.deep (752136184,20639121408) 12 4 (2267,62208),.ordinary (13928446,382205952),.ordinary (27856891,764411904),.ordinary (47008504,1289945088)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHHHHOOHODDIIIDDIIDDDIIIDIIIIOOOOHODDIIIRHHHOOOOOOOOOHHHHHHHODDIIIDDDIIIIIIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked6 : leaf6.ok m9=true := by decide +kernel
private theorem leaf6_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (88041547+2415919104*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(88041547+2415919104*k) → (P n ↔ P 1)) :
    P (88041547+2415919104*k) ↔ P (297140221+8153726976*k) :=
  Certificate.sound hp leaf6 checked6 k below interval

private def leaf7 : Certificate :=
  ⟨(1296001099,2415919104),(4374003709,8153726976),(33371,62208),(27368391,51018336),
   [.deep (9841508344,18345885696) 15 2 (33371,62208),.ordinary (1108419850,2066242608),.ordinary (82105174,153055008)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHHHHORHOHHIDDDIRHI"⟩
private theorem checked7 : leaf7.ok m9=true := by decide +kernel
private theorem leaf7_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (1296001099+2415919104*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(1296001099+2415919104*k) → (P n ↔ P 1)) :
    P (1296001099+2415919104*k) ↔ P (4374003709+8153726976*k) :=
  Certificate.sound hp leaf7 checked7 k below interval

private def leaf8 : Certificate :=
  ⟨(692021323,1207959552),(2335571965,4076863488),(17819,31104),(9123327,15925248),
   [.deep (5255036920,9172942848) 15 2 (17819,31104),.deep (4433937400,7739670528) 10 5 (17819,31104),.ordinary (291946492,509607936),.ordinary (656879608,1146617856),.ordinary (109479934,191102976),.ordinary (218959867,382205952),.ordinary (369494776,644972544)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHHHHOOHHIDIDDIDDDDIIIDIIIIOOOOHODDIIIRHHHIIIIIDDGOOHOOOHHHOOOOHHHHHODDIDDIIDDDIIIDIIIIOOOOHODDIIIRHHHIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked8 : leaf8.ok m9=true := by decide +kernel
private theorem leaf8_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (692021323+1207959552*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(692021323+1207959552*k) → (P n ↔ P 1)) :
    P (692021323+1207959552*k) ↔ P (2335571965+4076863488*k) :=
  Certificate.sound hp leaf8 checked8 k below interval

private def leaf9 : Certificate :=
  ⟨(390031435,2415919104),(1316356093,8153726976),(10043,62208),(5142015,31850496),
   [.ordinary (222385915,1377495072),.ordinary (61704190,382205952),.ordinary (123408379,764411904),.ordinary (208251640,1289945088)],"OHHIOOOOOOOOOOOOOOOHHHOHHHHIIDIDRDDDIIIIIIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked9 : leaf9.ok m9=true := by decide +kernel
private theorem leaf9_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (390031435+2415919104*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(390031435+2415919104*k) → (P n ↔ P 1)) :
    P (390031435+2415919104*k) ↔ P (1316356093+8153726976*k) :=
  Certificate.sound hp leaf9 checked9 k below interval

private def leaf10 : Certificate :=
  ⟨(1597990987,2415919104),(5393219581,8153726976),(41147,62208),(21067263,31850496),
   [.deep (18202116088,27518828544) 14 3 (41147,62208),.deep (17277789880,26121388032) 6 8 (41147,62208),.ordinary (252807166,382205952),.ordinary (505614331,764411904),.ordinary (853224184,1289945088)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOOOHOHHOHHIDIDIDDDIIDIIIIOOOOHODDIIIRHHHIIIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked10 : leaf10.ok m9=true := by decide +kernel
private theorem leaf10_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (1597990987+2415919104*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(1597990987+2415919104*k) → (P n ↔ P 1)) :
    P (1597990987+2415919104*k) ↔ P (5393219581+8153726976*k) :=
  Certificate.sound hp leaf10 checked10 k below interval

private def leaf11 : Certificate :=
  ⟨(994011211,2415919104),(3354787837,8153726976),(25595,62208),(13104639,31850496),
   [.deep (7548272632,18345885696) 15 2 (25595,62208),.deep (6368855032,15479341056) 10 5 (25595,62208),.ordinary (419348476,1019215872),.ordinary (943534072,2293235712),.ordinary (157255678,382205952),.ordinary (314511355,764411904),.ordinary (530737912,1289945088)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHHHHOOOHHIDIIDDIDDDDIIIDIIIIOOOOHODDIIIRHHHIIIIIDDGOOHOOOHHHOOOOHHHHHODDIDDIIDDDIIIDIIIIOOOOHODDIIIRHHHIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked11 : leaf11.ok m9=true := by decide +kernel
private theorem leaf11_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (994011211+2415919104*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(994011211+2415919104*k) → (P n ↔ P 1)) :
    P (994011211+2415919104*k) ↔ P (3354787837+8153726976*k) :=
  Certificate.sound hp leaf11 checked11 k below interval

private def leaf12 : Certificate :=
  ⟨(2201970763,2415919104),(7431651325,8153726976),(56699,62208),(29029887,31850496),
   [.deep (16721215480,18345885696) 15 2 (56699,62208),.deep (18811367416,20639121408) 12 4 (56699,62208),.ordinary (928956412,1019215872),.ordinary (2090151928,2293235712),.ordinary (348358654,382205952),.ordinary (696717307,764411904),.ordinary (1175710456,1289945088)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHHHHOOOHODDIIIIDDIIDDDIIIDIIIIOOOOHODDIIIRHHHOOOOOOOOOHHIDIIIIIIIIIIIIDDGOOHOOOHHHOOOOHHHHHODDIDDIIDDDIIIDIIIIOOOOHODDIIIRHHHIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked12 : leaf12.ok m9=true := by decide +kernel
private theorem leaf12_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (2201970763+2415919104*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(2201970763+2415919104*k) → (P n ↔ P 1)) :
    P (2201970763+2415919104*k) ↔ P (7431651325+8153726976*k) :=
  Certificate.sound hp leaf12 checked12 k below interval

private def leaf13 : Certificate :=
  ⟨(239036491,603979776),(806748157,2038431744),(6155,15552),(3151359,7962624),
   [.deep (1815183352,4586471424) 15 2 (6155,15552),.deep (1531560952,3869835264) 10 5 (6155,15552),.ordinary (100843516,254803968),.ordinary (179277355,452984832),.ordinary (89638678,226492416),.ordinary (37816318,95551488),.ordinary (75632635,191102976),.ordinary (127630072,322486272)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHHHHOHHIDDDIDDDDIIIDIIIIOOOOHODDIIIRHHHIIIIIDDGOOHOOOHHHOOOOHHHHHHIDDIDIDIIDIDDIIDDIDIDIDROOHODDIRHOOHOHHIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked13 : leaf13.ok m9=true := by decide +kernel
private theorem leaf13_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (239036491+603979776*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(239036491+603979776*k) → (P n ↔ P 1)) :
    P (239036491+603979776*k) ↔ P (806748157+2038431744*k) :=
  Certificate.sound hp leaf13 checked13 k below interval

private def leaf14 : Certificate :=
  ⟨(541026379,1207959552),(1825964029,4076863488),(13931,31104),(7132671,15925248),
   [.deep (4108419064,9172942848) 15 2 (13931,31104),.deep (4621971448,10319560704) 12 4 (13931,31104),.ordinary (228245500,509607936),.ordinary (85592062,191102976),.ordinary (171184123,382205952),.ordinary (288873208,644972544)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHHHHOHODDIIDDIIDDDIIIDIIIIOOOOHODDIIIRHHHOOOOOOOOOHHIDIIIIIIIIIIIIDDGOOHOOOHHHOOOOHHHHHHHODDIIIDDDIIDIIDIDDIRHIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked14 : leaf14.ok m9=true := by decide +kernel
private theorem leaf14_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (541026379+1207959552*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(541026379+1207959552*k) → (P n ↔ P 1)) :
    P (541026379+1207959552*k) ↔ P (1825964029+4076863488*k) :=
  Certificate.sound hp leaf14 checked14 k below interval

private def leaf15 : Certificate :=
  ⟨(1145006155,2415919104),(3864395773,8153726976),(29483,62208),(20401660,43046721),
   [.deep (8694890488,18345885696) 15 2 (29483,62208),.deep (9781751800,20639121408) 12 4 (29483,62208),.ordinary (483049468,1019215872)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHHHHOHODDIIDDIIDDDIIIDIIIIOOOOHODDIIIRHHHOOOOOOOOOHHIDIIIIIIIIIIIIDDGOOHOOOHHHOOOOHHHHHHHHH"⟩
private theorem checked15 : leaf15.ok m9=true := by decide +kernel
private theorem leaf15_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (1145006155+2415919104*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(1145006155+2415919104*k) → (P n ↔ P 1)) :
    P (1145006155+2415919104*k) ↔ P (3864395773+8153726976*k) :=
  Certificate.sound hp leaf15 checked15 k below interval

private def leaf16 : Certificate :=
  ⟨(2352965707,2415919104),(7941259261,8153726976),(60587,62208),(55900027,57395628),
   [.deep (53603500024,55037657088) 15 3 (60587,62208),.deep (15075984376,15479341056) 10 5 (60587,62208),.ordinary (992657404,1019215872)],"OHHIOOODDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHHOHHHHHHIIDDDDIDDDDIIIDIIIIOOOOHODDIIIRHHHIIIIIDDGOOHOOOHHHOOOOHHHHHHHHI"⟩
private theorem checked16 : leaf16.ok m9=true := by decide +kernel
private theorem leaf16_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (2352965707+2415919104*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(2352965707+2415919104*k) → (P n ↔ P 1)) :
    P (2352965707+2415919104*k) ↔ P (7941259261+8153726976*k) :=
  Certificate.sound hp leaf16 checked16 k below interval

private def leaf17 : Certificate :=
  ⟨(50292811,1207959552),(169738237,4076863488),(1295,31104),(663039,15925248),
   [.deep (859299832,20639121408) 13 4 (1295,31104),.deep (966712312,23219011584) 10 6 (1295,31104),.deep (95477752,2293235712) 13 2 (1295,31104),.deep (120839032,2902376448) 7 6 (1295,31104),.ordinary (7956478,191102976),.ordinary (15912955,382205952),.ordinary (26853112,644972544)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOHHHHHODDIIDDDDDIIIDIIIIOOOOHODDIIIRHHHOOOOOOOHHIDIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOHHHOHHODDDDDDIIIIDIIIIOOOOHODDIIIRHHHOOOOHODDIIIIIIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked17 : leaf17.ok m9=true := by decide +kernel
private theorem leaf17_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (50292811+1207959552*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(50292811+1207959552*k) → (P n ↔ P 1)) :
    P (50292811+1207959552*k) ↔ P (169738237+4076863488*k) :=
  Certificate.sound hp leaf17 checked17 k below interval

private def leaf18 : Certificate :=
  ⟨(654272587,2415919104),(2208169981,8153726976),(16847,62208),(8625663,31850496),
   [.deep (9936764920,36691771392) 16 2 (16847,62208),.deep (8384145400,30958682112) 11 5 (16847,62208),.deep (1242095608,4586471424) 13 2 (16847,62208),.ordinary (490704427,1811939328),.ordinary (245352214,905969664),.ordinary (103507966,382205952),.ordinary (207015931,764411904),.ordinary (349339384,1289945088)],"OHHIOODDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHOHOHHOHHIDIDIDDIDDDIIIDIIIIOOOOHODDIIIRHHHOOOOOOOOHHIDIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOHHHOHHHHIIDDDIIDIDIIDIDDIIDDIDIDIDROOHODDIRHOOHOHHIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked18 : leaf18.ok m9=true := by decide +kernel
private theorem leaf18_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (654272587+2415919104*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(654272587+2415919104*k) → (P n ↔ P 1)) :
    P (654272587+2415919104*k) ↔ P (2208169981+8153726976*k) :=
  Certificate.sound hp leaf18 checked18 k below interval

private def leaf19 : Certificate :=
  ⟨(1862232139,2415919104),(6285033469,8153726976),(47951,62208),(24550911,31850496),
   [.deep (28282650616,36691771392) 16 2 (47951,62208),.deep (23863486456,30958682112) 11 5 (47951,62208),.deep (3535331320,4586471424) 13 2 (47951,62208),.deep (3977247736,5159780352) 10 4 (47951,62208),.ordinary (294610942,382205952),.ordinary (589221883,764411904),.ordinary (994311928,1289945088)],"OHHIOODDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHOHOHHOHHIDIDIDDIDDDIIIDIIIIOOOOHODDIIIRHHHOOOOOOOOHHIDIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOHHHOHHHODDIIDIDDDDDIIIDIIIIOOOOHODDIIIRHHHIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked19 : leaf19.ok m9=true := by decide +kernel
private theorem leaf19_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (1862232139+2415919104*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(1862232139+2415919104*k) → (P n ↔ P 1)) :
    P (1862232139+2415919104*k) ↔ P (6285033469+8153726976*k) :=
  Certificate.sound hp leaf19 checked19 k below interval

private def leaf20 : Certificate :=
  ⟨(352282699,1207959552),(1188954109,4076863488),(9071,31104),(4644352,15925248),
   [.deep (2675146744,9172942848) 15 2 (9071,31104),.ordinary (49539754,169869312)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHHHOHHHHIIDIDIDDIIDIIDIIDIIDIRHOHHH"⟩
private theorem checked20 : leaf20.ok m9=true := by decide +kernel
private theorem leaf20_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (352282699+1207959552*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(352282699+1207959552*k) → (P n ↔ P 1)) :
    P (352282699+1207959552*k) ↔ P (1188954109+4076863488*k) :=
  Certificate.sound hp leaf20 checked20 k below interval

private def leaf21 : Certificate :=
  ⟨(956262475,1207959552),(3227385853,4076863488),(24623,31104),(12606975,15925248),
   [.deep (7261618168,9172942848) 15 2 (24623,31104),.deep (8169320440,10319560704) 12 4 (24623,31104),.ordinary (403423228,509607936),.ordinary (545236318,688747536),.ordinary (907702264,1146617856),.ordinary (151283710,191102976),.ordinary (302567419,382205952),.ordinary (510582520,644972544)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHHHOHHHODDIIDDDIIDDDIIIDIIIIOOOOHODDIIIRHHHOOOOOOOOOHHIDIIIIIIIIIIIIDDGOOHOOOHHHOOOOHHHOOHODDIRDDDIIDDDIIIDIIIIOOOOHODDIIIRHHHIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked21 : leaf21.ok m9=true := by decide +kernel
private theorem leaf21_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (956262475+1207959552*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(956262475+1207959552*k) → (P n ↔ P 1)) :
    P (956262475+1207959552*k) ↔ P (3227385853+4076863488*k) :=
  Certificate.sound hp leaf21 checked21 k below interval

private def leaf22 : Certificate :=
  ⟨(201287755,2415919104),(679346173,8153726976),(5183,62208),(2653696,31850496),
   [.deep (3439190008,41278242816) 13 4 (5183,62208),.deep (3869088760,46438023168) 10 6 (5183,62208),.deep (573198328,6879707136) 12 3 (5183,62208),.ordinary (28306090,339738624)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOHHHHOHODDIIIDDDDDIIIDIIIIOOOOHODDIIIRHHHOOOOOOOHHIDIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOHOHHHHHODDIIIDIDDIIDIIDIIDIIDIRHOHHH"⟩
private theorem checked22 : leaf22.ok m9=true := by decide +kernel
private theorem leaf22_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (201287755+2415919104*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(201287755+2415919104*k) → (P n ↔ P 1)) :
    P (201287755+2415919104*k) ↔ P (679346173+8153726976*k) :=
  Certificate.sound hp leaf22 checked22 k below interval

private def leaf23 : Certificate :=
  ⟨(1409247307,2415919104),(4756209661,8153726976),(36287,62208),(18578943,31850496),
   [.deep (10701471736,18345885696) 15 2 (36287,62208),.deep (13544050168,23219011584) 9 6 (36287,62208),.deep (4013051896,6879707136) 12 3 (36287,62208),.ordinary (1337683960,2293235712),.ordinary (222947326,382205952),.ordinary (445894651,764411904),.ordinary (752447224,1289945088)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHHHOHOHHODDDDIDIIDDIIIDIIIIOOOOHODDIIIRHHHIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOHOHHHHHHIDIDDDDDIIDDDIIIDIIIIOOOOHODDIIIRHHHIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked23 : leaf23.ok m9=true := by decide +kernel
private theorem leaf23_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (1409247307+2415919104*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(1409247307+2415919104*k) → (P n ↔ P 1)) :
    P (1409247307+2415919104*k) ↔ P (4756209661+8153726976*k) :=
  Certificate.sound hp leaf23 checked23 k below interval

private def leaf24 : Certificate :=
  ⟨(805267531,1207959552),(2717777917,4076863488),(20735,31104),(10616319,15925248),
   [.deep (13758750712,20639121408) 13 4 (20735,31104),.deep (10319063032,15479341056) 11 5 (20735,31104),.deep (2293125112,3439853568) 12 3 (20735,31104),.deep (1719843832,2579890176) 10 4 (20735,31104),.ordinary (127395838,191102976),.ordinary (254791675,382205952),.ordinary (429960952,644972544)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOHHHHOHHIDDDIDDIDDDIIIDIIIIOOOOHODDIIIRHHHOOOOOOOOHHIDIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOHOHHHHIDDIDDDDDIIIDIIIIOOOOHODDIIIRHHHIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked24 : leaf24.ok m9=true := by decide +kernel
private theorem leaf24_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (805267531+1207959552*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(805267531+1207959552*k) → (P n ↔ P 1)) :
    P (805267531+1207959552*k) ↔ P (2717777917+4076863488*k) :=
  Certificate.sound hp leaf24 checked24 k below interval

private def leaf25 : Certificate :=
  ⟨(503277643,603979776),(1698562045,2038431744),(12959,15552),(6635007,7962624),
   [.deep (7643529208,9172942848) 16 2 (12959,15552),.deep (6449227768,7739670528) 11 5 (12959,15552),.deep (1433161720,1719926784) 12 3 (12959,15552),.deep (1612306936,1934917632) 9 5 (12959,15552),.ordinary (79620094,95551488),.ordinary (159240187,191102976),.ordinary (268717816,322486272)],"OHHIOODDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHOHOHHHHIDDIDDIDDDIIIDIIIIOOOOHODDIIIRHHHOOOOOOOOHHIDIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOHOHHHODDIDDIDDIIIDIIIIOOOOHODDIIIRHHHIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked25 : leaf25.ok m9=true := by decide +kernel
private theorem leaf25_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (503277643+603979776*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(503277643+603979776*k) → (P n ↔ P 1)) :
    P (503277643+603979776*k) ↔ P (1698562045+2038431744*k) :=
  Certificate.sound hp leaf25 checked25 k below interval

private def leaf26 : Certificate :=
  ⟨(125790283,1207959552),(424542205,4076863488),(3239,31104),(1658367,15925248),
   [.deep (3223867384,30958682112) 12 5 (3239,31104),.deep (3626850808,34828517376) 9 7 (3239,31104),.ordinary (53067772,509607936),.ordinary (119402488,1146617856),.ordinary (19900414,191102976),.ordinary (39800827,382205952),.ordinary (67163896,644972544)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOHOHHHODDIDDIDDIIIDIIIIOOOOHODDIIIRHHHOOOOOOHHIDIIIIIIIIIIIIDDGOOHOOOHHHOOOOHHHOHHHODDIIDDDIIDDDIIIDIIIIOOOOHODDIIIRHHHIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked26 : leaf26.ok m9=true := by decide +kernel
private theorem leaf26_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (125790283+1207959552*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(125790283+1207959552*k) → (P n ↔ P 1)) :
    P (125790283+1207959552*k) ↔ P (424542205+4076863488*k) :=
  Certificate.sound hp leaf26 checked26 k below interval

private def leaf27 : Certificate :=
  ⟨(729770059,1207959552),(2462973949,4076863488),(18791,31104),(9620991,15925248),
   [.deep (18703208440,30958682112) 12 5 (18791,31104),.deep (21041109496,34828517376) 9 7 (18791,31104),.ordinary (307871740,509607936),.ordinary (410495644,679477248),.ordinary (547327531,905969664),.ordinary (273663766,452984832),.ordinary (115451902,191102976),.ordinary (230903803,382205952),.ordinary (389650168,644972544)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOHOHHHODDIDDIDDIIIDIIIIOOOOHODDIIIRHHHOOOOOOHHIDIIIIIIIIIIIIDDGOOHOOOHHHOOOOHHHOHHHHIIDIDDDDDIDDDIIDIDIIDIIRHHOOOHOOHODDIIDDIDIDIDROOHODDIRHOOHOHHIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked27 : leaf27.ok m9=true := by decide +kernel
private theorem leaf27_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (729770059+1207959552*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(729770059+1207959552*k) → (P n ↔ P 1)) :
    P (729770059+1207959552*k) ↔ P (2462973949+4076863488*k) :=
  Certificate.sound hp leaf27 checked27 k below interval

private def leaf28 : Certificate :=
  ⟨(427780171,603979776),(1443758077,2038431744),(11015,15552),(5639679,7962624),
   [.deep (10963537912,15479341056) 12 5 (11015,15552),.deep (8222653432,11609505792) 10 6 (11015,15552),.deep (812113912,1146617856) 13 2 (11015,15552),.deep (913628152,1289945088) 10 4 (11015,15552),.ordinary (67676158,95551488),.ordinary (135352315,191102976),.ordinary (228407032,322486272)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOHOHHHHIDDIDDDDDIIIDIIIIOOOOHODDIIIRHHHOOOOOOOHHIDIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOHHHHHODDIIDDDDDIIIDIIIIOOOOHODDIIIRHHHIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked28 : leaf28.ok m9=true := by decide +kernel
private theorem leaf28_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (427780171+603979776*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(427780171+603979776*k) → (P n ↔ P 1)) :
    P (427780171+603979776*k) ↔ P (1443758077+2038431744*k) :=
  Certificate.sound hp leaf28 checked28 k below interval

private def leaf29 : Certificate :=
  ⟨(276785227,2415919104),(934150141,8153726976),(7127,62208),(5473535,47775744),
   [.deep (4729135096,41278242816) 13 4 (7127,62208),.deep (5985311608,52242776064) 7 8 (7127,62208),.deep (525459448,4586471424) 13 2 (7127,62208),.ordinary (78907915,688747536),.deep (332517304,2902376448) 6 6 (7127,62208)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOHHHOHHODDDDDDIIIIDIIIIOOOOHODDIIIRHHHIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOHHHHOOHHIDIIGHODDIIDDIIDIIIIOOOOHODDIIIRHHHIIIII"⟩
private theorem checked29 : leaf29.ok m9=true := by decide +kernel
private theorem leaf29_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (276785227+2415919104*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(276785227+2415919104*k) → (P n ↔ P 1)) :
    P (276785227+2415919104*k) ↔ P (934150141+8153726976*k) :=
  Certificate.sound hp leaf29 checked29 k below interval

private def leaf30 : Certificate :=
  ⟨(1484744779,2415919104),(5011013629,8153726976),(38231,62208),(19574271,31850496),
   [.deep (22549561336,36691771392) 16 2 (38231,62208),.deep (12684128248,20639121408) 12 4 (38231,62208),.ordinary (939565054,1528823808),.deep (7134822136,11609505792) 8 6 (38231,62208),.ordinary (234891262,382205952),.ordinary (469782523,764411904),.ordinary (792758008,1289945088)],"OHHIOODDDGOOOHHIDIIIIOOOOHOOOHHHOOOOHOHOHOHHHHIIDIDDDDIIDDDIIIDIIIIOOOOHODDIIIRHHHIIIDGOHHOHOOHOOHOOOOHHHOODDDDIDIDIIIDIIIIOOOOHODDIIIRHHHIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked30 : leaf30.ok m9=true := by decide +kernel
private theorem leaf30_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (1484744779+2415919104*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(1484744779+2415919104*k) → (P n ↔ P 1)) :
    P (1484744779+2415919104*k) ↔ P (5011013629+8153726976*k) :=
  Certificate.sound hp leaf30 checked30 k below interval

private def leaf31 : Certificate :=
  ⟨(880765003,2415919104),(2972581885,8153726976),(22679,62208),(11611647,31850496),
   [.deep (15048695800,41278242816) 13 4 (22679,62208),.deep (16929782776,46438023168) 10 6 (22679,62208),.deep (3344154616,9172942848) 14 2 (22679,62208),.deep (28184480056,77309411328) 6 2 (48931389,134217728),.ordinary (139339774,382205952),.ordinary (278679547,764411904),.ordinary (470271736,1289945088)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOHHHOHHHODDIIDIDDDDDIIIDIIIIOOOOHODDIIIRHHHIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOOOOHHIDIIIDDDDDDIIIIIDIDIDIDIIDIIIIOOOOHODDIIIRHHHOOOHOOHHOHOOHOOHOOHOOHHHHOHODDIIDDIIIIIIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked31 : leaf31.ok m9=true := by decide +kernel
private theorem leaf31_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (880765003+2415919104*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(880765003+2415919104*k) → (P n ↔ P 1)) :
    P (880765003+2415919104*k) ↔ P (2972581885+8153726976*k) :=
  Certificate.sound hp leaf31 checked31 k below interval

private def leaf32 : Certificate :=
  ⟨(2088724555,2415919104),(7049445373,8153726976),(53783,62208),(27536895,31850496),
   [.deep (35687817208,41278242816) 13 4 (53783,62208),.deep (17843908600,20639121408) 12 4 (53783,62208),.deep (7930626040,9172942848) 14 2 (53783,62208),.deep (66839185720,77309411328) 6 2 (116040253,134217728),.ordinary (330442750,382205952),.ordinary (660885499,764411904),.ordinary (1115244280,1289945088)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOHHHOHHHHIDDIDDDDIIDDDIIIDIIIIOOOOHODDIIIRHHHIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOOOOHHIDIIIDDDDDDIIIIIDIDIDIDIIDIIIIOOOOHODDIIIRHHHOOOHOOHHOHOOHOOHOOHOOHHHHOHODDIIDDIIIIIIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked32 : leaf32.ok m9=true := by decide +kernel
private theorem leaf32_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (2088724555+2415919104*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(2088724555+2415919104*k) → (P n ↔ P 1)) :
    P (2088724555+2415919104*k) ↔ P (7049445373+8153726976*k) :=
  Certificate.sound hp leaf32 checked32 k below interval

private def leaf33 : Certificate :=
  ⟨(578775115,2415919104),(1953366013,8153726976),(14903,62208),(7630335,31850496),
   [.deep (14833373176,61917364224) 12 5 (14903,62208),.deep (16687544824,69657034752) 9 7 (14903,62208),.ordinary (366256126,1528823808),.deep (824076280,3439853568) 11 3 (14903,62208),.ordinary (91564030,382205952),.ordinary (183128059,764411904),.ordinary (309028600,1289945088)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOHOHHOHODDIIDDIDDIIIDIIIIOOOOHODDIIIRHHHIIIIIIDGOHHOHOOHOOHOOOOHHHHHHIDDDDIDDIDDDIIIDIIIIOOOOHODDIIIRHHHIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked33 : leaf33.ok m9=true := by decide +kernel
private theorem leaf33_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (578775115+2415919104*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(578775115+2415919104*k) → (P n ↔ P 1)) :
    P (578775115+2415919104*k) ↔ P (1953366013+8153726976*k) :=
  Certificate.sound hp leaf33 checked33 k below interval

private def leaf34 : Certificate :=
  ⟨(1786734667,2415919104),(6030229501,8153726976),(46007,62208),(23555583,31850496),
   [.deep (45792055288,61917364224) 12 5 (46007,62208),.deep (51516062200,69657034752) 9 7 (46007,62208),.ordinary (753778684,1019215872),.deep (1908002296,2579890176) 9 4 (46007,62208),.ordinary (282667006,382205952),.ordinary (565334011,764411904),.ordinary (954001144,1289945088)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOHOHHOHODDIIDDIDDIIIDIIIIOOOOHODDIIIRHHHOOOOOOHHIDIIIIIIIIIIIIDDGOOHOOOHHHOOOOHHHOHOHHODDDDIDIIDDIIIDIIIIOOOOHODDIIIRHHHOOOOOOHODDIIIIIIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked34 : leaf34.ok m9=true := by decide +kernel
private theorem leaf34_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (1786734667+2415919104*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(1786734667+2415919104*k) → (P n ↔ P 1)) :
    P (1786734667+2415919104*k) ↔ P (6030229501+8153726976*k) :=
  Certificate.sound hp leaf34 checked34 k below interval

private def leaf35 : Certificate :=
  ⟨(1182754891,1207959552),(3991797757,4076863488),(30455,31104),(15592959,15925248),
   [.deep (30312714232,30958682112) 12 5 (30455,31104),.deep (22734535672,23219011584) 10 6 (30455,31104),.deep (2245386232,2293235712) 13 2 (30455,31104),.deep (1684039672,1719926784) 11 3 (30455,31104),.ordinary (187115518,191102976),.ordinary (374231035,382205952),.ordinary (631514872,644972544)],"OHHIOOOOOOOOOOOOOOOHHIDIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOHOHHOHHIDIDIDDDDDIIIDIIIIOOOOHODDIIIRHHHOOOOOOOHHIDIIIIIIIIIIDDDGOOOHHIDIIIIOOOOHOOOHHHOOOHHHHOHHIDDDIDDIDDDIIIDIIIIOOOOHODDIIIRHHHIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII"⟩
private theorem checked35 : leaf35.ok m9=true := by decide +kernel
private theorem leaf35_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (1182754891+1207959552*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<(1182754891+1207959552*k) → (P n ↔ P 1)) :
    P (1182754891+1207959552*k) ↔ P (3991797757+4076863488*k) :=
  Certificate.sound hp leaf35 checked35 k below interval

/-- Every odd cofactor in the complementary phase3 at exact internal height15.
The36 leaves form a complete finite cover; no cofactor bound is assumed. -/
theorem phase_three {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith (weight m9) P (12544075+37748736*k))
    (interval : ∀ n : ℕ, 0<n → 38*n<12544075+37748736*k → (P n ↔ P 1)) :
    P (12544075+37748736*k) ↔ P (42336253+127401984*k) := by
  have bound : k%64<64 := Nat.mod_lt k (by decide)
  interval_cases h : k%64
  · have eb : 12544075+37748736*k=(12544075+603979776*(0+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(42336253+2038431744*(0+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf0_sound hp (0+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(50292811+1207959552*(0+2*(k/64))) := by omega
    have eu : 42336253+127401984*k=(169738237+4076863488*(0+2*(k/64))) := by omega
    rw [eb,eu]
    exact leaf17_sound hp (0+2*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(88041547+2415919104*(0+1*(k/64))) := by omega
    have eu : 42336253+127401984*k=(297140221+8153726976*(0+1*(k/64))) := by omega
    rw [eb,eu]
    exact leaf6_sound hp (0+1*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(125790283+1207959552*(0+2*(k/64))) := by omega
    have eu : 42336253+127401984*k=(424542205+4076863488*(0+2*(k/64))) := by omega
    rw [eb,eu]
    exact leaf26_sound hp (0+2*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(163539019+603979776*(0+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(551944189+2038431744*(0+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf2_sound hp (0+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(201287755+2415919104*(0+1*(k/64))) := by omega
    have eu : 42336253+127401984*k=(679346173+8153726976*(0+1*(k/64))) := by omega
    rw [eb,eu]
    exact leaf22_sound hp (0+1*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(239036491+603979776*(0+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(806748157+2038431744*(0+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf13_sound hp (0+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(276785227+2415919104*(0+1*(k/64))) := by omega
    have eu : 42336253+127401984*k=(934150141+8153726976*(0+1*(k/64))) := by omega
    rw [eb,eu]
    exact leaf29_sound hp (0+1*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(314533963+603979776*(0+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(1061552125+2038431744*(0+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf1_sound hp (0+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(352282699+1207959552*(0+2*(k/64))) := by omega
    have eu : 42336253+127401984*k=(1188954109+4076863488*(0+2*(k/64))) := by omega
    rw [eb,eu]
    exact leaf20_sound hp (0+2*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(390031435+2415919104*(0+1*(k/64))) := by omega
    have eu : 42336253+127401984*k=(1316356093+8153726976*(0+1*(k/64))) := by omega
    rw [eb,eu]
    exact leaf9_sound hp (0+1*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(427780171+603979776*(0+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(1443758077+2038431744*(0+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf28_sound hp (0+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(465528907+2415919104*(0+1*(k/64))) := by omega
    have eu : 42336253+127401984*k=(1571160061+8153726976*(0+1*(k/64))) := by omega
    rw [eb,eu]
    exact leaf3_sound hp (0+1*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(503277643+603979776*(0+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(1698562045+2038431744*(0+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf25_sound hp (0+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(541026379+1207959552*(0+2*(k/64))) := by omega
    have eu : 42336253+127401984*k=(1825964029+4076863488*(0+2*(k/64))) := by omega
    rw [eb,eu]
    exact leaf14_sound hp (0+2*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(578775115+2415919104*(0+1*(k/64))) := by omega
    have eu : 42336253+127401984*k=(1953366013+8153726976*(0+1*(k/64))) := by omega
    rw [eb,eu]
    exact leaf33_sound hp (0+1*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(12544075+603979776*(1+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(42336253+2038431744*(1+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf0_sound hp (1+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(654272587+2415919104*(0+1*(k/64))) := by omega
    have eu : 42336253+127401984*k=(2208169981+8153726976*(0+1*(k/64))) := by omega
    rw [eb,eu]
    exact leaf18_sound hp (0+1*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(692021323+1207959552*(0+2*(k/64))) := by omega
    have eu : 42336253+127401984*k=(2335571965+4076863488*(0+2*(k/64))) := by omega
    rw [eb,eu]
    exact leaf8_sound hp (0+2*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(729770059+1207959552*(0+2*(k/64))) := by omega
    have eu : 42336253+127401984*k=(2462973949+4076863488*(0+2*(k/64))) := by omega
    rw [eb,eu]
    exact leaf27_sound hp (0+2*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(163539019+603979776*(1+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(551944189+2038431744*(1+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf2_sound hp (1+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(805267531+1207959552*(0+2*(k/64))) := by omega
    have eu : 42336253+127401984*k=(2717777917+4076863488*(0+2*(k/64))) := by omega
    rw [eb,eu]
    exact leaf24_sound hp (0+2*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(239036491+603979776*(1+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(806748157+2038431744*(1+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf13_sound hp (1+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(880765003+2415919104*(0+1*(k/64))) := by omega
    have eu : 42336253+127401984*k=(2972581885+8153726976*(0+1*(k/64))) := by omega
    rw [eb,eu]
    exact leaf31_sound hp (0+1*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(314533963+603979776*(1+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(1061552125+2038431744*(1+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf1_sound hp (1+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(956262475+1207959552*(0+2*(k/64))) := by omega
    have eu : 42336253+127401984*k=(3227385853+4076863488*(0+2*(k/64))) := by omega
    rw [eb,eu]
    exact leaf21_sound hp (0+2*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(994011211+2415919104*(0+1*(k/64))) := by omega
    have eu : 42336253+127401984*k=(3354787837+8153726976*(0+1*(k/64))) := by omega
    rw [eb,eu]
    exact leaf11_sound hp (0+1*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(427780171+603979776*(1+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(1443758077+2038431744*(1+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf28_sound hp (1+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(1069508683+1207959552*(0+2*(k/64))) := by omega
    have eu : 42336253+127401984*k=(3609591805+4076863488*(0+2*(k/64))) := by omega
    rw [eb,eu]
    exact leaf5_sound hp (0+2*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(503277643+603979776*(1+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(1698562045+2038431744*(1+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf25_sound hp (1+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(1145006155+2415919104*(0+1*(k/64))) := by omega
    have eu : 42336253+127401984*k=(3864395773+8153726976*(0+1*(k/64))) := by omega
    rw [eb,eu]
    exact leaf15_sound hp (0+1*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(1182754891+1207959552*(0+2*(k/64))) := by omega
    have eu : 42336253+127401984*k=(3991797757+4076863488*(0+2*(k/64))) := by omega
    rw [eb,eu]
    exact leaf35_sound hp (0+2*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(12544075+603979776*(2+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(42336253+2038431744*(2+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf0_sound hp (2+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(50292811+1207959552*(1+2*(k/64))) := by omega
    have eu : 42336253+127401984*k=(169738237+4076863488*(1+2*(k/64))) := by omega
    rw [eb,eu]
    exact leaf17_sound hp (1+2*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(1296001099+2415919104*(0+1*(k/64))) := by omega
    have eu : 42336253+127401984*k=(4374003709+8153726976*(0+1*(k/64))) := by omega
    rw [eb,eu]
    exact leaf7_sound hp (0+1*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(125790283+1207959552*(1+2*(k/64))) := by omega
    have eu : 42336253+127401984*k=(424542205+4076863488*(1+2*(k/64))) := by omega
    rw [eb,eu]
    exact leaf26_sound hp (1+2*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(163539019+603979776*(2+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(551944189+2038431744*(2+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf2_sound hp (2+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(1409247307+2415919104*(0+1*(k/64))) := by omega
    have eu : 42336253+127401984*k=(4756209661+8153726976*(0+1*(k/64))) := by omega
    rw [eb,eu]
    exact leaf23_sound hp (0+1*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(239036491+603979776*(2+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(806748157+2038431744*(2+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf13_sound hp (2+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(1484744779+2415919104*(0+1*(k/64))) := by omega
    have eu : 42336253+127401984*k=(5011013629+8153726976*(0+1*(k/64))) := by omega
    rw [eb,eu]
    exact leaf30_sound hp (0+1*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(314533963+603979776*(2+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(1061552125+2038431744*(2+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf1_sound hp (2+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(352282699+1207959552*(1+2*(k/64))) := by omega
    have eu : 42336253+127401984*k=(1188954109+4076863488*(1+2*(k/64))) := by omega
    rw [eb,eu]
    exact leaf20_sound hp (1+2*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(1597990987+2415919104*(0+1*(k/64))) := by omega
    have eu : 42336253+127401984*k=(5393219581+8153726976*(0+1*(k/64))) := by omega
    rw [eb,eu]
    exact leaf10_sound hp (0+1*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(427780171+603979776*(2+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(1443758077+2038431744*(2+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf28_sound hp (2+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(1673488459+2415919104*(0+1*(k/64))) := by omega
    have eu : 42336253+127401984*k=(5648023549+8153726976*(0+1*(k/64))) := by omega
    rw [eb,eu]
    exact leaf4_sound hp (0+1*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(503277643+603979776*(2+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(1698562045+2038431744*(2+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf25_sound hp (2+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(541026379+1207959552*(1+2*(k/64))) := by omega
    have eu : 42336253+127401984*k=(1825964029+4076863488*(1+2*(k/64))) := by omega
    rw [eb,eu]
    exact leaf14_sound hp (1+2*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(1786734667+2415919104*(0+1*(k/64))) := by omega
    have eu : 42336253+127401984*k=(6030229501+8153726976*(0+1*(k/64))) := by omega
    rw [eb,eu]
    exact leaf34_sound hp (0+1*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(12544075+603979776*(3+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(42336253+2038431744*(3+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf0_sound hp (3+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(1862232139+2415919104*(0+1*(k/64))) := by omega
    have eu : 42336253+127401984*k=(6285033469+8153726976*(0+1*(k/64))) := by omega
    rw [eb,eu]
    exact leaf19_sound hp (0+1*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(692021323+1207959552*(1+2*(k/64))) := by omega
    have eu : 42336253+127401984*k=(2335571965+4076863488*(1+2*(k/64))) := by omega
    rw [eb,eu]
    exact leaf8_sound hp (1+2*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(729770059+1207959552*(1+2*(k/64))) := by omega
    have eu : 42336253+127401984*k=(2462973949+4076863488*(1+2*(k/64))) := by omega
    rw [eb,eu]
    exact leaf27_sound hp (1+2*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(163539019+603979776*(3+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(551944189+2038431744*(3+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf2_sound hp (3+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(805267531+1207959552*(1+2*(k/64))) := by omega
    have eu : 42336253+127401984*k=(2717777917+4076863488*(1+2*(k/64))) := by omega
    rw [eb,eu]
    exact leaf24_sound hp (1+2*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(239036491+603979776*(3+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(806748157+2038431744*(3+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf13_sound hp (3+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(2088724555+2415919104*(0+1*(k/64))) := by omega
    have eu : 42336253+127401984*k=(7049445373+8153726976*(0+1*(k/64))) := by omega
    rw [eb,eu]
    exact leaf32_sound hp (0+1*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(314533963+603979776*(3+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(1061552125+2038431744*(3+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf1_sound hp (3+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(956262475+1207959552*(1+2*(k/64))) := by omega
    have eu : 42336253+127401984*k=(3227385853+4076863488*(1+2*(k/64))) := by omega
    rw [eb,eu]
    exact leaf21_sound hp (1+2*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(2201970763+2415919104*(0+1*(k/64))) := by omega
    have eu : 42336253+127401984*k=(7431651325+8153726976*(0+1*(k/64))) := by omega
    rw [eb,eu]
    exact leaf12_sound hp (0+1*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(427780171+603979776*(3+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(1443758077+2038431744*(3+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf28_sound hp (3+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(1069508683+1207959552*(1+2*(k/64))) := by omega
    have eu : 42336253+127401984*k=(3609591805+4076863488*(1+2*(k/64))) := by omega
    rw [eb,eu]
    exact leaf5_sound hp (1+2*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(503277643+603979776*(3+4*(k/64))) := by omega
    have eu : 42336253+127401984*k=(1698562045+2038431744*(3+4*(k/64))) := by omega
    rw [eb,eu]
    exact leaf25_sound hp (3+4*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(2352965707+2415919104*(0+1*(k/64))) := by omega
    have eu : 42336253+127401984*k=(7941259261+8153726976*(0+1*(k/64))) := by omega
    rw [eb,eu]
    exact leaf16_sound hp (0+1*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)
  · have eb : 12544075+37748736*k=(1182754891+1207959552*(1+2*(k/64))) := by omega
    have eu : 42336253+127401984*k=(3991797757+4076863488*(1+2*(k/64))) := by omega
    rw [eb,eu]
    exact leaf35_sound hp (1+2*(k/64)) (by simpa only [eb] using below)
      (by simpa only [eb] using interval)

/-- The WHOLE internal-height15 band of external303 H1, at the literalM9
selected rank and the original parent. No interval theorem is presumed beyond
the caller's displayed38-interval, and no whole303 closure is asserted. -/
theorem height_fifteen {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B q : ℕ} (physical : B%288=235) (shape : 27*B+23=1048576*q)
    (odd : q%2=1) (below : TriplingAgreementBelowWith (weight m9) P B)
    (interval : ∀ n : ℕ, 0<n → 38*n<B → (P n ↔ P 1)) :
    P B ↔ P (131072*q-3) := by
  by_cases one : q%4=1
  · exact TriplingClockThreeZeroHeightOne.height_fifteen_phase_one hp
      (by decide +kernel) (by decide +kernel) shape one below interval
  · have eqQ : q=323+972*(q/972) := by omega
    have eqB : B=12544075+37748736*(q/972) := by omega
    have eqU : 131072*q-3=42336253+127401984*(q/972) := by omega
    rw [eqB] at below interval ⊢
    rw [eqU]
    exact phase_three hp (q/972) below interval

#print axioms phase_three
#print axioms height_fifteen
end CollatzConjecture.TriplingClockThreeZeroHeightFifteen
