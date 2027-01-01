import Collatz.Community.Ledger.Row314StockForest
import Collatz.Community.Ledger.Ray40HelperPrice
import Collatz.Community.Ledger.Row314Floor127PromotionAudit
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog

open CollatzConjecture.Row314CertifiedBudgetRank (Supports)
open CollatzConjecture.Row314PrepaidFrontier (old)
open CollatzConjecture.Ray40HelperPrice (rayBuyer)
open CollatzConjecture.Row314CommonRank (Below)
open CollatzConjecture.Row314ResidualBuyerRank (rank)
open CollatzConjecture.ThreeLowPairRank (Q)

namespace CollatzConjecture.Ray40Clock38RefusalForest
open ThreeHeightSixGateCertificates (Form value)
open Row314MergeForest (Offer Tape key view visit)
set_option maxRecDepth 60000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 8192

abbrev offset : ℕ := 363257
abbrev stride : ℕ := 2097152
abbrev rootOffer : Offer := (⟨7677267676883087122, 44322175732766736384⟩, 51)

def helpers : Array Offer := #[
  (⟨22085592953512644518194, 127503895037480420769792⟩, 72),
  (⟨49692584145403463104306, 286883763834330946732032⟩, 70),
  (⟨1628326597276580695317563698, 9400607173323356462515224576⟩, 85),
  (⟨38163904623669850318194994, 220326730624766167090200576⟩, 78),
  (⟨44171185907025301342258, 255007790074960841539584⟩, 73),
  (⟨30154196245862597329195570, 174085318024506601157689344⟩, 84),
  (⟨2171102129702107040334366514, 12534142897764475283353632768⟩, 87),
  (⟨120616784983450391118335794, 696341272098026404630757376⟩, 86),
  (⟨4342204259404214079879106354, 25068285795528950566707265536⟩, 88),
  (⟨18112946920999561890533170, 104569131917613630083825664⟩, 69),
  (⟨3859737119470413509567062834, 22282920707136844948184236032⟩, 91),
  (⟨180925177475175587385347890, 1044511908147039606946136064⟩, 85),
  (⟨223616628654315530061106, 1290976937254489260294144⟩, 69)
]

def menu (i : ℕ) : Offer := (helpers[i]?).getD (⟨22085592953512644518194, 127503895037480420769792⟩, 72)

def tape : Tape := [
  [(0, 2), (3, 12), (13, 18), (19, 8), (9, 15), (14, 16), (17, 27), (26, 25), (24, 20), (21, 5), (4, 6), (7, 22), (23, 10), (11, 1)]
]

theorem merge_certificate : visit 1 (view rootOffer menu) key tape=some [] := by
  decide +kernel

#print axioms merge_certificate

/-- Exact original support on this chart once the finite offers have their catalogued tickets. -/
theorem support (fit : ∀ i w,
      0<(menu i).1.constant ∧ 2^(menu i).2∣(menu i).1.slope ∧
        Ray40HelperPrice.Fit (offset+stride*w) (value (menu i).1 w)) (w : ℕ) :
    Supports old (rayBuyer (offset+stride*w)) (old (rayBuyer (offset+stride*w))) := by
  intro P inv pool
  have root_eq : value rootOffer.1 w=rayBuyer (offset+stride*w) := by
    unfold rootOffer rayBuyer offset stride value
    ring
  rw [←root_eq]
  have pos : 0<rootOffer.1.constant := by decide +kernel
  have prec : 2^rootOffer.2∣rootOffer.1.slope := by decide +kernel
  refine Row314MergeForest.payment (root:=rootOffer) (gs:=menu) (n:=w) inv pos prec merge_certificate ?_
  intro i
  obtain ⟨pos,precise,priced⟩ := fit i w
  apply (Row314MergeForest.lifted inv (menu i) pos precise).mp
  obtain ⟨cp,cu,fee⟩ := Ray40HelperPrice.old_priced priced
  exact pool _ cp cu fee

/-- Transfer the same original-wallet proof to the actual remaining rank. -/
theorem remaining (fit : ∀ i w,
      0<(menu i).1.constant ∧ 2^(menu i).2∣(menu i).1.slope ∧
        Ray40HelperPrice.Fit (offset+stride*w) (value (menu i).1 w))
    {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (w : ℕ) :
    Below rank P (rayBuyer (offset+stride*w)) → Q P (rayBuyer (offset+stride*w)) :=
  (Row314CriticalHead.step inv _).mp (support fit w P inv)

#print axioms support
#print axioms remaining


private theorem budget_expr (w : ℕ) : 2^30*rayBuyer (offset+stride*w)=8243403398712688601127190528+47590573814949492091483324416*w := by
  unfold rayBuyer offset stride
  ring

private theorem licensed_0 (w : ℕ) :
    0<(22085592953512644518194:ℕ) ∧ 2^72 ∣ (127503895037480420769792:ℕ) ∧
      Ray40HelperPrice.Fit (offset+stride*w) (22085592953512644518194+127503895037480420769792*w) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨?_, by omega, by unfold Row314OwnThreeFourFive.Raised; omega, ?_⟩
  · apply Or.inl; apply Or.inr; apply Or.inl
    refine ⟨Row314JointInterior.b124416_106674, .b124416_106674Path,
      Row314JointInterior.b124416_106674[4]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
    change (22085592953512644518194+127503895037480420769792*w)%38654705664=110451958066%38654705664
    omega
  · rw [budget_expr]; omega

private theorem licensed_1 (w : ℕ) :
    0<(49692584145403463104306:ℕ) ∧ 2^70 ∣ (286883763834330946732032:ℕ) ∧
      Ray40HelperPrice.Fit (offset+stride*w) (49692584145403463104306+286883763834330946732032*w) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨?_, by omega, by unfold Row314OwnThreeFourFive.Raised; omega, ?_⟩
  · apply Or.inl; apply Or.inr; apply Or.inl
    refine ⟨Row314JointInterior.b124416_60594, .b124416_60594Path,
      Row314JointInterior.b124416_60594[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
    change (49692584145403463104306+286883763834330946732032*w)%603979776=1502115634%603979776
    omega
  · rw [budget_expr]; omega

private theorem licensed_2 (w : ℕ) :
    0<(1628326597276580695317563698:ℕ) ∧ 2^85 ∣ (9400607173323356462515224576:ℕ) ∧
      Ray40HelperPrice.Fit (offset+stride*w) (1628326597276580695317563698+9400607173323356462515224576*w) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨?_, by omega, by unfold Row314OwnThreeFourFive.Raised; omega, ?_⟩
  · apply Or.inl; apply Or.inr; apply Or.inl
    refine ⟨Row314JointInterior.b41472_100, .b41472_100Path,
      Row314JointInterior.b41472_100[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
    change (1628326597276580695317563698+9400607173323356462515224576*w)%603979776=1209420082%603979776
    omega
  · rw [budget_expr]; omega

private theorem licensed_3 (w : ℕ) :
    0<(38163904623669850318194994:ℕ) ∧ 2^78 ∣ (220326730624766167090200576:ℕ) ∧
      Ray40HelperPrice.Fit (offset+stride*w) (38163904623669850318194994+220326730624766167090200576*w) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨?_, by omega, by unfold Row314OwnThreeFourFive.Raised; omega, ?_⟩
  · apply Or.inl; apply Or.inr; apply Or.inl
    refine ⟨Row314JointInterior.b41472_18610, .b41472_18610Path,
      Row314JointInterior.b41472_18610[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
    change (38163904623669850318194994+220326730624766167090200576*w)%339738624=831932722%339738624
    omega
  · rw [budget_expr]; omega

private theorem licensed_4 (w : ℕ) :
    0<(44171185907025301342258:ℕ) ∧ 2^73 ∣ (255007790074960841539584:ℕ) ∧
      Ray40HelperPrice.Fit (offset+stride*w) (44171185907025301342258+255007790074960841539584*w) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨?_, by omega, by unfold Row314OwnThreeFourFive.Raised; omega, ?_⟩
  · apply Or.inl; apply Or.inr; apply Or.inl
    refine ⟨Row314JointInterior.b41472_22194, .b41472_22194Path,
      Row314JointInterior.b41472_22194[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
    change (44171185907025301342258+255007790074960841539584*w)%301989888=463603762%301989888
    omega
  · rw [budget_expr]; omega

private theorem licensed_5 (w : ℕ) :
    0<(30154196245862597329195570:ℕ) ∧ 2^84 ∣ (174085318024506601157689344:ℕ) ∧
      Ray40HelperPrice.Fit (offset+stride*w) (30154196245862597329195570+174085318024506601157689344*w) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨?_, by omega, by unfold Row314OwnThreeFourFive.Raised; omega, ?_⟩
  · apply Or.inl; apply Or.inr; apply Or.inl
    refine ⟨Row314JointInterior.b41472_2404, .b41472_2404Path,
      Row314JointInterior.b41472_2404[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
    change (30154196245862597329195570+174085318024506601157689344*w)%1207959552=1277989426%1207959552
    omega
  · rw [budget_expr]; omega

private theorem licensed_6 (w : ℕ) :
    0<(2171102129702107040334366514:ℕ) ∧ 2^87 ∣ (12534142897764475283353632768:ℕ) ∧
      Ray40HelperPrice.Fit (offset+stride*w) (2171102129702107040334366514+12534142897764475283353632768*w) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨?_, by omega, by unfold Row314OwnThreeFourFive.Raised; omega, ?_⟩
  · apply Or.inl; apply Or.inr; apply Or.inl
    refine ⟨Row314JointInterior.b41472_30052, .b41472_30052Path,
      Row314JointInterior.b41472_30052[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
    change (2171102129702107040334366514+12534142897764475283353632768*w)%38654705664=66665465650%38654705664
    omega
  · rw [budget_expr]; omega

private theorem licensed_7 (w : ℕ) :
    0<(120616784983450391118335794:ℕ) ∧ 2^86 ∣ (696341272098026404630757376:ℕ) ∧
      Ray40HelperPrice.Fit (offset+stride*w) (120616784983450391118335794+696341272098026404630757376*w) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨?_, by omega, by unfold Row314OwnThreeFourFive.Raised; omega, ?_⟩
  · apply Or.inl; apply Or.inr; apply Or.inl
    refine ⟨Row314JointInterior.b41472_37042, .b41472_37042Path,
      Row314JointInterior.b41472_37042[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
    change (120616784983450391118335794+696341272098026404630757376*w)%301989888=571723570%301989888
    omega
  · rw [budget_expr]; omega

private theorem licensed_8 (w : ℕ) :
    0<(4342204259404214079879106354:ℕ) ∧ 2^88 ∣ (25068285795528950566707265536:ℕ) ∧
      Ray40HelperPrice.Fit (offset+stride*w) (4342204259404214079879106354+25068285795528950566707265536*w) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨?_, by omega, by unfold Row314OwnThreeFourFive.Raised; omega, ?_⟩
  · apply Or.inl; apply Or.inr; apply Or.inl
    refine ⟨Row314JointInterior.b41472_37042, .b41472_37042Path,
      Row314JointInterior.b41472_37042[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
    change (4342204259404214079879106354+25068285795528950566707265536*w)%301989888=571723570%301989888
    omega
  · rw [budget_expr]; omega

private theorem licensed_9 (w : ℕ) :
    0<(18112946920999561890533170:ℕ) ∧ 2^69 ∣ (104569131917613630083825664:ℕ) ∧
      Ray40HelperPrice.Fit (offset+stride*w) (18112946920999561890533170+104569131917613630083825664*w) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨?_, by omega, by unfold Row314OwnThreeFourFive.Raised; omega, ?_⟩
  · apply Or.inl; apply Or.inl
    refine ⟨⟨485650,419904⟩, Row314JointCheap.book729_114, .of729_114,
      Row314JointCheap.book729_114[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),
      159943076601730998+923378661099307008*w, ?_, ?_⟩
    · refine ⟨Row314FootRank.b81_73, .of81_73,
        Row314FootRank.b81_73[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
      change (485650+419904*(159943076601730998+923378661099307008*w))%663552=1263250%663552
      omega
    · change 18112946920999561890533170+104569131917613630083825664*w=130977586+113246208*(159943076601730998+923378661099307008*w)
      omega
  · rw [budget_expr]; omega

private theorem licensed_10 (w : ℕ) :
    0<(3859737119470413509567062834:ℕ) ∧ 2^91 ∣ (22282920707136844948184236032:ℕ) ∧
      Ray40HelperPrice.Fit (offset+stride*w) (3859737119470413509567062834+22282920707136844948184236032*w) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨?_, by omega, by unfold Row314OwnThreeFourFive.Raised; omega, ?_⟩
  · apply Or.inl; apply Or.inl
    refine ⟨⟨735634,419904⟩, Row314JointCheap.book729_548, .of729_548,
      Row314JointCheap.book729_548[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),
      817984924204172242389+4722366482869645213696*w, ?_, ?_⟩
    · refine ⟨Row314FootRank.b243_7, .of243_7,
        Row314FootRank.b243_7[18]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
      change (735634+419904*(817984924204172242389+4722366482869645213696*w))%42467328=43726546%42467328
      omega
    · change 3859737119470413509567062834+22282920707136844948184236032*w=8266546+4718592*(817984924204172242389+4722366482869645213696*w)
      omega
  · rw [budget_expr]; omega

private theorem licensed_11 (w : ℕ) :
    0<(180925177475175587385347890:ℕ) ∧ 2^85 ∣ (1044511908147039606946136064:ℕ) ∧
      Ray40HelperPrice.Fit (offset+stride*w) (180925177475175587385347890+1044511908147039606946136064*w) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨?_, by omega, by unfold Row314OwnThreeFourFive.Raised; omega, ?_⟩
  · apply Or.inl; apply Or.inl
    refine ⟨⟨345682,419904⟩, Row314JointCheap.book729_600, .of729_600,
      Row314JointCheap.book729_600[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),
      1597626805086273505+9223372036854775808*w, ?_, ?_⟩
    · refine ⟨Row314FootRank.b81_73, .of81_73,
        Row314FootRank.b81_73[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
      change (345682+419904*(1597626805086273505+9223372036854775808*w))%663552=1263250%663552
      omega
    · change 180925177475175587385347890+1044511908147039606946136064*w=93228850+113246208*(1597626805086273505+9223372036854775808*w)
      omega
  · rw [budget_expr]; omega

private theorem licensed_12 (w : ℕ) :
    0<(223616628654315530061106:ℕ) ∧ 2^69 ∣ (1290976937254489260294144:ℕ) ∧
      Ray40HelperPrice.Fit (offset+stride*w) (223616628654315530061106+1290976937254489260294144*w) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨?_, by omega, by unfold Row314OwnThreeFourFive.Raised; omega, ?_⟩
  · apply Or.inl; apply Or.inl
    refine ⟨⟨463762,419904⟩, Row314JointCheap.book729_76, .of729_76,
      Row314JointCheap.book729_76[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),
      47390541215327692+273593677362757632*w, ?_, ?_⟩
    · refine ⟨Row314FootRank.b81_64, .of81_64,
        Row314FootRank.b81_64[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
      change (463762+419904*(47390541215327692+273593677362757632*w))%663552=1189522%663552
      omega
    · change 223616628654315530061106+1290976937254489260294144*w=5211442+4718592*(47390541215327692+273593677362757632*w)
      omega
  · rw [budget_expr]; omega

private abbrev PricedOffer := {f : Offer // ∀ w,
  0<f.1.constant ∧ 2^f.2∣f.1.slope ∧
    Ray40HelperPrice.Fit (offset+stride*w) (value f.1 w)}

private def certified : Array PricedOffer := #[
  ⟨(⟨22085592953512644518194, 127503895037480420769792⟩, 72), licensed_0⟩,
  ⟨(⟨49692584145403463104306, 286883763834330946732032⟩, 70), licensed_1⟩,
  ⟨(⟨1628326597276580695317563698, 9400607173323356462515224576⟩, 85), licensed_2⟩,
  ⟨(⟨38163904623669850318194994, 220326730624766167090200576⟩, 78), licensed_3⟩,
  ⟨(⟨44171185907025301342258, 255007790074960841539584⟩, 73), licensed_4⟩,
  ⟨(⟨30154196245862597329195570, 174085318024506601157689344⟩, 84), licensed_5⟩,
  ⟨(⟨2171102129702107040334366514, 12534142897764475283353632768⟩, 87), licensed_6⟩,
  ⟨(⟨120616784983450391118335794, 696341272098026404630757376⟩, 86), licensed_7⟩,
  ⟨(⟨4342204259404214079879106354, 25068285795528950566707265536⟩, 88), licensed_8⟩,
  ⟨(⟨18112946920999561890533170, 104569131917613630083825664⟩, 69), licensed_9⟩,
  ⟨(⟨3859737119470413509567062834, 22282920707136844948184236032⟩, 91), licensed_10⟩,
  ⟨(⟨180925177475175587385347890, 1044511908147039606946136064⟩, 85), licensed_11⟩,
  ⟨(⟨223616628654315530061106, 1290976937254489260294144⟩, 69), licensed_12⟩
]

private theorem via_certified : certified.map (fun f => f.val)=helpers := by
  decide +kernel

private def offered (i : ℕ) : PricedOffer := (certified[i]?).getD ⟨(⟨22085592953512644518194, 127503895037480420769792⟩, 72), licensed_0⟩

private theorem offered_eq (i : ℕ) : (offered i).val=menu i := by
  unfold offered menu
  rw [←via_certified,Array.getElem?_map]
  cases certified[i]? <;> rfl

private theorem all_licensed (i w : ℕ) :
    0<(menu i).1.constant ∧ 2^(menu i).2∣(menu i).1.slope ∧
      Ray40HelperPrice.Fit (offset+stride*w) (value (menu i).1 w) := by
  rw [←offered_eq]
  exact (offered i).property w

/-- Original-wallet support on the whole phase. -/
theorem actual_support (w : ℕ) : Supports old (rayBuyer (offset+stride*w))
    (old (rayBuyer (offset+stride*w))) := support all_licensed w

/-- The resulting callback at the maintained residual rank. -/
theorem actual_remaining {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (w : ℕ) :
    Below rank P (rayBuyer (offset+stride*w)) → Q P (rayBuyer (offset+stride*w)) :=
  remaining all_licensed inv w

#print axioms actual_support
#print axioms actual_remaining

end CollatzConjecture.Ray40Clock38RefusalForest
