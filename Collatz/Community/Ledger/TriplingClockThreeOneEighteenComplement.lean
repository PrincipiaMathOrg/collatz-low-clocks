import Mathlib.Tactic.ClearExcept
import Collatz.Community.Ledger.TriplingSelectiveScaledRank

/-! Physical (3;1,3), exact outer height18: a complete paired comparison
outside two explicit internal-height bands. Every gate uses the original
physical parent and the same selected-rank induction hypothesis. The235
discount is essential: no ordinary-seven-rank Below assumption is inferred. -/
set_option maxHeartbeats 2000000
namespace CollatzConjecture.TriplingClockThreeOneEighteenComplement
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
abbrev joint : List (ℕ×ℕ) := [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),
  (288,262),(288,136),(576,172),(576,280),(288,244),(288,28)]
private noncomputable def W := TriplingSelectiveValuationRank.weight joint

private theorem floor (B : ℕ) (outside : B%576≠568) : B≤W B := by
  change B≤TriplingSelectiveValuationRank.weight joint B
  rw [TriplingSelectiveValuationRank.weight,if_neg outside]
  unfold rank
  split <;> omega

private theorem free_price (c : Form) (j : ℕ) (ok : permit joint c=true) :
    W (value c j)≤value c j :=
  TriplingSelectiveValuationRank.prices joint c j ok

private theorem full_price (n : ℕ) : W n≤152*n := by
  have h := TriplingSelectiveValuationRank.weight_le_rank joint n
  have r : rank joint n≤152*n := by unfold rank; split <;> omega
  exact h.trans r

private def allowed0 (c : Form) : Bool := decide (c=(6803758,25509168) ∨ c=(4893179896,18345885696) ∨ c=(5225285368,19591041024) ∨ c=(25485310,95551488) ∨ c=(50970619,191102976) ∨ c=(86012920,322486272))
private theorem left0_checked : follow allowed0 (80546171,301989888)
    (digits "OOHOOHOHOHOHOHOHOHOHOOHODDIRH")=some (3401879,12754584) := by decide +kernel
private theorem right0_checked : follow allowed0 (271843327,1019215872)
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII")=some (2123775,7962624) := by decide +kernel
private theorem chart0 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (161092342+603979776*j))
    (intv : ∀ n, 0<n → 38*n<(161092342+603979776*j) → (P n ↔ P 1)) :
    P (80546171+301989888*j) ↔ P (271843327+1019215872*j) := by
  have wallet := floor (161092342+603979776*j) (by norm_num [Nat.add_mod,Nat.mul_mod])
  have gate (c : Form) (pos : 0<value c j) (adm : value c j%9=1)
      (ok : allowed0 c=true) : P (value c j) ↔ P (9*value c j-1) := by
    have cases : c=(6803758,25509168) ∨ c=(4893179896,18345885696) ∨ c=(5225285368,19591041024) ∨ c=(25485310,95551488) ∨ c=(50970619,191102976) ∨ c=(86012920,322486272) := by simpa only [allowed0,decide_eq_true_eq] using ok
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · apply below _ pos adm
      change W (6803758+25509168*j)<W (161092342+603979776*j)
      have p := free_price (6803758,25509168) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (4893179896+18345885696*j)<W (161092342+603979776*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=4893179896+18345885696*j) (a:=19) (b:=2) (q:=1037+3888*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (4893179896+18345885696*j)=TriplingSelectiveValuationRank.weight joint (4893179896+18345885696*j) := by
        rfl
      have p : W (4893179896+18345885696*j)≤23851+89424*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (5225285368+19591041024*j)<W (161092342+603979776*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=5225285368+19591041024*j) (a:=8) (b:=9) (q:=1037+3888*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (5225285368+19591041024*j)=TriplingSelectiveValuationRank.weight joint (5225285368+19591041024*j) := by
        rfl
      have p : W (5225285368+19591041024*j)≤26962+101088*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (25485310+95551488*j)<W (161092342+603979776*j)
      have p := free_price (25485310,95551488) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (50970619+191102976*j)<W (161092342+603979776*j)
      have p := free_price (50970619,191102976) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (86012920+322486272*j)<W (161092342+603979776*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=86012920+322486272*j) (a:=10) (b:=4) (q:=1037+3888*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (86012920+322486272*j)=TriplingSelectiveValuationRank.weight joint (86012920+322486272*j) := by
        rfl
      have p : W (86012920+322486272*j)≤18666+69984*j := by rw [same]; nlinarith only [h]
      omega
  have left := walk_label hp (afford:=allowed0) (k:=j) gate
    (digits "OOHOOHOHOHOHOHOHOHOHOOHODDIRH") (80546171,301989888) (3401879,12754584) left0_checked
  change P (80546171+301989888*j) ↔ P (3401879+12754584*j) at left
  have right := walk_label hp (afford:=allowed0) (k:=j) gate
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII") (271843327,1019215872) (2123775,7962624) right0_checked
  change P (271843327+1019215872*j) ↔ P (2123775+7962624*j) at right
  have lend := intv (3401879+12754584*j) (by positivity) (by omega)
  have rend := intv (2123775+7962624*j) (by positivity) (by omega)
  exact (left.trans lend).trans (right.trans rend).symm

private def allowed1 (c : Form) : Bool := decide (c=(14066122744,36691771392) ∨ c=(15020805880,39182082048) ∨ c=(73261054,191102976) ∨ c=(146522107,382205952) ∨ c=(247256056,644972544))
private theorem left1_checked : follow allowed1 (231541115,603979776)
    (digits "OOHOOHOHOHOHOHOHOHOHOOHOHHI")=some (11001567,28697814) := by decide +kernel
private theorem right1_checked : follow allowed1 (781451263,2038431744)
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII")=some (6105087,15925248) := by decide +kernel
private theorem chart1 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (463082230+1207959552*j))
    (intv : ∀ n, 0<n → 38*n<(463082230+1207959552*j) → (P n ↔ P 1)) :
    P (231541115+603979776*j) ↔ P (781451263+2038431744*j) := by
  have wallet := floor (463082230+1207959552*j) (by norm_num [Nat.add_mod,Nat.mul_mod])
  have gate (c : Form) (pos : 0<value c j) (adm : value c j%9=1)
      (ok : allowed1 c=true) : P (value c j) ↔ P (9*value c j-1) := by
    have cases : c=(14066122744,36691771392) ∨ c=(15020805880,39182082048) ∨ c=(73261054,191102976) ∨ c=(146522107,382205952) ∨ c=(247256056,644972544) := by simpa only [allowed1,decide_eq_true_eq] using ok
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · apply below _ pos adm
      change W (14066122744+36691771392*j)<W (463082230+1207959552*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=14066122744+36691771392*j) (a:=19) (b:=2) (q:=2981+7776*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (14066122744+36691771392*j)=TriplingSelectiveValuationRank.weight joint (14066122744+36691771392*j) := by
        rfl
      have p : W (14066122744+36691771392*j)≤68563+178848*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (15020805880+39182082048*j)<W (463082230+1207959552*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=15020805880+39182082048*j) (a:=8) (b:=9) (q:=2981+7776*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (15020805880+39182082048*j)=TriplingSelectiveValuationRank.weight joint (15020805880+39182082048*j) := by
        rfl
      have p : W (15020805880+39182082048*j)≤77506+202176*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (73261054+191102976*j)<W (463082230+1207959552*j)
      have p := free_price (73261054,191102976) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (146522107+382205952*j)<W (463082230+1207959552*j)
      have p := free_price (146522107,382205952) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (247256056+644972544*j)<W (463082230+1207959552*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=247256056+644972544*j) (a:=10) (b:=4) (q:=2981+7776*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (247256056+644972544*j)=TriplingSelectiveValuationRank.weight joint (247256056+644972544*j) := by
        rfl
      have p : W (247256056+644972544*j)≤53658+139968*j := by rw [same]; nlinarith only [h]
      omega
  have left := walk_label hp (afford:=allowed1) (k:=j) gate
    (digits "OOHOOHOHOHOHOHOHOHOHOOHOHHI") (231541115,603979776) (11001567,28697814) left1_checked
  change P (231541115+603979776*j) ↔ P (11001567+28697814*j) at left
  have right := walk_label hp (afford:=allowed1) (k:=j) gate
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII") (781451263,2038431744) (6105087,15925248) right1_checked
  change P (781451263+2038431744*j) ↔ P (6105087+15925248*j) at right
  have lend := intv (11001567+28697814*j) (by positivity) (by omega)
  have rend := intv (6105087+15925248*j) (by positivity) (by omega)
  exact (left.trans lend).trans (right.trans rend).symm

private def allowed2 (c : Form) : Bool := decide (c=(45067510,51018336) ∨ c=(32412008440,36691771392) ∨ c=(34611846904,39182082048) ∨ c=(168812542,191102976) ∨ c=(337625083,382205952) ∨ c=(569742328,644972544))
private theorem left2_checked : follow allowed2 (533531003,603979776)
    (digits "OOHOOHOHOHOHOHOHOHOHOOHODDIRH")=some (22533755,25509168) := by decide +kernel
private theorem right2_checked : follow allowed2 (1800667135,2038431744)
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII")=some (14067711,15925248) := by decide +kernel
private theorem chart2 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (1067062006+1207959552*j))
    (intv : ∀ n, 0<n → 38*n<(1067062006+1207959552*j) → (P n ↔ P 1)) :
    P (533531003+603979776*j) ↔ P (1800667135+2038431744*j) := by
  have wallet := floor (1067062006+1207959552*j) (by norm_num [Nat.add_mod,Nat.mul_mod])
  have gate (c : Form) (pos : 0<value c j) (adm : value c j%9=1)
      (ok : allowed2 c=true) : P (value c j) ↔ P (9*value c j-1) := by
    have cases : c=(45067510,51018336) ∨ c=(32412008440,36691771392) ∨ c=(34611846904,39182082048) ∨ c=(168812542,191102976) ∨ c=(337625083,382205952) ∨ c=(569742328,644972544) := by simpa only [allowed2,decide_eq_true_eq] using ok
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · apply below _ pos adm
      change W (45067510+51018336*j)<W (1067062006+1207959552*j)
      have p := free_price (45067510,51018336) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (32412008440+36691771392*j)<W (1067062006+1207959552*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=32412008440+36691771392*j) (a:=19) (b:=2) (q:=6869+7776*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (32412008440+36691771392*j)=TriplingSelectiveValuationRank.weight joint (32412008440+36691771392*j) := by
        rfl
      have p : W (32412008440+36691771392*j)≤157987+178848*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (34611846904+39182082048*j)<W (1067062006+1207959552*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=34611846904+39182082048*j) (a:=8) (b:=9) (q:=6869+7776*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (34611846904+39182082048*j)=TriplingSelectiveValuationRank.weight joint (34611846904+39182082048*j) := by
        rfl
      have p : W (34611846904+39182082048*j)≤178594+202176*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (168812542+191102976*j)<W (1067062006+1207959552*j)
      have p := free_price (168812542,191102976) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (337625083+382205952*j)<W (1067062006+1207959552*j)
      have p := free_price (337625083,382205952) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (569742328+644972544*j)<W (1067062006+1207959552*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=569742328+644972544*j) (a:=10) (b:=4) (q:=6869+7776*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (569742328+644972544*j)=TriplingSelectiveValuationRank.weight joint (569742328+644972544*j) := by
        rfl
      have p : W (569742328+644972544*j)≤123642+139968*j := by rw [same]; nlinarith only [h]
      omega
  have left := walk_label hp (afford:=allowed2) (k:=j) gate
    (digits "OOHOOHOHOHOHOHOHOHOHOOHODDIRH") (533531003,603979776) (22533755,25509168) left2_checked
  change P (533531003+603979776*j) ↔ P (22533755+25509168*j) at left
  have right := walk_label hp (afford:=allowed2) (k:=j) gate
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII") (1800667135,2038431744) (14067711,15925248) right2_checked
  change P (1800667135+2038431744*j) ↔ P (14067711+15925248*j) at right
  have lend := intv (22533755+25509168*j) (by positivity) (by omega)
  have rend := intv (14067711+15925248*j) (by positivity) (by omega)
  exact (left.trans lend).trans (right.trans rend).symm

private def allowed3 (c : Form) : Bool := decide (c=(119908846,306110016) ∨ c=(126323722,322486272) ∨ c=(7186415608,18345885696) ∨ c=(7674165496,19591041024) ∨ c=(149716990,382205952) ∨ c=(1136913400,2902376448) ∨ c=(37429246,95551488) ∨ c=(74858491,191102976) ∨ c=(126323704,322486272))
private theorem left3_checked : follow allowed3 (118294907,301989888)
    (digits "OOHOOHOHOHOHOHOHOHOHOOOHODDIIIDGOHHIDIIDDDIIDIRHOHHHOHOHOOHH")=some (3747152,9565938) := by decide +kernel
private theorem right3_checked : follow allowed3 (399245311,1019215872)
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHOOHOOHOOHOOHOHHODDDDDDIIDDIIIRHHHIIIIIDGOHHIDIIGHOHOOOOHODDIIIRHHHIII")=some (4678655,11943936) := by decide +kernel
private theorem chart3 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (236589814+603979776*j))
    (intv : ∀ n, 0<n → 38*n<(236589814+603979776*j) → (P n ↔ P 1)) :
    P (118294907+301989888*j) ↔ P (399245311+1019215872*j) := by
  have wallet := floor (236589814+603979776*j) (by norm_num [Nat.add_mod,Nat.mul_mod])
  have gate (c : Form) (pos : 0<value c j) (adm : value c j%9=1)
      (ok : allowed3 c=true) : P (value c j) ↔ P (9*value c j-1) := by
    have cases : c=(119908846,306110016) ∨ c=(126323722,322486272) ∨ c=(7186415608,18345885696) ∨ c=(7674165496,19591041024) ∨ c=(149716990,382205952) ∨ c=(1136913400,2902376448) ∨ c=(37429246,95551488) ∨ c=(74858491,191102976) ∨ c=(126323704,322486272) := by simpa only [allowed3,decide_eq_true_eq] using ok
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply below _ pos adm
      change W (119908846+306110016*j)<W (236589814+603979776*j)
      have p := free_price (119908846,306110016) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (126323722+322486272*j)<W (236589814+603979776*j)
      have p := free_price (126323722,322486272) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (7186415608+18345885696*j)<W (236589814+603979776*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=7186415608+18345885696*j) (a:=19) (b:=2) (q:=1523+3888*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (7186415608+18345885696*j)=TriplingSelectiveValuationRank.weight joint (7186415608+18345885696*j) := by
        rfl
      have p : W (7186415608+18345885696*j)≤35029+89424*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (7674165496+19591041024*j)<W (236589814+603979776*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=7674165496+19591041024*j) (a:=8) (b:=9) (q:=1523+3888*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (7674165496+19591041024*j)=TriplingSelectiveValuationRank.weight joint (7674165496+19591041024*j) := by
        rfl
      have p : W (7674165496+19591041024*j)≤39598+101088*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (149716990+382205952*j)<W (236589814+603979776*j)
      have p := free_price (149716990,382205952) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (1136913400+2902376448*j)<W (236589814+603979776*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=1136913400+2902376448*j) (a:=10) (b:=6) (q:=1523+3888*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (1136913400+2902376448*j)=TriplingSelectiveValuationRank.weight joint (1136913400+2902376448*j) := by
        rfl
      have p : W (1136913400+2902376448*j)≤33506+85536*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (37429246+95551488*j)<W (236589814+603979776*j)
      have p := free_price (37429246,95551488) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (74858491+191102976*j)<W (236589814+603979776*j)
      have p := free_price (74858491,191102976) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (126323704+322486272*j)<W (236589814+603979776*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=126323704+322486272*j) (a:=10) (b:=4) (q:=1523+3888*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (126323704+322486272*j)=TriplingSelectiveValuationRank.weight joint (126323704+322486272*j) := by
        rfl
      have p : W (126323704+322486272*j)≤27414+69984*j := by rw [same]; nlinarith only [h]
      omega
  have left := walk_label hp (afford:=allowed3) (k:=j) gate
    (digits "OOHOOHOHOHOHOHOHOHOHOOOHODDIIIDGOHHIDIIDDDIIDIRHOHHHOHOHOOHH") (118294907,301989888) (3747152,9565938) left3_checked
  change P (118294907+301989888*j) ↔ P (3747152+9565938*j) at left
  have right := walk_label hp (afford:=allowed3) (k:=j) gate
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHOOHOOHOOHOOHOHHODDDDDDIIDDIIIRHHHIIIIIDGOHHIDIIGHOHOOOOHODDIIIRHHHIII") (399245311,1019215872) (4678655,11943936) right3_checked
  change P (399245311+1019215872*j) ↔ P (4678655+11943936*j) at right
  have lend := intv (3747152+9565938*j) (by positivity) (by omega)
  have rend := intv (4678655+11943936*j) (by positivity) (by omega)
  exact (left.trans lend).trans (right.trans rend).symm

private def allowed4 (c : Form) : Bool := decide (c=(403934779,452984832) ∨ c=(16359358456,18345885696) ∨ c=(17469686008,19591041024) ∨ c=(340819966,382205952) ∨ c=(2588101624,2902376448) ∨ c=(85204990,95551488) ∨ c=(170409979,191102976) ∨ c=(287566840,322486272))
private theorem left4_checked : follow allowed4 (269289851,301989888)
    (digits "OOHOOHOHOHOHOHOHOHOHOOOHHIDIDDIDIDIDDDIDDIDIIIDIDROOHOOHHHOHOHOHOHOHOHH")=some (11373494,12754584) := by decide +kernel
private theorem right4_checked : follow allowed4 (908853247,1019215872)
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHOOHOOHOOHOOHOHHODDDDDDIIDDIIIRHHHIIIIIDGOHHIDIIGHOHOOOOHODDIIIRHHHIII")=some (10650623,11943936) := by decide +kernel
private theorem chart4 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (538579702+603979776*j))
    (intv : ∀ n, 0<n → 38*n<(538579702+603979776*j) → (P n ↔ P 1)) :
    P (269289851+301989888*j) ↔ P (908853247+1019215872*j) := by
  have wallet := floor (538579702+603979776*j) (by norm_num [Nat.add_mod,Nat.mul_mod])
  have gate (c : Form) (pos : 0<value c j) (adm : value c j%9=1)
      (ok : allowed4 c=true) : P (value c j) ↔ P (9*value c j-1) := by
    have cases : c=(403934779,452984832) ∨ c=(16359358456,18345885696) ∨ c=(17469686008,19591041024) ∨ c=(340819966,382205952) ∨ c=(2588101624,2902376448) ∨ c=(85204990,95551488) ∨ c=(170409979,191102976) ∨ c=(287566840,322486272) := by simpa only [allowed4,decide_eq_true_eq] using ok
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply below _ pos adm
      change W (403934779+452984832*j)<W (538579702+603979776*j)
      have p := free_price (403934779,452984832) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (16359358456+18345885696*j)<W (538579702+603979776*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=16359358456+18345885696*j) (a:=19) (b:=2) (q:=3467+3888*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (16359358456+18345885696*j)=TriplingSelectiveValuationRank.weight joint (16359358456+18345885696*j) := by
        rfl
      have p : W (16359358456+18345885696*j)≤79741+89424*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (17469686008+19591041024*j)<W (538579702+603979776*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=17469686008+19591041024*j) (a:=8) (b:=9) (q:=3467+3888*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (17469686008+19591041024*j)=TriplingSelectiveValuationRank.weight joint (17469686008+19591041024*j) := by
        rfl
      have p : W (17469686008+19591041024*j)≤90142+101088*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (340819966+382205952*j)<W (538579702+603979776*j)
      have p := free_price (340819966,382205952) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (2588101624+2902376448*j)<W (538579702+603979776*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=2588101624+2902376448*j) (a:=10) (b:=6) (q:=3467+3888*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (2588101624+2902376448*j)=TriplingSelectiveValuationRank.weight joint (2588101624+2902376448*j) := by
        rfl
      have p : W (2588101624+2902376448*j)≤76274+85536*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (85204990+95551488*j)<W (538579702+603979776*j)
      have p := free_price (85204990,95551488) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (170409979+191102976*j)<W (538579702+603979776*j)
      have p := free_price (170409979,191102976) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (287566840+322486272*j)<W (538579702+603979776*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=287566840+322486272*j) (a:=10) (b:=4) (q:=3467+3888*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (287566840+322486272*j)=TriplingSelectiveValuationRank.weight joint (287566840+322486272*j) := by
        rfl
      have p : W (287566840+322486272*j)≤62406+69984*j := by rw [same]; nlinarith only [h]
      omega
  have left := walk_label hp (afford:=allowed4) (k:=j) gate
    (digits "OOHOOHOHOHOHOHOHOHOHOOOHHIDIDDIDIDIDDDIDDIDIIIDIDROOHOOHHHOHOHOHOHOHOHH") (269289851,301989888) (11373494,12754584) left4_checked
  change P (269289851+301989888*j) ↔ P (11373494+12754584*j) at left
  have right := walk_label hp (afford:=allowed4) (k:=j) gate
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHOOHOOHOOHOOHOHHODDDDDDIIDDIIIRHHHIIIIIDGOHHIDIIGHOHOOOOHODDIIIRHHHIII") (908853247,1019215872) (10650623,11943936) right4_checked
  change P (908853247+1019215872*j) ↔ P (10650623+11943936*j) at right
  have lend := intv (11373494+12754584*j) (by positivity) (by omega)
  have rend := intv (10650623+11943936*j) (by positivity) (by omega)
  exact (left.trans lend).trans (right.trans rend).symm

private def allowed5 (c : Form) : Bool := decide (c=(51414922,1451188224) ∨ c=(2599944184,73383542784) ∨ c=(2776405240,78364164096) ∨ c=(54165502,1528823808) ∨ c=(24401998,688747536) ∨ c=(137106424,3869835264) ∨ c=(40624120,1146617856) ∨ c=(508375,14348907))
private theorem left5_checked : follow allowed5 (42797435,1207959552)
    (digits "OOHOOHOHOHOHOHOHOHOHOOOOHHIDDDDDDDIIDIRHOHHHOHH")=some (1807556,51018336) := by decide +kernel
private theorem right5_checked : follow allowed5 (144441343,4076863488)
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHOOHOOHOOHOOHOHHHHIDGIDDDDIIDDIIIRHHHIIIDDDGOOOHHOOHHHOOOHHHHHHR")=some (508375,14348907) := by decide +kernel
private theorem chart5 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (85594870+2415919104*j))
    (intv : ∀ n, 0<n → 38*n<(85594870+2415919104*j) → (P n ↔ P 1)) :
    P (42797435+1207959552*j) ↔ P (144441343+4076863488*j) := by
  have wallet := floor (85594870+2415919104*j) (by norm_num [Nat.add_mod,Nat.mul_mod])
  have gate (c : Form) (pos : 0<value c j) (adm : value c j%9=1)
      (ok : allowed5 c=true) : P (value c j) ↔ P (9*value c j-1) := by
    have cases : c=(51414922,1451188224) ∨ c=(2599944184,73383542784) ∨ c=(2776405240,78364164096) ∨ c=(54165502,1528823808) ∨ c=(24401998,688747536) ∨ c=(137106424,3869835264) ∨ c=(40624120,1146617856) ∨ c=(508375,14348907) := by simpa only [allowed5,decide_eq_true_eq] using ok
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply below _ pos adm
      change W (51414922+1451188224*j)<W (85594870+2415919104*j)
      have p := free_price (51414922,1451188224) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (2599944184+73383542784*j)<W (85594870+2415919104*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=2599944184+73383542784*j) (a:=19) (b:=2) (q:=551+15552*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (2599944184+73383542784*j)=TriplingSelectiveValuationRank.weight joint (2599944184+73383542784*j) := by
        rfl
      have p : W (2599944184+73383542784*j)≤12673+357696*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (2776405240+78364164096*j)<W (85594870+2415919104*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=2776405240+78364164096*j) (a:=8) (b:=9) (q:=551+15552*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (2776405240+78364164096*j)=TriplingSelectiveValuationRank.weight joint (2776405240+78364164096*j) := by
        rfl
      have p : W (2776405240+78364164096*j)≤14326+404352*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (54165502+1528823808*j)<W (85594870+2415919104*j)
      have p := free_price (54165502,1528823808) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (24401998+688747536*j)<W (85594870+2415919104*j)
      have p := free_price (24401998,688747536) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (137106424+3869835264*j)<W (85594870+2415919104*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=137106424+3869835264*j) (a:=10) (b:=5) (q:=551+15552*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (137106424+3869835264*j)=TriplingSelectiveValuationRank.weight joint (137106424+3869835264*j) := by
        rfl
      have p : W (137106424+3869835264*j)≤11020+311040*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (40624120+1146617856*j)<W (85594870+2415919104*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=40624120+1146617856*j) (a:=13) (b:=2) (q:=551+15552*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (40624120+1146617856*j)=TriplingSelectiveValuationRank.weight joint (40624120+1146617856*j) := by
        rfl
      have p : W (40624120+1146617856*j)≤9367+264384*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (508375+14348907*j)<W (85594870+2415919104*j)
      have p := full_price (508375+14348907*j)
      have p' : W (508375+14348907*j)≤77273000+2181033864*j := by nlinarith only [p]
      omega
  have left := walk_label hp (afford:=allowed5) (k:=j) gate
    (digits "OOHOOHOHOHOHOHOHOHOHOOOOHHIDDDDDDDIIDIRHOHHHOHH") (42797435,1207959552) (1807556,51018336) left5_checked
  change P (42797435+1207959552*j) ↔ P (1807556+51018336*j) at left
  have right := walk_label hp (afford:=allowed5) (k:=j) gate
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHOOHOOHOOHOOHOHHHHIDGIDDDDIIDDIIIRHHHIIIDDDGOOOHHOOHHHOOOHHHHHHR") (144441343,4076863488) (508375,14348907) right5_checked
  change P (144441343+4076863488*j) ↔ P (508375+14348907*j) at right
  have lend := intv (1807556+51018336*j) (by positivity) (by omega)
  have rend := intv (508375+14348907*j) (by positivity) (by omega)
  exact (left.trans lend).trans (right.trans rend).symm

private def allowed6 (c : Form) : Bool := decide (c=(777009034,2902376448) ∨ c=(39291715576,146767085568) ∨ c=(41958487288,156728328192) ∨ c=(818577406,3057647616))
private theorem left6_checked : follow allowed6 (646777211,2415919104)
    (digits "OOHOOHOHOHOHOHOHOHOHOOOOHHIDDDDDDDIIDIRHOHHHOHH")=some (27316724,102036672) := by decide +kernel
private theorem right6_checked : follow allowed6 (2182873087,8153726976)
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHOOHOOHOOHOOHOHHHHOHODDIIIIDIIIIIII")=some (28778111,107495424) := by decide +kernel
private theorem chart6 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (1293554422+4831838208*j))
    (intv : ∀ n, 0<n → 38*n<(1293554422+4831838208*j) → (P n ↔ P 1)) :
    P (646777211+2415919104*j) ↔ P (2182873087+8153726976*j) := by
  have wallet := floor (1293554422+4831838208*j) (by norm_num [Nat.add_mod,Nat.mul_mod])
  have gate (c : Form) (pos : 0<value c j) (adm : value c j%9=1)
      (ok : allowed6 c=true) : P (value c j) ↔ P (9*value c j-1) := by
    have cases : c=(777009034,2902376448) ∨ c=(39291715576,146767085568) ∨ c=(41958487288,156728328192) ∨ c=(818577406,3057647616) := by simpa only [allowed6,decide_eq_true_eq] using ok
    rcases cases with rfl|rfl|rfl|rfl
    · apply below _ pos adm
      change W (777009034+2902376448*j)<W (1293554422+4831838208*j)
      have p := free_price (777009034,2902376448) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (39291715576+146767085568*j)<W (1293554422+4831838208*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=39291715576+146767085568*j) (a:=19) (b:=2) (q:=8327+31104*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (39291715576+146767085568*j)=TriplingSelectiveValuationRank.weight joint (39291715576+146767085568*j) := by
        rfl
      have p : W (39291715576+146767085568*j)≤191521+715392*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (41958487288+156728328192*j)<W (1293554422+4831838208*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=41958487288+156728328192*j) (a:=8) (b:=9) (q:=8327+31104*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (41958487288+156728328192*j)=TriplingSelectiveValuationRank.weight joint (41958487288+156728328192*j) := by
        rfl
      have p : W (41958487288+156728328192*j)≤216502+808704*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (818577406+3057647616*j)<W (1293554422+4831838208*j)
      have p := free_price (818577406,3057647616) j (by decide +kernel)
      dsimp only [value] at p
      omega
  have left := walk_label hp (afford:=allowed6) (k:=j) gate
    (digits "OOHOOHOHOHOHOHOHOHOHOOOOHHIDDDDDDDIIDIRHOHHHOHH") (646777211,2415919104) (27316724,102036672) left6_checked
  change P (646777211+2415919104*j) ↔ P (27316724+102036672*j) at left
  have right := walk_label hp (afford:=allowed6) (k:=j) gate
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHOOHOOHOOHOOHOHHHHOHODDIIIIDIIIIIII") (2182873087,8153726976) (28778111,107495424) right6_checked
  change P (2182873087+8153726976*j) ↔ P (28778111+107495424*j) at right
  have lend := intv (27316724+102036672*j) (by positivity) (by omega)
  have rend := intv (28778111+107495424*j) (by positivity) (by omega)
  exact (left.trans lend).trans (right.trans rend).symm

private def allowed7 (c : Form) : Bool := decide (c=(2228197258,2902376448) ∨ c=(112675258360,146767085568) ∨ c=(120322651384,156728328192) ∨ c=(2347401214,3057647616) ∨ c=(150233677624,195689447424) ∨ c=(6684591736,8707129344))
private theorem left7_checked : follow allowed7 (1854736763,2415919104)
    (digits "OOHOOHOHOHOHOHOHOHOHOOOOHHIDDDDDDDIIDIRHOHHHOHH")=some (78335060,102036672) := by decide +kernel
private theorem right7_checked : follow allowed7 (6259736575,8153726976)
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHOOHOOHOOHOOHOHHHHIDDDDIIDDDDDDDIDDIDIDDIIIRHHHIOOOOHOOOHHHOOOOHODDIIIRHHHIIIIIII")=some (48904191,63700992) := by decide +kernel
private theorem chart7 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (3709473526+4831838208*j))
    (intv : ∀ n, 0<n → 38*n<(3709473526+4831838208*j) → (P n ↔ P 1)) :
    P (1854736763+2415919104*j) ↔ P (6259736575+8153726976*j) := by
  have wallet := floor (3709473526+4831838208*j) (by norm_num [Nat.add_mod,Nat.mul_mod])
  have gate (c : Form) (pos : 0<value c j) (adm : value c j%9=1)
      (ok : allowed7 c=true) : P (value c j) ↔ P (9*value c j-1) := by
    have cases : c=(2228197258,2902376448) ∨ c=(112675258360,146767085568) ∨ c=(120322651384,156728328192) ∨ c=(2347401214,3057647616) ∨ c=(150233677624,195689447424) ∨ c=(6684591736,8707129344) := by simpa only [allowed7,decide_eq_true_eq] using ok
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · apply below _ pos adm
      change W (2228197258+2902376448*j)<W (3709473526+4831838208*j)
      have p := free_price (2228197258,2902376448) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (112675258360+146767085568*j)<W (3709473526+4831838208*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=112675258360+146767085568*j) (a:=19) (b:=2) (q:=23879+31104*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (112675258360+146767085568*j)=TriplingSelectiveValuationRank.weight joint (112675258360+146767085568*j) := by
        rfl
      have p : W (112675258360+146767085568*j)≤549217+715392*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (120322651384+156728328192*j)<W (3709473526+4831838208*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=120322651384+156728328192*j) (a:=8) (b:=9) (q:=23879+31104*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (120322651384+156728328192*j)=TriplingSelectiveValuationRank.weight joint (120322651384+156728328192*j) := by
        rfl
      have p : W (120322651384+156728328192*j)≤620854+808704*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (2347401214+3057647616*j)<W (3709473526+4831838208*j)
      have p := free_price (2347401214,3057647616) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (150233677624+195689447424*j)<W (3709473526+4831838208*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=150233677624+195689447424*j) (a:=6) (b:=2) (q:=260822357+339738624*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (150233677624+195689447424*j)=TriplingSelectiveValuationRank.weight joint (150233677624+195689447424*j) := by
        rfl
      have p : W (150233677624+195689447424*j)≤2608223570+3397386240*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (6684591736+8707129344*j)<W (3709473526+4831838208*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=6684591736+8707129344*j) (a:=7) (b:=7) (q:=23879+31104*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (6684591736+8707129344*j)=TriplingSelectiveValuationRank.weight joint (6684591736+8707129344*j) := by
        rfl
      have p : W (6684591736+8707129344*j)≤501459+653184*j := by rw [same]; nlinarith only [h]
      omega
  have left := walk_label hp (afford:=allowed7) (k:=j) gate
    (digits "OOHOOHOHOHOHOHOHOHOHOOOOHHIDDDDDDDIIDIRHOHHHOHH") (1854736763,2415919104) (78335060,102036672) left7_checked
  change P (1854736763+2415919104*j) ↔ P (78335060+102036672*j) at left
  have right := walk_label hp (afford:=allowed7) (k:=j) gate
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHOOHOOHOOHOOHOHHHHIDDDDIIDDDDDDDIDDIDIDDIIIRHHHIOOOOHOOOHHHOOOOHODDIIIRHHHIIIIIII") (6259736575,8153726976) (48904191,63700992) right7_checked
  change P (6259736575+8153726976*j) ↔ P (48904191+63700992*j) at right
  have lend := intv (78335060+102036672*j) (by positivity) (by omega)
  have rend := intv (48904191+63700992*j) (by positivity) (by omega)
  exact (left.trans lend).trans (right.trans rend).symm

private def allowed8 (c : Form) : Bool := decide (c=(349491358,612220032) ∨ c=(368188426,644972544) ∨ c=(9708094,17006112) ∨ c=(20945829880,36691771392) ∨ c=(22367446264,39182082048) ∨ c=(436371454,764411904) ∨ c=(517180978,905969664) ∨ c=(11033194168,19327352832) ∨ c=(218185723,382205952) ∨ c=(368188408,644972544))
private theorem left8_checked : follow allowed8 (344787323,603979776)
    (digits "OOHOOHOHOHOHOHOHOHOHOOOOHODDIIIIDGOHHIDIIDDDIIDIRHOHHHOHOHOOHODDIR")=some (9708094,17006112) := by decide +kernel
private theorem right8_checked : follow allowed8 (1163657215,2038431744)
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHODDIRHOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIIDDIIDIDGOHOHOHHOOHHIDIDDIIIDDDIIIDDDGOOOHHOHHHOHHHOHOHHOOHHIDIIDIIDIIGHOHOOOOHODDIIIRHHHIII")=some (13636607,23887872) := by decide +kernel
private theorem chart8 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (689574646+1207959552*j))
    (intv : ∀ n, 0<n → 38*n<(689574646+1207959552*j) → (P n ↔ P 1)) :
    P (344787323+603979776*j) ↔ P (1163657215+2038431744*j) := by
  have wallet := floor (689574646+1207959552*j) (by norm_num [Nat.add_mod,Nat.mul_mod])
  have gate (c : Form) (pos : 0<value c j) (adm : value c j%9=1)
      (ok : allowed8 c=true) : P (value c j) ↔ P (9*value c j-1) := by
    have cases : c=(349491358,612220032) ∨ c=(368188426,644972544) ∨ c=(9708094,17006112) ∨ c=(20945829880,36691771392) ∨ c=(22367446264,39182082048) ∨ c=(436371454,764411904) ∨ c=(517180978,905969664) ∨ c=(11033194168,19327352832) ∨ c=(218185723,382205952) ∨ c=(368188408,644972544) := by simpa only [allowed8,decide_eq_true_eq] using ok
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply below _ pos adm
      change W (349491358+612220032*j)<W (689574646+1207959552*j)
      have p := free_price (349491358,612220032) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (368188426+644972544*j)<W (689574646+1207959552*j)
      have p := free_price (368188426,644972544) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (9708094+17006112*j)<W (689574646+1207959552*j)
      have p := free_price (9708094,17006112) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (20945829880+36691771392*j)<W (689574646+1207959552*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=20945829880+36691771392*j) (a:=19) (b:=2) (q:=4439+7776*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (20945829880+36691771392*j)=TriplingSelectiveValuationRank.weight joint (20945829880+36691771392*j) := by
        rfl
      have p : W (20945829880+36691771392*j)≤102097+178848*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (22367446264+39182082048*j)<W (689574646+1207959552*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=22367446264+39182082048*j) (a:=8) (b:=9) (q:=4439+7776*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (22367446264+39182082048*j)=TriplingSelectiveValuationRank.weight joint (22367446264+39182082048*j) := by
        rfl
      have p : W (22367446264+39182082048*j)≤115414+202176*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (436371454+764411904*j)<W (689574646+1207959552*j)
      have p := free_price (436371454,764411904) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (517180978+905969664*j)<W (689574646+1207959552*j)
      have p := free_price (517180978,905969664) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (11033194168+19327352832*j)<W (689574646+1207959552*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=11033194168+19327352832*j) (a:=6) (b:=2) (q:=19154851+33554432*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (11033194168+19327352832*j)=TriplingSelectiveValuationRank.weight joint (11033194168+19327352832*j) := by
        rfl
      have p : W (11033194168+19327352832*j)≤191548510+335544320*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (218185723+382205952*j)<W (689574646+1207959552*j)
      have p := free_price (218185723,382205952) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (368188408+644972544*j)<W (689574646+1207959552*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=368188408+644972544*j) (a:=10) (b:=4) (q:=4439+7776*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (368188408+644972544*j)=TriplingSelectiveValuationRank.weight joint (368188408+644972544*j) := by
        rfl
      have p : W (368188408+644972544*j)≤79902+139968*j := by rw [same]; nlinarith only [h]
      omega
  have left := walk_label hp (afford:=allowed8) (k:=j) gate
    (digits "OOHOOHOHOHOHOHOHOHOHOOOOHODDIIIIDGOHHIDIIDDDIIDIRHOHHHOHOHOOHODDIR") (344787323,603979776) (9708094,17006112) left8_checked
  change P (344787323+603979776*j) ↔ P (9708094+17006112*j) at left
  have right := walk_label hp (afford:=allowed8) (k:=j) gate
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHODDIRHOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIIDDIIDIDGOHOHOHHOOHHIDIDDIIIDDDIIIDDDGOOOHHOHHHOHHHOHOHHOOHHIDIIDIIDIIGHOHOOOOHODDIIIRHHHIII") (1163657215,2038431744) (13636607,23887872) right8_checked
  change P (1163657215+2038431744*j) ↔ P (13636607+23887872*j) at right
  have lend := intv (9708094+17006112*j) (by positivity) (by omega)
  have rend := intv (13636607+23887872*j) (by positivity) (by omega)
  exact (left.trans lend).trans (right.trans rend).symm

private def allowed9 (c : Form) : Bool := decide (c=(2033096446,4897760256) ∨ c=(2141862922,5159780352) ∨ c=(121848201208,293534171136) ∨ c=(130118171896,313456656384) ∨ c=(2538504190,6115295232) ∨ c=(15231025144,36691771392) ∨ c=(2573137675,6198727824) ∨ c=(10843180984,26121388032))
private theorem left9_checked : follow allowed9 (2005731707,4831838208)
    (digits "OOHOOHOHOHOHOHOHOHOHOOOOOOOHODDIIIIIIIDGOHHIDIIDDDIIDIRHOHHHOHOHOOHOH")=some (95301397,229582512) := by decide +kernel
private theorem right9_checked : follow allowed9 (6769344511,16307453952)
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHODDIRHODDDGOOOHHOOHHHOOOOHOHOHHHHIIGHODDIIDDIDDIIIRHHHIIIIIII")=some (79328255,191102976) := by decide +kernel
private theorem chart9 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (4011463414+9663676416*j))
    (intv : ∀ n, 0<n → 38*n<(4011463414+9663676416*j) → (P n ↔ P 1)) :
    P (2005731707+4831838208*j) ↔ P (6769344511+16307453952*j) := by
  have wallet := floor (4011463414+9663676416*j) (by norm_num [Nat.add_mod,Nat.mul_mod])
  have gate (c : Form) (pos : 0<value c j) (adm : value c j%9=1)
      (ok : allowed9 c=true) : P (value c j) ↔ P (9*value c j-1) := by
    have cases : c=(2033096446,4897760256) ∨ c=(2141862922,5159780352) ∨ c=(121848201208,293534171136) ∨ c=(130118171896,313456656384) ∨ c=(2538504190,6115295232) ∨ c=(15231025144,36691771392) ∨ c=(2573137675,6198727824) ∨ c=(10843180984,26121388032) := by simpa only [allowed9,decide_eq_true_eq] using ok
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply below _ pos adm
      change W (2033096446+4897760256*j)<W (4011463414+9663676416*j)
      have p := free_price (2033096446,4897760256) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (2141862922+5159780352*j)<W (4011463414+9663676416*j)
      have p := free_price (2141862922,5159780352) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (121848201208+293534171136*j)<W (4011463414+9663676416*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=121848201208+293534171136*j) (a:=19) (b:=2) (q:=25823+62208*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (121848201208+293534171136*j)=TriplingSelectiveValuationRank.weight joint (121848201208+293534171136*j) := by
        rfl
      have p : W (121848201208+293534171136*j)≤593929+1430784*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (130118171896+313456656384*j)<W (4011463414+9663676416*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=130118171896+313456656384*j) (a:=8) (b:=9) (q:=25823+62208*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (130118171896+313456656384*j)=TriplingSelectiveValuationRank.weight joint (130118171896+313456656384*j) := by
        rfl
      have p : W (130118171896+313456656384*j)≤671398+1617408*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (2538504190+6115295232*j)<W (4011463414+9663676416*j)
      have p := free_price (2538504190,6115295232) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (15231025144+36691771392*j)<W (4011463414+9663676416*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=15231025144+36691771392*j) (a:=16) (b:=2) (q:=25823+62208*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (15231025144+36691771392*j)=TriplingSelectiveValuationRank.weight joint (15231025144+36691771392*j) := by
        rfl
      have p : W (15231025144+36691771392*j)≤516460+1244160*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (2573137675+6198727824*j)<W (4011463414+9663676416*j)
      have p := free_price (2573137675,6198727824) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (10843180984+26121388032*j)<W (4011463414+9663676416*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=10843180984+26121388032*j) (a:=6) (b:=8) (q:=25823+62208*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (10843180984+26121388032*j)=TriplingSelectiveValuationRank.weight joint (10843180984+26121388032*j) := by
        rfl
      have p : W (10843180984+26121388032*j)≤568106+1368576*j := by rw [same]; nlinarith only [h]
      omega
  have left := walk_label hp (afford:=allowed9) (k:=j) gate
    (digits "OOHOOHOHOHOHOHOHOHOHOOOOOOOHODDIIIIIIIDGOHHIDIIDDDIIDIRHOHHHOHOHOOHOH") (2005731707,4831838208) (95301397,229582512) left9_checked
  change P (2005731707+4831838208*j) ↔ P (95301397+229582512*j) at left
  have right := walk_label hp (afford:=allowed9) (k:=j) gate
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHODDIRHODDDGOOOHHOOHHHOOOOHOHOHHHHIIGHODDIIDDIDDIIIRHHHIIIIIII") (6769344511,16307453952) (79328255,191102976) right9_checked
  change P (6769344511+16307453952*j) ↔ P (79328255+191102976*j) at right
  have lend := intv (95301397+229582512*j) (by positivity) (by omega)
  have rend := intv (79328255+191102976*j) (by positivity) (by omega)
  exact (left.trans lend).trans (right.trans rend).symm

private def allowed10 (c : Form) : Bool := decide (c=(5311972234,11609505792) ∨ c=(268615286776,587068342272) ∨ c=(286846500088,626913312768) ∨ c=(5596151806,12230590464) ∨ c=(4721753080,10319560704))
private theorem left10_checked : follow allowed10 (4421650811,9663676416)
    (digits "OOHOOHOHOHOHOHOHOHOHOOOOOOOHHIDIIIDDDDDDIIDIRHOHHHOHH")=some (186749024,408146688) := by decide +kernel
private theorem right10_checked : follow allowed10 (14923071487,32614907904)
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHOOHOOHOOHOOHOHHHOHHOHHIDIDDDIDDDDDIIDDIIIRHHHIII")=some (174879743,382205952) := by decide +kernel
private theorem chart10 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (8843301622+19327352832*j))
    (intv : ∀ n, 0<n → 38*n<(8843301622+19327352832*j) → (P n ↔ P 1)) :
    P (4421650811+9663676416*j) ↔ P (14923071487+32614907904*j) := by
  have wallet := floor (8843301622+19327352832*j) (by norm_num [Nat.add_mod,Nat.mul_mod])
  have gate (c : Form) (pos : 0<value c j) (adm : value c j%9=1)
      (ok : allowed10 c=true) : P (value c j) ↔ P (9*value c j-1) := by
    have cases : c=(5311972234,11609505792) ∨ c=(268615286776,587068342272) ∨ c=(286846500088,626913312768) ∨ c=(5596151806,12230590464) ∨ c=(4721753080,10319560704) := by simpa only [allowed10,decide_eq_true_eq] using ok
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · apply below _ pos adm
      change W (5311972234+11609505792*j)<W (8843301622+19327352832*j)
      have p := free_price (5311972234,11609505792) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (268615286776+587068342272*j)<W (8843301622+19327352832*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=268615286776+587068342272*j) (a:=19) (b:=2) (q:=56927+124416*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (268615286776+587068342272*j)=TriplingSelectiveValuationRank.weight joint (268615286776+587068342272*j) := by
        rfl
      have p : W (268615286776+587068342272*j)≤1309321+2861568*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (286846500088+626913312768*j)<W (8843301622+19327352832*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=286846500088+626913312768*j) (a:=8) (b:=9) (q:=56927+124416*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (286846500088+626913312768*j)=TriplingSelectiveValuationRank.weight joint (286846500088+626913312768*j) := by
        rfl
      have p : W (286846500088+626913312768*j)≤1480102+3234816*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (5596151806+12230590464*j)<W (8843301622+19327352832*j)
      have p := free_price (5596151806,12230590464) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (4721753080+10319560704*j)<W (8843301622+19327352832*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=4721753080+10319560704*j) (a:=10) (b:=4) (q:=56927+124416*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (4721753080+10319560704*j)=TriplingSelectiveValuationRank.weight joint (4721753080+10319560704*j) := by
        rfl
      have p : W (4721753080+10319560704*j)≤1024686+2239488*j := by rw [same]; nlinarith only [h]
      omega
  have left := walk_label hp (afford:=allowed10) (k:=j) gate
    (digits "OOHOOHOHOHOHOHOHOHOHOOOOOOOHHIDIIIDDDDDDIIDIRHOHHHOHH") (4421650811,9663676416) (186749024,408146688) left10_checked
  change P (4421650811+9663676416*j) ↔ P (186749024+408146688*j) at left
  have right := walk_label hp (afford:=allowed10) (k:=j) gate
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHOOHOOHOOHOOHOHHHOHHOHHIDIDDDIDDDDDIIDDIIIRHHHIII") (14923071487,32614907904) (174879743,382205952) right10_checked
  change P (14923071487+32614907904*j) ↔ P (174879743+382205952*j) at right
  have lend := intv (186749024+408146688*j) (by positivity) (by omega)
  have rend := intv (174879743+382205952*j) (by positivity) (by omega)
  exact (left.trans lend).trans (right.trans rend).symm

private def allowed11 (c : Form) : Bool := decide (c=(11116725130,11609505792) ∨ c=(562149457912,587068342272) ∨ c=(600303156472,626913312768) ∨ c=(11711447038,12230590464))
private theorem left11_checked : follow allowed11 (9253489019,9663676416)
    (digits "OOHOOHOHOHOHOHOHOHOHOOOOOOOHHIDIIIDDDDDDIIDIRHOHHHOHH")=some (390822368,408146688) := by decide +kernel
private theorem right11_checked : follow allowed11 (31230525439,32614907904)
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHOOHOOHOOHOOHOHHHOHHOHODDIIIDIIDIIIIIII")=some (411730559,429981696) := by decide +kernel
private theorem chart11 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (18506978038+19327352832*j))
    (intv : ∀ n, 0<n → 38*n<(18506978038+19327352832*j) → (P n ↔ P 1)) :
    P (9253489019+9663676416*j) ↔ P (31230525439+32614907904*j) := by
  have wallet := floor (18506978038+19327352832*j) (by norm_num [Nat.add_mod,Nat.mul_mod])
  have gate (c : Form) (pos : 0<value c j) (adm : value c j%9=1)
      (ok : allowed11 c=true) : P (value c j) ↔ P (9*value c j-1) := by
    have cases : c=(11116725130,11609505792) ∨ c=(562149457912,587068342272) ∨ c=(600303156472,626913312768) ∨ c=(11711447038,12230590464) := by simpa only [allowed11,decide_eq_true_eq] using ok
    rcases cases with rfl|rfl|rfl|rfl
    · apply below _ pos adm
      change W (11116725130+11609505792*j)<W (18506978038+19327352832*j)
      have p := free_price (11116725130,11609505792) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (562149457912+587068342272*j)<W (18506978038+19327352832*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=562149457912+587068342272*j) (a:=19) (b:=2) (q:=119135+124416*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (562149457912+587068342272*j)=TriplingSelectiveValuationRank.weight joint (562149457912+587068342272*j) := by
        rfl
      have p : W (562149457912+587068342272*j)≤2740105+2861568*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (600303156472+626913312768*j)<W (18506978038+19327352832*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=600303156472+626913312768*j) (a:=8) (b:=9) (q:=119135+124416*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (600303156472+626913312768*j)=TriplingSelectiveValuationRank.weight joint (600303156472+626913312768*j) := by
        rfl
      have p : W (600303156472+626913312768*j)≤3097510+3234816*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (11711447038+12230590464*j)<W (18506978038+19327352832*j)
      have p := free_price (11711447038,12230590464) j (by decide +kernel)
      dsimp only [value] at p
      omega
  have left := walk_label hp (afford:=allowed11) (k:=j) gate
    (digits "OOHOOHOHOHOHOHOHOHOHOOOOOOOHHIDIIIDDDDDDIIDIRHOHHHOHH") (9253489019,9663676416) (390822368,408146688) left11_checked
  change P (9253489019+9663676416*j) ↔ P (390822368+408146688*j) at left
  have right := walk_label hp (afford:=allowed11) (k:=j) gate
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHOOHOOHOOHOOHOHHHOHHOHODDIIIDIIDIIIIIII") (31230525439,32614907904) (411730559,429981696) right11_checked
  change P (31230525439+32614907904*j) ↔ P (411730559+429981696*j) at right
  have lend := intv (390822368+408146688*j) (by positivity) (by omega)
  have rend := intv (411730559+429981696*j) (by positivity) (by omega)
  exact (left.trans lend).trans (right.trans rend).symm

private def allowed12 (c : Form) : Bool := decide (c=(124975882,241864704) ∨ c=(166634506,322486272) ∨ c=(158172598,306110016) ∨ c=(13181050,25509168) ∨ c=(9479651320,18345885696) ∨ c=(10123045624,19591041024) ∨ c=(49373182,95551488) ∨ c=(98746363,191102976) ∨ c=(166634488,322486272) ∨ c=(4876363,9437184) ∨ c=(64288,124416))
private theorem left12_checked : follow allowed12 (156043643,301989888)
    (digits "OOHOOHOHOHOHOHOHOHOHOOHHODDDDIDDDIIDIRHOHHIDDDIDGOHOOHHHOOHODDIRHORH")=some (6590525,12754584) := by decide +kernel
private theorem right12_checked : follow allowed12 (526647295,1019215872)
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIIIODDIDIDROOHOHHHHHHHGOOOOOHOHODDI")=some (6590525,12754584) := by decide +kernel
private theorem chart12 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (312087286+603979776*j))
    (intv : ∀ n, 0<n → 38*n<(312087286+603979776*j) → (P n ↔ P 1)) :
    P (156043643+301989888*j) ↔ P (526647295+1019215872*j) := by
  have wallet := floor (312087286+603979776*j) (by norm_num [Nat.add_mod,Nat.mul_mod])
  have gate (c : Form) (pos : 0<value c j) (adm : value c j%9=1)
      (ok : allowed12 c=true) : P (value c j) ↔ P (9*value c j-1) := by
    have cases : c=(124975882,241864704) ∨ c=(166634506,322486272) ∨ c=(158172598,306110016) ∨ c=(13181050,25509168) ∨ c=(9479651320,18345885696) ∨ c=(10123045624,19591041024) ∨ c=(49373182,95551488) ∨ c=(98746363,191102976) ∨ c=(166634488,322486272) ∨ c=(4876363,9437184) ∨ c=(64288,124416) := by simpa only [allowed12,decide_eq_true_eq] using ok
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply below _ pos adm
      change W (124975882+241864704*j)<W (312087286+603979776*j)
      have p := free_price (124975882,241864704) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (166634506+322486272*j)<W (312087286+603979776*j)
      have p := free_price (166634506,322486272) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (158172598+306110016*j)<W (312087286+603979776*j)
      have p := free_price (158172598,306110016) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (13181050+25509168*j)<W (312087286+603979776*j)
      have p := free_price (13181050,25509168) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (9479651320+18345885696*j)<W (312087286+603979776*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=9479651320+18345885696*j) (a:=19) (b:=2) (q:=2009+3888*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (9479651320+18345885696*j)=TriplingSelectiveValuationRank.weight joint (9479651320+18345885696*j) := by
        rfl
      have p : W (9479651320+18345885696*j)≤46207+89424*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (10123045624+19591041024*j)<W (312087286+603979776*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=10123045624+19591041024*j) (a:=8) (b:=9) (q:=2009+3888*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (10123045624+19591041024*j)=TriplingSelectiveValuationRank.weight joint (10123045624+19591041024*j) := by
        rfl
      have p : W (10123045624+19591041024*j)≤52234+101088*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (49373182+95551488*j)<W (312087286+603979776*j)
      have p := free_price (49373182,95551488) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (98746363+191102976*j)<W (312087286+603979776*j)
      have p := free_price (98746363,191102976) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (166634488+322486272*j)<W (312087286+603979776*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=166634488+322486272*j) (a:=10) (b:=4) (q:=2009+3888*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (166634488+322486272*j)=TriplingSelectiveValuationRank.weight joint (166634488+322486272*j) := by
        rfl
      have p : W (166634488+322486272*j)≤36162+69984*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (4876363+9437184*j)<W (312087286+603979776*j)
      have p := free_price (4876363,9437184) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (64288+124416*j)<W (312087286+603979776*j)
      have p := full_price (64288+124416*j)
      have p' : W (64288+124416*j)≤9771776+18911232*j := by nlinarith only [p]
      omega
  have left := walk_label hp (afford:=allowed12) (k:=j) gate
    (digits "OOHOOHOHOHOHOHOHOHOHOOHHODDDDIDDDIIDIRHOHHIDDDIDGOHOOHHHOOHODDIRHORH") (156043643,301989888) (6590525,12754584) left12_checked
  change P (156043643+301989888*j) ↔ P (6590525+12754584*j) at left
  have right := walk_label hp (afford:=allowed12) (k:=j) gate
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIIIODDIDIDROOHOHHHHHHHGOOOOOHOHODDI") (526647295,1019215872) (6590525,12754584) right12_checked
  change P (526647295+1019215872*j) ↔ P (6590525+12754584*j) at right
  exact left.trans right.symm

private def allowed13 (c : Form) : Bool := decide (c=(306708472,18345885696) ∨ c=(327525112,19591041024) ∨ c=(1597438,95551488) ∨ c=(3194875,191102976) ∨ c=(5391352,322486272))
private theorem left13_checked : follow allowed13 (5048699,301989888)
    (digits "OOHOOHOHOHOHOHOHOHOHOOHHH")=some (239887,14348907) := by decide +kernel
private theorem right13_checked : follow allowed13 (17039359,1019215872)
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII")=some (133119,7962624) := by decide +kernel
private theorem chart13 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (10097398+603979776*j))
    (intv : ∀ n, 0<n → 38*n<(10097398+603979776*j) → (P n ↔ P 1)) :
    P (5048699+301989888*j) ↔ P (17039359+1019215872*j) := by
  have wallet := floor (10097398+603979776*j) (by norm_num [Nat.add_mod,Nat.mul_mod])
  have gate (c : Form) (pos : 0<value c j) (adm : value c j%9=1)
      (ok : allowed13 c=true) : P (value c j) ↔ P (9*value c j-1) := by
    have cases : c=(306708472,18345885696) ∨ c=(327525112,19591041024) ∨ c=(1597438,95551488) ∨ c=(3194875,191102976) ∨ c=(5391352,322486272) := by simpa only [allowed13,decide_eq_true_eq] using ok
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · apply below _ pos adm
      change W (306708472+18345885696*j)<W (10097398+603979776*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=306708472+18345885696*j) (a:=19) (b:=2) (q:=65+3888*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (306708472+18345885696*j)=TriplingSelectiveValuationRank.weight joint (306708472+18345885696*j) := by
        rfl
      have p : W (306708472+18345885696*j)≤1495+89424*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (327525112+19591041024*j)<W (10097398+603979776*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=327525112+19591041024*j) (a:=8) (b:=9) (q:=65+3888*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (327525112+19591041024*j)=TriplingSelectiveValuationRank.weight joint (327525112+19591041024*j) := by
        rfl
      have p : W (327525112+19591041024*j)≤1690+101088*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (1597438+95551488*j)<W (10097398+603979776*j)
      have p := free_price (1597438,95551488) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (3194875+191102976*j)<W (10097398+603979776*j)
      have p := free_price (3194875,191102976) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (5391352+322486272*j)<W (10097398+603979776*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=5391352+322486272*j) (a:=10) (b:=4) (q:=65+3888*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (5391352+322486272*j)=TriplingSelectiveValuationRank.weight joint (5391352+322486272*j) := by
        rfl
      have p : W (5391352+322486272*j)≤1170+69984*j := by rw [same]; nlinarith only [h]
      omega
  have left := walk_label hp (afford:=allowed13) (k:=j) gate
    (digits "OOHOOHOHOHOHOHOHOHOHOOHHH") (5048699,301989888) (239887,14348907) left13_checked
  change P (5048699+301989888*j) ↔ P (239887+14348907*j) at left
  have right := walk_label hp (afford:=allowed13) (k:=j) gate
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHHIDIIIIIIIIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII") (17039359,1019215872) (133119,7962624) right13_checked
  change P (17039359+1019215872*j) ↔ P (133119+7962624*j) at right
  have lend := intv (239887+14348907*j) (by positivity) (by omega)
  have rend := intv (133119+7962624*j) (by positivity) (by omega)
  exact (left.trans lend).trans (right.trans rend).symm

private def allowed14 (c : Form) : Bool := decide (c=(1437611338,8707129344) ∨ c=(48464658424,293534171136) ∨ c=(51754007800,313456656384) ∨ c=(1009680382,6115295232))
private theorem left14_checked : follow allowed14 (797772155,4831838208)
    (digits "OOHOOHOHOHOHOHOHOHOHDDDIDGOHOOHHOHHHHHHIII")=some (37905767,229582512) := by decide +kernel
private theorem right14_checked : follow allowed14 (2692481023,16307453952)
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHOOHOOHOOHOOHOHHHOHHHODDIIDIIDIIIIIII")=some (35496575,214990848) := by decide +kernel
private theorem chart14 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (1595544310+9663676416*j))
    (intv : ∀ n, 0<n → 38*n<(1595544310+9663676416*j) → (P n ↔ P 1)) :
    P (797772155+4831838208*j) ↔ P (2692481023+16307453952*j) := by
  have wallet := floor (1595544310+9663676416*j) (by norm_num [Nat.add_mod,Nat.mul_mod])
  have gate (c : Form) (pos : 0<value c j) (adm : value c j%9=1)
      (ok : allowed14 c=true) : P (value c j) ↔ P (9*value c j-1) := by
    have cases : c=(1437611338,8707129344) ∨ c=(48464658424,293534171136) ∨ c=(51754007800,313456656384) ∨ c=(1009680382,6115295232) := by simpa only [allowed14,decide_eq_true_eq] using ok
    rcases cases with rfl|rfl|rfl|rfl
    · apply below _ pos adm
      change W (1437611338+8707129344*j)<W (1595544310+9663676416*j)
      have p := free_price (1437611338,8707129344) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (48464658424+293534171136*j)<W (1595544310+9663676416*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=48464658424+293534171136*j) (a:=19) (b:=2) (q:=10271+62208*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (48464658424+293534171136*j)=TriplingSelectiveValuationRank.weight joint (48464658424+293534171136*j) := by
        rfl
      have p : W (48464658424+293534171136*j)≤236233+1430784*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (51754007800+313456656384*j)<W (1595544310+9663676416*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=51754007800+313456656384*j) (a:=8) (b:=9) (q:=10271+62208*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (51754007800+313456656384*j)=TriplingSelectiveValuationRank.weight joint (51754007800+313456656384*j) := by
        rfl
      have p : W (51754007800+313456656384*j)≤267046+1617408*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (1009680382+6115295232*j)<W (1595544310+9663676416*j)
      have p := free_price (1009680382,6115295232) j (by decide +kernel)
      dsimp only [value] at p
      omega
  have left := walk_label hp (afford:=allowed14) (k:=j) gate
    (digits "OOHOOHOHOHOHOHOHOHOHDDDIDGOHOOHHOHHHHHHIII") (797772155,4831838208) (37905767,229582512) left14_checked
  change P (797772155+4831838208*j) ↔ P (37905767+229582512*j) at left
  have right := walk_label hp (afford:=allowed14) (k:=j) gate
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHOOHOOHOOHOOHOHHHOHHHODDIIDIIDIIIIIII") (2692481023,16307453952) (35496575,214990848) right14_checked
  change P (2692481023+16307453952*j) ↔ P (35496575+214990848*j) at right
  have lend := intv (37905767+229582512*j) (by positivity) (by omega)
  have rend := intv (35496575+214990848*j) (by positivity) (by omega)
  exact (left.trans lend).trans (right.trans rend).symm

private def allowed15 (c : Form) : Bool := decide (c=(5791176010,8707129344) ∨ c=(195231743992,293534171136) ∨ c=(208482335992,313456656384) ∨ c=(4067327998,6115295232))
private theorem left15_checked : follow allowed15 (3213691259,4831838208)
    (digits "OOHOOHOHOHOHOHOHOHOHDDDIDGOHOOHHOHHHHHHIII")=some (152697023,229582512) := by decide +kernel
private theorem right15_checked : follow allowed15 (10846207999,16307453952)
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHOOHOOHOOHOOHOHHHOHHHHII")=some (114522767,172186884) := by decide +kernel
private theorem chart15 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (6427382518+9663676416*j))
    (intv : ∀ n, 0<n → 38*n<(6427382518+9663676416*j) → (P n ↔ P 1)) :
    P (3213691259+4831838208*j) ↔ P (10846207999+16307453952*j) := by
  have wallet := floor (6427382518+9663676416*j) (by norm_num [Nat.add_mod,Nat.mul_mod])
  have gate (c : Form) (pos : 0<value c j) (adm : value c j%9=1)
      (ok : allowed15 c=true) : P (value c j) ↔ P (9*value c j-1) := by
    have cases : c=(5791176010,8707129344) ∨ c=(195231743992,293534171136) ∨ c=(208482335992,313456656384) ∨ c=(4067327998,6115295232) := by simpa only [allowed15,decide_eq_true_eq] using ok
    rcases cases with rfl|rfl|rfl|rfl
    · apply below _ pos adm
      change W (5791176010+8707129344*j)<W (6427382518+9663676416*j)
      have p := free_price (5791176010,8707129344) j (by decide +kernel)
      dsimp only [value] at p
      omega
    · apply below _ pos adm
      change W (195231743992+293534171136*j)<W (6427382518+9663676416*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=195231743992+293534171136*j) (a:=19) (b:=2) (q:=41375+62208*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (195231743992+293534171136*j)=TriplingSelectiveValuationRank.weight joint (195231743992+293534171136*j) := by
        rfl
      have p : W (195231743992+293534171136*j)≤951625+1430784*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (208482335992+313456656384*j)<W (6427382518+9663676416*j)
      have h := TriplingSelectiveValuationRank.minus_eight_price (bl:=joint)
        (n:=208482335992+313456656384*j) (a:=8) (b:=9) (q:=41375+62208*j)
        (by decide) (by decide) (by positivity) (by norm_num; omega)
      have same : W (208482335992+313456656384*j)=TriplingSelectiveValuationRank.weight joint (208482335992+313456656384*j) := by
        rfl
      have p : W (208482335992+313456656384*j)≤1075750+1617408*j := by rw [same]; nlinarith only [h]
      omega
    · apply below _ pos adm
      change W (4067327998+6115295232*j)<W (6427382518+9663676416*j)
      have p := free_price (4067327998,6115295232) j (by decide +kernel)
      dsimp only [value] at p
      omega
  have left := walk_label hp (afford:=allowed15) (k:=j) gate
    (digits "OOHOOHOHOHOHOHOHOHOHDDDIDGOHOOHHOHHHHHHIII") (3213691259,4831838208) (152697023,229582512) left15_checked
  change P (3213691259+4831838208*j) ↔ P (152697023+229582512*j) at left
  have right := walk_label hp (afford:=allowed15) (k:=j) gate
    (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIODGOHHOHDIIDIIOOHOOHOOHOOHOOHOHHHOHHHHII") (10846207999,16307453952) (114522767,172186884) right15_checked
  change P (10846207999+16307453952*j) ↔ P (114522767+172186884*j) at right
  have lend := intv (152697023+229582512*j) (by positivity) (by omega)
  have rend := intv (114522767+172186884*j) (by positivity) (by omega)
  exact (left.trans lend).trans (right.trans rend).symm

private theorem cofactor_index {u v q : ℕ} (shape : 27*u=1+8*v)
    (height : v+1=262144*q) (adm : (2*u)%9=1) (odd : q%2=1) :
    ∃ j, q=65+486*j := by
  have ur : u=5+9*(u/9) := by clear * - adm; omega
  have sm : 2097152*q=142+243*(u/9) := by
    calc
      2097152*q = 8*(262144*q) := by ring
      _ = 8*(v+1) := by rw [height]
      _ = 27*u+7 := by clear * - shape; omega
      _ = 27*(5+9*(u/9))+7 := congrArg (fun x : ℕ => 27*x+7) ur
      _ = 142+243*(u/9) := by ring
  have hm : (2097152*q)%243=142 := by rw [sm]; norm_num [Nat.add_mod,Nat.mul_mod]
  norm_num [Nat.mul_mod] at hm
  simp only [Nat.mod_mod,show 62%243=62 by decide] at hm
  have finite243 : ∀ r : Fin 243, (62*r.val)%243=142 → r.val=65 := by decide +kernel
  have qr := finite243 ⟨q%243,Nat.mod_lt _ (by decide)⟩ hm
  change q%243=65 at qr
  exact ⟨q/486,by clear * - qr odd; omega⟩

private def Covered (q : ℕ) : Prop := q%3888=1037 ∨ q%7776=2981 ∨ q%7776=6869 ∨ q%3888=1523 ∨ q%3888=3467 ∨ q%15552=551 ∨ q%31104=8327 ∨ q%31104=23879 ∨ q%7776=4439 ∨ q%62208=25823 ∨ q%124416=56927 ∨ q%124416=119135 ∨ q%3888=2009 ∨ q%3888=65 ∨ q%62208=10271 ∨ q%62208=41375
private theorem cover_checked : ∀ r : Fin 256,
    (65+486*r.val)%32≠15 → (65+486*r.val)%64≠63 → Covered (65+486*r.val) := by
  unfold Covered
  decide +kernel

private theorem cover {q : ℕ} (index : ∃ j, q=65+486*j)
    (not_four : q%32≠15) (not_five : q%64≠63) : Covered q := by
  obtain ⟨j,hj⟩ := index
  let z := 65+486*(j%256)
  have he : q=z+124416*(j/256) := by dsimp [z]; omega
  have modulo (m : ℕ) (hm : m∣124416) : q%m=z%m := by
    rw [he,Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd hm]
    simp
  have a : z%32≠15 := by rw [←modulo 32 (by decide)]; exact not_four
  have b : z%64≠63 := by rw [←modulo 64 (by decide)]; exact not_five
  have hit := cover_checked ⟨j%256,Nat.mod_lt _ (by decide)⟩ a b
  change Covered z at hit
  unfold Covered at hit ⊢
  rw [modulo 3888 (by decide)]
  rw [modulo 7776 (by decide)]
  rw [modulo 15552 (by decide)]
  rw [modulo 31104 (by decide)]
  rw [modulo 62208 (by decide)]
  rw [modulo 124416 (by decide)]
  exact hit

/-- Complete physical outer-height18 comparison outside exactly the two
internal bands q=15mod32 and q=63mod64. The interval is a separate explicit
premise; every comparison purchase uses the original physical selected-rank parent. -/
theorem comparison {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {u v q : ℕ} (adm : (2*u)%9=1) (shape : 27*u=1+8*v)
    (height : v+1=262144*q) (odd : q%2=1)
    (not_four : q%32≠15) (not_five : q%64≠63)
    (below : TriplingAgreementBelowWith (TriplingSelectiveValuationRank.weight joint) P (2*u))
    (intv : ∀ n, 0<n → 38*n<2*u → (P n ↔ P 1)) : P u ↔ P v := by
  have hit := cover (cofactor_index shape height adm odd) not_four not_five
  unfold Covered at hit
  rcases hit with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15
  · have qeq : q=1037+3888*(q/3888) := by clear * - h0; omega
    have hu : u=80546171+301989888*(q/3888) := by clear * - shape height qeq; omega
    have hv : v=271843327+1019215872*(q/3888) := by clear * - height qeq; omega
    have hb : 2*u=161092342+603979776*(q/3888) := by clear * - hu; omega
    rw [hu,hv]
    exact chart0 hp (q/3888) (by simpa only [←hb,W] using below)
      (by simpa only [←hb] using intv)
  · have qeq : q=2981+7776*(q/7776) := by clear * - h1; omega
    have hu : u=231541115+603979776*(q/7776) := by clear * - shape height qeq; omega
    have hv : v=781451263+2038431744*(q/7776) := by clear * - height qeq; omega
    have hb : 2*u=463082230+1207959552*(q/7776) := by clear * - hu; omega
    rw [hu,hv]
    exact chart1 hp (q/7776) (by simpa only [←hb,W] using below)
      (by simpa only [←hb] using intv)
  · have qeq : q=6869+7776*(q/7776) := by clear * - h2; omega
    have hu : u=533531003+603979776*(q/7776) := by clear * - shape height qeq; omega
    have hv : v=1800667135+2038431744*(q/7776) := by clear * - height qeq; omega
    have hb : 2*u=1067062006+1207959552*(q/7776) := by clear * - hu; omega
    rw [hu,hv]
    exact chart2 hp (q/7776) (by simpa only [←hb,W] using below)
      (by simpa only [←hb] using intv)
  · have qeq : q=1523+3888*(q/3888) := by clear * - h3; omega
    have hu : u=118294907+301989888*(q/3888) := by clear * - shape height qeq; omega
    have hv : v=399245311+1019215872*(q/3888) := by clear * - height qeq; omega
    have hb : 2*u=236589814+603979776*(q/3888) := by clear * - hu; omega
    rw [hu,hv]
    exact chart3 hp (q/3888) (by simpa only [←hb,W] using below)
      (by simpa only [←hb] using intv)
  · have qeq : q=3467+3888*(q/3888) := by clear * - h4; omega
    have hu : u=269289851+301989888*(q/3888) := by clear * - shape height qeq; omega
    have hv : v=908853247+1019215872*(q/3888) := by clear * - height qeq; omega
    have hb : 2*u=538579702+603979776*(q/3888) := by clear * - hu; omega
    rw [hu,hv]
    exact chart4 hp (q/3888) (by simpa only [←hb,W] using below)
      (by simpa only [←hb] using intv)
  · have qeq : q=551+15552*(q/15552) := by clear * - h5; omega
    have hu : u=42797435+1207959552*(q/15552) := by clear * - shape height qeq; omega
    have hv : v=144441343+4076863488*(q/15552) := by clear * - height qeq; omega
    have hb : 2*u=85594870+2415919104*(q/15552) := by clear * - hu; omega
    rw [hu,hv]
    exact chart5 hp (q/15552) (by simpa only [←hb,W] using below)
      (by simpa only [←hb] using intv)
  · have qeq : q=8327+31104*(q/31104) := by clear * - h6; omega
    have hu : u=646777211+2415919104*(q/31104) := by clear * - shape height qeq; omega
    have hv : v=2182873087+8153726976*(q/31104) := by clear * - height qeq; omega
    have hb : 2*u=1293554422+4831838208*(q/31104) := by clear * - hu; omega
    rw [hu,hv]
    exact chart6 hp (q/31104) (by simpa only [←hb,W] using below)
      (by simpa only [←hb] using intv)
  · have qeq : q=23879+31104*(q/31104) := by clear * - h7; omega
    have hu : u=1854736763+2415919104*(q/31104) := by clear * - shape height qeq; omega
    have hv : v=6259736575+8153726976*(q/31104) := by clear * - height qeq; omega
    have hb : 2*u=3709473526+4831838208*(q/31104) := by clear * - hu; omega
    rw [hu,hv]
    exact chart7 hp (q/31104) (by simpa only [←hb,W] using below)
      (by simpa only [←hb] using intv)
  · have qeq : q=4439+7776*(q/7776) := by clear * - h8; omega
    have hu : u=344787323+603979776*(q/7776) := by clear * - shape height qeq; omega
    have hv : v=1163657215+2038431744*(q/7776) := by clear * - height qeq; omega
    have hb : 2*u=689574646+1207959552*(q/7776) := by clear * - hu; omega
    rw [hu,hv]
    exact chart8 hp (q/7776) (by simpa only [←hb,W] using below)
      (by simpa only [←hb] using intv)
  · have qeq : q=25823+62208*(q/62208) := by clear * - h9; omega
    have hu : u=2005731707+4831838208*(q/62208) := by clear * - shape height qeq; omega
    have hv : v=6769344511+16307453952*(q/62208) := by clear * - height qeq; omega
    have hb : 2*u=4011463414+9663676416*(q/62208) := by clear * - hu; omega
    rw [hu,hv]
    exact chart9 hp (q/62208) (by simpa only [←hb,W] using below)
      (by simpa only [←hb] using intv)
  · have qeq : q=56927+124416*(q/124416) := by clear * - h10; omega
    have hu : u=4421650811+9663676416*(q/124416) := by clear * - shape height qeq; omega
    have hv : v=14923071487+32614907904*(q/124416) := by clear * - height qeq; omega
    have hb : 2*u=8843301622+19327352832*(q/124416) := by clear * - hu; omega
    rw [hu,hv]
    exact chart10 hp (q/124416) (by simpa only [←hb,W] using below)
      (by simpa only [←hb] using intv)
  · have qeq : q=119135+124416*(q/124416) := by clear * - h11; omega
    have hu : u=9253489019+9663676416*(q/124416) := by clear * - shape height qeq; omega
    have hv : v=31230525439+32614907904*(q/124416) := by clear * - height qeq; omega
    have hb : 2*u=18506978038+19327352832*(q/124416) := by clear * - hu; omega
    rw [hu,hv]
    exact chart11 hp (q/124416) (by simpa only [←hb,W] using below)
      (by simpa only [←hb] using intv)
  · have qeq : q=2009+3888*(q/3888) := by clear * - h12; omega
    have hu : u=156043643+301989888*(q/3888) := by clear * - shape height qeq; omega
    have hv : v=526647295+1019215872*(q/3888) := by clear * - height qeq; omega
    have hb : 2*u=312087286+603979776*(q/3888) := by clear * - hu; omega
    rw [hu,hv]
    exact chart12 hp (q/3888) (by simpa only [←hb,W] using below)
      (by simpa only [←hb] using intv)
  · have qeq : q=65+3888*(q/3888) := by clear * - h13; omega
    have hu : u=5048699+301989888*(q/3888) := by clear * - shape height qeq; omega
    have hv : v=17039359+1019215872*(q/3888) := by clear * - height qeq; omega
    have hb : 2*u=10097398+603979776*(q/3888) := by clear * - hu; omega
    rw [hu,hv]
    exact chart13 hp (q/3888) (by simpa only [←hb,W] using below)
      (by simpa only [←hb] using intv)
  · have qeq : q=10271+62208*(q/62208) := by clear * - h14; omega
    have hu : u=797772155+4831838208*(q/62208) := by clear * - shape height qeq; omega
    have hv : v=2692481023+16307453952*(q/62208) := by clear * - height qeq; omega
    have hb : 2*u=1595544310+9663676416*(q/62208) := by clear * - hu; omega
    rw [hu,hv]
    exact chart14 hp (q/62208) (by simpa only [←hb,W] using below)
      (by simpa only [←hb] using intv)
  · have qeq : q=41375+62208*(q/62208) := by clear * - h15; omega
    have hu : u=3213691259+4831838208*(q/62208) := by clear * - shape height qeq; omega
    have hv : v=10846207999+16307453952*(q/62208) := by clear * - height qeq; omega
    have hb : 2*u=6427382518+9663676416*(q/62208) := by clear * - hu; omega
    rw [hu,hv]
    exact chart15 hp (q/62208) (by simpa only [←hb,W] using below)
      (by simpa only [←hb] using intv)

/-- In particular the entire q=1mod4 phase is covered, with every cofactor. -/
theorem cofactor_one {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {u v q : ℕ} (adm : (2*u)%9=1) (shape : 27*u=1+8*v)
    (height : v+1=262144*q) (phase : q%4=1)
    (below : TriplingAgreementBelowWith (TriplingSelectiveValuationRank.weight joint) P (2*u))
    (intv : ∀ n, 0<n → 38*n<2*u → (P n ↔ P 1)) : P u ↔ P v := by
  exact comparison hp adm shape height (by clear * - phase; omega)
    (by clear * - phase; omega) (by clear * - phase; omega) below intv

/-- The same comparison under the scaled rank, transported at the original parent. -/
theorem scaled_comparison {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {u v q : ℕ} (adm : (2*u)%9=1) (shape : 27*u=1+8*v)
    (height : v+1=262144*q) (odd : q%2=1)
    (not_four : q%32≠15) (not_five : q%64≠63)
    (below : TriplingAgreementBelowWith (TriplingSelectiveScaledRank.weight joint) P (2*u))
    (intv : ∀ n, 0<n → 38*n<2*u → (P n ↔ P 1)) : P u ↔ P v := by
  have outside : (2*u)%576≠568 := by clear * - shape; omega
  exact comparison hp adm shape height odd not_four not_five
    (TriplingSelectiveScaledRank.below_selected_outside outside below) intv

#print axioms comparison
#print axioms cofactor_one
#print axioms scaled_comparison
end CollatzConjecture.TriplingClockThreeOneEighteenComplement
