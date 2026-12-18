import Collatz.Community.Ledger.RayFortyPaidDoors

/-!
# Even half of the exact valuation-31 class on ray 40 (n-0b5ab16b0b with its erratum)

On `t = 694531617 + 2^33 w` (the even `z` half of `v₂(X t) = 31`) the buyer
`RayFortyPaidDoors.b t` is paid under shortcut invariance and the literal original
`Below (FifthBatchPhysical.cost extra)`.

Helpers (Interior gates, affine on the whole ray):
* `ah t` at `b41472_40420[0]`, `ch t` at `b4608_2738[1]`, `dh t` at `b41472_10468[0]`;
  each is its own stock (fee one), so its cost is below the buyer's `K * 2^30 * b t`.

Contacts (all `t`): `T^56 ah = x`, `T^56 (9ah-1) = T^53 ch`, `T^53 (9ch-1) = m`,
`T^52 dh = 3x-4`, `T^52 (9dh-1) = n`. With the buyer arms this gives
`P (b t) ↔ P (m t)` and `P (9 b t - 1) ↔ P (n t)`. On the even-`z` chart, 33 more
steps take both `m` and `n` to `2149815236315783401613+26588814358957503287787*w`.
-/

namespace CollatzConjecture.RayFortyValuation31Even
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open ThreeLowPairRank (Q)
open Row314CommonRank (Below)
open FifthBatchPhysical (stock cost)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open RayFortyPaidDoors (b x)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048

abbrev ah (t : ℕ) := 22389314795355653938+17509995351216488448*t
abbrev ch (t : ℕ) := 75563937434325332530+59096234310355648512*t
abbrev dh (t : ℕ) := 51827117579979058+40532396646334464*t
abbrev m (t : ℕ) := 87754856156468+68630377364883*t
abbrev n (t : ℕ) := 263264568459943+205891132094649*t

private theorem eval {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k))
    (f lo hi : Form) (j t : ℕ) (pos : 0<f.constant) (prec : 2^j∣f.slope)
    (low : endpoint f j=lo) (top : endpoint (upper f) j=hi) :
    (P (value f t) ↔ P (value lo t)) ∧ (P (9*value f t-1) ↔ P (value hi t)) := by
  simpa only [low,top] using endpoints_labels inv (f:=f) (j:=j) (k:=t) pos prec

/-- the helper contacts, for every `t` -/
theorem contacts {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (t : ℕ) :
    (P (ah t) ↔ P (x t)) ∧ (P (9*ah t-1) ↔ P (2369381116224622+1853020188851841*t)) ∧
    (P (ch t) ↔ P (2369381116224622+1853020188851841*t)) ∧ (P (9*ch t-1) ↔ P (m t)) ∧
    (P (dh t) ↔ P (3*x t-4)) ∧ (P (9*dh t-1) ↔ P (n t)) := by
  have ea := eval inv ⟨22389314795355653938,17509995351216488448⟩ ⟨40125677255,31381059609⟩ ⟨2369381116224622,1853020188851841⟩ 56 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have ec := eval inv ⟨75563937434325332530,59096234310355648512⟩ ⟨2369381116224622,1853020188851841⟩ ⟨87754856156468,68630377364883⟩ 53 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have ed := eval inv ⟨51827117579979058,40532396646334464⟩ ⟨120377031761,94143178827⟩ ⟨263264568459943,205891132094649⟩ 52 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  change (P (ah t) ↔ P (x t)) ∧ (P (9*ah t-1) ↔ P (2369381116224622+1853020188851841*t)) at ea
  change (P (ch t) ↔ P (2369381116224622+1853020188851841*t)) ∧ (P (9*ch t-1) ↔ P (m t)) at ec
  change (P (dh t) ↔ P (120377031761+94143178827*t)) ∧ (P (9*dh t-1) ↔ P (n t)) at ed
  rw [show 3*x t-4=120377031761+94143178827*t by unfold x;omega]
  exact ⟨ea.1,ea.2,ec.1,ec.2,ed.1,ed.2⟩

theorem stock_ah (t : ℕ) : stock (ah t)=ah t := by
  have five : ah t%2304=2098 := by unfold ah;omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised (ah t) := by unfold Row314OwnThreeFourFive.Raised ah;omega
  have interior : Row314JointInterior.Donors (ah t) := by
    refine ⟨Row314JointInterior.b41472_40420,.b41472_40420Path,
      Row314JointInterior.b41472_40420[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change ah t%38654705664=76329142066%38654705664
    unfold ah;omega
  have rate : fee (ah t)=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (ah t)=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade five ordinary (.inr (.inl interior))
  have eq : ah t=2098+2304*(ah t/2304) := by omega
  have live : ThreeRow224Price.Live (ah t) := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ (ah t)=ah t
  rw [ThreeRow314Price.at_open314 live (by omega),rate,Nat.one_mul]

theorem stock_ch (t : ℕ) : stock (ch t)=ch t := by
  have five : ch t%2304=2098 := by unfold ch;omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised (ch t) := by unfold Row314OwnThreeFourFive.Raised ch;omega
  have interior : Row314JointInterior.Donors (ch t) := by
    refine ⟨Row314JointInterior.b4608_2738,.b4608_2738Path,
      Row314JointInterior.b4608_2738[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change ch t%8153726976=21152772658%8153726976
    unfold ch;omega
  have rate : fee (ch t)=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (ch t)=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade five ordinary (.inr (.inl interior))
  have eq : ch t=2098+2304*(ch t/2304) := by omega
  have live : ThreeRow224Price.Live (ch t) := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ (ch t)=ch t
  rw [ThreeRow314Price.at_open314 live (by omega),rate,Nat.one_mul]

theorem stock_dh (t : ℕ) : stock (dh t)=dh t := by
  have five : dh t%2304=2098 := by unfold dh;omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised (dh t) := by unfold Row314OwnThreeFourFive.Raised dh;omega
  have interior : Row314JointInterior.Donors (dh t) := by
    refine ⟨Row314JointInterior.b41472_10468,.b41472_10468Path,
      Row314JointInterior.b41472_10468[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change dh t%603979776=1360415026%603979776
    unfold dh;omega
  have rate : fee (dh t)=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (dh t)=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade five ordinary (.inr (.inl interior))
  have eq : dh t=2098+2304*(dh t/2304) := by omega
  have live : ThreeRow224Price.Live (dh t) := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ (dh t)=dh t
  rw [ThreeRow314Price.at_open314 live (by omega),rate,Nat.one_mul]

/-- each helper costs less than the buyer -/
theorem funded (extra : ℕ → Prop) (t : ℕ) :
    cost extra (ah t)<cost extra (b t) ∧ cost extra (ch t)<cost extra (b t) ∧
    cost extra (dh t)<cost extra (b t) := by
  classical
  have k : 0<Row314CostedPointed.K := Nat.succ_pos _
  have buy {c : ℕ} (fit : stock c<2^30*b t) (physical : c<2^30*b t) :
      cost extra c<cost extra (b t) := by
    rw [RayFortyPaidDoors.buyer]
    by_cases hit : RayFortyPaidDoors.Mark extra c
    · rw [show cost extra c=c from Row314CostlyTerminalLift.at_discount hit]
      exact physical.trans_le (Nat.le_mul_of_pos_left _ k)
    rw [show cost extra c=Row314CostedPointed.K*stock c from Row314CostlyTerminalLift.at_retained hit]
    exact Nat.mul_lt_mul_of_pos_left fit k
  refine ⟨?_,?_,?_⟩
  · apply buy <;> try rw [stock_ah]
    all_goals unfold ah b;omega
  · apply buy <;> try rw [stock_ch]
    all_goals unfold ch b;omega
  · apply buy <;> try rw [stock_dh]
    all_goals unfold dh b;omega

/-- for every `t`, both buyer labels reach the two endpoints `m`, `n` -/
theorem labels {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k))
    (extra : ℕ → Prop) (t : ℕ) (below : Below (cost extra) P (b t)) :
    (P (b t) ↔ P (m t)) ∧ (P (9*b t-1) ↔ P (n t)) := by
  obtain ⟨bl,bu,-,-,-,-⟩:=RayFortyPaidDoors.arms inv t
  obtain ⟨al,au,cl,cu,dl,du⟩:=contacts inv t
  obtain ⟨fa,fc,fd⟩:=funded extra t
  have qa : Q P (ah t) := below (ah t) (by unfold ah;omega) (by unfold ah;omega) fa
  have qc : Q P (ch t) := below (ch t) (by unfold ch;omega) (by unfold ch;omega) fc
  have qd : Q P (dh t) := below (dh t) (by unfold dh;omega) (by unfold dh;omega) fd
  exact ⟨bl.trans (al.symm.trans (qa.trans (au.trans (cl.symm.trans (qc.trans cu))))),
    bu.trans (dl.symm.trans (qd.trans du))⟩

/-- on the even-`z` chart both endpoints meet after 33 steps -/
theorem meet {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (w : ℕ) :
    P (m (694531617+8589934592*w)) ↔ P (n (694531617+8589934592*w)) := by
  have em := eval inv ⟨47665967054307245162279,589530452588622287732736⟩ ⟨2149815236315783401613,26588814358957503287787⟩ (endpoint (upper ⟨47665967054307245162279,589530452588622287732736⟩) 33) 33 w (by decide) (by decide) (by decide +kernel) rfl
  have en := eval inv ⟨142997901162921735477376,1768591357765866863198208⟩ ⟨2149815236315783401613,26588814358957503287787⟩ (endpoint (upper ⟨142997901162921735477376,1768591357765866863198208⟩) 33) 33 w (by decide) (by decide) (by decide +kernel) rfl
  change (P (47665967054307245162279+589530452588622287732736*w) ↔ P (2149815236315783401613+26588814358957503287787*w)) ∧ _ at em
  change (P (142997901162921735477376+1768591357765866863198208*w) ↔ P (2149815236315783401613+26588814358957503287787*w)) ∧ _ at en
  rw [show m (694531617+8589934592*w)=47665967054307245162279+589530452588622287732736*w by unfold m;ring,
      show n (694531617+8589934592*w)=142997901162921735477376+1768591357765866863198208*w by unfold n;ring]
  exact em.1.trans en.1.symm

/-- the even half of the exact valuation-31 class is paid at the original cost -/
theorem paid {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (694531617+8589934592*w))) : Q P (b (694531617+8589934592*w)) := by
  obtain ⟨l,u⟩:=labels inv extra _ below
  exact l.trans ((meet inv w).trans u.symm)

/-- the chart is the even-`z` half of `v₂(x t)=31`: `x t = 2^31 * odd` -/
theorem valuation (w : ℕ) : x (694531617+8589934592*w)%4294967296=2147483648 := by unfold x;omega

#print axioms contacts
#print axioms funded
#print axioms labels
#print axioms meet
#print axioms paid
end CollatzConjecture.RayFortyValuation31Even
