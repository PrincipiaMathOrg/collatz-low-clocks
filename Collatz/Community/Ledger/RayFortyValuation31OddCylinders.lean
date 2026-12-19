import Collatz.Community.Ledger.RayFortyPaidDoors

/-!
# Depth-11 odd cylinders of the ray-40 valuation-31 class (n-eb818f358f, chains of n-7b0acd8829)

Buyer `RayFortyPaidDoors.b t` on `t = 694531617 + 2^32 z` (`v₂(x t) = 31`). For each of
41 residues `r` of `z` mod `2^11` (`cylinders`), `Q P (b t)` holds under shortcut
invariance and the literal original `Below (FifthBatchPhysical.cost extra)`.

Proof: the helpers are Interior gates and are their own stock (fee one), each below
`2^30 b t` coefficientwise, so the original Below pays them (`helper`). Each chain of
n-7b0acd8829 links a buyer door (`x`, `243x-1` on the lower arm; `3x-4`, `9x-1` on the
upper arm, `RayFortyPaidDoors.labels`) to an affine endpoint by whole-`t` contacts
(`stepL`, `stepU`). On `z = r + 2^11 w` the lower and upper endpoints meet after 43 more
ordinary steps.

Not covered: `r = 7` of the note's 42. It needs chain 11, whose helpers H14, H15 are not
below `2^30 b t` and whose H14 contact does not replay.
-/

namespace CollatzConjecture.RayFortyValuation31OddCylinders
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
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 2048

private theorem eval {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k))
    (f lo hi : Form) (j t : ℕ) (pos : 0<f.constant) (prec : 2^j∣f.slope)
    (low : endpoint f j=lo) (top : endpoint (upper f) j=hi) :
    (P (value f t) ↔ P (value lo t)) ∧ (P (9*value f t-1) ↔ P (value hi t)) := by
  simpa only [low,top] using endpoints_labels inv (f:=f) (j:=j) (k:=t) pos prec

/-- lower contact: `T^j h = cur`, then `T^j (9h-1) = nxt` -/
theorem stepL {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (f cur nxt : Form) (j t : ℕ)
    (pos : 0<f.constant) (prec : 2^j∣f.slope) (low : endpoint f j=cur) (top : endpoint (upper f) j=nxt)
    (q : Q P (value f t)) : P (value cur t) ↔ P (value nxt t) := by
  obtain ⟨a,c⟩:=eval inv f cur nxt j t pos prec low top
  exact a.symm.trans (q.trans c)

/-- upper contact: `T^j (9h-1) = cur`, then `T^j h = nxt` -/
theorem stepU {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (f cur nxt : Form) (j t : ℕ)
    (pos : 0<f.constant) (prec : 2^j∣f.slope) (low : endpoint f j=nxt) (top : endpoint (upper f) j=cur)
    (q : Q P (value f t)) : P (value cur t) ↔ P (value nxt t) := by
  obtain ⟨a,c⟩:=eval inv f nxt cur j t pos prec low top
  exact c.symm.trans (q.symm.trans a)

/-- a helper that is its own stock and below `2^30 b t` is paid by the original Below -/
theorem helper {P : ℕ → Prop} (extra : ℕ → Prop) (t : ℕ) (below : Below (cost extra) P (b t)) {c : ℕ}
    (cp : 0<c) (cu : c%9=1) (stk : stock c=c) (small : c<2^30*b t) : Q P c := by
  classical
  have k : 0<Row314CostedPointed.K := Nat.succ_pos _
  apply below c cp cu
  rw [RayFortyPaidDoors.buyer]
  by_cases hit : RayFortyPaidDoors.Mark extra c
  · rw [show cost extra c=c from Row314CostlyTerminalLift.at_discount hit]
    exact small.trans_le (Nat.le_mul_of_pos_left _ k)
  rw [show cost extra c=Row314CostedPointed.K*stock c from Row314CostlyTerminalLift.at_retained hit,stk]
  exact Nat.mul_lt_mul_of_pos_left small k

abbrev h1 (t : ℕ) := 22389314795355653938+17509995351216488448*t

theorem stock_h1 (t : ℕ) : stock (h1 t)=h1 t := by
  have five : h1 t%2304=2098 := by unfold h1;omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised (h1 t) := by unfold Row314OwnThreeFourFive.Raised h1;omega
  have interior : Row314JointInterior.Donors (h1 t) := by
    refine ⟨Row314JointInterior.b41472_40420,.b41472_40420Path,
      Row314JointInterior.b41472_40420[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change h1 t%38654705664=76329142066%38654705664
    unfold h1;omega
  have rate : fee (h1 t)=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (h1 t)=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade five ordinary (.inr (.inl interior))
  have eq : h1 t=2098+2304*(h1 t/2304) := by omega
  have live : ThreeRow224Price.Live (h1 t) := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ (h1 t)=h1 t
  rw [ThreeRow314Price.at_open314 live (by omega),rate,Nat.one_mul]

theorem q_h1 {P : ℕ → Prop} (extra : ℕ → Prop) (t : ℕ) (below : Below (cost extra) P (b t)) :
    Q P (h1 t) :=
  helper extra t below (by unfold h1;omega) (by unfold h1;omega) (stock_h1 t) (by unfold h1 b;omega)

abbrev h2 (t : ℕ) := 75563937434325332530+59096234310355648512*t

theorem stock_h2 (t : ℕ) : stock (h2 t)=h2 t := by
  have five : h2 t%2304=2098 := by unfold h2;omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised (h2 t) := by unfold Row314OwnThreeFourFive.Raised h2;omega
  have interior : Row314JointInterior.Donors (h2 t) := by
    refine ⟨Row314JointInterior.b4608_2738,.b4608_2738Path,
      Row314JointInterior.b4608_2738[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change h2 t%8153726976=21152772658%8153726976
    unfold h2;omega
  have rate : fee (h2 t)=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (h2 t)=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade five ordinary (.inr (.inl interior))
  have eq : h2 t=2098+2304*(h2 t/2304) := by omega
  have live : ThreeRow224Price.Live (h2 t) := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ (h2 t)=h2 t
  rw [ThreeRow314Price.at_open314 live (by omega),rate,Nat.one_mul]

theorem q_h2 {P : ℕ → Prop} (extra : ℕ → Prop) (t : ℕ) (below : Below (cost extra) P (b t)) :
    Q P (h2 t) :=
  helper extra t below (by unfold h2;omega) (by unfold h2;omega) (stock_h2 t) (by unfold h2 b;omega)

abbrev h3 (t : ℕ) := 51827117579979058+40532396646334464*t

theorem stock_h3 (t : ℕ) : stock (h3 t)=h3 t := by
  have five : h3 t%2304=2098 := by unfold h3;omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised (h3 t) := by unfold Row314OwnThreeFourFive.Raised h3;omega
  have interior : Row314JointInterior.Donors (h3 t) := by
    refine ⟨Row314JointInterior.b41472_10468,.b41472_10468Path,
      Row314JointInterior.b41472_10468[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change h3 t%603979776=1360415026%603979776
    unfold h3;omega
  have rate : fee (h3 t)=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (h3 t)=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade five ordinary (.inr (.inl interior))
  have eq : h3 t=2098+2304*(h3 t/2304) := by omega
  have live : ThreeRow224Price.Live (h3 t) := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ (h3 t)=h3 t
  rw [ThreeRow314Price.at_open314 live (by omega),rate,Nat.one_mul]

theorem q_h3 {P : ℕ → Prop} (extra : ℕ → Prop) (t : ℕ) (below : Below (cost extra) P (b t)) :
    Q P (h3 t) :=
  helper extra t below (by unfold h3;omega) (by unfold h3;omega) (stock_h3 t) (by unfold h3 b;omega)

abbrev h4 (t : ℕ) := 77740676366934322+60798594969501696*t

theorem stock_h4 (t : ℕ) : stock (h4 t)=h4 t := by
  have five : h4 t%2304=2098 := by unfold h4;omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised (h4 t) := by unfold Row314OwnThreeFourFive.Raised h4;omega
  have interior : Row314JointInterior.Donors (h4 t) := by
    refine ⟨Row314JointInterior.b124416_106674,.b124416_106674Path,
      Row314JointInterior.b124416_106674[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change h4 t%38654705664=110451958066%38654705664
    unfold h4;omega
  have rate : fee (h4 t)=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (h4 t)=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade five ordinary (.inr (.inl interior))
  have eq : h4 t=2098+2304*(h4 t/2304) := by omega
  have live : ThreeRow224Price.Live (h4 t) := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ (h4 t)=h4 t
  rw [ThreeRow314Price.at_open314 live (by omega),rate,Nat.one_mul]

theorem q_h4 {P : ℕ → Prop} (extra : ℕ → Prop) (t : ℕ) (below : Below (cost extra) P (b t)) :
    Q P (h4 t) :=
  helper extra t below (by unfold h4;omega) (by unfold h4;omega) (stock_h4 t) (by unfold h4 b;omega)

abbrev h5 (t : ℕ) := 25187979142886713138+19698744770118549504*t

theorem stock_h5 (t : ℕ) : stock (h5 t)=h5 t := by
  have five : h5 t%2304=2098 := by unfold h5;omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised (h5 t) := by unfold Row314OwnThreeFourFive.Raised h5;omega
  have interior : Row314JointInterior.Donors (h5 t) := by
    refine ⟨Row314JointInterior.b124416_106674,.b124416_106674Path,
      Row314JointInterior.b124416_106674[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change h5 t%12524124635136=35786434406194%12524124635136
    unfold h5;omega
  have rate : fee (h5 t)=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (h5 t)=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade five ordinary (.inr (.inl interior))
  have eq : h5 t=2098+2304*(h5 t/2304) := by omega
  have live : ThreeRow224Price.Live (h5 t) := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ (h5 t)=h5 t
  rw [ThreeRow314Price.at_open314 live (by omega),rate,Nat.one_mul]

theorem q_h5 {P : ℕ → Prop} (extra : ℕ → Prop) (t : ℕ) (below : Below (cost extra) P (b t)) :
    Q P (h5 t) :=
  helper extra t below (by unfold h5;omega) (by unfold h5;omega) (stock_h5 t) (by unfold h5 b;omega)

abbrev h6 (t : ℕ) := 442757445871055410+346266997912240128*t

theorem stock_h6 (t : ℕ) : stock (h6 t)=h6 t := by
  have five : h6 t%2304=2098 := by unfold h6;omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised (h6 t) := by unfold Row314OwnThreeFourFive.Raised h6;omega
  have interior : Row314JointInterior.Donors (h6 t) := by
    refine ⟨Row314JointInterior.b124416_106674,.b124416_106674Path,
      Row314JointInterior.b124416_106674[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change h6 t%220150628352=629058417202%220150628352
    unfold h6;omega
  have rate : fee (h6 t)=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (h6 t)=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade five ordinary (.inr (.inl interior))
  have eq : h6 t=2098+2304*(h6 t/2304) := by omega
  have live : ThreeRow224Price.Live (h6 t) := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ (h6 t)=h6 t
  rw [ThreeRow314Price.at_open314 live (by omega),rate,Nat.one_mul]

theorem q_h6 {P : ℕ → Prop} (extra : ℕ → Prop) (t : ℕ) (below : Below (cost extra) P (b t)) :
    Q P (h6 t) :=
  helper extra t below (by unfold h6;omega) (by unfold h6;omega) (stock_h6 t) (by unfold h6 b;omega)

abbrev h7 (t : ℕ) := 26535484200700007218+20752587082923245568*t

theorem stock_h7 (t : ℕ) : stock (h7 t)=h7 t := by
  have five : h7 t%2304=2098 := by unfold h7;omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised (h7 t) := by unfold Row314OwnThreeFourFive.Raised h7;omega
  have interior : Row314JointInterior.Donors (h7 t) := by
    refine ⟨Row314JointInterior.b13824_178,.b13824_178Path,
      Row314JointInterior.b13824_178[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change h7 t%38654705664=39153226546%38654705664
    unfold h7;omega
  have rate : fee (h7 t)=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (h7 t)=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade five ordinary (.inr (.inl interior))
  have eq : h7 t=2098+2304*(h7 t/2304) := by omega
  have live : ThreeRow224Price.Live (h7 t) := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ (h7 t)=h7 t
  rw [ThreeRow314Price.at_open314 live (by omega),rate,Nat.one_mul]

theorem q_h7 {P : ℕ → Prop} (extra : ℕ → Prop) (t : ℕ) (below : Below (cost extra) P (b t)) :
    Q P (h7 t) :=
  helper extra t below (by unfold h7;omega) (by unfold h7;omega) (stock_h7 t) (by unfold h7 b;omega)

abbrev h8 (t : ℕ) := 2040226310634290009650+1595598326379602509824*t

theorem stock_h8 (t : ℕ) : stock (h8 t)=h8 t := by
  have five : h8 t%2304=2098 := by unfold h8;omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised (h8 t) := by unfold Row314OwnThreeFourFive.Raised h8;omega
  have interior : Row314JointInterior.Donors (h8 t) := by
    refine ⟨Row314JointInterior.b13824_178,.b13824_178Path,
      Row314JointInterior.b13824_178[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change h8 t%2972033482752=3010363119154%2972033482752
    unfold h8;omega
  have rate : fee (h8 t)=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (h8 t)=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade five ordinary (.inr (.inl interior))
  have eq : h8 t=2098+2304*(h8 t/2304) := by omega
  have live : ThreeRow224Price.Live (h8 t) := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ (h8 t)=h8 t
  rw [ThreeRow314Price.at_open314 live (by omega),rate,Nat.one_mul]

theorem q_h8 {P : ℕ → Prop} (extra : ℕ → Prop) (t : ℕ) (below : Below (cost extra) P (b t)) :
    Q P (h8 t) :=
  helper extra t below (by unfold h8;omega) (by unfold h8;omega) (stock_h8 t) (by unfold h8 b;omega)

abbrev h9 (t : ℕ) := 358229036709450097714+280159925619463815168*t

theorem stock_h9 (t : ℕ) : stock (h9 t)=h9 t := by
  have five : h9 t%2304=2098 := by unfold h9;omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised (h9 t) := by unfold Row314OwnThreeFourFive.Raised h9;omega
  have interior : Row314JointInterior.Donors (h9 t) := by
    refine ⟨Row314JointInterior.b13824_178,.b13824_178Path,
      Row314JointInterior.b13824_178[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change h9 t%521838526464=528568558642%521838526464
    unfold h9;omega
  have rate : fee (h9 t)=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (h9 t)=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade five ordinary (.inr (.inl interior))
  have eq : h9 t=2098+2304*(h9 t/2304) := by omega
  have live : ThreeRow224Price.Live (h9 t) := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ (h9 t)=h9 t
  rw [ThreeRow314Price.at_open314 live (by omega),rate,Nat.one_mul]

theorem q_h9 {P : ℕ → Prop} (extra : ℕ → Prop) (t : ℕ) (below : Below (cost extra) P (b t)) :
    Q P (h9 t) :=
  helper extra t below (by unfold h9;omega) (by unfold h9;omega) (stock_h9 t) (by unfold h9 b;omega)

abbrev h10 (t : ℕ) := 716458073418900195634+560319851238927630336*t

theorem stock_h10 (t : ℕ) : stock (h10 t)=h10 t := by
  have five : h10 t%2304=2098 := by unfold h10;omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised (h10 t) := by unfold Row314OwnThreeFourFive.Raised h10;omega
  have interior : Row314JointInterior.Donors (h10 t) := by
    refine ⟨Row314JointInterior.b13824_178,.b13824_178Path,
      Row314JointInterior.b13824_178[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change h10 t%1043677052928=1057137117490%1043677052928
    unfold h10;omega
  have rate : fee (h10 t)=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (h10 t)=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade five ordinary (.inr (.inl interior))
  have eq : h10 t=2098+2304*(h10 t/2304) := by omega
  have live : ThreeRow224Price.Live (h10 t) := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ (h10 t)=h10 t
  rw [ThreeRow314Price.at_open314 live (by omega),rate,Nat.one_mul]

theorem q_h10 {P : ℕ → Prop} (extra : ℕ → Prop) (t : ℕ) (below : Below (cost extra) P (b t)) :
    Q P (h10 t) :=
  helper extra t below (by unfold h10;omega) (by unfold h10;omega) (stock_h10 t) (by unfold h10 b;omega)

abbrev h12 (t : ℕ) := 14926209862985355826+11673330234144325632*t

theorem stock_h12 (t : ℕ) : stock (h12 t)=h12 t := by
  have five : h12 t%2304=2098 := by unfold h12;omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised (h12 t) := by unfold Row314OwnThreeFourFive.Raised h12;omega
  have interior : Row314JointInterior.Donors (h12 t) := by
    refine ⟨Row314JointInterior.b41472_12772,.b41472_12772Path,
      Row314JointInterior.b41472_12772[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change h12 t%1207959552=1579979314%1207959552
    unfold h12;omega
  have rate : fee (h12 t)=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (h12 t)=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade five ordinary (.inr (.inl interior))
  have eq : h12 t=2098+2304*(h12 t/2304) := by omega
  have live : ThreeRow224Price.Live (h12 t) := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ (h12 t)=h12 t
  rw [ThreeRow314Price.at_open314 live (by omega),rate,Nat.one_mul]

theorem q_h12 {P : ℕ → Prop} (extra : ℕ → Prop) (t : ℕ) (below : Below (cost extra) P (b t)) :
    Q P (h12 t) :=
  helper extra t below (by unfold h12;omega) (by unfold h12;omega) (stock_h12 t) (by unfold h12 b;omega)

abbrev h13 (t : ℕ) := 6296994786207034162+4924686192529637376*t

theorem stock_h13 (t : ℕ) : stock (h13 t)=h13 t := by
  have five : h13 t%2304=2098 := by unfold h13;omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised (h13 t) := by unfold Row314OwnThreeFourFive.Raised h13;omega
  have interior : Row314JointInterior.Donors (h13 t) := by
    refine ⟨Row314JointInterior.b41472_13490,.b41472_13490Path,
      Row314JointInterior.b41472_13490[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change h13 t%32614907904=75839007538%32614907904
    unfold h13;omega
  have rate : fee (h13 t)=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (h13 t)=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade five ordinary (.inr (.inl interior))
  have eq : h13 t=2098+2304*(h13 t/2304) := by omega
  have live : ThreeRow224Price.Live (h13 t) := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ (h13 t)=h13 t
  rw [ThreeRow314Price.at_open314 live (by omega),rate,Nat.one_mul]

theorem q_h13 {P : ℕ → Prop} (extra : ℕ → Prop) (t : ℕ) (below : Below (cost extra) P (b t)) :
    Q P (h13 t) :=
  helper extra t below (by unfold h13;omega) (by unfold h13;omega) (stock_h13 t) (by unfold h13 b;omega)

/-- chain 1 of n-7b0acd8829 (start X) -/
theorem chain1 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (t : ℕ)
    (below : Below (cost extra) P (b t)) : P (x t) ↔ P (87754856156468+68630377364883*t) := by
  rw [show x t=40125677255+31381059609*t by unfold x;omega]
  have s0 := stepL inv ⟨22389314795355653938,17509995351216488448⟩ ⟨40125677255,31381059609⟩ ⟨2369381116224622,1853020188851841⟩ 56 t (by decide) (by decide) (by decide +kernel) (by decide +kernel) (q_h1 extra t below)
  have s1 := stepL inv ⟨75563937434325332530,59096234310355648512⟩ ⟨2369381116224622,1853020188851841⟩ ⟨87754856156468,68630377364883⟩ 53 t (by decide) (by decide) (by decide +kernel) (by decide +kernel) (q_h2 extra t below)
  exact (s0).trans s1

/-- chain 2 of n-7b0acd8829 (start 3X-4) -/
theorem chain2 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (t : ℕ)
    (below : Below (cost extra) P (b t)) : P (3*x t-4) ↔ P (263264568459943+205891132094649*t) := by
  rw [show 3*x t-4=120377031761+94143178827*t by unfold x;omega]
  have s0 := stepL inv ⟨51827117579979058,40532396646334464⟩ ⟨120377031761,94143178827⟩ ⟨263264568459943,205891132094649⟩ 52 t (by decide) (by decide) (by decide +kernel) (by decide +kernel) (q_h3 extra t below)
  exact s0

/-- chain 3 of n-7b0acd8829 (start X) -/
theorem chain3 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (t : ℕ)
    (below : Below (cost extra) P (b t)) : P (x t) ↔ P (3250179857405+2541865828329*t) := by
  rw [show x t=40125677255+31381059609*t by unfold x;omega]
  have s0 := stepL inv ⟨77740676366934322,60798594969501696⟩ ⟨40125677255,31381059609⟩ ⟨9750539572211,7625597484987⟩ 51 t (by decide) (by decide) (by decide +kernel) (by decide +kernel) (q_h4 extra t below)
  have s1 := stepL inv ⟨25187979142886713138,19698744770118549504⟩ ⟨9750539572211,7625597484987⟩ ⟨789793705348996,617673396283947⟩ 53 t (by decide) (by decide) (by decide +kernel) (by decide +kernel) (q_h5 extra t below)
  have s2 := stepL inv ⟨442757445871055410,346266997912240128⟩ ⟨789793705348996,617673396283947⟩ ⟨3250179857405,2541865828329⟩ 44 t (by decide) (by decide) (by decide +kernel) (by decide +kernel) (q_h6 extra t below)
  exact ((s0).trans s1).trans s2

/-- chain 4 of n-7b0acd8829 (start 3X-4) -/
theorem chain4 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (t : ℕ)
    (below : Below (cost extra) P (b t)) : P (3*x t-4) ↔ P (87754856152490+68630377364883*t) := by
  rw [show 3*x t-4=120377031761+94143178827*t by unfold x;omega]
  have s0 := stepL inv ⟨26535484200700007218,20752587082923245568⟩ ⟨120377031761,94143178827⟩ ⟨2369381116117205,1853020188851841⟩ 61 t (by decide) (by decide) (by decide +kernel) (by decide +kernel) (q_h7 extra t below)
  have s1 := stepL inv ⟨2040226310634290009650,1595598326379602509824⟩ ⟨2369381116117205,1853020188851841⟩ ⟨3777558809191330584673,2954312706550833698643⟩ 53 t (by decide) (by decide) (by decide +kernel) (by decide +kernel) (q_h8 extra t below)
  have s2 := stepU inv ⟨358229036709450097714,280159925619463815168⟩ ⟨3777558809191330584673,2954312706550833698643⟩ ⟨21324430045054847,16677181699666569⟩ 60 t (by decide) (by decide) (by decide +kernel) (by decide +kernel) (q_h9 extra t below)
  have s3 := stepU inv ⟨716458073418900195634,560319851238927630336⟩ ⟨21324430045054847,16677181699666569⟩ ⟨87754856152490,68630377364883⟩ 61 t (by decide) (by decide) (by decide +kernel) (by decide +kernel) (q_h10 extra t below)
  exact (((s0).trans s1).trans s2).trans s3

/-- chain 6 of n-7b0acd8829 (start X) -/
theorem chain6 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (t : ℕ)
    (below : Below (cost extra) P (b t)) : P (x t) ↔ P (9750539572211+7625597484987*t) := by
  rw [show x t=40125677255+31381059609*t by unfold x;omega]
  have s0 := stepL inv ⟨77740676366934322,60798594969501696⟩ ⟨40125677255,31381059609⟩ ⟨9750539572211,7625597484987⟩ 51 t (by decide) (by decide) (by decide +kernel) (by decide +kernel) (q_h4 extra t below)
  exact s0

/-- chain 7 of n-7b0acd8829 (start 3X-4) -/
theorem chain7 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (t : ℕ)
    (below : Below (cost extra) P (b t)) : P (3*x t-4) ↔ P (263264568459083+205891132094649*t) := by
  rw [show 3*x t-4=120377031761+94143178827*t by unfold x;omega]
  have s0 := stepL inv ⟨14926209862985355826,11673330234144325632⟩ ⟨120377031761,94143178827⟩ ⟨263264568459083,205891132094649⟩ 57 t (by decide) (by decide) (by decide +kernel) (by decide +kernel) (q_h12 extra t below)
  exact s0

/-- chain 8 of n-7b0acd8829 (start 243X-1) -/
theorem chain8 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (t : ℕ)
    (below : Below (cost extra) P (b t)) : P (243*x t-1) ↔ P (191919870414598355+150094635296999121*t) := by
  rw [show 243*x t-1=9750539572964+7625597484987*t by unfold x;omega]
  have s0 := stepU inv ⟨6296994786207034162,4924686192529637376⟩ ⟨9750539572964,7625597484987⟩ ⟨191919870414598355,150094635296999121⟩ 51 t (by decide) (by decide) (by decide +kernel) (by decide +kernel) (q_h13 extra t below)
  exact s0

/-- chain 9 of n-7b0acd8829 (start 243X-1) -/
theorem chain9 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (t : ℕ)
    (below : Below (cost extra) P (b t)) : P (243*x t-1) ↔ P (9750539572964+7625597484987*t) := by
  rw [show 243*x t-1=9750539572964+7625597484987*t by unfold x;omega]

/-- chain 10 of n-7b0acd8829 (start 9X-1) -/
theorem chain10 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (t : ℕ)
    (below : Below (cost extra) P (b t)) : P (9*x t-1) ↔ P (361131095294+282429536481*t) := by
  rw [show 9*x t-1=361131095294+282429536481*t by unfold x;omega]

/-- chain 13 of n-7b0acd8829 (start 3X-4) -/
theorem chain13 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (t : ℕ)
    (below : Below (cost extra) P (b t)) : P (3*x t-4) ↔ P (120377031761+94143178827*t) := by
  rw [show 3*x t-4=120377031761+94143178827*t by unfold x;omega]

theorem cyl3 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (13579433505+8796093022208*w))) : Q P (b (13579433505+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain8 inv extra _ below
  have cu := chain2 inv extra _ below
  have el := eval inv ⟨2038200119664745360077547460,1320246374206788549910009479168⟩ ⟨9974636656508540346671,6461081889226673298932241⟩ (endpoint (upper ⟨2038200119664745360077547460,1320246374206788549910009479168⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨2795884937811722030274688,1811037550352247667914964992⟩ ⟨9974636656508540346671,6461081889226673298932241⟩ (endpoint (upper ⟨2795884937811722030274688,1811037550352247667914964992⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 191919870414598355+150094635296999121*(13579433505+8796093022208*w)=2038200119664745360077547460+1320246374206788549910009479168*w by ring] at cl
  rw [show 263264568459943+205891132094649*(13579433505+8796093022208*w)=2795884937811722030274688+1811037550352247667914964992*w by ring] at cu
  change (P (2038200119664745360077547460+1320246374206788549910009479168*w) ↔ P (9974636656508540346671+6461081889226673298932241*w)) ∧ _ at el
  change (P (2795884937811722030274688+1811037550352247667914964992*w) ↔ P (9974636656508540346671+6461081889226673298932241*w)) ∧ _ at eu
  exact (l2.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl31 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (133838517793+8796093022208*w))) : Q P (b (133838517793+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain8 inv extra _ below
  have cu := chain2 inv extra _ below
  have el := eval inv ⟨20088443517023182565878458308,1320246374206788549910009479168⟩ ⟨32769913536926488118504,2153693963075557766310747⟩ (endpoint (upper ⟨20088443517023182565878458308,1320246374206788549910009479168⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨27556163946533858115049600,1811037550352247667914964992⟩ ⟨32769913536926488118504,2153693963075557766310747⟩ (endpoint (upper ⟨27556163946533858115049600,1811037550352247667914964992⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 191919870414598355+150094635296999121*(133838517793+8796093022208*w)=20088443517023182565878458308+1320246374206788549910009479168*w by ring] at cl
  rw [show 263264568459943+205891132094649*(133838517793+8796093022208*w)=27556163946533858115049600+1811037550352247667914964992*w by ring] at cu
  change (P (20088443517023182565878458308+1320246374206788549910009479168*w) ↔ P (32769913536926488118504+2153693963075557766310747*w)) ∧ _ at el
  change (P (27556163946533858115049600+1811037550352247667914964992*w) ↔ P (32769913536926488118504+2153693963075557766310747*w)) ∧ _ at eu
  exact (l2.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl37 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (159608321569+8796093022208*w))) : Q P (b (159608321569+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain9 inv extra _ below
  have cu := chain10 inv extra _ below
  have el := eval inv ⟨1217108815549313285357567,67075464827861024737591296⟩ ⟨2307609163970239610609347430,127173474825648610542883299603⟩ (endpoint (upper ⟨1217108815549313285357567,67075464827861024737591296⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨45078104279604195753983,2484276475105963879170048⟩ ⟨2307609163970239610609347430,127173474825648610542883299603⟩ (endpoint (upper ⟨45078104279604195753983,2484276475105963879170048⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 9750539572964+7625597484987*(159608321569+8796093022208*w)=1217108815549313285357567+67075464827861024737591296*w by ring] at cl
  rw [show 361131095294+282429536481*(159608321569+8796093022208*w)=45078104279604195753983+2484276475105963879170048*w by ring] at cu
  change (P (1217108815549313285357567+67075464827861024737591296*w) ↔ P (2307609163970239610609347430+127173474825648610542883299603*w)) ∧ _ at el
  change (P (45078104279604195753983+2484276475105963879170048*w) ↔ P (2307609163970239610609347430+127173474825648610542883299603*w)) ∧ _ at eu
  exact (l2.trans (cl.trans el.1)).trans (u2.trans (cu.trans eu.1)).symm

theorem cyl95 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (408716424737+8796093022208*w))) : Q P (b (408716424737+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain3 inv extra _ below
  have cu := chain4 inv extra _ below
  have el := eval inv ⟨1038902313519032070831878,22358488275953674912530432⟩ ⟨11119205542559740923971,239299329230617529590083⟩ (endpoint (upper ⟨1038902313519032070831878,22358488275953674912530432⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨28050362465013865912463261,603679183450749222638321664⟩ ⟨11119205542559740923971,239299329230617529590083⟩ (endpoint (upper ⟨28050362465013865912463261,603679183450749222638321664⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 3250179857405+2541865828329*(408716424737+8796093022208*w)=1038902313519032070831878+22358488275953674912530432*w by ring] at cl
  rw [show 87754856152490+68630377364883*(408716424737+8796093022208*w)=28050362465013865912463261+603679183450749222638321664*w by ring] at cu
  change (P (1038902313519032070831878+22358488275953674912530432*w) ↔ P (11119205542559740923971+239299329230617529590083*w)) ∧ _ at el
  change (P (28050362465013865912463261+603679183450749222638321664*w) ↔ P (11119205542559740923971+239299329230617529590083*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl139 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (597694985761+8796093022208*w))) : Q P (b (597694985761+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain1 inv extra _ below
  have cu := chain2 inv extra _ below
  have el := eval inv ⟨41020032421963556242587431,603679183450749222638321664⟩ ⟨146343618620989104701297,2153693963075557766310747⟩ (endpoint (upper ⟨41020032421963556242587431,603679183450749222638321664⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨123060097265890668727752832,1811037550352247667914964992⟩ ⟨146343618620989104701297,2153693963075557766310747⟩ (endpoint (upper ⟨123060097265890668727752832,1811037550352247667914964992⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 87754856156468+68630377364883*(597694985761+8796093022208*w)=41020032421963556242587431+603679183450749222638321664*w by ring] at cl
  rw [show 263264568459943+205891132094649*(597694985761+8796093022208*w)=123060097265890668727752832+1811037550352247667914964992*w by ring] at cu
  change (P (41020032421963556242587431+603679183450749222638321664*w) ↔ P (146343618620989104701297+2153693963075557766310747*w)) ∧ _ at el
  change (P (123060097265890668727752832+1811037550352247667914964992*w) ↔ P (146343618620989104701297+2153693963075557766310747*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl143 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (614874854945+8796093022208*w))) : Q P (b (614874854945+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain3 inv extra _ below
  have cu := chain4 inv extra _ below
  have el := eval inv ⟨1562929382486696326594310,22358488275953674912530432⟩ ⟨1858642619044704363749,26588814358957503287787⟩ (endpoint (upper ⟨1562929382486696326594310,22358488275953674912530432⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨42199093327140800818048925,603679183450749222638321664⟩ ⟨1858642619044704363749,26588814358957503287787⟩ (endpoint (upper ⟨42199093327140800818048925,603679183450749222638321664⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 3250179857405+2541865828329*(614874854945+8796093022208*w)=1562929382486696326594310+22358488275953674912530432*w by ring] at cl
  rw [show 87754856152490+68630377364883*(614874854945+8796093022208*w)=42199093327140800818048925+603679183450749222638321664*w by ring] at cu
  change (P (1562929382486696326594310+22358488275953674912530432*w) ↔ P (1858642619044704363749+26588814358957503287787*w)) ∧ _ at el
  change (P (42199093327140800818048925+603679183450749222638321664*w) ↔ P (1858642619044704363749+26588814358957503287787*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl167 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (717954070049+8796093022208*w))) : Q P (b (717954070049+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain3 inv extra _ below
  have cu := chain4 inv extra _ below
  have el := eval inv ⟨1824942916970528454475526,22358488275953674912530432⟩ ⟨2170230287313737605403,26588814358957503287787⟩ (endpoint (upper ⟨1824942916970528454475526,22358488275953674912530432⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨49273458758204268270841757,603679183450749222638321664⟩ ⟨2170230287313737605403,26588814358957503287787⟩ (endpoint (upper ⟨49273458758204268270841757,603679183450749222638321664⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 3250179857405+2541865828329*(717954070049+8796093022208*w)=1824942916970528454475526+22358488275953674912530432*w by ring] at cl
  rw [show 87754856152490+68630377364883*(717954070049+8796093022208*w)=49273458758204268270841757+603679183450749222638321664*w by ring] at cu
  change (P (1824942916970528454475526+22358488275953674912530432*w) ↔ P (2170230287313737605403+26588814358957503287787*w)) ∧ _ at el
  change (P (49273458758204268270841757+603679183450749222638321664*w) ↔ P (2170230287313737605403+26588814358957503287787*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl209 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (898342696481+8796093022208*w))) : Q P (b (898342696481+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain1 inv extra _ below
  have cu := chain2 inv extra _ below
  have el := eval inv ⟨61653598262565336313233191,603679183450749222638321664⟩ ⟨1979605847245933872377966,19383245667680019896796723⟩ (endpoint (upper ⟨61653598262565336313233191,603679183450749222638321664⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨184960794787696008939690112,1811037550352247667914964992⟩ ⟨1979605847245933872377966,19383245667680019896796723⟩ (endpoint (upper ⟨184960794787696008939690112,1811037550352247667914964992⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 87754856156468+68630377364883*(898342696481+8796093022208*w)=61653598262565336313233191+603679183450749222638321664*w by ring] at cl
  rw [show 263264568459943+205891132094649*(898342696481+8796093022208*w)=184960794787696008939690112+1811037550352247667914964992*w by ring] at cu
  change (P (61653598262565336313233191+603679183450749222638321664*w) ↔ P (1979605847245933872377966+19383245667680019896796723*w)) ∧ _ at el
  change (P (184960794787696008939690112+1811037550352247667914964992*w) ↔ P (1979605847245933872377966+19383245667680019896796723*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl257 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (1104501126689+8796093022208*w))) : Q P (b (1104501126689+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain6 inv extra _ below
  have cu := chain4 inv extra _ below
  have el := eval inv ⟨8422481013854696802090254,67075464827861024737591296⟩ ⟨1112894681107537420535,8862938119652501095929⟩ (endpoint (upper ⟨8422481013854696802090254,67075464827861024737591296⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨75802329124692271218814877,603679183450749222638321664⟩ ⟨1112894681107537420535,8862938119652501095929⟩ (endpoint (upper ⟨75802329124692271218814877,603679183450749222638321664⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 9750539572211+7625597484987*(1104501126689+8796093022208*w)=8422481013854696802090254+67075464827861024737591296*w by ring] at cl
  rw [show 87754856152490+68630377364883*(1104501126689+8796093022208*w)=75802329124692271218814877+603679183450749222638321664*w by ring] at cu
  change (P (8422481013854696802090254+67075464827861024737591296*w) ↔ P (1112894681107537420535+8862938119652501095929*w)) ∧ _ at el
  change (P (75802329124692271218814877+603679183450749222638321664*w) ↔ P (1112894681107537420535+8862938119652501095929*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl365 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (1568357594657+8796093022208*w))) : Q P (b (1568357594657+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain6 inv extra _ below
  have cu := chain4 inv extra _ below
  have el := eval inv ⟨11959663729386430528486670,67075464827861024737591296⟩ ⟨1580276183511087283016,8862938119652501095929⟩ (endpoint (upper ⟨11959663729386430528486670,67075464827861024737591296⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨107636973564477874756382621,603679183450749222638321664⟩ ⟨1580276183511087283016,8862938119652501095929⟩ (endpoint (upper ⟨107636973564477874756382621,603679183450749222638321664⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 9750539572211+7625597484987*(1568357594657+8796093022208*w)=11959663729386430528486670+67075464827861024737591296*w by ring] at cl
  rw [show 87754856152490+68630377364883*(1568357594657+8796093022208*w)=107636973564477874756382621+603679183450749222638321664*w by ring] at cu
  change (P (11959663729386430528486670+67075464827861024737591296*w) ↔ P (1580276183511087283016+8862938119652501095929*w)) ∧ _ at el
  change (P (107636973564477874756382621+603679183450749222638321664*w) ↔ P (1580276183511087283016+8862938119652501095929*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl367 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (1576947529249+8796093022208*w))) : Q P (b (1576947529249+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain3 inv extra _ below
  have cu := chain2 inv extra _ below
  have el := eval inv ⟨4008389037669129520152326,22358488275953674912530432⟩ ⟨42901147706001131572652,239299329230617529590083⟩ (endpoint (upper ⟨4008389037669129520152326,22358488275953674912530432⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨324679512051199491132348544,1811037550352247667914964992⟩ ⟨42901147706001131572652,239299329230617529590083⟩ (endpoint (upper ⟨324679512051199491132348544,1811037550352247667914964992⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 3250179857405+2541865828329*(1576947529249+8796093022208*w)=4008389037669129520152326+22358488275953674912530432*w by ring] at cl
  rw [show 263264568459943+205891132094649*(1576947529249+8796093022208*w)=324679512051199491132348544+1811037550352247667914964992*w by ring] at cu
  change (P (4008389037669129520152326+22358488275953674912530432*w) ↔ P (42901147706001131572652+239299329230617529590083*w)) ∧ _ at el
  change (P (324679512051199491132348544+1811037550352247667914964992*w) ↔ P (42901147706001131572652+239299329230617529590083*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl393 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (1688616678945+8796093022208*w))) : Q P (b (1688616678945+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain6 inv extra _ below
  have cu := chain7 inv extra _ below
  have el := eval inv ⟨12876711100079842976070926,67075464827861024737591296⟩ ⟨45939127471624205678774,239299329230617529590083⟩ (endpoint (upper ⟨12876711100079842976070926,67075464827861024737591296⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨347671199702155760353924388,1811037550352247667914964992⟩ ⟨45939127471624205678774,239299329230617529590083⟩ (endpoint (upper ⟨347671199702155760353924388,1811037550352247667914964992⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 9750539572211+7625597484987*(1688616678945+8796093022208*w)=12876711100079842976070926+67075464827861024737591296*w by ring] at cl
  rw [show 263264568459083+205891132094649*(1688616678945+8796093022208*w)=347671199702155760353924388+1811037550352247667914964992*w by ring] at cu
  change (P (12876711100079842976070926+67075464827861024737591296*w) ↔ P (45939127471624205678774+239299329230617529590083*w)) ∧ _ at el
  change (P (347671199702155760353924388+1811037550352247667914964992*w) ↔ P (45939127471624205678774+239299329230617529590083*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl513 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (2204012754465+8796093022208*w))) : Q P (b (2204012754465+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain1 inv extra _ below
  have cu := chain2 inv extra _ below
  have el := eval inv ⟨151262227056035924048609063,603679183450749222638321664⟩ ⟨539645152893576313978748,2153693963075557766310747⟩ (endpoint (upper ⟨151262227056035924048609063,603679183450749222638321664⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨453786681168107772145817728,1811037550352247667914964992⟩ ⟨539645152893576313978748,2153693963075557766310747⟩ (endpoint (upper ⟨453786681168107772145817728,1811037550352247667914964992⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 87754856156468+68630377364883*(2204012754465+8796093022208*w)=151262227056035924048609063+603679183450749222638321664*w by ring] at cl
  rw [show 263264568459943+205891132094649*(2204012754465+8796093022208*w)=453786681168107772145817728+1811037550352247667914964992*w by ring] at cu
  change (P (151262227056035924048609063+603679183450749222638321664*w) ↔ P (539645152893576313978748+2153693963075557766310747*w)) ∧ _ at el
  change (P (453786681168107772145817728+1811037550352247667914964992*w) ↔ P (539645152893576313978748+2153693963075557766310747*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl535 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (2298502034977+8796093022208*w))) : Q P (b (2298502034977+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain9 inv extra _ below
  have cu := chain10 inv extra _ below
  have el := eval inv ⟨17527451337167863245963263,67075464827861024737591296⟩ ⟨299084651503347914529274629218,1144561273430837494885949696427⟩ (endpoint (upper ⟨17527451337167863245963263,67075464827861024737591296⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨649164864339550490591231,2484276475105963879170048⟩ ⟨299084651503347914529274629218,1144561273430837494885949696427⟩ (endpoint (upper ⟨649164864339550490591231,2484276475105963879170048⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 9750539572964+7625597484987*(2298502034977+8796093022208*w)=17527451337167863245963263+67075464827861024737591296*w by ring] at cl
  rw [show 361131095294+282429536481*(2298502034977+8796093022208*w)=649164864339550490591231+2484276475105963879170048*w by ring] at cu
  change (P (17527451337167863245963263+67075464827861024737591296*w) ↔ P (299084651503347914529274629218+1144561273430837494885949696427*w)) ∧ _ at el
  change (P (649164864339550490591231+2484276475105963879170048*w) ↔ P (299084651503347914529274629218+1144561273430837494885949696427*w)) ∧ _ at eu
  exact (l2.trans (cl.trans el.1)).trans (u2.trans (cu.trans eu.1)).symm

theorem cyl569 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (2444530923041+8796093022208*w))) : Q P (b (2444530923041+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain3 inv extra _ below
  have cu := chain4 inv extra _ below
  have el := eval inv ⟨6213669619574716596485894,22358488275953674912530432⟩ ⟨7389323730820044403103,26588814358957503287787⟩ (endpoint (upper ⟨6213669619574716596485894,22358488275953674912530432⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨167769079728517348105121693,603679183450749222638321664⟩ ⟨7389323730820044403103,26588814358957503287787⟩ (endpoint (upper ⟨167769079728517348105121693,603679183450749222638321664⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 3250179857405+2541865828329*(2444530923041+8796093022208*w)=6213669619574716596485894+22358488275953674912530432*w by ring] at cl
  rw [show 87754856152490+68630377364883*(2444530923041+8796093022208*w)=167769079728517348105121693+603679183450749222638321664*w by ring] at cu
  change (P (6213669619574716596485894+22358488275953674912530432*w) ↔ P (7389323730820044403103+26588814358957503287787*w)) ∧ _ at el
  change (P (167769079728517348105121693+603679183450749222638321664*w) ↔ P (7389323730820044403103+26588814358957503287787*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl665 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (2856847783457+8796093022208*w))) : Q P (b (2856847783457+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain1 inv extra _ below
  have cu := chain2 inv extra _ below
  have el := eval inv ⟨196066541452771217916296999,603679183450749222638321664⟩ ⟨699489626715590366947124,2153693963075557766310747⟩ (endpoint (upper ⟨196066541452771217916296999,603679183450749222638321664⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨588199624358313653748881536,1811037550352247667914964992⟩ ⟨699489626715590366947124,2153693963075557766310747⟩ (endpoint (upper ⟨588199624358313653748881536,1811037550352247667914964992⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 87754856156468+68630377364883*(2856847783457+8796093022208*w)=196066541452771217916296999+603679183450749222638321664*w by ring] at cl
  rw [show 263264568459943+205891132094649*(2856847783457+8796093022208*w)=588199624358313653748881536+1811037550352247667914964992*w by ring] at cu
  change (P (196066541452771217916296999+603679183450749222638321664*w) ↔ P (699489626715590366947124+2153693963075557766310747*w)) ∧ _ at el
  change (P (588199624358313653748881536+1811037550352247667914964992*w) ↔ P (699489626715590366947124+2153693963075557766310747*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl701 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (3011466606113+8796093022208*w))) : Q P (b (3011466606113+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain3 inv extra _ below
  have cu := chain2 inv extra _ below
  have el := eval inv ⟨7654744059235793299832582,22358488275953674912530432⟩ ⟨81927503156697545089784,239299329230617529590083⟩ (endpoint (upper ⟨7654744059235793299832582,22358488275953674912530432⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨620034268798099257286449280,1811037550352247667914964992⟩ ⟨81927503156697545089784,239299329230617529590083⟩ (endpoint (upper ⟨620034268798099257286449280,1811037550352247667914964992⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 3250179857405+2541865828329*(3011466606113+8796093022208*w)=7654744059235793299832582+22358488275953674912530432*w by ring] at cl
  rw [show 263264568459943+205891132094649*(3011466606113+8796093022208*w)=620034268798099257286449280+1811037550352247667914964992*w by ring] at cu
  change (P (7654744059235793299832582+22358488275953674912530432*w) ↔ P (81927503156697545089784+239299329230617529590083*w)) ∧ _ at el
  change (P (620034268798099257286449280+1811037550352247667914964992*w) ↔ P (81927503156697545089784+239299329230617529590083*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl811 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (3483913008673+8796093022208*w))) : Q P (b (3483913008673+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain3 inv extra _ below
  have cu := chain4 inv extra _ below
  have el := eval inv ⟨8855639425620023885954822,22358488275953674912530432⟩ ⟨284341483418385498924008,717897987691852588770249⟩ (endpoint (upper ⟨8855639425620023885954822,22358488275953674912530432⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨239102264491740644920782749,603679183450749222638321664⟩ ⟨284341483418385498924008,717897987691852588770249⟩ (endpoint (upper ⟨239102264491740644920782749,603679183450749222638321664⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 3250179857405+2541865828329*(3483913008673+8796093022208*w)=8855639425620023885954822+22358488275953674912530432*w by ring] at cl
  rw [show 87754856152490+68630377364883*(3483913008673+8796093022208*w)=239102264491740644920782749+603679183450749222638321664*w by ring] at cu
  change (P (8855639425620023885954822+22358488275953674912530432*w) ↔ P (284341483418385498924008+717897987691852588770249*w)) ∧ _ at el
  change (P (239102264491740644920782749+603679183450749222638321664*w) ↔ P (284341483418385498924008+717897987691852588770249*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl847 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (3638531831329+8796093022208*w))) : Q P (b (3638531831329+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain3 inv extra _ below
  have cu := chain4 inv extra _ below
  have el := eval inv ⟨9248659727345772077776646,22358488275953674912530432⟩ ⟨32995642664809038356777,79766443076872509863361⟩ (endpoint (upper ⟨9248659727345772077776646,22358488275953674912530432⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨249713812638335846099971997,603679183450749222638321664⟩ ⟨32995642664809038356777,79766443076872509863361⟩ (endpoint (upper ⟨249713812638335846099971997,603679183450749222638321664⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 3250179857405+2541865828329*(3638531831329+8796093022208*w)=9248659727345772077776646+22358488275953674912530432*w by ring] at cl
  rw [show 87754856152490+68630377364883*(3638531831329+8796093022208*w)=249713812638335846099971997+603679183450749222638321664*w by ring] at cu
  change (P (9248659727345772077776646+22358488275953674912530432*w) ↔ P (32995642664809038356777+79766443076872509863361*w)) ∧ _ at el
  change (P (249713812638335846099971997+603679183450749222638321664*w) ↔ P (32995642664809038356777+79766443076872509863361*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl1027 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (4411625944609+8796093022208*w))) : Q P (b (4411625944609+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain3 inv extra _ below
  have cu := chain4 inv extra _ below
  have el := eval inv ⟨11213761235974513036885766,22358488275953674912530432⟩ ⟨4445151688984698477110,8862938119652501095929⟩ (endpoint (upper ⟨11213761235974513036885766,22358488275953674912530432⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨302771553371311851995918237,603679183450749222638321664⟩ ⟨4445151688984698477110,8862938119652501095929⟩ (endpoint (upper ⟨302771553371311851995918237,603679183450749222638321664⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 3250179857405+2541865828329*(4411625944609+8796093022208*w)=11213761235974513036885766+22358488275953674912530432*w by ring] at cl
  rw [show 87754856152490+68630377364883*(4411625944609+8796093022208*w)=302771553371311851995918237+603679183450749222638321664*w by ring] at cu
  change (P (11213761235974513036885766+22358488275953674912530432*w) ↔ P (4445151688984698477110+8862938119652501095929*w)) ∧ _ at el
  change (P (302771553371311851995918237+603679183450749222638321664*w) ↔ P (4445151688984698477110+8862938119652501095929*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl1093 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (4695093786145+8796093022208*w))) : Q P (b (4695093786145+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain3 inv extra _ below
  have cu := chain2 inv extra _ below
  have el := eval inv ⟨11934298455805051388559110,22358488275953674912530432⟩ ⟨127730890392245431612886,239299329230617529590083⟩ (endpoint (upper ⟨11934298455805051388559110,22358488275953674912530432⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨966678174920209162473298048,1811037550352247667914964992⟩ ⟨127730890392245431612886,239299329230617529590083⟩ (endpoint (upper ⟨966678174920209162473298048,1811037550352247667914964992⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 3250179857405+2541865828329*(4695093786145+8796093022208*w)=11934298455805051388559110+22358488275953674912530432*w by ring] at cl
  rw [show 263264568459943+205891132094649*(4695093786145+8796093022208*w)=966678174920209162473298048+1811037550352247667914964992*w by ring] at cu
  change (P (11934298455805051388559110+22358488275953674912530432*w) ↔ P (127730890392245431612886+239299329230617529590083*w)) ∧ _ at el
  change (P (966678174920209162473298048+1811037550352247667914964992*w) ↔ P (127730890392245431612886+239299329230617529590083*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl1137 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (4884072347169+8796093022208*w))) : Q P (b (4884072347169+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain8 inv extra _ below
  have cu := chain13 inv extra _ below
  have el := eval inv ⟨733073057712681452195014436804,1320246374206788549910009479168⟩ ⟨32287917121240328664341933,58149737003040059690390169⟩ (endpoint (upper ⟨733073057712681452195014436804,1320246374206788549910009479168⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨459802096383657171222524,828092158368654626390016⟩ ⟨32287917121240328664341933,58149737003040059690390169⟩ (endpoint (upper ⟨459802096383657171222524,828092158368654626390016⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 191919870414598355+150094635296999121*(4884072347169+8796093022208*w)=733073057712681452195014436804+1320246374206788549910009479168*w by ring] at cl
  rw [show 120377031761+94143178827*(4884072347169+8796093022208*w)=459802096383657171222524+828092158368654626390016*w by ring] at cu
  change (P (733073057712681452195014436804+1320246374206788549910009479168*w) ↔ P (32287917121240328664341933+58149737003040059690390169*w)) ∧ _ at el
  change (P (459802096383657171222524+828092158368654626390016*w) ↔ P (32287917121240328664341933+58149737003040059690390169*w)) ∧ _ at eu
  exact (l2.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl1237 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (5313569076769+8796093022208*w))) : Q P (b (5313569076769+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain3 inv extra _ below
  have cu := chain2 inv extra _ below
  have el := eval inv ⟨13506379662708044155846406,22358488275953674912530432⟩ ⟨433669873436319679986566,717897987691852588770249⟩ (endpoint (upper ⟨13506379662708044155846406,22358488275953674912530432⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨1094016752679351576623569024,1811037550352247667914964992⟩ ⟨433669873436319679986566,717897987691852588770249⟩ (endpoint (upper ⟨1094016752679351576623569024,1811037550352247667914964992⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 3250179857405+2541865828329*(5313569076769+8796093022208*w)=13506379662708044155846406+22358488275953674912530432*w by ring] at cl
  rw [show 263264568459943+205891132094649*(5313569076769+8796093022208*w)=1094016752679351576623569024+1811037550352247667914964992*w by ring] at cu
  change (P (13506379662708044155846406+22358488275953674912530432*w) ↔ P (433669873436319679986566+717897987691852588770249*w)) ∧ _ at el
  change (P (1094016752679351576623569024+1811037550352247667914964992*w) ↔ P (433669873436319679986566+717897987691852588770249*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl1317 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (5657166460449+8796093022208*w))) : Q P (b (5657166460449+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain6 inv extra _ below
  have cu := chain7 inv extra _ below
  have el := eval inv ⟨43139274332962453746351374,67075464827861024737591296⟩ ⟨461712763580532671735399,717897987691852588770249⟩ (endpoint (upper ⟨43139274332962453746351374,67075464827861024737591296⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨1164760406989986251151496484,1811037550352247667914964992⟩ ⟨461712763580532671735399,717897987691852588770249⟩ (endpoint (upper ⟨1164760406989986251151496484,1811037550352247667914964992⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 9750539572211+7625597484987*(5657166460449+8796093022208*w)=43139274332962453746351374+67075464827861024737591296*w by ring] at cl
  rw [show 263264568459083+205891132094649*(5657166460449+8796093022208*w)=1164760406989986251151496484+1811037550352247667914964992*w by ring] at cu
  change (P (43139274332962453746351374+67075464827861024737591296*w) ↔ P (461712763580532671735399+717897987691852588770249*w)) ∧ _ at el
  change (P (1164760406989986251151496484+1811037550352247667914964992*w) ↔ P (461712763580532671735399+717897987691852588770249*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl1357 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (5828965152289+8796093022208*w))) : Q P (b (5828965152289+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain9 inv extra _ below
  have cu := chain10 inv extra _ below
  have el := eval inv ⟨44449342005381614385758207,67075464827861024737591296⟩ ⟨84274887860189070624577099127,127173474825648610542883299603⟩ (endpoint (upper ⟨44449342005381614385758207,67075464827861024737591296⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨1646271926125244977250303,2484276475105963879170048⟩ ⟨84274887860189070624577099127,127173474825648610542883299603⟩ (endpoint (upper ⟨1646271926125244977250303,2484276475105963879170048⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 9750539572964+7625597484987*(5828965152289+8796093022208*w)=44449342005381614385758207+67075464827861024737591296*w by ring] at cl
  rw [show 361131095294+282429536481*(5828965152289+8796093022208*w)=1646271926125244977250303+2484276475105963879170048*w by ring] at cu
  change (P (44449342005381614385758207+67075464827861024737591296*w) ↔ P (84274887860189070624577099127+127173474825648610542883299603*w)) ∧ _ at el
  change (P (1646271926125244977250303+2484276475105963879170048*w) ↔ P (84274887860189070624577099127+127173474825648610542883299603*w)) ∧ _ at eu
  exact (l2.trans (cl.trans el.1)).trans (u2.trans (cu.trans eu.1)).symm

theorem cyl1391 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (5974994040353+8796093022208*w))) : Q P (b (5974994040353+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain6 inv extra _ below
  have cu := chain2 inv extra _ below
  have el := eval inv ⟨45562899526937900929252622,67075464827861024737591296⟩ ⟨54183604107103298789231,79766443076872509863361⟩ (endpoint (upper ⟨45562899526937900929252622,67075464827861024737591296⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨1230198287227323325089831040,1811037550352247667914964992⟩ ⟨54183604107103298789231,79766443076872509863361⟩ (endpoint (upper ⟨1230198287227323325089831040,1811037550352247667914964992⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 9750539572211+7625597484987*(5974994040353+8796093022208*w)=45562899526937900929252622+67075464827861024737591296*w by ring] at cl
  rw [show 263264568459943+205891132094649*(5974994040353+8796093022208*w)=1230198287227323325089831040+1811037550352247667914964992*w by ring] at cu
  change (P (45562899526937900929252622+67075464827861024737591296*w) ↔ P (54183604107103298789231+79766443076872509863361*w)) ∧ _ at el
  change (P (1230198287227323325089831040+1811037550352247667914964992*w) ↔ P (54183604107103298789231+79766443076872509863361*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl1415 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (6078073255457+8796093022208*w))) : Q P (b (6078073255457+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain6 inv extra _ below
  have cu := chain7 inv extra _ below
  have el := eval inv ⟨46348940130389397312896270,67075464827861024737591296⟩ ⟨165355101335731195542575,239299329230617529590083⟩ (endpoint (upper ⟨46348940130389397312896270,67075464827861024737591296⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨1251421383520513727448208676,1811037550352247667914964992⟩ ⟨165355101335731195542575,239299329230617529590083⟩ (endpoint (upper ⟨1251421383520513727448208676,1811037550352247667914964992⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 9750539572211+7625597484987*(6078073255457+8796093022208*w)=46348940130389397312896270+67075464827861024737591296*w by ring] at cl
  rw [show 263264568459083+205891132094649*(6078073255457+8796093022208*w)=1251421383520513727448208676+1811037550352247667914964992*w by ring] at cu
  change (P (46348940130389397312896270+67075464827861024737591296*w) ↔ P (165355101335731195542575+239299329230617529590083*w)) ∧ _ at el
  change (P (1251421383520513727448208676+1811037550352247667914964992*w) ↔ P (165355101335731195542575+239299329230617529590083*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl1481 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (6361541096993+8796093022208*w))) : Q P (b (6361541096993+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain3 inv extra _ below
  have cu := chain4 inv extra _ below
  have el := eval inv ⟨16170183929960337455972102,22358488275953674912530432⟩ ⟨19229655125043307585946,26588814358957503287787⟩ (endpoint (upper ⟨16170183929960337455972102,22358488275953674912530432⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨436594966108929111311249309,603679183450749222638321664⟩ ⟨19229655125043307585946,26588814358957503287787⟩ (endpoint (upper ⟨436594966108929111311249309,603679183450749222638321664⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 3250179857405+2541865828329*(6361541096993+8796093022208*w)=16170183929960337455972102+22358488275953674912530432*w by ring] at cl
  rw [show 87754856152490+68630377364883*(6361541096993+8796093022208*w)=436594966108929111311249309+603679183450749222638321664*w by ring] at cu
  change (P (16170183929960337455972102+22358488275953674912530432*w) ↔ P (19229655125043307585946+26588814358957503287787*w)) ∧ _ at el
  change (P (436594966108929111311249309+603679183450749222638321664*w) ↔ P (19229655125043307585946+26588814358957503287787*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl1497 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (6430260573729+8796093022208*w))) : Q P (b (6430260573729+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain6 inv extra _ below
  have cu := chain7 inv extra _ below
  have el := eval inv ⟨49034578858848676623678734,67075464827861024737591296⟩ ⟨174936422135003967723428,239299329230617529590083⟩ (endpoint (upper ⟨49034578858848676623678734,67075464827861024737591296⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨1323933629188914268839335204,1811037550352247667914964992⟩ ⟨174936422135003967723428,239299329230617529590083⟩ (endpoint (upper ⟨1323933629188914268839335204,1811037550352247667914964992⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 9750539572211+7625597484987*(6430260573729+8796093022208*w)=49034578858848676623678734+67075464827861024737591296*w by ring] at cl
  rw [show 263264568459083+205891132094649*(6430260573729+8796093022208*w)=1323933629188914268839335204+1811037550352247667914964992*w by ring] at cu
  change (P (49034578858848676623678734+67075464827861024737591296*w) ↔ P (174936422135003967723428+239299329230617529590083*w)) ∧ _ at el
  change (P (1323933629188914268839335204+1811037550352247667914964992*w) ↔ P (174936422135003967723428+239299329230617529590083*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl1531 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (6576289461793+8796093022208*w))) : Q P (b (6576289461793+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain1 inv extra _ below
  have cu := chain2 inv extra _ below
  have el := eval inv ⟨451333227423644668504571687,603679183450749222638321664⟩ ⟨4830547452446721821971898,6461081889226673298932241⟩ (endpoint (upper ⟨451333227423644668504571687,603679183450749222638321664⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨1353999682270934005513705600,1811037550352247667914964992⟩ ⟨4830547452446721821971898,6461081889226673298932241⟩ (endpoint (upper ⟨1353999682270934005513705600,1811037550352247667914964992⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 87754856156468+68630377364883*(6576289461793+8796093022208*w)=451333227423644668504571687+603679183450749222638321664*w by ring] at cl
  rw [show 263264568459943+205891132094649*(6576289461793+8796093022208*w)=1353999682270934005513705600+1811037550352247667914964992*w by ring] at cu
  change (P (451333227423644668504571687+603679183450749222638321664*w) ↔ P (4830547452446721821971898+6461081889226673298932241*w)) ∧ _ at el
  change (P (1353999682270934005513705600+1811037550352247667914964992*w) ↔ P (4830547452446721821971898+6461081889226673298932241*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl1549 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (6653598873121+8796093022208*w))) : Q P (b (6653598873121+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain9 inv extra _ below
  have cu := chain10 inv extra _ below
  have el := eval inv ⟨50737666832993585454907391,67075464827861024737591296⟩ ⟨288592203375280883588917225394,381520424476945831628649898809⟩ (endpoint (upper ⟨50737666832993585454907391,67075464827861024737591296⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨1879172845666429090922495,2484276475105963879170048⟩ ⟨288592203375280883588917225394,381520424476945831628649898809⟩ (endpoint (upper ⟨1879172845666429090922495,2484276475105963879170048⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 9750539572964+7625597484987*(6653598873121+8796093022208*w)=50737666832993585454907391+67075464827861024737591296*w by ring] at cl
  rw [show 361131095294+282429536481*(6653598873121+8796093022208*w)=1879172845666429090922495+2484276475105963879170048*w by ring] at cu
  change (P (50737666832993585454907391+67075464827861024737591296*w) ↔ P (288592203375280883588917225394+381520424476945831628649898809*w)) ∧ _ at el
  change (P (1879172845666429090922495+2484276475105963879170048*w) ↔ P (288592203375280883588917225394+381520424476945831628649898809*w)) ∧ _ at eu
  exact (l2.trans (cl.trans el.1)).trans (u2.trans (cu.trans eu.1)).symm

theorem cyl1625 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (6980016387617+8796093022208*w))) : Q P (b (6980016387617+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain3 inv extra _ below
  have cu := chain2 inv extra _ below
  have el := eval inv ⟨17742265136863330223259398,22358488275953674912530432⟩ ⟨569677890635752689968429,717897987691852588770249⟩ (endpoint (upper ⟨17742265136863330223259398,22358488275953674912530432⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨1437123476085929748084021376,1811037550352247667914964992⟩ ⟨569677890635752689968429,717897987691852588770249⟩ (endpoint (upper ⟨1437123476085929748084021376,1811037550352247667914964992⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 3250179857405+2541865828329*(6980016387617+8796093022208*w)=17742265136863330223259398+22358488275953674912530432*w by ring] at cl
  rw [show 263264568459943+205891132094649*(6980016387617+8796093022208*w)=1437123476085929748084021376+1811037550352247667914964992*w by ring] at cu
  change (P (17742265136863330223259398+22358488275953674912530432*w) ↔ P (569677890635752689968429+717897987691852588770249*w)) ∧ _ at el
  change (P (1437123476085929748084021376+1811037550352247667914964992*w) ↔ P (569677890635752689968429+717897987691852588770249*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl1673 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (7186174817825+8796093022208*w))) : Q P (b (7186174817825+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain8 inv extra _ below
  have cu := chain13 inv extra _ below
  have el := eval inv ⟨1078606288462114392991774730180,1320246374206788549910009479168⟩ ⟨15835597867501573095478745,19383245667680019896796723⟩ (endpoint (upper ⟨1078606288462114392991774730180,1320246374206788549910009479168⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨676529340956703499223036,828092158368654626390016⟩ ⟨15835597867501573095478745,19383245667680019896796723⟩ (endpoint (upper ⟨676529340956703499223036,828092158368654626390016⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 191919870414598355+150094635296999121*(7186174817825+8796093022208*w)=1078606288462114392991774730180+1320246374206788549910009479168*w by ring] at cl
  rw [show 120377031761+94143178827*(7186174817825+8796093022208*w)=676529340956703499223036+828092158368654626390016*w by ring] at cu
  change (P (1078606288462114392991774730180+1320246374206788549910009479168*w) ↔ P (15835597867501573095478745+19383245667680019896796723*w)) ∧ _ at el
  change (P (676529340956703499223036+828092158368654626390016*w) ↔ P (15835597867501573095478745+19383245667680019896796723*w)) ∧ _ at eu
  exact (l2.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl1827 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (7847599781409+8796093022208*w))) : Q P (b (7847599781409+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain1 inv extra _ below
  have cu := chain2 inv extra _ below
  have el := eval inv ⟨538583734406760767089016615,603679183450749222638321664⟩ ⟨5764375694249014447208198,6461081889226673298932241⟩ (endpoint (upper ⟨538583734406760767089016615,603679183450749222638321664⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨1615751203220282301267040384,1811037550352247667914964992⟩ ⟨5764375694249014447208198,6461081889226673298932241⟩ (endpoint (upper ⟨1615751203220282301267040384,1811037550352247667914964992⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 87754856156468+68630377364883*(7847599781409+8796093022208*w)=538583734406760767089016615+603679183450749222638321664*w by ring] at cl
  rw [show 263264568459943+205891132094649*(7847599781409+8796093022208*w)=1615751203220282301267040384+1811037550352247667914964992*w by ring] at cu
  change (P (538583734406760767089016615+603679183450749222638321664*w) ↔ P (5764375694249014447208198+6461081889226673298932241*w)) ∧ _ at el
  change (P (1615751203220282301267040384+1811037550352247667914964992*w) ↔ P (5764375694249014447208198+6461081889226673298932241*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl1851 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (7950678996513+8796093022208*w))) : Q P (b (7950678996513+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain8 inv extra _ below
  have cu := chain2 inv extra _ below
  have el := eval inv ⟨1193354264345321600942937663428,1320246374206788549910009479168⟩ ⟨1946697165879463174976687,2153693963075557766310747⟩ (endpoint (upper ⟨1193354264345321600942937663428,1320246374206788549910009479168⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨1636974299513472703625418880,1811037550352247667914964992⟩ ⟨1946697165879463174976687,2153693963075557766310747⟩ (endpoint (upper ⟨1636974299513472703625418880,1811037550352247667914964992⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 191919870414598355+150094635296999121*(7950678996513+8796093022208*w)=1193354264345321600942937663428+1320246374206788549910009479168*w by ring] at cl
  rw [show 263264568459943+205891132094649*(7950678996513+8796093022208*w)=1636974299513472703625418880+1811037550352247667914964992*w by ring] at cu
  change (P (1193354264345321600942937663428+1320246374206788549910009479168*w) ↔ P (1946697165879463174976687+2153693963075557766310747*w)) ∧ _ at el
  change (P (1636974299513472703625418880+1811037550352247667914964992*w) ↔ P (1946697165879463174976687+2153693963075557766310747*w)) ∧ _ at eu
  exact (l2.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl1871 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (8036578342433+8796093022208*w))) : Q P (b (8036578342433+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain9 inv extra _ below
  have cu := chain10 inv extra _ below
  have el := eval inv ⟨61283711595967828602126335,67075464827861024737591296⟩ ⟨348577348239331937194593625499,381520424476945831628649898809⟩ (endpoint (upper ⟨61283711595967828602126335,67075464827861024737591296⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨2269767096146956614893567,2484276475105963879170048⟩ ⟨348577348239331937194593625499,381520424476945831628649898809⟩ (endpoint (upper ⟨2269767096146956614893567,2484276475105963879170048⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 9750539572964+7625597484987*(8036578342433+8796093022208*w)=61283711595967828602126335+67075464827861024737591296*w by ring] at cl
  rw [show 361131095294+282429536481*(8036578342433+8796093022208*w)=2269767096146956614893567+2484276475105963879170048*w by ring] at cu
  change (P (61283711595967828602126335+67075464827861024737591296*w) ↔ P (348577348239331937194593625499+381520424476945831628649898809*w)) ∧ _ at el
  change (P (2269767096146956614893567+2484276475105963879170048*w) ↔ P (348577348239331937194593625499+381520424476945831628649898809*w)) ∧ _ at eu
  exact (l2.trans (cl.trans el.1)).trans (u2.trans (cu.trans eu.1)).symm

theorem cyl1925 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (8268506576417+8796093022208*w))) : Q P (b (8268506576417+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain6 inv extra _ below
  have cu := chain2 inv extra _ below
  have el := eval inv ⟨63052302953733695465323790,67075464827861024737591296⟩ ⟨74982080964061267669619,79766443076872509863361⟩ (endpoint (upper ⟨63052302953733695465323790,67075464827861024737591296⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨1702412179750809777563752576,1811037550352247667914964992⟩ ⟨74982080964061267669619,79766443076872509863361⟩ (endpoint (upper ⟨1702412179750809777563752576,1811037550352247667914964992⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 9750539572211+7625597484987*(8268506576417+8796093022208*w)=63052302953733695465323790+67075464827861024737591296*w by ring] at cl
  rw [show 263264568459943+205891132094649*(8268506576417+8796093022208*w)=1702412179750809777563752576+1811037550352247667914964992*w by ring] at cu
  change (P (63052302953733695465323790+67075464827861024737591296*w) ↔ P (74982080964061267669619+79766443076872509863361*w)) ∧ _ at el
  change (P (1702412179750809777563752576+1811037550352247667914964992*w) ↔ P (74982080964061267669619+79766443076872509863361*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl1927 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (8277096511009+8796093022208*w))) : Q P (b (8277096511009+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain8 inv extra _ below
  have cu := chain2 inv extra _ below
  have el := eval inv ⟨1242347782138151644787254421444,1320246374206788549910009479168⟩ ⟨2026619402790470201460875,2153693963075557766310747⟩ (endpoint (upper ⟨1242347782138151644787254421444,1320246374206788549910009479168⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨1704180771108575644426950784,1811037550352247667914964992⟩ ⟨2026619402790470201460875,2153693963075557766310747⟩ (endpoint (upper ⟨1704180771108575644426950784,1811037550352247667914964992⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 191919870414598355+150094635296999121*(8277096511009+8796093022208*w)=1242347782138151644787254421444+1320246374206788549910009479168*w by ring] at cl
  rw [show 263264568459943+205891132094649*(8277096511009+8796093022208*w)=1704180771108575644426950784+1811037550352247667914964992*w by ring] at cu
  change (P (1242347782138151644787254421444+1320246374206788549910009479168*w) ↔ P (2026619402790470201460875+2153693963075557766310747*w)) ∧ _ at el
  change (P (1704180771108575644426950784+1811037550352247667914964992*w) ↔ P (2026619402790470201460875+2153693963075557766310747*w)) ∧ _ at eu
  exact (l2.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

theorem cyl1949 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (8371585791521+8796093022208*w))) : Q P (b (8371585791521+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain9 inv extra _ below
  have cu := chain10 inv extra _ below
  have el := eval inv ⟨63838343557185191848968191,67075464827861024737591296⟩ ⟨1089323733842803098986663726264,1144561273430837494885949696427⟩ (endpoint (upper ⟨63838343557185191848968191,67075464827861024737591296⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨2364383094710562661072895,2484276475105963879170048⟩ ⟨1089323733842803098986663726264,1144561273430837494885949696427⟩ (endpoint (upper ⟨2364383094710562661072895,2484276475105963879170048⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 9750539572964+7625597484987*(8371585791521+8796093022208*w)=63838343557185191848968191+67075464827861024737591296*w by ring] at cl
  rw [show 361131095294+282429536481*(8371585791521+8796093022208*w)=2364383094710562661072895+2484276475105963879170048*w by ring] at cu
  change (P (63838343557185191848968191+67075464827861024737591296*w) ↔ P (1089323733842803098986663726264+1144561273430837494885949696427*w)) ∧ _ at el
  change (P (2364383094710562661072895+2484276475105963879170048*w) ↔ P (1089323733842803098986663726264+1144561273430837494885949696427*w)) ∧ _ at eu
  exact (l2.trans (cl.trans el.1)).trans (u2.trans (cu.trans eu.1)).symm

theorem cyl1991 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (8551974417953+8796093022208*w))) : Q P (b (8551974417953+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain9 inv extra _ below
  have cu := chain10 inv extra _ below
  have el := eval inv ⟨65213914613225310520344575,67075464827861024737591296⟩ ⟨123644020203675994005528276836,127173474825648610542883299603⟩ (endpoint (upper ⟨65213914613225310520344575,67075464827861024737591296⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨2415330170860196685938687,2484276475105963879170048⟩ ⟨123644020203675994005528276836,127173474825648610542883299603⟩ (endpoint (upper ⟨2415330170860196685938687,2484276475105963879170048⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 9750539572964+7625597484987*(8551974417953+8796093022208*w)=65213914613225310520344575+67075464827861024737591296*w by ring] at cl
  rw [show 361131095294+282429536481*(8551974417953+8796093022208*w)=2415330170860196685938687+2484276475105963879170048*w by ring] at cu
  change (P (65213914613225310520344575+67075464827861024737591296*w) ↔ P (123644020203675994005528276836+127173474825648610542883299603*w)) ∧ _ at el
  change (P (2415330170860196685938687+2484276475105963879170048*w) ↔ P (123644020203675994005528276836+127173474825648610542883299603*w)) ∧ _ at eu
  exact (l2.trans (cl.trans el.1)).trans (u2.trans (cu.trans eu.1)).symm

theorem cyl2033 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (8732363044385+8796093022208*w))) : Q P (b (8732363044385+8796093022208*w)) := by
  obtain ⟨l1,l2,u1,u2⟩:=RayFortyPaidDoors.labels inv extra _ below
  have cl := chain3 inv extra _ below
  have cu := chain4 inv extra _ below
  have el := eval inv ⟨22196495223088476397240070,22358488275953674912530432⟩ ⟨8798723831743690714661,8862938119652501095929⟩ (endpoint (upper ⟨22196495223088476397240070,22358488275953674912530432⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  have eu := eval inv ⟨599305371023388862725484445,603679183450749222638321664⟩ ⟨8798723831743690714661,8862938119652501095929⟩ (endpoint (upper ⟨599305371023388862725484445,603679183450749222638321664⟩) 43) 43 w (by decide) (by decide) (by decide +kernel) rfl
  rw [show 3250179857405+2541865828329*(8732363044385+8796093022208*w)=22196495223088476397240070+22358488275953674912530432*w by ring] at cl
  rw [show 87754856152490+68630377364883*(8732363044385+8796093022208*w)=599305371023388862725484445+603679183450749222638321664*w by ring] at cu
  change (P (22196495223088476397240070+22358488275953674912530432*w) ↔ P (8798723831743690714661+8862938119652501095929*w)) ∧ _ at el
  change (P (599305371023388862725484445+603679183450749222638321664*w) ↔ P (8798723831743690714661+8862938119652501095929*w)) ∧ _ at eu
  exact (l1.trans (cl.trans el.1)).trans (u1.trans (cu.trans eu.1)).symm

/-- the 41 residues of `z` mod `2^11` paid here -/
def cylinders : List ℕ := [3, 31, 37, 95, 139, 143, 167, 209, 257, 365, 367, 393, 513, 535, 569, 665, 701, 811, 847, 1027, 1093, 1137, 1237, 1317, 1357, 1391, 1415, 1481, 1497, 1531, 1549, 1625, 1673, 1827, 1851, 1871, 1925, 1927, 1949, 1991, 2033]

/-- every buyer on the listed depth-11 odd cylinders of `v₂(x t)=31` is paid at the original cost -/
theorem paid {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (z : ℕ)
    (hz : z%2048∈cylinders) (below : Below (cost extra) P (b (694531617+4294967296*z))) :
    Q P (b (694531617+4294967296*z)) := by
  simp only [cylinders,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · obtain ⟨w,rfl⟩ : ∃ w, z=3+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(3+2048*w)=13579433505+8796093022208*w by ring] at below ⊢
    exact cyl3 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=31+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(31+2048*w)=133838517793+8796093022208*w by ring] at below ⊢
    exact cyl31 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=37+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(37+2048*w)=159608321569+8796093022208*w by ring] at below ⊢
    exact cyl37 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=95+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(95+2048*w)=408716424737+8796093022208*w by ring] at below ⊢
    exact cyl95 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=139+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(139+2048*w)=597694985761+8796093022208*w by ring] at below ⊢
    exact cyl139 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=143+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(143+2048*w)=614874854945+8796093022208*w by ring] at below ⊢
    exact cyl143 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=167+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(167+2048*w)=717954070049+8796093022208*w by ring] at below ⊢
    exact cyl167 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=209+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(209+2048*w)=898342696481+8796093022208*w by ring] at below ⊢
    exact cyl209 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=257+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(257+2048*w)=1104501126689+8796093022208*w by ring] at below ⊢
    exact cyl257 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=365+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(365+2048*w)=1568357594657+8796093022208*w by ring] at below ⊢
    exact cyl365 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=367+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(367+2048*w)=1576947529249+8796093022208*w by ring] at below ⊢
    exact cyl367 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=393+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(393+2048*w)=1688616678945+8796093022208*w by ring] at below ⊢
    exact cyl393 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=513+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(513+2048*w)=2204012754465+8796093022208*w by ring] at below ⊢
    exact cyl513 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=535+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(535+2048*w)=2298502034977+8796093022208*w by ring] at below ⊢
    exact cyl535 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=569+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(569+2048*w)=2444530923041+8796093022208*w by ring] at below ⊢
    exact cyl569 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=665+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(665+2048*w)=2856847783457+8796093022208*w by ring] at below ⊢
    exact cyl665 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=701+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(701+2048*w)=3011466606113+8796093022208*w by ring] at below ⊢
    exact cyl701 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=811+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(811+2048*w)=3483913008673+8796093022208*w by ring] at below ⊢
    exact cyl811 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=847+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(847+2048*w)=3638531831329+8796093022208*w by ring] at below ⊢
    exact cyl847 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=1027+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(1027+2048*w)=4411625944609+8796093022208*w by ring] at below ⊢
    exact cyl1027 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=1093+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(1093+2048*w)=4695093786145+8796093022208*w by ring] at below ⊢
    exact cyl1093 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=1137+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(1137+2048*w)=4884072347169+8796093022208*w by ring] at below ⊢
    exact cyl1137 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=1237+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(1237+2048*w)=5313569076769+8796093022208*w by ring] at below ⊢
    exact cyl1237 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=1317+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(1317+2048*w)=5657166460449+8796093022208*w by ring] at below ⊢
    exact cyl1317 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=1357+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(1357+2048*w)=5828965152289+8796093022208*w by ring] at below ⊢
    exact cyl1357 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=1391+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(1391+2048*w)=5974994040353+8796093022208*w by ring] at below ⊢
    exact cyl1391 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=1415+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(1415+2048*w)=6078073255457+8796093022208*w by ring] at below ⊢
    exact cyl1415 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=1481+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(1481+2048*w)=6361541096993+8796093022208*w by ring] at below ⊢
    exact cyl1481 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=1497+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(1497+2048*w)=6430260573729+8796093022208*w by ring] at below ⊢
    exact cyl1497 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=1531+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(1531+2048*w)=6576289461793+8796093022208*w by ring] at below ⊢
    exact cyl1531 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=1549+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(1549+2048*w)=6653598873121+8796093022208*w by ring] at below ⊢
    exact cyl1549 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=1625+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(1625+2048*w)=6980016387617+8796093022208*w by ring] at below ⊢
    exact cyl1625 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=1673+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(1673+2048*w)=7186174817825+8796093022208*w by ring] at below ⊢
    exact cyl1673 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=1827+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(1827+2048*w)=7847599781409+8796093022208*w by ring] at below ⊢
    exact cyl1827 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=1851+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(1851+2048*w)=7950678996513+8796093022208*w by ring] at below ⊢
    exact cyl1851 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=1871+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(1871+2048*w)=8036578342433+8796093022208*w by ring] at below ⊢
    exact cyl1871 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=1925+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(1925+2048*w)=8268506576417+8796093022208*w by ring] at below ⊢
    exact cyl1925 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=1927+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(1927+2048*w)=8277096511009+8796093022208*w by ring] at below ⊢
    exact cyl1927 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=1949+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(1949+2048*w)=8371585791521+8796093022208*w by ring] at below ⊢
    exact cyl1949 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=1991+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(1991+2048*w)=8551974417953+8796093022208*w by ring] at below ⊢
    exact cyl1991 inv extra w below
  · obtain ⟨w,rfl⟩ : ∃ w, z=2033+2048*w := ⟨z/2048,by omega⟩
    rw [show 694531617+4294967296*(2033+2048*w)=8732363044385+8796093022208*w by ring] at below ⊢
    exact cyl2033 inv extra w below

#print axioms paid
end CollatzConjecture.RayFortyValuation31OddCylinders
