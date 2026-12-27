import Collatz.Community.Ledger.RayFortyPaidDoors

/-!
# Helpers and chains for the 63 binary payment cylinders of the ray-40 valuation-31 class (n-7b0acd8829)

Buyer `RayFortyPaidDoors.b t` on `t = 694531617 + 2^32 z` (`v₂(x t) = 31`). For each of the
62 pairs `(h,r)` in `cylinders`, every `z` with `z % 2^h = r` pays: `Q P (b t)` holds
under shortcut invariance and the literal original `Below (FifthBatchPhysical.cost extra)`,
so the buyer keeps its original `K * 2^30 * b t` fee.

Proof: the helpers are Interior gates and are their own stock (fee one), each below
`2^30 b t` coefficientwise, so the original Below pays them (`helper`). Each chain of
n-7b0acd8829 links a buyer door (`x`, `243x-1` on the lower arm; `3x-4`, `9x-1` on the
upper arm, `RayFortyPaidDoors.labels`) to an affine endpoint by whole-`t` contacts
(`stepL`, `stepU`). On `z = r + 2^h w` the lower and upper endpoints meet after `32+h`
ordinary steps (`cyl_h_r`).

Not covered: `(9,71)` of the note's 63. Its only pair uses chain 11, whose helpers H14, H15
are not below `2^30 b t` and whose H14 contact does not replay; no other chain pair meets
there. The listed 62 cylinders hold 723 of the 1024 residues of `z` mod `2^10` (`count`).
-/

namespace CollatzConjecture.RayFortyValuation31MaskCylinders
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

theorem eval {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k))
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

abbrev h11 (t : ℕ) := 59704839454407436594+46693320936577302528*t

theorem stock_h11 (t : ℕ) : stock (h11 t)=h11 t := by
  have five : h11 t%2304=2098 := by unfold h11;omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised (h11 t) := by unfold Row314OwnThreeFourFive.Raised h11;omega
  have interior : Row314JointInterior.Donors (h11 t) := by
    refine ⟨Row314JointInterior.b41472_13490,.b41472_13490Path,
      Row314JointInterior.b41472_13490[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change h11 t%309237645312=719066147122%309237645312
    unfold h11;omega
  have rate : fee (h11 t)=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (h11 t)=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade five ordinary (.inr (.inl interior))
  have eq : h11 t=2098+2304*(h11 t/2304) := by omega
  have live : ThreeRow224Price.Live (h11 t) := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ (h11 t)=h11 t
  rw [ThreeRow314Price.at_open314 live (by omega),rate,Nat.one_mul]

theorem q_h11 {P : ℕ → Prop} (extra : ℕ → Prop) (t : ℕ) (below : Below (cost extra) P (b t)) :
    Q P (h11 t) :=
  helper extra t below (by unfold h11;omega) (by unfold h11;omega) (stock_h11 t) (by unfold h11 b;omega)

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

abbrev h16 (t : ℕ) := 4298748440556888034354+3361919107433565782016*t

theorem stock_h16 (t : ℕ) : stock (h16 t)=h16 t := by
  have five : h16 t%2304=2098 := by unfold h16;omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised (h16 t) := by unfold Row314OwnThreeFourFive.Raised h16;omega
  have interior : Row314JointInterior.Donors (h16 t) := by
    refine ⟨Row314JointInterior.b13824_12466,.b13824_12466Path,
      Row314JointInterior.b13824_12466[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change h16 t%309237645312=897341361202%309237645312
    unfold h16;omega
  have rate : fee (h16 t)=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (h16 t)=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade five ordinary (.inr (.inl interior))
  have eq : h16 t=2098+2304*(h16 t/2304) := by omega
  have live : ThreeRow224Price.Live (h16 t) := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ (h16 t)=h16 t
  rw [ThreeRow314Price.at_open314 live (by omega),rate,Nat.one_mul]

theorem q_h16 {P : ℕ → Prop} (extra : ℕ → Prop) (t : ℕ) (below : Below (cost extra) P (b t)) :
    Q P (h16 t) :=
  helper extra t below (by unfold h16;omega) (by unfold h16;omega) (stock_h16 t) (by unfold h16 b;omega)

abbrev h17 (t : ℕ) := 113345906147496071218+88644351465533472768*t

theorem stock_h17 (t : ℕ) : stock (h17 t)=h17 t := by
  have five : h17 t%2304=2098 := by unfold h17;omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised (h17 t) := by unfold Row314OwnThreeFourFive.Raised h17;omega
  have interior : Row314JointInterior.Donors (h17 t) := by
    refine ⟨Row314JointInterior.b13824_12466,.b13824_12466Path,
      Row314JointInterior.b13824_12466[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change h17 t%8153726976=23660367922%8153726976
    unfold h17;omega
  have rate : fee (h17 t)=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (h17 t)=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade five ordinary (.inr (.inl interior))
  have eq : h17 t=2098+2304*(h17 t/2304) := by omega
  have live : ThreeRow224Price.Live (h17 t) := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ (h17 t)=h17 t
  rw [ThreeRow314Price.at_open314 live (by omega),rate,Nat.one_mul]

theorem q_h17 {P : ℕ → Prop} (extra : ℕ → Prop) (t : ℕ) (below : Below (cost extra) P (b t)) :
    Q P (h17 t) :=
  helper extra t below (by unfold h17;omega) (by unfold h17;omega) (stock_h17 t) (by unfold h17 b;omega)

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

/-- chain 5 of n-7b0acd8829 (start X) -/
theorem chain5 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (t : ℕ)
    (below : Below (cost extra) P (b t)) : P (x t) ↔ P (7108143348688832+5559060566555523*t) := by
  rw [show x t=40125677255+31381059609*t by unfold x;omega]
  have s0 := stepL inv ⟨59704839454407436594,46693320936577302528⟩ ⟨40125677255,31381059609⟩ ⟨7108143348688832,5559060566555523⟩ 59 t (by decide) (by decide) (by decide +kernel) (by decide +kernel) (q_h11 extra t below)
  exact s0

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

/-- chain 12 of n-7b0acd8829 (start 3X-4) -/
theorem chain12 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (t : ℕ)
    (below : Below (cost extra) P (b t)) : P (3*x t-4) ↔ P (63973290135811699+50031545098999707*t) := by
  rw [show 3*x t-4=120377031761+94143178827*t by unfold x;omega]
  have s0 := stepL inv ⟨4298748440556888034354,3361919107433565782016⟩ ⟨120377031761,94143178827⟩ ⟨5181836501000747606,4052555153018976267⟩ 62 t (by decide) (by decide) (by decide +kernel) (by decide +kernel) (q_h16 extra t below)
  have s1 := stepU inv ⟨113345906147496071218,88644351465533472768⟩ ⟨5181836501000747606,4052555153018976267⟩ ⟨63973290135811699,50031545098999707⟩ 52 t (by decide) (by decide) (by decide +kernel) (by decide +kernel) (q_h17 extra t below)
  exact (s0).trans s1

/-- chain 13 of n-7b0acd8829 (start 3X-4) -/
theorem chain13 {P : ℕ → Prop} (inv : ∀ k,P k ↔ P (shortcutStep k)) (extra : ℕ → Prop) (t : ℕ)
    (below : Below (cost extra) P (b t)) : P (3*x t-4) ↔ P (120377031761+94143178827*t) := by
  rw [show 3*x t-4=120377031761+94143178827*t by unfold x;omega]

end CollatzConjecture.RayFortyValuation31MaskCylinders
