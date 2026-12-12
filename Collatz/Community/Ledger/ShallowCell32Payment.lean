import Collatz.Community.Ledger.Row314ShallowCell32NoFloor
import Collatz.Community.Ledger.Row314D7Unified
import Collatz.Community.Ledger.SignedCycleSuccessorSix
import Collatz.Community.Ledger.Row314MiddleFourCutParallel
import Collatz.Community.Ledger.Original54Crossed

namespace CollatzConjecture.ShallowCell32ParityFork

private def Fork (P : ℕ → Prop) (n : ℕ) : Prop :=
  (P (3*n-1) ↔ P (n-1)) ∨ (P (3*n-1) ↔ P (9*n-1))

private theorem step_eq_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {a b : ℕ} (meet : shortcutStep a=shortcutStep b) : P a ↔ P b :=
  (inv a).trans (by simpa only [meet] using (inv b).symm)

private theorem odd_shift {n : ℕ} (positive : 0 < n) :
    shortcutStep (2*n-1)=3*n-1 := by
  simp only [shortcutStep,Nat.even_iff]
  rw [ite_eq_right (show (2*n-1)%2≠0 by omega)]
  omega

private theorem odd_base {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {n : ℕ} (odd : n%2=1) : Fork P n := by
  let a := n/2
  have addr : n=2*a+1 := by unfold a; omega
  rw [addr]
  have lo : shortcutStep (2*a+1-1)=a := by
    simp only [shortcutStep,Nat.even_iff]
    rw [ite_eq_left (show (2*a+1-1)%2=0 by omega)]
    omega
  have mid : shortcutStep (3*(2*a+1)-1)=3*a+1 := by
    simp only [shortcutStep,Nat.even_iff]
    rw [ite_eq_left (show (3*(2*a+1)-1)%2=0 by omega)]
    omega
  have hi : shortcutStep (9*(2*a+1)-1)=9*a+4 := by
    simp only [shortcutStep,Nat.even_iff]
    rw [ite_eq_left (show (9*(2*a+1)-1)%2=0 by omega)]
    omega
  have leftLabel : P (2*a+1-1) ↔ P a := by simpa only [lo] using inv (2*a+1-1)
  have midLabel : P (3*(2*a+1)-1) ↔ P (3*a+1) := by simpa only [mid] using inv (3*(2*a+1)-1)
  have rightLabel : P (9*(2*a+1)-1) ↔ P (9*a+4) := by simpa only [hi] using inv (9*(2*a+1)-1)
  by_cases parity : a%2=0
  · have eq : shortcutStep (3*a+1)=shortcutStep (9*a+4) := by
      simp only [shortcutStep,Nat.even_iff]
      rw [ite_eq_right (show (3*a+1)%2≠0 by omega),ite_eq_left (show (9*a+4)%2=0 by omega)]
      omega
    exact Or.inr (midLabel.trans ((step_eq_label inv eq).trans rightLabel.symm))
  · have eq : shortcutStep a=shortcutStep (3*a+1) := by
      simp only [shortcutStep,Nat.even_iff]
      rw [ite_eq_right parity,ite_eq_left (show (3*a+1)%2=0 by omega)]
    exact Or.inl (midLabel.trans ((step_eq_label inv eq).symm.trans leftLabel.symm))

private theorem fork_mul {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (u : ℕ) : ∀ s, s%2=1 → 0 < u → Fork P (s*u) := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro s odd pos
    by_cases even : u%2=0
    · let w := u/2
      have split : u=2*w := by unfold w; omega
      have wpos : 0 < w := by omega
      have drop : w < u := by omega
      let j := s*w
      have addr : s*u=2*j := by change s*u=2*(s*w); rw [split]; ring
      have spos : 0 < s := by omega
      have jpos : 0 < j := Nat.mul_pos spos wpos
      have oddNext : (3*s)%2=1 := by rw [Nat.mul_mod,odd]
      have next := ih w drop (3*s) oddNext wpos
      have addrNext : 3*s*w=3*j := by change 3*s*w=3*(s*w); ring
      rw [addrNext] at next
      have label (c : ℕ) (cp : 0 < c) : P (c*(2*j)-1) ↔ P (c*(3*j)-1) := by
        have input : c*(2*j)=2*(c*j) := by ring
        have output : c*(3*j)=3*(c*j) := by ring
        have hop : shortcutStep (c*(2*j)-1)=c*(3*j)-1 := by
          rw [input,output]
          exact odd_shift (Nat.mul_pos cp jpos)
        simpa only [hop] using inv (c*(2*j)-1)
      rw [addr]
      have a : P (2*j-1) ↔ P (3*j-1) := by simpa only [Nat.one_mul] using label 1 (by decide)
      have b := label 3 (by decide)
      have c := label 9 (by decide)
      rcases next with low | high
      · exact Or.inl (b.trans (low.trans a.symm))
      · exact Or.inr (b.trans (high.trans c.symm))
    · have oddU : u%2=1 := by omega
      have product : (s*u)%2=1 := by rw [Nat.mul_mod,odd,oddU]
      exact odd_base inv product

/-- For every input, the middle label meets one of the two outer labels. -/
theorem labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (X : ℕ) :
    (P (3*X+2) ↔ P X) ∨ (P (3*X+2) ↔ P (9*X+8)) := by
  have fork := fork_mul inv (X+1) 1 (by decide) (by omega)
  unfold Fork at fork
  simpa only [Nat.one_mul,show X+1-1=X by omega,show 3*(X+1)-1=3*X+2 by omega,
    show 9*(X+1)-1=9*X+8 by omega] using fork

#print axioms labels
end CollatzConjecture.ShallowCell32ParityFork

namespace CollatzConjecture.ShallowCell32Contacts
open Function
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open ThreeLowPairRank (Q)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 18000
set_option exponentiation.threshold 2048

def B : Form := ⟨7721562275657638820146,20446719959719867318272⟩
def C1 : Form := ⟨3385614619187364284722,8965117619822842085376⟩
def C2 : Form := ⟨411352176231264760628626,1089261790808475313373184⟩
def C6 : Form := ⟨68558696038544126771602,181543631801412552228864⟩
def H : Form := ⟨25709511014454047576626,68078861925529707085824⟩
def X : Form := ⟨510139801578913289,1350851717672992089⟩

private def middle : Form := ⟨3*X.constant+2,3*X.slope⟩
private def right : Form := ⟨9*X.constant+8,9*X.slope⟩

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (inv _)

private theorem contact {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {f g : Form} {i j : ℕ} (fitF : 2^i∣f.slope) (fitG : 2^j∣g.slope)
    (join : endpoint f i=endpoint g j) (z : ℕ) : P (value f z) ↔ P (value g z) := by
  have a := label inv i (value f z)
  have b := label inv j (value g z)
  rw [endpoint_value f i z fitF,join] at a
  rw [endpoint_value g j z fitG] at b
  exact a.trans b.symm

theorem source (z : ℕ) : value B z=Original54Crossed.B 32 (48768888+129140163*z) := by
  have a : (Original54Crossed.cell 32).b=117780056455474 := by decide +kernel
  have m : (Original54Crossed.cell 32).bs=158329674399744 := by decide +kernel
  unfold Original54Crossed.B
  rw [a,m]
  change 7721562275657638820146+20446719959719867318272*z=
    117780056455474+158329674399744*(48768888+129140163*z)
  ring

/-- The seven actual contacts, followed by the parity fork. This statement
is independent of which original rank supplied the four comparisons. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (q1 : Q P (value C1 z)) (q2 : Q P (value C2 z))
    (q6 : Q P (value C6 z)) (qh : Q P (value H z)) : Q P (value B z) := by
  have one := contact inv (f:=B) (g:=upper C2) (i:=44) (j:=64)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) z
  have two := contact inv (f:=C2) (g:=C1) (i:=26) (j:=27)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) z
  have three := contact inv (f:=upper C1) (g:=middle) (i:=65) (j:=0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) z
  have four := contact inv (f:=upper B) (g:=X) (i:=44) (j:=0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) z
  have five := contact inv (f:=upper B) (g:=upper C6) (i:=10) (j:=29)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) z
  have six := contact inv (f:=C6) (g:=H) (i:=63) (j:=60)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) z
  have seven := contact inv (f:=upper H) (g:=right) (i:=60) (j:=0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) z
  rw [upper_value C2 z (by decide)] at one
  rw [upper_value C1 z (by decide)] at three
  rw [upper_value B z (by decide)] at four five
  rw [upper_value C6 z (by decide)] at five
  rw [upper_value H z (by decide)] at seven
  have m : value middle z=3*value X z+2 := by
    change (3*X.constant+2)+(3*X.slope)*z=3*(X.constant+X.slope*z)+2
    ring
  have r : value right z=9*value X z+8 := by
    change (9*X.constant+8)+(9*X.slope)*z=9*(X.constant+X.slope*z)+8
    ring
  rw [m] at three
  rw [r] at seven
  have lo := one.trans (q2.symm.trans (two.trans (q1.trans three)))
  have hi := five.trans (q6.symm.trans (six.trans (qh.trans seven)))
  rcases ShallowCell32ParityFork.labels inv (value X z) with left | right
  · exact lo.trans (left.trans four.symm)
  · exact lo.trans (right.trans hi.symm)

#print axioms source
#print axioms pay
end CollatzConjecture.ShallowCell32Contacts

namespace CollatzConjecture.ShallowCell32Ranks
open ThreeHeightSixGateCertificates (Form value)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314MiddleFootprints (Allowed SixDonor)
open Row314OwnOneFullGradeTable (grade)
open Row314StratifiedPrice (Floor Keep Middle)
open Row314MiddleRaise (old)
open Row314CommonRank (parent Below)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open ShallowCell32Contacts (B C1 C2 C6 H)
open private shield_of_carry from Collatz.Community.Ledger.SignedCycleSuccessorSix

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

private abbrev gs := Row314FootRank.b2187_2058
private abbrev j (z : ℕ) : ℕ := 6487858689+17179869184*z
private abbrev source (z : ℕ) : ℕ := 65382667578262450+173133498956120064*z

private theorem source_at (z : ℕ) : source z=value ⟨19561906,10077696⟩ (j z) := by
  change 65382667578262450+173133498956120064*z=19561906+10077696*(6487858689+17179869184*z)
  omega

private theorem source_cheap (z : ℕ) : CheapSix (source z) := by
  let ts := Row314IndependentOwnOne.replace729_547
  let ticket := ts[30]'(by decide +kernel)
  apply Or.inl
  refine ⟨?_,ts,.breplace729_547,ticket,List.getElem_mem (by decide +kernel),36950382700+97844723712*z,?_⟩
  · unfold source
    omega
  · change 65382667578262450+173133498956120064*z=1328050+1769472*(36950382700+97844723712*z)
    omega

private theorem c1_at (z : ℕ) : value C1 z=value (gs[1]'(by decide +kernel)).form (j z) := by
  change 3385614619187364284722+8965117619822842085376*z=
    1012945439026+521838526464*(6487858689+17179869184*z)
  omega

private theorem c2_at (z : ℕ) : value C2 z=value (gs[2]'(by decide +kernel)).form (j z) := by
  change 411352176231264760628626+1089261790808475313373184*z=
    123072870876562+63403380965376*(6487858689+17179869184*z)
  omega

private theorem b_at (z : ℕ) : value B z=value (gs[5]'(by decide +kernel)).form (j z) := by
  change 7721562275657638820146+20446719959719867318272*z=
    2310221974834+1190155742208*(6487858689+17179869184*z)
  omega

private theorem c6_at (z : ℕ) : value C6 z=value (gs[6]'(by decide +kernel)).form (j z) := by
  change 68558696038544126771602+181543631801412552228864*z=
    20512145146258+10567230160896*(6487858689+17179869184*z)
  omega

private theorem six_donor {g : ThreeHeightSixGateCertificates.Gate} (member : g∈gs)
    {n z : ℕ} (eq : n=value g.form (j z)) : SixDonor n :=
  ⟨source z,.inl (source_cheap z),⟨⟨19561906,10077696⟩,gs,.b2187_2058,g,member,j z,source_at z,eq⟩⟩

private theorem shield {g : ThreeHeightSixGateCertificates.Gate} (member : g∈gs)
    {n z : ℕ} (row : n%576=82) (eq : n=value g.form (j z)) : Shield n :=
  shield_of_carry .of2187_2058 .b2187_2058 (by decide +kernel) member row eq
    (source_at z) (source_cheap z)

private theorem c1_foot (z : ℕ) : Row314FootRank.Foot (value C1 z) := by
  rw [c1_at]
  exact Row314FootRank.in_foot .of2187_2058 (List.getElem_mem (by decide +kernel)) _

private theorem b_foot (z : ℕ) : Row314FootRank.Foot (value B z) := by
  rw [b_at]
  exact Row314FootRank.in_foot .of2187_2058 (List.getElem_mem (by decide +kernel)) _

private theorem h_donor (z : ℕ) : LowDonors (value H z) := by
  right;left
  refine ⟨Row314JointInterior.b41472_12772,.b41472_12772Path,
    Row314JointInterior.b41472_12772[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (25709511014454047576626+68078861925529707085824*z)%1207959552=1579979314%1207959552
  omega

private theorem h_floor (z : ℕ) : Floor LowDonors (value H z) := .inl (h_donor z)

private theorem chart_mod {f : Form} {M r : ℕ} (base : f.constant%M=r) (step : f.slope%M=0)
    (z : ℕ) : value f z%M=r := by
  unfold value
  rw [Nat.add_mod,Nat.mul_mod f.slope z M,step,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,base]

private theorem five_form (z : ℕ) : value B z%2304=2098 ∧ value C1 z%2304=2098 ∧ value H z%2304=2098 :=
  ⟨chart_mod (by decide +kernel) (by decide +kernel) z,
   chart_mod (by decide +kernel) (by decide +kernel) z,
   chart_mod (by decide +kernel) (by decide +kernel) z⟩

private theorem one_form (z : ℕ) : value C2 z%576=82 ∧ value C6 z%576=82 :=
  ⟨chart_mod (by decide +kernel) (by decide +kernel) z,
   chart_mod (by decide +kernel) (by decide +kernel) z⟩

private theorem not_raised {f : Form} (phase : f.slope%9437184=0)
    (notBase : ¬Row314OwnThreeFourFive.Raised f.constant) (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (value f z) := by
  have fixed := chart_mod (f:=f) rfl phase z
  have smaller (d : ℕ) (divides : d∣9437184) : value f z%d=f.constant%d := by
    have eq := congrArg (fun n : ℕ => n%d) fixed
    simpa only [Nat.mod_mod_of_dvd _ divides] using eq
  unfold Row314OwnThreeFourFive.Raised at notBase ⊢
  rwa [smaller 2304 (by decide),smaller 4608 (by decide),smaller 9216 (by decide),fixed]

private theorem five_live {n : ℕ} (five : n%2304=2098) : Live n := by
  have eq : n=2098+2304*(n/2304) := by omega
  rw [eq]
  exact Original54CrossedRank.h2live _

private theorem one_live {n : ℕ} (one : n%576=82) : Live n := by
  have addr : n=82+576*(n/576) := by omega
  rw [addr]
  exact Original54HeightOneRank.live _

private theorem fee_h1 {n : ℕ} (one : n%576=82) (covered : Shield n) : old n=2^30 := by
  rw [Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_low grade one covered] <;> rfl

private theorem fee_h2 {n : ℕ} (five : n%2304=2098) :
    old n=Row314StratifiedPrice.price LowDonors Donors grade n := by
  rw [Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]

private theorem kept_foot {n : ℕ} (foot : Row314FootRank.Foot n) : Keep LowDonors Donors n :=
  Row314JointPrice.keep_of_foot foot

private theorem banned {n : ℕ} (donor : SixDonor n) : ¬Allowed n := fun admit => admit (.inl donor)

private theorem priced {w : ℕ → ℕ} {L cap b c limit : ℕ} (liveB : Live b) (liveC : Live c)
    (rowB : b%288=82) (rowC : c%288=82) (feeB : 2^65 ≤ w b) (feeC : w c ≤ limit)
    (fit : limit*c<2^65*b) :
    ThreeRow314Price.weight L w cap c<ThreeRow314Price.weight L w cap b := by
  rw [ThreeRow314Price.at_open314 liveC rowC,ThreeRow314Price.at_open314 liveB rowB]
  exact ((Nat.mul_le_mul_right c feeC).trans_lt fit).trans_le (Nat.mul_le_mul_right b feeB)

private structure Bounds (w : ℕ → ℕ) (z : ℕ) : Prop where
  buyer : 2^65 ≤ w (value B z)
  c1 : w (value C1 z) ≤ 2^65
  c2 : w (value C2 z) ≤ 2^30
  c6 : w (value C6 z) ≤ 2^30
  last : w (value H z) ≤ 1

private theorem old_bounds (z : ℕ) : Bounds old z := by
  obtain ⟨fiveB,fiveC1,fiveH⟩ := five_form z
  obtain ⟨oneC2,oneC6⟩ := one_form z
  have bOrd := not_raised (f:=B) (by decide +kernel) (by unfold Row314OwnThreeFourFive.Raised; decide +kernel) z
  have cOrd := not_raised (f:=C1) (by decide +kernel) (by unfold Row314OwnThreeFourFive.Raised; decide +kernel) z
  have hOrd := not_raised (f:=H) (by decide +kernel) (by unfold Row314OwnThreeFourFive.Raised; decide +kernel) z
  have bNoFloor : ¬Floor LowDonors (value B z) :=
    (ShallowCell32Contacts.source z).symm ▸ Row314ShallowCell32NoFloor.not_floor z
  have shieldC2 : Shield (value C2 z) := shield (List.getElem_mem (by decide +kernel)) oneC2 (c2_at z)
  have shieldC6 : Shield (value C6 z) := shield (List.getElem_mem (by decide +kernel)) oneC6 (c6_at z)
  refine ⟨?_,?_,(fee_h1 oneC2 shieldC2).le,(fee_h1 oneC6 shieldC6).le,?_⟩
  · rw [fee_h2 fiveB]
    have isMiddle : Middle (value B z) := .inl (b_foot z)
    have keep := kept_foot (b_foot z)
    rw [Row314StratifiedPrice.price,ite_eq_left ⟨fiveB,bOrd⟩,
      ite_eq_right (not_not_intro keep),ite_eq_right bNoFloor,ite_eq_left isMiddle] <;> exact le_rfl
  · rw [fee_h2 fiveC1]
    exact Row314StratifiedPrice.of_foot grade fiveC1 cOrd (c1_foot z)
  · rw [fee_h2 fiveH,Row314StratifiedPrice.of_A grade fiveH hOrd (h_donor z)]

private theorem middle_bounds (z : ℕ) : Bounds (Row314MiddleRaise.price Allowed) z := by
  have oldFee := old_bounds z
  have noC1 : ¬Allowed (value C1 z) := banned (six_donor (List.getElem_mem (by decide +kernel)) (c1_at z))
  obtain ⟨rowC2,rowC6⟩ := one_form z
  refine ⟨oldFee.buyer.trans (Row314MiddleRaise.old_le _ _),?_,?_,?_,?_⟩
  · rw [Row314MiddleRaise.off (fun hit => noC1 hit.2.2.2.2)]
    exact oldFee.c1
  · rw [Row314MiddleRaise.non_five (by omega : value C2 z%2304≠2098)]
    exact oldFee.c2
  · rw [Row314MiddleRaise.non_five (by omega : value C6 z%2304≠2098)]
    exact oldFee.c6
  · rw [Row314MiddleRaise.at_floor (h_floor z)]
    exact oldFee.last

private theorem joint_bounds (z : ℕ) : Bounds (Row314ShieldFloor.price' Allowed) z := by
  have oldFee := old_bounds z
  have noC1 : ¬Allowed (value C1 z) := banned (six_donor (List.getElem_mem (by decide +kernel)) (c1_at z))
  obtain ⟨rowC2,rowC6⟩ := one_form z
  refine ⟨oldFee.buyer.trans (Row314ShieldFloor.old_le _ _),?_,?_,?_,?_⟩
  · rw [Row314ShieldFloor.off (fun hit => noC1 hit.2.2.2.2)]
    exact oldFee.c1
  · rw [Row314ShieldFloor.non_five (by omega : value C2 z%2304≠2098)]
    exact oldFee.c2
  · rw [Row314ShieldFloor.non_five (by omega : value C6 z%2304≠2098)]
    exact oldFee.c6
  · rw [Row314ShieldFloor.at_floor (.inl (h_donor z))]
    exact oldFee.last

private def Cheaper (W : ℕ → ℕ) (z : ℕ) : Prop :=
  W (value C1 z)<W (value B z) ∧ W (value C2 z)<W (value B z) ∧
    W (value C6 z)<W (value B z) ∧ W (value H z)<W (value B z)

private theorem sizes (z : ℕ) :
    2^65*value C1 z<2^65*value B z ∧ 2^30*value C2 z<2^65*value B z ∧
    2^30*value C6 z<2^65*value B z ∧ 1*value H z<2^65*value B z := by
  change 2^65*(3385614619187364284722+8965117619822842085376*z)<2^65*(7721562275657638820146+20446719959719867318272*z) ∧
    2^30*(411352176231264760628626+1089261790808475313373184*z)<2^65*(7721562275657638820146+20446719959719867318272*z) ∧
    2^30*(68558696038544126771602+181543631801412552228864*z)<2^65*(7721562275657638820146+20446719959719867318272*z) ∧
    1*(25709511014454047576626+68078861925529707085824*z)<2^65*(7721562275657638820146+20446719959719867318272*z)
  norm_num <;> omega

private theorem comparisons {w : ℕ → ℕ} {L cap z : ℕ} (fee : Bounds w z) :
    Cheaper (ThreeRow314Price.weight L w cap) z := by
  obtain ⟨b,c1,h⟩ := five_form z
  obtain ⟨c2,c6⟩ := one_form z
  obtain ⟨s1,s2,s6,sH⟩ := sizes z
  exact ⟨priced (five_live b) (five_live c1) (by omega) (by omega) fee.buyer fee.c1 s1,
    priced (five_live b) (one_live c2) (by omega) (by omega) fee.buyer fee.c2 s2,
    priced (five_live b) (one_live c6) (by omega) (by omega) fee.buyer fee.c6 s6,
    priced (five_live b) (five_live h) (by omega) (by omega) fee.buyer fee.last sH⟩

private theorem positive_value {f : Form} (positive : 0<f.constant) (z : ℕ) :
    0<value f z := positive.trans_le (Nat.le_add_right _ _)

private theorem pay {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (z : ℕ)
    (cheaper : Cheaper W z) (below : Below W P (value B z)) : Q P (value B z) := by
  obtain ⟨_,c1,h⟩ := five_form z
  obtain ⟨c2,c6⟩ := one_form z
  obtain ⟨p1,p2,p6,pH⟩ := cheaper
  exact ShallowCell32Contacts.pay inv z
    (below _ (positive_value (by decide +kernel) _) (by omega) p1)
    (below _ (positive_value (by decide +kernel) _) (by omega) p2)
    (below _ (positive_value (by decide +kernel) _) (by omega) p6)
    (below _ (positive_value (by decide +kernel) _) (by omega) pH)

abbrev caller (z : ℕ) : ℕ := Original54Crossed.B 32 (48768888+129140163*z)

theorem at_middle {P : ℕ → Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (L z : ℕ)
    (below : Below (Row314MiddleFootprints.weight L) P (caller z)) : Q P (caller z) := by
  change Below (Row314MiddleFootprints.weight L) P (Original54Crossed.B 32 (48768888+129140163*z)) at below
  change Q P (Original54Crossed.B 32 (48768888+129140163*z))
  rw [←ShallowCell32Contacts.source] at below ⊢
  exact pay inv z (comparisons (L:=L) (cap:=Row314TariffBottom.ceiling Row314FootRank.high) (middle_bounds z)) below

theorem at_joint {P : ℕ → Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (L z : ℕ)
    (below : Below (Row314ShieldFloor.joint L) P (caller z)) : Q P (caller z) := by
  change Below (Row314ShieldFloor.joint L) P (Original54Crossed.B 32 (48768888+129140163*z)) at below
  change Q P (Original54Crossed.B 32 (48768888+129140163*z))
  rw [←ShallowCell32Contacts.source] at below ⊢
  exact pay inv z (comparisons (L:=L) (cap:=Row314TariffBottom.ceiling Row314FootRank.high) (joint_bounds z)) below

private abbrev index (z : ℕ) := 26810980123811245903+70995555415693983744*z

private theorem at_index (z : ℕ) : value B z=parent (index z) := by
  change 7721562275657638820146+20446719959719867318272*z=
    82+288*(26810980123811245903+70995555415693983744*z)
  omega

private theorem tight (z : ℕ) :
    Row314TariffBottom.Tight Row314D7Kernel.Splus Row314ShieldFloor.Kept' (index z) := by
  refine Or.inr ⟨by unfold index; omega,?_⟩
  change Row314ShieldFloor.Kept' (parent (index z))
  rw [←at_index]
  refine ⟨kept_foot (b_foot z),?_⟩
  have noB : ¬Allowed (value B z) := banned (six_donor (List.getElem_mem (by decide +kernel)) (b_at z))
  exact fun hit => noB hit.2.2.2.2

private theorem v_le (L n : ℕ) : Row314D7Unified.V L n ≤ Row314ShieldFloor.joint L n := by
  calc Row314D7Unified.V L n ≤ Row314ShieldFloorDiscount.weight (fun _ => False) L n :=
    Row314D7Kernel.discount_weight_le (fun _ h => h.elim) L n
  _ = Row314ShieldFloor.joint L n := Row314ShieldFloorDiscount.weight_eq_of_out L (by simp)

theorem at_unified {P : ℕ → Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (L z : ℕ)
    (below : Below (Row314D7Unified.U L) P (caller z)) : Q P (caller z) := by
  have five := (five_form z).1
  have notSafe : ¬Row314D7Kernel.Safe (value B z) := fun yes => by
    have one := Row314D7Kernel.safe_phase yes
    omega
  have buyer : Row314D7Unified.V L (value B z)=Row314ShieldFloor.joint L (value B z) :=
    Row314ShieldFloorDiscount.weight_eq_of_out L notSafe
  have transfer (c : ℕ) (smaller : Row314ShieldFloor.joint L c<Row314ShieldFloor.joint L (value B z)) :
      Row314D7Unified.U L c<Row314D7Unified.U L (value B z) := by
    have inV : Row314D7Unified.V L c<Row314D7Unified.V L (value B z) := by
      rw [buyer]
      exact (v_le L c).trans_lt smaller
    rw [at_index] at inV ⊢
    exact Row314D7Unified.carry_order (tight z) c inV
  have ix := comparisons (L:=L) (cap:=Row314TariffBottom.ceiling Row314FootRank.high) (joint_bounds z)
  change Below (Row314D7Unified.U L) P (Original54Crossed.B 32 (48768888+129140163*z)) at below
  change Q P (Original54Crossed.B 32 (48768888+129140163*z))
  rw [←ShallowCell32Contacts.source] at below ⊢
  exact pay inv z ⟨transfer _ ix.1,transfer _ ix.2.1,transfer _ ix.2.2.1,transfer _ ix.2.2.2⟩ below

#print axioms at_middle
#print axioms at_joint
#print axioms at_unified
end CollatzConjecture.ShallowCell32Ranks

namespace CollatzConjecture.ShallowCell32Cut
open Original54Crossed (B)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314MiddleFootprints (weight)
open Row314MiddleFourCut (Rest CoveredFour)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

def Whole (b : ℕ) : Prop := ∃ q, b=B 32 q

def RestWithout32 (b : ℕ) : Prop := Rest b ∧ ¬Whole b

abbrev Remaining (L : ℕ) (P : ℕ → Prop) :=
  Row314CrossedCallbackReduction.SparseCallback (weight L) Shield RestWithout32
    Row314CompSixCuts.Six Checked P

/-- Removing cell 32 keeps every previously verified cut and the height-one arm. -/
theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFourCut.Remaining L P ↔ Remaining L P := by
  constructor
  · intro prior h active special six paid checked below
    apply prior h _ special six paid checked below
    rcases active with one | ⟨five,rest,_⟩
    · exact Or.inl one
    · exact Or.inr ⟨five,rest⟩
  · intro reduced h active special six paid checked below
    rcases active with one | ⟨five,rest⟩
    · exact reduced h (Or.inl one) special six paid checked below
    · by_cases cell : Whole (82+288*h)
      · obtain ⟨q,row⟩ := cell
        have kept : Row314MiddleFootprints.Kept (B 32 q) := row ▸ rest.1
        have off : ¬CoveredFour (B 32 q) := row ▸ rest.2.2.2.2
        have phase := Row314MiddleFourCut.kept32_shallow_of_not_covered kept off
        have chart : q=48768888+129140163*(q/129140163) := by omega
        rw [row,chart] at below ⊢
        exact ShallowCell32Ranks.at_middle inv L _ below
      · exact reduced h (Or.inr ⟨five,rest,cell⟩) special six paid checked below

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314MiddleFourCutParallel.open_steps_iff_remaining big).trans (remaining_iff invariant L)

#print axioms remaining_iff
#print axioms open_steps_iff_remaining
end CollatzConjecture.ShallowCell32Cut
