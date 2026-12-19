import Collatz.Community.Ledger.Row314Cell28FloorFrontier

namespace CollatzConjecture.Row314Cell28Reversed
open ThreeHeightSixGateCertificates (Form value Safe safe_at)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open TwoHelperCatalog (B D E)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314OwnOneFullGradeTable (grade)
open Row314TariffBottom (parent)
open private labels from Collatz.Community.Ledger.TwoHelperPath
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 2048

/-- Rotate the two-helper path to its second helper. -/
theorem reverse_labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b d e : ℕ} {a c : Bool} (p : TwoHelperPath.Path b d e a c)
    (qb : Q P b) (qd : Q P d) : Q P e := by
  obtain ⟨x,y,z⟩ := p
  have rd : P (TwoHelperPath.limb d a) ↔ P (TwoHelperPath.limb d (!a)) := by
    cases a
    · exact qd
    · exact qd.symm
  have r := (labels inv z).trans (qb.symm.trans ((labels inv x).trans (rd.trans (labels inv y))))
  cases c
  · exact r
  · exact r.symm

def index (t : ℕ) := 23546610332945202+623984373770747904*t

theorem parent_index (t : ℕ) : parent (index t)=E 4 t := by
  change 82+288*(23546610332945202+623984373770747904*t)=
    6781423775888218258+179707499645975396352*t
  omega

theorem floor_weight (U : ℕ → Prop) (L t : ℕ) : Row314MiddleRaise.weight U L (B 4 t)=B 4 t := by
  have phase := TwoHelperIndependentFloor.height_two (i:=4) (by decide) t
  have row : B 4 t%288=82 := by omega
  have live : Live (B 4 t) := ThreeRow224Price.live_of_cheap
    (safe_at (f:=⟨19051242651603663922,504857282956046106624⟩) (by decide +kernel) t).1 (Or.inr row)
  change ThreeRow314Price.weight L _ _ (B 4 t)=B 4 t
  rw [ThreeRow314Price.at_open314 live row,Row314MiddleRaise.at_floor (Row314Cell28FloorFrontier.floor t),
    Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega : B 4 t%4608≠946),
    Row314FlexiblePrice.at_not_one grade (by omega : B 4 t%576≠82),
    Row314StratifiedPrice.of_A grade phase.1 phase.2 (Or.inl (Row314Cell28FloorFrontier.called t)),Nat.one_mul]

/-- On the whole second-helper ray, buy the Floor caller and the smaller Shield helper. -/
theorem pay {U P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight U L) P (E 4 t)) : Q P (E 4 t) := by
  obtain ⟨sd,se⟩ := TwoHelperCatalogCarry.donor_shields (R:=CheapSix) (fun _ hit => Or.inl hit) 4 t
  obtain ⟨dr,er,_⟩ := TwoHelperCatalogCarry.residues 4 t
  have ew := Row314TwoDonorCuts.h1_weight U L _ er se
  have dw := Row314TwoDonorCuts.h1_weight U L _ dr sd
  have br := TwoHelperIndependentFloor.height_two (i:=4) (by decide) t
  apply reverse_labels inv (TwoHelperCatalog.contacts 4 t)
  · apply below _ (by omega) (by omega)
    rw [floor_weight U L t,ew]
    change 19051242651603663922+504857282956046106624*t <
      2^30*(6781423775888218258+179707499645975396352*t)
    omega
  · apply below _ (by omega) (by omega)
    rw [dw,ew]
    change 2^30*(847677971986027282+22463437455746924544*t) <
      2^30*(6781423775888218258+179707499645975396352*t)
    omega

def Cut (h : ℕ) : Prop := ∃ t, h=index t

theorem cut_pay {U P : ℕ → Prop} {L h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (hit : Cut h) : Row314TariffBottom.Goal (Row314MiddleRaise.weight U L) P h := by
  obtain ⟨t,rfl⟩ := hit
  intro below
  rw [parent_index] at below ⊢
  exact pay inv t below

theorem unchecked (t : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Checked (index t) := by
  have even : index t%2=0 := by unfold index; omega
  rintro (cheap|splice|inside|⟨v,eq,_⟩)
  · obtain ⟨u,e⟩ := cheap
    unfold index at e
    repeat' rcases e with e|e
    all_goals omega
  · obtain ⟨u,e⟩ := splice
    unfold index at e
    repeat' rcases e with e|e
    all_goals omega
  · rcases inside with e|e|e
    · unfold Row314JointInterior.Part0 index at e; omega
    · unfold Row314JointInterior.Part1 index at e; omega
    · unfold Row314JointInterior.Part2 index at e; omega
  · omega

theorem explicit (L t : ℕ) : Row314BuyerFootprints.Explicit L (index t) := by
  have sh := (TwoHelperCatalogCarry.donor_shields (R:=CheapSix) (fun _ hit => Or.inl hit) 4 t).2
  refine ⟨Or.inl ⟨by unfold index; omega,(parent_index t) ▸ sh⟩,?_,?_,unchecked t⟩
  · unfold index; omega
  · rintro ⟨u,e⟩
    unfold index at e
    rcases e with e|e|e|e|e|e <;> omega

def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314BuyerFootprints.Explicit L h → ¬Row314CommonRank.Paid (Row314BuyerFootprints.weight L) h →
    ¬Row314TwoDonorCuts.Cut h → ¬Row314Cell28FloorCover.Covered h → ¬Cut h →
    Row314TariffBottom.Goal (Row314BuyerFootprints.weight L) P h

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne := by
  rw [Row314Cell28FloorCover.open_steps_iff_remaining big]
  constructor
  · intro prior h scope unpaid nine covered _
    exact prior h scope unpaid nine covered
  intro next h scope unpaid nine covered
  by_cases hit : Cut h
  · exact cut_pay invariant hit
  exact next h scope unpaid nine covered hit

#print axioms cut_pay
#print axioms explicit
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314Cell28Reversed
