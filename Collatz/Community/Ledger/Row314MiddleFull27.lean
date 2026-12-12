import Collatz.Community.Ledger.Row314MiddleCrossed2533

/-! Three crossed rules for the five cell-27 classes in think-61704dec5d4a. -/

namespace CollatzConjecture.Row314MiddleFull27.Cell27Form0
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Original54CrossedRank (Swapped)
open Original54HeightOneBook (pair)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314LocalizedFootprints (LowDonors)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def b (m : ℕ) : ℕ := 214268750843467967794 + 425973332494163902464*m
def d (m : ℕ) : ℕ := 3152398209850748530654774930 + 6267071448882237641676816384*m

theorem b_eq (m : ℕ) : b m = Original54Crossed.B 27 (21652921 + 43046721*m) := by
  show _ = 5110131764530 + 9895604649984*(21652921 + 43046721*m)
  unfold b; ring

private theorem pairs :
    pair 22 68 (9*214268750843467967794-1) 3152398209850748530654774930
      (9*425973332494163902464) 6267071448882237641676816384 ∧
    pair 40 86 214268750843467967794 (9*3152398209850748530654774930-1)
      425973332494163902464 (9*6267071448882237641676816384) := by decide +kernel

theorem contacts (m : ℕ) :
    shortcutStep^[22] (9*b m-1) = shortcutStep^[68] (d m) ∧
    shortcutStep^[40] (b m) = shortcutStep^[86] (9*d m-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*m)-1=(9*a-1)+(9*c)*m := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  unfold b d
  rw [e 214268750843467967794 425973332494163902464 (by norm_num),
    e 3152398209850748530654774930 6267071448882237641676816384 (by norm_num)]
  exact ⟨lift pairs.1 m, lift pairs.2 m⟩

/-- The companion-six source of the Edge into `d m`. -/
def src (m : ℕ) : ℕ := 1773223993041046048493310898 + 3525227689996258673443209216*m

private theorem gate9_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314IndependentOwnOne.replace729_185[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_185 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314IndependentOwnOne.replace729_185[0]'(by decide)).gate.form = ⟨1361351602,603979776⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .breplace729_185, _, ticket_mem,
    2935899617011424646 + 5836665117072162816*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate9_mem,
    4750793019764462364146 + 9444732965739290427392*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of81_37, by decide +kernel, _, gate9_mem, ?_⟩
  rw [gate9_form]; unfold d; dsimp only; omega

theorem shield (m : ℕ) : Shield (d m) :=
  .seed (.seed (Or.inl (legacy m))) (Or.inr ⟨src m, src_cheap m, edge m⟩)

theorem swapped (L m : ℕ) (nf : ¬Row314StratifiedPrice.Floor LowDonors (b m)) :
    Swapped (Row314MiddleFootprints.weight L) (b m) := by
  have five : b m % 2304 = 2098 := by unfold b; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    unfold Row314OwnThreeFourFive.Raised b; omega
  have one : d m % 576 = 82 := by unfold d; omega
  have hB := Row314MiddleCrossed2533.caller_fee five nr nf
  have hD := Row314MiddleCrossed2533.helper_fee one (shield m)
  have lb : ThreeRow224Price.Live (b m) := by
    have : b m = 2098 + 2304*(b m/2304) := by omega
    rw [this]; exact Original54CrossedRank.h2live _
  have ld : ThreeRow224Price.Live (d m) := by
    have : d m = 82 + 576*(d m/576) := by omega
    rw [this]; exact Original54HeightOneRank.live _
  obtain ⟨up, low⟩ := contacts m
  refine ⟨d m, 22, 68, 40, 86, by unfold d; omega, by unfold d; omega, ?_, up, low⟩
  change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
  rw [ThreeRow314Price.at_open314 ld (by omega), ThreeRow314Price.at_open314 lb (by omega),
    show Row314MiddleRaise.price Row314MiddleFootprints.Allowed (d m) = 2^30 from hD]
  replace hB : 2^65 ≤ Row314MiddleRaise.price Row314MiddleFootprints.Allowed (b m) := hB
  have h30 : (2:ℕ)^30 = 1073741824 := by norm_num
  have h65 : (2:ℕ)^65 = 36893488147419103232 := by norm_num
  rw [h65] at hB
  rw [h30]
  have size : 1073741824 * d m < 36893488147419103232 * b m := by unfold b d; omega
  exact size.trans_le (Nat.mul_le_mul_right _ hB)

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b m))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b m)) : Q P (b m) :=
  Original54CrossedRank.buy inv (swapped L m nf) below

#print axioms shield
#print axioms swapped
#print axioms paid
theorem full27form0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (Original54Crossed.B 27 (21652921 + 43046721*m)))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (Original54Crossed.B 27 (21652921 + 43046721*m))) :
    Q P (Original54Crossed.B 27 (21652921 + 43046721*m)) := by
  rw [← b_eq] at nf below ⊢
  exact paid inv L m nf below

#print axioms full27form0
end CollatzConjecture.Row314MiddleFull27.Cell27Form0

namespace CollatzConjecture.Row314MiddleFull27.Cell27Form1
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Original54CrossedRank (Swapped)
open Original54HeightOneBook (pair)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314LocalizedFootprints (LowDonors)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def b (m : ℕ) : ℕ := 35752923666570456370 + 47330370277129322496*m
def d (m : ℕ) : ℕ := 18492530355383738200409746 + 24480747847196240787800064*m

theorem b_eq (m : ℕ) : b m = Original54Crossed.B 27 (3613010 + 4782969*m) := by
  show _ = 5110131764530 + 9895604649984*(3613010 + 4782969*m)
  unfold b; ring

private theorem pairs :
    pair 28 66 (9*35752923666570456370-1) 18492530355383738200409746
      (9*47330370277129322496) 24480747847196240787800064 ∧
    pair 40 78 35752923666570456370 (9*18492530355383738200409746-1)
      47330370277129322496 (9*24480747847196240787800064) := by decide +kernel

theorem contacts (m : ℕ) :
    shortcutStep^[28] (9*b m-1) = shortcutStep^[66] (d m) ∧
    shortcutStep^[40] (b m) = shortcutStep^[78] (9*d m-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*m)-1=(9*a-1)+(9*c)*m := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  unfold b d
  rw [e 35752923666570456370 47330370277129322496 (by norm_num),
    e 18492530355383738200409746 24480747847196240787800064 (by norm_num)]
  exact ⟨lift pairs.1 m, lift pairs.2 m⟩

/-- The companion-six source of the Edge into `d m`. -/
def src (m : ℕ) : ℕ := 10402048324903352737730482 + 13770420664047885443137536*m

private theorem gate9_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314JointOwnOne.tickets81_37[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_37 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314JointOwnOne.tickets81_37[0]'(by decide)).gate.form = ⟨27529138,18874368⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .btickets81_37, _, ticket_mem,
    551120351415387933 + 729583139634020352*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate9_mem,
    27868999498733691104 + 36893488147419103232*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of81_37, by decide +kernel, _, gate9_mem, ?_⟩
  rw [gate9_form]; unfold d; dsimp only; omega

theorem shield (m : ℕ) : Shield (d m) :=
  .seed (.seed (Or.inl (legacy m))) (Or.inr ⟨src m, src_cheap m, edge m⟩)

theorem swapped (L m : ℕ) (nf : ¬Row314StratifiedPrice.Floor LowDonors (b m)) :
    Swapped (Row314MiddleFootprints.weight L) (b m) := by
  have five : b m % 2304 = 2098 := by unfold b; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    unfold Row314OwnThreeFourFive.Raised b; omega
  have one : d m % 576 = 82 := by unfold d; omega
  have hB := Row314MiddleCrossed2533.caller_fee five nr nf
  have hD := Row314MiddleCrossed2533.helper_fee one (shield m)
  have lb : ThreeRow224Price.Live (b m) := by
    have : b m = 2098 + 2304*(b m/2304) := by omega
    rw [this]; exact Original54CrossedRank.h2live _
  have ld : ThreeRow224Price.Live (d m) := by
    have : d m = 82 + 576*(d m/576) := by omega
    rw [this]; exact Original54HeightOneRank.live _
  obtain ⟨up, low⟩ := contacts m
  refine ⟨d m, 28, 66, 40, 78, by unfold d; omega, by unfold d; omega, ?_, up, low⟩
  change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
  rw [ThreeRow314Price.at_open314 ld (by omega), ThreeRow314Price.at_open314 lb (by omega),
    show Row314MiddleRaise.price Row314MiddleFootprints.Allowed (d m) = 2^30 from hD]
  replace hB : 2^65 ≤ Row314MiddleRaise.price Row314MiddleFootprints.Allowed (b m) := hB
  have h30 : (2:ℕ)^30 = 1073741824 := by norm_num
  have h65 : (2:ℕ)^65 = 36893488147419103232 := by norm_num
  rw [h65] at hB
  rw [h30]
  have size : 1073741824 * d m < 36893488147419103232 * b m := by unfold b d; omega
  exact size.trans_le (Nat.mul_le_mul_right _ hB)

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b m))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b m)) : Q P (b m) :=
  Original54CrossedRank.buy inv (swapped L m nf) below

#print axioms shield
#print axioms swapped
#print axioms paid
theorem full27form1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (Original54Crossed.B 27 (3613010 + 4782969*m)))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (Original54Crossed.B 27 (3613010 + 4782969*m))) :
    Q P (Original54Crossed.B 27 (3613010 + 4782969*m)) := by
  rw [← b_eq] at nf below ⊢
  exact paid inv L m nf below

#print axioms full27form1
end CollatzConjecture.Row314MiddleFull27.Cell27Form1

namespace CollatzConjecture.Row314MiddleFull27.Cell27Form2
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Original54CrossedRank (Swapped)
open Original54HeightOneBook (pair)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314LocalizedFootprints (LowDonors)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def b (m : ℕ) : ℕ := 119895804159244807474 + 141991110831387967488*m
def d (m : ℕ) : ℕ := 645977706890733213427090 + 765023370224882524618752*m

theorem b_eq (m : ℕ) : b m = Original54Crossed.B 27 (12116066 + 14348907*m) := by
  show _ = 5110131764530 + 9895604649984*(12116066 + 14348907*m)
  unfold b; ring

private theorem pairs :
    pair 39 72 (9*119895804159244807474-1) 645977706890733213427090
      (9*141991110831387967488) 765023370224882524618752 ∧
    pair 39 72 119895804159244807474 (9*645977706890733213427090-1)
      141991110831387967488 (9*765023370224882524618752) := by decide +kernel

theorem contacts (m : ℕ) :
    shortcutStep^[39] (9*b m-1) = shortcutStep^[72] (d m) ∧
    shortcutStep^[39] (b m) = shortcutStep^[72] (9*d m-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*m)-1=(9*a-1)+(9*c)*m := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  unfold b d
  rw [e 119895804159244807474 141991110831387967488 (by norm_num),
    e 645977706890733213427090 765023370224882524618752 (by norm_num)]
  exact ⟨lift pairs.1 m, lift pairs.2 m⟩

/-- The companion-six source of the Edge into `d m`. -/
def src (m : ℕ) : ℕ := 102195691910448027905458 + 121029087867608368152576*m

private theorem gate9_mem : (Row314FootRank.b729_188[0]'(by decide)) ∈ Row314FootRank.b729_188 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b729_188[0]'(by decide)).form = ⟨26715538,21233664⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314IndependentOwnOne.replace729_227[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_227 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314IndependentOwnOne.replace729_227[0]'(by decide)).gate.form = ⟨9203122,3981312⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .breplace729_227, _, ticket_mem,
    25668847834695703 + 30399297484750848*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨4226482,3359232⟩, _, .b729_188, _, gate9_mem,
    30422338174454168 + 36028797018963968*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of729_188, by decide +kernel, _, gate9_mem, ?_⟩
  rw [gate9_form]; unfold d; dsimp only; omega

theorem shield (m : ℕ) : Shield (d m) :=
  .seed (.seed (Or.inl (legacy m))) (Or.inr ⟨src m, src_cheap m, edge m⟩)

theorem swapped (L m : ℕ) (nf : ¬Row314StratifiedPrice.Floor LowDonors (b m)) :
    Swapped (Row314MiddleFootprints.weight L) (b m) := by
  have five : b m % 2304 = 2098 := by unfold b; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    unfold Row314OwnThreeFourFive.Raised b; omega
  have one : d m % 576 = 82 := by unfold d; omega
  have hB := Row314MiddleCrossed2533.caller_fee five nr nf
  have hD := Row314MiddleCrossed2533.helper_fee one (shield m)
  have lb : ThreeRow224Price.Live (b m) := by
    have : b m = 2098 + 2304*(b m/2304) := by omega
    rw [this]; exact Original54CrossedRank.h2live _
  have ld : ThreeRow224Price.Live (d m) := by
    have : d m = 82 + 576*(d m/576) := by omega
    rw [this]; exact Original54HeightOneRank.live _
  obtain ⟨up, low⟩ := contacts m
  refine ⟨d m, 39, 72, 39, 72, by unfold d; omega, by unfold d; omega, ?_, up, low⟩
  change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
  rw [ThreeRow314Price.at_open314 ld (by omega), ThreeRow314Price.at_open314 lb (by omega),
    show Row314MiddleRaise.price Row314MiddleFootprints.Allowed (d m) = 2^30 from hD]
  replace hB : 2^65 ≤ Row314MiddleRaise.price Row314MiddleFootprints.Allowed (b m) := hB
  have h30 : (2:ℕ)^30 = 1073741824 := by norm_num
  have h65 : (2:ℕ)^65 = 36893488147419103232 := by norm_num
  rw [h65] at hB
  rw [h30]
  have size : 1073741824 * d m < 36893488147419103232 * b m := by unfold b d; omega
  exact size.trans_le (Nat.mul_le_mul_right _ hB)

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b m))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b m)) : Q P (b m) :=
  Original54CrossedRank.buy inv (swapped L m nf) below

#print axioms shield
#print axioms swapped
#print axioms paid
theorem full27form2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (Original54Crossed.B 27 (12116066 + 14348907*m)))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (Original54Crossed.B 27 (12116066 + 14348907*m))) :
    Q P (Original54Crossed.B 27 (12116066 + 14348907*m)) := by
  rw [← b_eq] at nf below ⊢
  exact paid inv L m nf below

#print axioms full27form2
theorem specialized2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (Original54Crossed.B 27 (987841742 + 3486784401*m)))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (Original54Crossed.B 27 (987841742 + 3486784401*m))) :
    Q P (Original54Crossed.B 27 (987841742 + 3486784401*m)) := by
  have eq : 987841742 + 3486784401*m = 12116066 + 14348907*(68+243*m) := by ring
  rw [eq] at nf below ⊢
  exact full27form2 inv L _ nf below
#print axioms specialized2

theorem specialized3 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (Original54Crossed.B 27 (213000764 + 3486784401*m)))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (Original54Crossed.B 27 (213000764 + 3486784401*m))) :
    Q P (Original54Crossed.B 27 (213000764 + 3486784401*m)) := by
  have eq : 213000764 + 3486784401*m = 12116066 + 14348907*(14+243*m) := by ring
  rw [eq] at nf below ⊢
  exact full27form2 inv L _ nf below
#print axioms specialized3

theorem specialized4 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (Original54Crossed.B 27 (2150103209 + 3486784401*m)))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (Original54Crossed.B 27 (2150103209 + 3486784401*m))) :
    Q P (Original54Crossed.B 27 (2150103209 + 3486784401*m)) := by
  have eq : 2150103209 + 3486784401*m = 12116066 + 14348907*(149+243*m) := by ring
  rw [eq] at nf below ⊢
  exact full27form2 inv L _ nf below
#print axioms specialized4

end CollatzConjecture.Row314MiddleFull27.Cell27Form2
