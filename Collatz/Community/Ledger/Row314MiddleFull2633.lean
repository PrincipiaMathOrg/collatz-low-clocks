import Collatz.Community.Ledger.Row314MiddleCrossed2533

/-! Full crossed payments for two non-Floor classes in think-61704dec5d4a. -/

namespace CollatzConjecture.Row314MiddleFull2633.Cell26Form0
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

def b (m : ℕ) : ℕ := 58246146284904727858 + 212986666247081951232*m
def d (m : ℕ) : ℕ := 1412190403516275773991634 + 5163907749017957041176576*m

theorem b_eq (m : ℕ) : b m = Original54Crossed.B 26 (11772124 + 43046721*m) := by
  show _ = 3787610604850 + 4947802324992*(11772124 + 43046721*m)
  unfold b; ring

private theorem pairs :
    pair 27 59 (9*58246146284904727858-1) 1412190403516275773991634
      (9*212986666247081951232) 5163907749017957041176576 ∧
    pair 39 71 58246146284904727858 (9*1412190403516275773991634-1)
      212986666247081951232 (9*5163907749017957041176576) := by decide +kernel

theorem contacts (m : ℕ) :
    shortcutStep^[27] (9*b m-1) = shortcutStep^[59] (d m) ∧
    shortcutStep^[39] (b m) = shortcutStep^[71] (9*d m-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*m)-1=(9*a-1)+(9*c)*m := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  unfold b d
  rw [e 58246146284904727858 212986666247081951232 (by norm_num),
    e 1412190403516275773991634 5163907749017957041176576 (by norm_num)]
  exact ⟨lift pairs.1 m, lift pairs.2 m⟩

/-- The companion-six source of the Edge into `d m`. -/
def src (m : ℕ) : ℕ := 62834887949424135695794 + 229766158998662761414656*m

private theorem gate9_mem : (Row314FootRank.b729_132[0]'(by decide)) ∈ Row314FootRank.b729_132 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b729_132[0]'(by decide)).form = ⟨89189074,75497472⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314IndependentOwnOne.replace243_119[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_119 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314IndependentOwnOne.replace243_119[0]'(by decide)).gate.form = ⟨1977778,1327104⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .breplace243_119, _, ticket_mem,
    47347372888201779 + 173133498956120064*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨3968434,3359232⟩, _, .b729_132, _, gate9_mem,
    18705134968178480 + 68398419340689408*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of729_132, by decide +kernel, _, gate9_mem, ?_⟩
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
  refine ⟨d m, 27, 59, 39, 71, by unfold d; omega, by unfold d; omega, ?_, up, low⟩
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
theorem full26 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (Original54Crossed.B 26 (11772124 + 43046721*m)))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (Original54Crossed.B 26 (11772124 + 43046721*m))) :
    Q P (Original54Crossed.B 26 (11772124 + 43046721*m)) := by
  rw [← b_eq] at nf below ⊢
  exact paid inv L m nf below

#print axioms full26
end CollatzConjecture.Row314MiddleFull2633.Cell26Form0

namespace CollatzConjecture.Row314MiddleFull2633.Cell33Form0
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

def b (m : ℕ) : ℕ := 12396570839839662755122 + 13631146639813244878848*m
def d (m : ℕ) : ℕ := 400743385170949214816487058 + 440653461249532334180401152*m

theorem b_eq (m : ℕ) : b m = Original54Crossed.B 33 (39147970 + 43046721*m) := by
  show _ = 152817770515762 + 316659348799488*(39147970 + 43046721*m)
  unfold b; ring

private theorem pairs :
    pair 29 63 (9*12396570839839662755122-1) 400743385170949214816487058
      (9*13631146639813244878848) 440653461249532334180401152 ∧
    pair 45 79 12396570839839662755122 (9*400743385170949214816487058-1)
      13631146639813244878848 (9*440653461249532334180401152) := by decide +kernel

theorem contacts (m : ℕ) :
    shortcutStep^[29] (9*b m-1) = shortcutStep^[63] (d m) ∧
    shortcutStep^[45] (b m) = shortcutStep^[79] (9*d m-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*m)-1=(9*a-1)+(9*c)*m := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  unfold b d
  rw [e 12396570839839662755122 13631146639813244878848 (by norm_num),
    e 400743385170949214816487058 440653461249532334180401152 (by norm_num)]
  exact ⟨lift pairs.1 m, lift pairs.2 m⟩

/-- The companion-six source of the Edge into `d m`. -/
def src (m : ℕ) : ℕ := 225418154158658933334273970 + 247867571952861937976475648*m

private theorem gate9_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314IndependentOwnOne.replace729_281[5]'(by decide)) ∈ Row314IndependentOwnOne.replace729_281 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314IndependentOwnOne.replace729_281[5]'(by decide)).gate.form = ⟨1883041714,1358954496⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .breplace729_281, _, ticket_mem,
    165876160550013686 + 182395784908505088*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate9_mem,
    603936669878094278693 + 664082786653543858176*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of81_64, by decide +kernel, _, gate9_mem, ?_⟩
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
  refine ⟨d m, 29, 63, 45, 79, by unfold d; omega, by unfold d; omega, ?_, up, low⟩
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
theorem full33 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (Original54Crossed.B 33 (39147970 + 43046721*m)))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (Original54Crossed.B 33 (39147970 + 43046721*m))) :
    Q P (Original54Crossed.B 33 (39147970 + 43046721*m)) := by
  rw [← b_eq] at nf below ⊢
  exact paid inv L m nf below

#print axioms full33
end CollatzConjecture.Row314MiddleFull2633.Cell33Form0
