import Collatz.Community.Ledger.Row314MiddleCrossed2533

/-! A crossed own-one helper for the WHOLE cell-29 Middle-Kept companion-five class
`q ≡ 34821528 (mod 3^16)` of `Original54Crossed.B 29 q`.

For `b m = B 29 (34821528 + 43046721*m)` the helper is
`d m = 8468399965777820004785554 + 10468720619376572066955264*m` (`= 12288*b m + 3718546`) with
`T^31 (9 b - 1) = T^43 d` and `T^31 b = T^43 (9 d - 1)`.
`d m` is in the Middle `Shield` for every `m`: it is a `LegacyH1` point of companion book `b729_491`
(gate 12) and the `Edge` image (book `b729_491`, gate 12, `t = 315116668251025084 + 389550372651270144 m`)
of a companion-six source on the first ticket gate of the `Used` list `replace243_129` (so `SixDonor`,
hence `CheapSix`). Its Middle fee is `2^30`, the caller's is `≥ 2^65` off `Floor`, so the crossed pair is
`Swapped` at `Row314MiddleFootprints.weight L`. Part think-61704dec5d4a. -/

namespace CollatzConjecture.Row314MiddleCell29Partner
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

def b (m : ℕ) : ℕ := 689160153464991862066 + 851946664988327804928*m
def d (m : ℕ) : ℕ := 8468399965777820004785554 + 10468720619376572066955264*m

theorem b_eq (m : ℕ) : b m = Original54Crossed.B 29 (34821528 + 43046721*m) := by
  show _ = 4672295750962 + 19791209299968*(34821528 + 43046721*m)
  unfold b; ring

private theorem pairs :
    pair 31 43 (9*689160153464991862066-1) 8468399965777820004785554
      (9*851946664988327804928) 10468720619376572066955264 ∧
    pair 31 43 689160153464991862066 (9*8468399965777820004785554-1)
      851946664988327804928 (9*10468720619376572066955264) := by decide +kernel

theorem contacts (m : ℕ) :
    shortcutStep^[31] (9*b m-1) = shortcutStep^[43] (d m) ∧
    shortcutStep^[31] (b m) = shortcutStep^[43] (9*d m-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*m)-1=(9*a-1)+(9*c)*m := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  unfold b d
  rw [e 689160153464991862066 851946664988327804928 (by norm_num),
    e 8468399965777820004785554 10468720619376572066955264 (by norm_num)]
  exact ⟨lift pairs.1 m, lift pairs.2 m⟩

/-- The companion-six source of the Edge into `d m`. -/
def src (m : ℕ) : ℕ := 1058549995722227500598194 + 1308590077422071508369408*m

private theorem gate9_mem : (Row314FootRank.b729_491[12]'(by decide)) ∈ Row314FootRank.b729_491 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b729_491[12]'(by decide)).form = ⟨44981650,26873856⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314IndependentOwnOne.replace243_129[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_129 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314IndependentOwnOne.replace243_129[0]'(by decide)).gate.form = ⟨7226290,4718592⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .breplace243_129, _, ticket_mem,
    224335987456052037 + 277326388342554624*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨5622706,3359232⟩, _, .b729_491, _, gate9_mem,
    315116668251025084 + 389550372651270144*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of729_491, by decide +kernel, _, gate9_mem, ?_⟩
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
  refine ⟨d m, 31, 43, 31, 43, by unfold d; omega, by unfold d; omega, ?_, up, low⟩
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

/-- The cell-29 Middle-Kept caller on `q = 34821528 + 3^16*m` is paid at the Middle rank
whenever it is outside `Floor` (the only branch where it is still open). -/
theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b m))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b m)) : Q P (b m) :=
  Original54CrossedRank.buy inv (swapped L m nf) below

#print axioms shield
#print axioms swapped
#print axioms paid
end CollatzConjecture.Row314MiddleCell29Partner
