import Collatz.Community.Ledger.Row314MiddleCell15TwoHelper

/-!
# Cell-15 dyadic Shield payment on the `322609177229 mod 892616806656` Kept class

From `@ryansandford`'s `n-fccced4aa4`: at `q = 322609177229 + 892616806656*(26 + 512*n)` the caller
`B = Original54Crossed.B 15 q` is bought by one own-one Shield helper `F = b2187_1230[2]`
(book source CheapSix via `replace243_119[0]`) with crossed contacts
`T^30 (9B-1) = T^54 F` and `T^39 B = T^63 (9F-1)`, at both `Row314MiddleFootprints.weight L` and
`Row314ShieldFloor.joint L`, using only original `Below` at `B`.
-/

namespace CollatzConjecture.Row314Cell15DyadicShield
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Original54HeightOneBook (pair)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314LocalizedFootprints (LowDonors)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def b (m : ℕ) : ℕ := 888252149436551944498 + 17251919966013638049792 * m
def f (m : ℕ) : ℕ := 20442247151661605305634194 + 397035922749689251724525568 * m

theorem b_eq (m : ℕ) :
    b m = Original54Crossed.B 15 (322609177229 + 892616806656 * (26 + 512 * m)) := by
  show _ = 27154738 + 37748736 * (322609177229 + 892616806656 * (26 + 512 * m))
  dsimp only [b]; ring

private theorem pair1 :
    pair 30 54 (9 * 888252149436551944498 - 1) 20442247151661605305634194
      (9 * 17251919966013638049792) 397035922749689251724525568 := by decide +kernel

private theorem pair2 :
    pair 39 63 888252149436551944498 (9 * 20442247151661605305634194 - 1)
      17251919966013638049792 (9 * 397035922749689251724525568) := by decide +kernel

theorem contacts (m : ℕ) :
    shortcutStep^[30] (9 * b m - 1) = shortcutStep^[54] (f m) ∧
    shortcutStep^[39] (b m) = shortcutStep^[63] (9 * f m - 1) := by
  have lin (a c : ℕ) (non : 0 < a) : 9 * (a + c * m) - 1 = (9 * a - 1) + (9 * c) * m := by
    rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  dsimp only [b, f]
  rw [lin 888252149436551944498 17251919966013638049792 (by norm_num),
    lin 20442247151661605305634194 397035922749689251724525568 (by norm_num)]
  exact ⟨lift pair1 m, lift pair2 m⟩

def src (m : ℕ) : ℕ := 2368672398497471851954 + 46005119909369701466112 * m

private theorem gate_mem : (Row314FootRank.b2187_1230[2]'(by decide)) ∈ Row314FootRank.b2187_1230 :=
  List.getElem_mem _
private theorem gate_form :
    (Row314FootRank.b2187_1230[2]'(by decide)).form = ⟨135896157586, 86973087744⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314IndependentOwnOne.replace243_119[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_119 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314IndependentOwnOne.replace243_119[0]'(by decide)).gate.form = ⟨1977778, 1327104⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  refine Or.inl ⟨by dsimp only [src]; omega, _, .breplace243_119, _, ticket_mem,
    1784843085769819 + 34665798542819328 * m, ?_⟩
  rw [ticket_form]; dsimp only [src, value]; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (f m) := by
  refine ⟨⟨15746482, 10077696⟩, _, .b2187_1230, _, gate_mem,
    235041064792732 + 4565043429507072 * m, ?_, ?_⟩
  · dsimp only [src, value]; ring
  · rw [gate_form]; dsimp only [f, value]; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (f m) := by
  refine ⟨by dsimp only [f]; omega, _, .of2187_1230, by decide +kernel, _, gate_mem, ?_⟩
  rw [gate_form]; dsimp only [f]; omega

theorem shield (m : ℕ) : Shield (f m) :=
  .seed (.seed (Or.inl (legacy m))) (Or.inr ⟨src m, src_cheap m, edge m⟩)

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b m) → Q P (b m)) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b m) → Q P (b m)) := by
  have five : b m % 2304 = 2098 := by dsimp only [b]; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    rw [b_eq]; exact Row314MiddleCrossed2533.not_raised 15 _ (by rw [← b_eq]; exact five)
  have nf : ¬Row314StratifiedPrice.Floor LowDonors (b m) := by
    rw [b_eq]; exact Row314MiddleFourParallel.Cell15Form2.noFloor _
  have lb : ThreeRow224Price.Live (b m) := by
    rw [show b m = 2098 + 2304 * (b m / 2304) by omega]; exact Original54CrossedRank.h2live _
  have one : f m % 576 = 82 := by dsimp only [f]; omega
  have size : 1073741824 * f m < 36893488147419103232 * b m := by dsimp only [f, b]; omega
  have fpos : 0 < f m := by dsimp only [f]; omega
  have fmod : f m % 9 = 1 := by dsimp only [f]; omega
  obtain ⟨up, low⟩ := contacts m
  have sc := shield m
  constructor
  · intro below
    refine Row314MiddleFull19.buyX inv fpos fmod ?_ up low below
    change ThreeRow314Price.weight L _ _ (f m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleCrossed2533.helper_fee one sc)
      (Row314MiddleCrossed2533.caller_fee five nr nf) size
  · intro below
    refine Row314MiddleFull19.buyX inv fpos fmod ?_ up low below
    change ThreeRow314Price.weight L _ _ (f m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleFull19.joint_helper_fee one sc)
      (Row314MiddleFull19.joint_caller_fee five nr nf) size

/-- The second dyadic cell-15 Kept payment of `n-fccced4aa4` at the Middle weight. -/
theorem kept15_shield {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L n : ℕ)
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P
      (Original54Crossed.B 15 (322609177229 + 892616806656 * (26 + 512 * n)))) :
    Q P (Original54Crossed.B 15 (322609177229 + 892616806656 * (26 + 512 * n))) := by
  rw [← b_eq] at below ⊢
  exact (paid inv L n).1 below

/-- The same at `Row314ShieldFloor.joint L`. -/
theorem kept15_shield_joint {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L n : ℕ)
    (below : TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P
      (Original54Crossed.B 15 (322609177229 + 892616806656 * (26 + 512 * n)))) :
    Q P (Original54Crossed.B 15 (322609177229 + 892616806656 * (26 + 512 * n))) := by
  rw [← b_eq] at below ⊢
  exact (paid inv L n).2 below

#print axioms kept15_shield
#print axioms kept15_shield_joint
end CollatzConjecture.Row314Cell15DyadicShield
