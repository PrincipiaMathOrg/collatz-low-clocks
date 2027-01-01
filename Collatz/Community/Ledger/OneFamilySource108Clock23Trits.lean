import Collatz.Community.Ledger.OriginalSparseFirstFailure
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.OneFamilySource108Clock23Trits

open Function
open OneFamilyChainEndToEnd (V label_iterate S_mod_nine)
open TriplingOneFamilySparseRequests (Q rank_at_sparse)
open TriplingMersenneSupport (S)
open OneFamilyComponentMinimum (HasSmaller)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def candidate (k : ℕ) := 2365439306239+2677850419968*k
def buyer (k : ℕ) := 691437441466+782757789696*k

private theorem meeting (i j x d y e a s t : ℕ)
    (hx : Row314AffineWordReplay.run i x d = some (a,s))
    (hy : Row314AffineWordReplay.run j y e = some (a,s)) :
    OneFamilyComponentMinimum.Joined (x+d*t) (y+e*t) :=
  ⟨i,j,(Row314AffineWordReplay.sound i x d a s hx t).trans
    (Row314AffineWordReplay.sound j y e a s hy t).symm⟩

private theorem funded {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {b y z : ℕ} (hy : 0 < y) (hz : 0 < z)
    (py : 196609*y ≤ b) (pz : 196609*z ≤ b)
    (lo : P b ↔ P z) (hi : P (9*b-1) ↔ P y)
    (below : TriplingAgreementBelowWith V P b) : Q P b := by
  have floor : b ≤ V b := by
    unfold V TriplingOneFamilySparseRequests.rank
    split <;> omega
  have earlier (c : ℕ) (pos : 0 < c) (hit : S c) (lt : c < b) : Q P c := by
    apply below c pos (S_mod_nine hit)
    rw [show V c = c from rank_at_sparse hit]
    omega
  have l := OriginalSparseFirstFailure.paid_of_earlier hp (B := b) earlier hz pz
  have r := OriginalSparseFirstFailure.paid_of_earlier hp (B := b) earlier hy py
  exact lo.trans (l.trans (r.symm.trans hi.symm))

theorem smaller3756 (t : ℕ) : HasSmaller (candidate (3756+19683*t)) := by
  have h : candidate (3756+19683*t) = 10060371616706047+52708129816230144*t := by unfold candidate; omega
  rw [h]
  exact ⟨6876796581047295+36028797018963968*t, by omega, by omega,
    meeting 8 55 10060371616706047 52708129816230144 6876796581047295 36028797018963968 257836321004720237 1350851717672992089 t (by decide +kernel) (by decide +kernel)⟩

theorem smaller12212 (t : ℕ) : HasSmaller (candidate (12212+19683*t)) := by
  have h : candidate (12212+19683*t) = 32704274767955455+52708129816230144*t := by unfold candidate; omega
  rw [h]
  exact ⟨22355103119296511+36028797018963968*t, by omega, by omega,
    meeting 8 55 32704274767955455 52708129816230144 22355103119296511 36028797018963968 838174792002170885 1350851717672992089 t (by decide +kernel) (by decide +kernel)⟩

theorem originalFirst (t : ℕ) :
    OriginalSparseFirstFailure.Callback (buyer (43132334487917344046+109418989131512359209*t)) := by
  have hb : buyer (43132334487917344046+109418989131512359209*t) = 33762170808190732244481183191482+85648566083353260956143230910464*t := by unfold buyer; omega
  rw [hb]
  intro P hp below
  have eq : 9*(33762170808190732244481183191482+85648566083353260956143230910464*t)-1 = 303859537273716590200330648723337+770837094750179348605289078194176*t := by omega
  have low := OneFamilyComponentMinimum.joined_label hp (meeting 30 77 33762170808190732244481183191482 85648566083353260956143230910464 130277289856625714109874175 330490095937149250635300864 1353538359640660663800207229885 3433683820292512484657849089281 t (by decide +kernel) (by decide +kernel))
  have high := OneFamilyComponentMinimum.joined_label hp (meeting 30 88 303859537273716590200330648723337 770837094750179348605289078194176 121997206047722662321455103 309485009821345068724781056 2960188392534124871731053211756307 7509466514979724803946715958257547 t (by decide +kernel) (by decide +kernel))
  exact funded hp (y := 121997206047722662321455103+309485009821345068724781056*t) (z := 130277289856625714109874175+330490095937149250635300864*t)
    (by omega) (by omega) (by omega) (by omega) low (eq.symm ▸ high) below

theorem originalSecond (t : ℕ) :
    OriginalSparseFirstFailure.Callback (buyer (47838793013024984490+109418989131512359209*t)) := by
  have hb : buyer (47838793013024984490+109418989131512359209*t) = 37446187880599884998908519256506+85648566083353260956143230910464*t := by unfold buyer; omega
  rw [hb]
  intro P hp below
  have eq : 9*(37446187880599884998908519256506+85648566083353260956143230910464*t)-1 = 337015690925398964990176673308553+770837094750179348605289078194176*t := by omega
  have low := OneFamilyComponentMinimum.joined_label hp (meeting 30 77 37446187880599884998908519256506 85648566083353260956143230910464 144492719388857394486312959 330490095937149250635300864 1501232015164349751714710456281 3433683820292512484657849089281 t (by decide +kernel) (by decide +kernel))
  have high := OneFamilyComponentMinimum.joined_label hp (meeting 30 88 337015690925398964990176673308553 770837094750179348605289078194176 135309140058701391818915839 309485009821345068724781056 3283194417164432907000071767884359 7509466514979724803946715958257547 t (by decide +kernel) (by decide +kernel))
  exact funded hp (y := 135309140058701391818915839+309485009821345068724781056*t) (z := 144492719388857394486312959+330490095937149250635300864*t)
    (by omega) (by omega) (by omega) (by omega) low (eq.symm ▸ high) below

#print axioms smaller3756
#print axioms smaller12212
#print axioms originalFirst
#print axioms originalSecond

end CollatzConjecture.OneFamilySource108Clock23Trits
