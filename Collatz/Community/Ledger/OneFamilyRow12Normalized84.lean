import Collatz.Community.Ledger.OriginalSparseFirstFailure
import Collatz.Community.Ledger.TriplingSurvivingSourceTransfer

namespace CollatzConjecture.OneFamilyRow12Normalized84
open Function
open OneFamilyChainEndToEnd (V label_iterate S_mod_nine)
open TriplingOneFamilySparseRequests (Q rank_at_sparse)
open TriplingMersenneSupport (S)
open private on_ray from Collatz.Community.Ledger.TriplingSurvivingSourceTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

private theorem same_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (i j a d b e t : ℕ) (left : 2^i ∣ d) (right : 2^j ∣ e)
    (base : TriplingOneFamilyEvenMergers.iter i a = TriplingOneFamilyEvenMergers.iter j b)
    (slope : TriplingOneFamilyEvenMergers.derivative i a * (d/2^i) =
      TriplingOneFamilyEvenMergers.derivative j b * (e/2^j)) :
    P (a+d*t) ↔ P (b+e*t) := by
  have eq : shortcutStep^[i] (a+d*t) = shortcutStep^[j] (b+e*t) := by
    rw [on_ray i a d t left, on_ray j b e t right, base, slope]
  rw [label_iterate hp i (a+d*t), eq]
  exact (label_iterate hp j (b+e*t)).symm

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
    exact lt.trans_le floor
  have l := OriginalSparseFirstFailure.paid_of_earlier hp (B := b) earlier hz pz
  have r := OriginalSparseFirstFailure.paid_of_earlier hp (B := b) earlier hy py
  exact lo.trans (l.trans (r.symm.trans hi.symm))

/-- The two normalized physical heads meet for all natural lifts. -/
theorem normalized {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (11134+19342813113834066795298816*t) ↔ P (349428098746214+606997971330973752638159745863122944*t) := by
  exact same_label hp 84 84 11134 19342813113834066795298816 349428098746214 606997971330973752638159745863122944 t
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Variable approach clocks can be supplied to the normalized heads. -/
theorem original_of_prefixes {b y z i j l t : ℕ} (hy : 0 < y) (hz : 0 < z)
    (py : 196609*y ≤ b) (pz : 196609*z ≤ b)
    (lower : shortcutStep^[l] b = z)
    (from_small : shortcutStep^[i] y = 11134+19342813113834066795298816*t)
    (from_upper : shortcutStep^[j] (9*b-1) = 349428098746214+606997971330973752638159745863122944*t) :
    OriginalSparseFirstFailure.Callback b := by
  intro P hp below
  have lo := label_iterate hp l b
  rw [lower] at lo
  have left := label_iterate hp i y
  rw [from_small] at left
  have right := label_iterate hp j (9*b-1)
  rw [from_upper] at right
  exact funded hp hy hz py pz lo (right.trans ((normalized hp t).symm.trans left.symm)) below

def buyer (t : ℕ) := 5644832857208799699360955703721750925268715396078543626888232739639738+17708393895808615970039799291286083421800235156155550152196424598552576*t
def small (t : ℕ) := 17481407568425225200017498764450055733229903843866284142400372735+54840888810287237338888970866103963167430779961910555364791681024*t
def low (t : ℕ) := 911364120353930673349417432315482694745313842849917303106615801+2859038563936272872502919636631004771652572368025627890250940416*t

/-- Literal shell h=96, native cofactor k=488507384323163396288917898368217149837376204506694762+2^180*t. -/
theorem original (t : ℕ) : OriginalSparseFirstFailure.Callback (buyer t) := by
  intro P hp below
  have lo : P (buyer t) ↔ P (low t) := by
    exact same_label hp 124 0 5644832857208799699360955703721750925268715396078543626888232739639738 17708393895808615970039799291286083421800235156155550152196424598552576 911364120353930673349417432315482694745313842849917303106615801 2859038563936272872502919636631004771652572368025627890250940416 t
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have eq : 9*buyer t-1 = 50803495714879197294248601333495758327418438564706892641994094656757641+159375545062277543730358193621574750796202116405399951369767821386973184*t := by unfold buyer; omega
  have hi : P (9*buyer t-1) ↔ P (small t) := by
    rw [eq]
    exact same_label hp 208 158 50803495714879197294248601333495758327418438564706892641994094656757641 159375545062277543730358193621574750796202116405399951369767821386973184 17481407568425225200017498764450055733229903843866284142400372735 54840888810287237338888970866103963167430779961910555364791681024 t
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact funded hp (by unfold small; omega) (by unfold low; omega)
    (by unfold buyer small; omega) (by unfold buyer low; omega) lo hi below

#print axioms normalized
#print axioms original_of_prefixes
#print axioms original
end CollatzConjecture.OneFamilyRow12Normalized84
