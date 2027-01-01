import Collatz.Community.Ledger.SuffixSafeBandGateCorridor
import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy
import Collatz.Community.Ledger.SuffixSafeBand61151

namespace CollatzConjecture.SuffixSafeWallet.BandGateCorridor
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open private drops_false_iff_stays from Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy
attribute [local irreducible] paperRequests
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000

private theorem compatible (r : RequestRay) (t k : ℕ)
    (par : parent r t=133737130+7213895789838336*k) :
    r.parentBase % common r = 133737130 % common r := by
  have ds : common r ∣ r.parentStride := Nat.gcd_dvd_left _ _
  have dg : common r ∣ 429981696 := Nat.gcd_dvd_right _ _
  have dm : common r ∣ 7213895789838336 := dvd_trans dg (by decide +kernel)
  have a : common r ∣ r.parentStride*t := dvd_mul_of_dvd_left ds _
  have b : common r ∣ 7213895789838336*k := dvd_mul_of_dvd_left dm _
  have ee := congrArg (fun x => x % common r) par
  simpa only [parent,Nat.add_mod,Nat.mod_eq_zero_of_dvd a,Nat.mod_eq_zero_of_dvd b,
    Nat.add_zero,Nat.mod_mod] using ee

private theorem fails_firstRay (t k : ℕ) (hk : 0<k)
    (par : parent firstRay t=133737130+7213895789838336*k) :
    drops (source firstRay t) (Nat.size (source firstRay t)) (source firstRay t) ≠ false := by
  change 154+144*t=133737130+7213895789838336*k at par
  have src : source firstRay t=534948519+2^21*(13759414272*k) := by
    change 615+576*t=534948519+2097152*(13759414272*k)
    omega
  have run := shortcutIterate_add_pow 21 534948519 (13759414272*k)
  have fixed : shortcutStep^[21] 534948519=406685224 ∧ shortcutSlope 21 534948519=1594323 := by decide +kernel
  rw [fixed.1,fixed.2,←src] at run
  have low : shortcutStep^[21] (source firstRay t)<source firstRay t := by
    rw [run,src]
    norm_num
    omega
  have pos : 0<source firstRay t := by rw [src]; positivity
  have fuel : 21≤Nat.size (source firstRay t) := by
    apply (show 2^20 ≤ _ → 20 < _ from Nat.lt_size.mpr)
    rw [src]
    norm_num
    omega
  intro surv
  have stays := (drops_false_iff_stays _ _ _ pos).mp surv 21 fuel
  omega

private theorem fails_secondRay (t k : ℕ) (hk : 0<k)
    (par : parent secondRay t=133737130+7213895789838336*k) :
    drops (source secondRay t) (Nat.size (source secondRay t)) (source secondRay t) ≠ false := by
  change 2353834+1327104*t=133737130+7213895789838336*k at par
  have src : source secondRay t=50151423+2^37*(19683*k) := by
    change 882687+497664*t=50151423+137438953472*(19683*k)
    omega
  have run := shortcutIterate_add_pow 37 50151423 (19683*k)
  have fixed : shortcutStep^[37] 50151423=34352812 ∧ shortcutSlope 37 50151423=94143178827 := by decide +kernel
  rw [fixed.1,fixed.2,←src] at run
  have low : shortcutStep^[37] (source secondRay t)<source secondRay t := by
    rw [run,src]
    norm_num
    omega
  have pos : 0<source secondRay t := by rw [src]; positivity
  have fuel : 37≤Nat.size (source secondRay t) := by
    apply (show 2^36 ≤ _ → 36 < _ from Nat.lt_size.mpr)
    rw [src]
    norm_num
    omega
  intro surv
  have stays := (drops_false_iff_stays _ _ _ pos).mp surv 37 fuel
  omega

/-- The actual secondary gate at 61151 is isolated throughout this arithmetic progression. -/
theorem no_later_gate (k : ℕ) (hk : 0<k) : ¬ S (133737130+7213895789838336*k) := by
  intro h
  obtain ⟨r,mem,live⟩ := List.any_eq_true.mp h
  change liveRay Nat.size r (133737130+7213895789838336*k)=true at live
  unfold liveRay at live
  split at live
  · simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at live
    obtain ⟨par,surv⟩ := live
    rcases corridor mem (compatible _ _ _ par) with er | er
    · subst r; exact fails_firstRay _ _ hk par surv
    · subst r; exact fails_secondRay _ _ hk par surv
  · contradiction

theorem unique_gate (k : ℕ) : S (133737130+7213895789838336*k) ↔ k=0 := by
  cases k with
  | zero => exact ⟨fun _ => rfl,fun _ => Band61151.sparse_133737130⟩
  | succ k => simp [no_later_gate _ (Nat.succ_pos k)]

/-- The original 26-step middle word followed by the original 51-bit
secondary-gate word fixes both physical gate prices, even with a free endpoint. -/
theorem rigid_gate_pair {B C : ℕ} (pb : 0<B) (pc : 0<C) (physical : S C)
    (head : (9*B-1)%67108864=57044985)
    (middle : shortcutStep^[26] (9*B-1)=9*C-1)
    (terminal : C%2251799813685248=133737130) :
    B=16887945898 ∧ C=133737130 ∧ shortcutStep^[51] C=1 := by
  let z := (9*B-1)/67108864
  have inp : 57044985+2^26*z=9*B-1 := by
    change 57044985+67108864*((9*B-1)/67108864)=9*B-1
    omega
  have run := shortcutIterate_add_pow 26 57044985 z
  have fixed : shortcutStep^[26] 57044985=451745 ∧ shortcutSlope 26 57044985=531441 := by decide +kernel
  rw [inp,middle,fixed.1,fixed.2] at run
  have cform : C=50194+59049*z := by
    clear * - run pc
    omega
  have cperiod : (50194+59049*z)%6561=4267 := by
    rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  have cmod : C%6561=4267 := by rw [cform]; exact cperiod
  let q := C/2251799813685248
  have cq : C=133737130+2251799813685248*q := by
    change C=133737130+2251799813685248*(C/2251799813685248)
    rw [←terminal,Nat.mod_add_div]
  have divides : 6561 ∣ 2251799813685248*q := by
    refine ⟨C/6561-20383,?_⟩
    clear * - cq cmod
    omega
  have cop : Nat.Coprime 6561 2251799813685248 := by decide +kernel
  obtain ⟨u,hu⟩ := cop.dvd_of_dvd_mul_left divides
  have eqC : C=133737130+7213895789838336*(2048*u) := by rw [cq,hu]; ring
  rw [eqC] at physical
  have zero := (unique_gate _).mp physical
  have same : C=133737130 := by rw [eqC,zero]
  refine ⟨?_,same,?_⟩
  · change 57044985+67108864*z=9*B-1 at inp
    clear * - inp run same pb
    omega
  · rw [same]
    decide +kernel
end CollatzConjecture.SuffixSafeWallet.BandGateCorridor
