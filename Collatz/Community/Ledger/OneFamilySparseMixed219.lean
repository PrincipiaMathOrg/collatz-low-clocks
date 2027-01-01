import Collatz.Community.Ledger.OneFamilySparseTwoSiblings

namespace CollatzConjecture.OneFamilySparseMixed219

open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ h n : ℕ, P n ↔ P (shortcutStep^[h] n)
  | 0, _ => Iff.rfl
  | h+1, n => by rw [Function.iterate_succ_apply]; exact (inv n).trans (along inv h _)

/-- Independent affordable incoming lower and outgoing upper paths use the caller's original rank. -/
theorem mixed_of_paths {B y z i j : ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P B)
    (yp : 0 < y) (zp : 0 < z) (ly : 196609*y ≤ B) (uz : 196609*z ≤ B)
    (incoming : shortcutStep^[i] y = B) (outgoing : shortcutStep^[j] (9*B-1) = z) :
    (P B ↔ P 1) ∧ (P (9*B-1) ↔ P 1) := by
  have floor : B ≤ V B := by unfold V TriplingOneFamilySparseRequests.rank; split <;> omega
  have pay (x : ℕ) (p : 0 < x) (fee : 196609*x ≤ B) : P x ↔ P 1 :=
    TriplingOneFamilySparseRequests.interval (fuel:=Nat.size) OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below p (fee.trans floor)
  have low := along inv i y
  have high := along inv j (9*B-1)
  rw [incoming] at low
  rw [outgoing] at high
  exact ⟨low.symm.trans (pay y yp ly), high.trans (pay z zp uz)⟩

private def coeff (a s h : ℕ) := (shortcutStep^[h] a, shortcutSlope h a*(s/2^h))

private theorem affine (a s h t : ℕ) (ds : 2^h ∣ s) :
    shortcutStep^[h] (a+s*t) = (coeff a s h).1+(coeff a s h).2*t := by
  obtain ⟨r,rfl⟩ := ds
  unfold coeff
  rw [Nat.mul_assoc, shortcutIterate_add_pow,
    Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide) : 0 < 2^h)]
  simp only [Nat.mul_assoc]

abbrev buyer (t : ℕ) := 568454133522225901990383108969652469760746519012895623360640846394 + 555870963119777160064497376182599318650081206825166725513678087330558348234699421695971001807283421184*t
abbrev lower (t : ℕ) := 2184339064779490243197242226556879286227330993732168263401471 + 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576*t
abbrev upperPayment (t : ℕ) := 2444639888102134686804837683276484481843730049310576356084254 + 2390525899882872924049031898322016641463101073880550463771174655651832418111719646949462291396009*t

theorem raw_address (t : ℕ) : buyer t =
    10+144*(3947598149459902097155438256733697706671850826478441828893339211 + (2^101*3^145)*t) := by
  unfold buyer
  omega

theorem lower_path (t : ℕ) : shortcutStep^[215] (lower t)=buyer t := by
  unfold lower buyer
  rw [affine _ _ _ _ (by decide +kernel)]
  have word : coeff 2184339064779490243197242226556879286227330993732168263401471 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576 215 = (568454133522225901990383108969652469760746519012895623360640846394, 555870963119777160064497376182599318650081206825166725513678087330558348234699421695971001807283421184) := by decide +kernel
  rw [word]

theorem upper_path (t : ℕ) : shortcutStep^[105] (9*buyer t-1)=upperPayment t := by
  have head : 9*buyer t-1 = 5116087201700033117913447980726872227846718671116060610245767617545 + 5002838668077994440580476385643393867850730861426500529623102785975025134112294795263739016265550790656*t := by unfold buyer; omega
  rw [head, affine _ _ _ _ (by decide +kernel)]
  have word : coeff 5116087201700033117913447980726872227846718671116060610245767617545 5002838668077994440580476385643393867850730861426500529623102785975025134112294795263739016265550790656 105 = (2444639888102134686804837683276484481843730049310576356084254, 2390525899882872924049031898322016641463101073880550463771174655651832418111719646949462291396009) := by decide +kernel
  rw [word]

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer t)) :
    (P (buyer t) ↔ P 1) ∧ (P (9*buyer t-1) ↔ P 1) := by
  apply mixed_of_paths inv below _ _ _ _ (lower_path t) (upper_path t)
  all_goals dsimp only [lower, upperPayment, buyer]; omega

theorem original_step : StepOn (fun B => Residual4 B ∧ ∃ t, B=buyer t) := by
  intro P inv B pos hit addr below
  obtain ⟨t,rfl⟩ := addr.2
  obtain ⟨lo,hi⟩ := paid inv t below
  exact lo.trans hi.symm

#print axioms lower_path
#print axioms upper_path
#print axioms paid
#print axioms original_step
end CollatzConjecture.OneFamilySparseMixed219
