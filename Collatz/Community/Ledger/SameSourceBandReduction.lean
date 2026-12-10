import Collatz.Community.Ledger.TriplingForwardBandResidual
import Collatz.Community.Ledger.OriginalWalletBandSources
import Collatz.Community.Ledger.ComponentPacketSourceRule

/-! A source needs an ordinary smaller orbit-mate only if it stays live and
one of its own requested parents passes the physical residual-band test. -/
namespace CollatzConjecture.SameSourceBandReduction

open Function TriplingOneFamilySparseRequests
open OneFamilyComponentMinimum (HasSmaller)
open TriplingForwardBandResidual (ResidualBand bandPair)
open private HasWalletLabel labels_of_old label_of_search from Collatz.Community.Ledger.TriplingFullHorizonResidual
open private forward_label from Collatz.Community.Ledger.TriplingForwardBandResidual

/-- Each successful older test or bounded forward-band test places the labels
of both physical arms in the wallet at the same physical parent. -/
theorem outside_wallet_labels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) {B : ℕ}
    (phase : B % 144 = 10) (outside : ¬ ResidualBand B) :
    (∃ y, 0<y ∧ 196609*y≤B ∧ (P B ↔ P y)) ∧
      (∃ z, 0<z ∧ 196609*z≤B ∧ (P (9*B-1) ↔ P z)) := by
  by_cases old : TriplingFullHorizonResidual.Residual4 B
  · have accepted : bandPair B = true := by
      cases h : bandPair B with
      | true => rfl
      | false => exact False.elim (outside ⟨old,h⟩)
    obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp accepted
    exact ⟨forward_label hp lo,forward_label hp hi⟩
  · let k := B/144
    have index : 10+144*k=B := by dsimp [k]; omega
    have accepted : TriplingFullHorizonResidual.test4 k = true := by
      cases h : TriplingFullHorizonResidual.test4 k with
      | true => rfl
      | false => exact False.elim (old h)
    have paid : HasWalletLabel P (10+144*k) (10+144*k) ∧
        HasWalletLabel P (10+144*k) (9*(10+144*k)-1) := by
      obtain yes | both := Bool.or_eq_true_iff.mp accepted
      · exact labels_of_old hp yes
      · obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp both
        exact ⟨label_of_search hp lo,label_of_search hp hi⟩
    simpa only [index,HasWalletLabel] using paid

private def residualBandTest (B : ℕ) : Bool :=
  !(TriplingFullHorizonResidual.test4 (B/144)) && !(bandPair B)

private theorem residualBandTest_iff (B : ℕ) :
    residualBandTest B = true ↔ ResidualBand B := by
  change (!(TriplingFullHorizonResidual.test4 (B/144)) && !(bandPair B)) = true ↔
    TriplingFullHorizonResidual.test4 (B/144) = false ∧ bandPair B = false
  simp only [Bool.and_eq_true,Bool.not_eq_true']

private def bandAt (r : RequestRay) (n : ℕ) : Bool :=
  let t := (n-r.sourceBase)/r.sourceStride
  decide (source r t=n) && residualBandTest (parent r t)

/-- The source must be live; a retained request *at that source* must have its
physical parent in the historical ResidualBand. -/
def bandSource (rays : List RequestRay) (n : ℕ) : Bool :=
  decide (1<n) && !(drops n n.size n) && rays.any (fun r => bandAt r n)

theorem sourceStride_pos {rays : List RequestRay} {K : ℕ} (bounds : RayBounds rays K)
    {r : RequestRay} (mem : r ∈ rays) : 0 < r.sourceStride := by
  obtain ⟨parentPos,price⟩ := bounds r mem
  by_contra! zero
  have d : r.sourceStride=0 := by omega
  let t := K*r.sourceBase
  have cost := (price t).2.2
  change r.parentBase+r.parentStride*t < K*(r.sourceBase+r.sourceStride*t) at cost
  simp only [d,Nat.zero_mul,Nat.add_zero] at cost
  have grows : t ≤ r.parentStride*t := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right t parentPos
  change r.parentBase+r.parentStride*t < t at cost
  omega

theorem bandSource_iff {rays : List RequestRay} (bounds : RayBounds rays 196609) (n : ℕ) :
    bandSource rays n = true ↔ 1 < n ∧ drops n n.size n = false ∧
      ∃ r ∈ rays, ∃ t, source r t = n ∧ ResidualBand (parent r t) := by
  simp only [bandSource,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,List.any_eq_true,
    bandAt,residualBandTest_iff]
  constructor
  · rintro ⟨⟨large,live⟩,r,mem,hit,band⟩
    exact ⟨large,live,r,mem,_,hit,band⟩
  · rintro ⟨large,live,r,mem,t,hit,band⟩
    have ct : (n-r.sourceBase)/r.sourceStride=t := by
      rw [←hit]
      change (r.sourceBase+r.sourceStride*t-r.sourceBase)/r.sourceStride=t
      rw [Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (sourceStride_pos bounds mem)]
    exact ⟨⟨large,live⟩,r,mem,ct ▸ hit,ct ▸ band⟩

/-- The executable incidence test implements @mali's published source predicate. -/
theorem test_iff_published {rays : List RequestRay} (bounds : RayBounds rays 196609) (n : ℕ) :
    bandSource rays n = true ↔ OriginalWalletBandSources.BandSource rays n :=
  bandSource_iff bounds n

/-- A successful wallet test pays below the source of this very request. -/
theorem compare_below_source {rays : List RequestRay} (bounds : RayBounds rays 196609)
    {r : RequestRay} (mem : r ∈ rays) (t : ℕ) {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (settled : ∀ y, 0<y → y<source r t → (P y ↔ P 1))
    (outside : ¬ ResidualBand (parent r t)) : Q P (parent r t) := by
  obtain ⟨_, profile, tariff⟩ := (bounds r mem).2 t
  obtain ⟨⟨y,yp,py,lo⟩,⟨z,zp,pz,hi⟩⟩ := outside_wallet_labels hp profile outside
  exact (lo.trans (settled y yp (by omega))).trans (hi.trans (settled z zp (by omega))).symm

/-- Every invariant label is constant provided the selected sources have
smaller positive ordinary orbit-mates. -/
theorem constant_of_band_source {rays : List RequestRay} (raw : SourceRule rays)
    (bounds : RayBounds rays 196609) (smaller : ∀ n, bandSource rays n = true → HasSmaller n)
    {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (n : ℕ) :
    0<n → (P n ↔ P 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro pn
    by_cases one : n=1
    · rw [one]
    have large : 1<n := by omega
    have finish (h : ∃ y, 0<y ∧ y<n ∧ (P n ↔ P y)) : P n ↔ P 1 := by
      obtain ⟨y,yp,ly,lab⟩ := h
      exact lab.trans (ih y ly yp)
    cases live : drops n n.size n with
    | true => exact finish (drops_sound hp n n.size n live)
    | false =>
      by_cases selected : bandSource rays n = true
      · exact finish (OneFamilyComponentMinimum.hasSmaller_sound P hp n (smaller n selected))
      · apply finish (raw P hp n large ?_)
        intro r mem t hit
        apply compare_below_source bounds mem t hp
        · intro y py lt
          exact ih y (hit ▸ lt) py
        · exact fun hb => selected ((bandSource_iff bounds n).mpr ⟨large,live,r,mem,t,hit,hb⟩)

theorem convergence_iff_band_source {rays : List RequestRay} (raw : SourceRule rays)
    (bounds : RayBounds rays 196609) :
    (∀ n, 0<n → ReachesOne n) ↔ ∀ n, bandSource rays n = true → HasSmaller n := by
  constructor
  · intro all n hn
    have large := ((bandSource_iff bounds n).mp hn).1
    obtain ⟨i,hit⟩ := (reachesOne_iff_shortcut n).mp (all n (by omega))
    exact ⟨1,by decide,large,i,0,hit⟩
  · intro smaller n pn
    exact (constant_of_band_source raw bounds smaller
      OneFamilyChainEndToEnd.reachesOne_shortcut_invariant n pn).mpr
        ((reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩)

/-- The original 18,822-ray paper table with its original physical residual. -/
theorem original_step_iff_band_source : OneFamilyChainEndToEnd.StepOnS ↔
    ∀ n, bandSource TriplingMersenneSupport.paperRequests n = true → HasSmaller n :=
  OriginalWalletBandSources.stepOnS_iff_bandSource.trans (by
    constructor
    · exact fun h n test => h n ((test_iff_published OneFamilyPaperRequestBounds.paper_ray_bounds n).mp test)
    · exact fun h n witness => h n ((test_iff_published OneFamilyPaperRequestBounds.paper_ray_bounds n).mpr witness))

/-- The same source criterion on the retained requests. -/
theorem old_step_iff_band_source : OneFamilyChainEndToEnd.StepOnS ↔
    ∀ n, bandSource ComponentPacketSourceRule.remaining n = true → HasSmaller n :=
  OneFamilyPaperSourceRule.collatz_iff_stepOnS.symm.trans
    (convergence_iff_band_source ComponentPacketSourceRule.source_rule ComponentPacketSourceRule.bounds)

#print axioms outside_wallet_labels
#print axioms constant_of_band_source
#print axioms original_step_iff_band_source
#print axioms old_step_iff_band_source
end CollatzConjecture.SameSourceBandReduction
