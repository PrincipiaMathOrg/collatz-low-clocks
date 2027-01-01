import Collatz.Community.Ledger.TauRankReduction

/-!
# The computable source rank and row-zero ownership

Fable proposed scanning each parent's live paper requests, starting the minimum
at `9*B`. We identify this scan with the published `TauRankReduction.Vtau`
capped at the same value and apply the published source-budget interval to
this precise rank. At a row-zero-owned parent the two ordinary meeting
receipts reduce to one smaller start meeting `4*B-1`. The literal paper
parent `369946` has both a live row-zero source and a live source below itself.
-/
namespace CollatzConjecture.OriginalCappedSourceRank

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
  LeastLiveSourceRank StepFailsAtComponentMin

/-- Fable's computable scan, with the off-support value included in the minimum. -/
def wallet (fuel : ℕ → ℕ) (B : ℕ) : List RequestRay → ℕ
  | [] => 9*B
  | r :: rs =>
    if liveRay fuel r B then
      min (source r ((B-r.parentBase)/r.parentStride)) (wallet fuel B rs)
    else wallet fuel B rs

theorem le_wallet_iff (fuel : ℕ → ℕ) (B x : ℕ) (rays : List RequestRay) :
    x ≤ wallet fuel B rays ↔ x ≤ 9*B ∧
      ∀ r ∈ rays, liveRay fuel r B = true →
        x ≤ source r ((B-r.parentBase)/r.parentStride) := by
  induction rays with
  | nil => simp [wallet]
  | cons r rs ih =>
    cases h : liveRay fuel r B <;> simp [wallet, h, le_min_iff, ih]
    tauto

private theorem live_coordinates {fuel : ℕ → ℕ} {r : RequestRay} {B : ℕ}
    (h : liveRay fuel r B = true) :
    let t := (B-r.parentBase)/r.parentStride
    parent r t=B ∧ drops (source r t) (fuel (source r t)) (source r t) = false := by
  unfold liveRay at h
  split at h
  · simpa using h
  · contradiction

private theorem recorded {fuel : ℕ → ℕ} {rays : List RequestRay} {B : ℕ}
    {r : RequestRay} (mem : r ∈ rays) (h : liveRay fuel r B = true) :
    LiveFor fuel rays B (source r ((B-r.parentBase)/r.parentStride)) :=
  ⟨r, mem, _, rfl, live_coordinates h⟩

theorem wallet_le_live {fuel : ℕ → ℕ} {rays : List RequestRay} {K B x : ℕ}
    (bounds : RayBounds rays K) (h : LiveFor fuel rays B x) :
    wallet fuel B rays ≤ x := by
  rcases h with ⟨r, mem, t, rfl, rfl, live⟩
  obtain ⟨stride, price⟩ := bounds r mem
  have key := ((le_wallet_iff fuel (parent r t) _ rays).mp le_rfl).2 r mem
    (liveRay_of_survives stride (price t).2.1 live)
  have cofactor : (parent r t-r.parentBase)/r.parentStride=t := by
    simp only [parent, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ stride]
  rwa [cofactor] at key

private theorem wallet_off {fuel : ℕ → ℕ} {rays : List RequestRay} {B : ℕ}
    (h : sparse fuel rays B=false) : wallet fuel B rays=9*B := by
  apply le_antisymm ((le_wallet_iff fuel B _ rays).mp le_rfl).1
  apply (le_wallet_iff fuel B _ rays).mpr
  refine ⟨le_rfl, fun r mem live => ?_⟩
  have hit : sparse fuel rays B=true := List.any_eq_true.mpr ⟨r,mem,live⟩
  simp_all

/-- The scan computes precisely the capped version of the established rank. -/
theorem wallet_eq {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (bounds : RayBounds rays K) (B : ℕ) :
    wallet fuel B rays = min (9*B) (TauRankReduction.Vtau fuel rays B) := by
  cases hit : sparse fuel rays B with
  | false => rw [wallet_off hit, TauRankReduction.vtau_off hit]; omega
  | true =>
    rw [TauRankReduction.vtau_sparse hit]
    obtain ⟨r, mem, t, _, par, _, live⟩ := sparse_iff.mp hit
    have represented : ∃ x, LiveFor fuel rays B x := ⟨_,r,mem,t,rfl,par,live⟩
    apply le_antisymm
    · exact le_min ((le_wallet_iff fuel B _ rays).mp le_rfl).1
        (wallet_le_live bounds (tau_spec represented))
    · apply (le_wallet_iff fuel B _ rays).mpr
      refine ⟨min_le_left _ _, fun r mem live => ?_⟩
      obtain ⟨r', mem', u, src, eq, good⟩ := recorded mem live
      have le := tau_le mem' good
      rw [src,eq] at le
      exact (min_le_right _ _).trans le

abbrev rank (fuel : ℕ → ℕ) (rays : List RequestRay) (B : ℕ) := wallet fuel B rays

theorem interval {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B n : ℕ}
    (below : TriplingAgreementBelowWith (rank fuel rays) P B)
    (pos : 0<n) (lt : n<rank fuel rays B) : P n ↔ P 1 := by
  apply TriplingRequestSourceRank.interval_of_source_budget (fuel := fuel)
    raw bounds hp (N := n) ?_ below pos le_rfl
  intro r mem t le live
  exact (wallet_le_live bounds ⟨r,mem,t,rfl,rfl,live⟩).trans_lt (le.trans_lt lt)

/-- Callback reduction with the exact computational default of the scan. -/
theorem agreement {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (callback : ∀ B, 0<B → sparse fuel rays B=true →
      TriplingAgreementBelowWith (rank fuel rays) P B → Q P B)
    {B : ℕ} (pos : 0<B) (adm : B%9=1) : Q P B := by
  apply TriplingLowClockRank.agreement_of_rank_step (V := rank fuel rays) ?_ pos adm
  intro c pc _ below
  cases hit : sparse fuel rays c with
  | true => exact callback c pc hit below
  | false =>
    have top : rank fuel rays c=9*c := wallet_off hit
    have lo := interval raw bounds hp below pc (by omega)
    have hi := interval raw bounds hp below (show 0<9*c-1 by omega) (by omega)
    exact lo.trans hi.symm

/-- With the published paper source rule and ray bounds this is the original
positive Collatz statement, phrased with the capped rank on the actual support. -/
theorem reachesOne_iff_step {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K) :
    (∀ n, 0<n → ReachesOne n) ↔
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        ∀ B, 0<B → sparse fuel rays B=true →
          TriplingAgreementBelowWith (rank fuel rays) P B → Q P B := by
  constructor
  · intro all P hp B pos _ _
    obtain ⟨i,hi⟩ := (reachesOne_iff_shortcut B).mp (all B pos)
    obtain ⟨j,hj⟩ := (reachesOne_iff_shortcut (9*B-1)).mp (all _ (by omega))
    have lo := TriplingResidualFirstPassage.label hp i B
    have up := TriplingResidualFirstPassage.label hp j (9*B-1)
    rw [hi] at lo
    rw [hj] at up
    exact lo.trans up.symm
  · intro step n pos
    have gates (c : ℕ) (pc : 0<c) (h : sparse fuel rays c=true) : Q ReachesOne c := by
      have profile := sparse_profile h
      exact agreement raw bounds TriplingResidualFirstPassage.invariant
        (step _ TriplingResidualFirstPassage.invariant) pc (by omega)
    exact (constant_of_sparse raw bounds TriplingResidualFirstPassage.invariant gates n pos).mpr
      ((reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩)

/-- A live row-zero source achieves the rank exactly when no live source undercuts it. -/
theorem owner_iff {fuel : ℕ → ℕ} {rays : List RequestRay} {K B : ℕ}
    (bounds : RayBounds rays K) (row : LiveFor fuel rays B (4*B-1)) :
    rank fuel rays B = 4*B-1 ↔ ∀ x, LiveFor fuel rays B x → 4*B-1 ≤ x := by
  constructor
  · intro eq x hx
    exact eq ▸ wallet_le_live bounds hx
  · intro minimal
    apply le_antisymm (wallet_le_live bounds row)
    apply (le_wallet_iff fuel B _ rays).mpr
    exact ⟨by omega, fun r mem live => minimal _ (recorded mem live)⟩

/-- Two positive starts strictly below the stated budget, one for each ordinary arm. -/
def Partners (V : ℕ → ℕ) (B : ℕ) : Prop :=
  (∃ x, 0<x ∧ x<V B ∧ StepFailsAtComponentMin.Joined B x) ∧
    ∃ y, 0<y ∧ y<V B ∧ StepFailsAtComponentMin.Joined (9*B-1) y

theorem step_of_partners {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (below : TriplingAgreementBelowWith (rank fuel rays) P B)
    (h : Partners (rank fuel rays) B) : Q P B := by
  have label {n x : ℕ} (meets : StepFailsAtComponentMin.Joined n x) (pos : 0<x) (lt : x<rank fuel rays B) :
      P n ↔ P 1 := by
    obtain ⟨i,j,meet⟩ := meets
    have a := TriplingResidualFirstPassage.label hp i n
    rw [meet] at a
    exact (a.trans (TriplingResidualFirstPassage.label hp j x).symm).trans
      (interval raw bounds hp below pos lt)
  obtain ⟨⟨x,px,lx,hx⟩,y,py,ly,hy⟩ := h
  exact (label hx px lx).trans (label hy py ly).symm

private theorem joined_iter_left (z y k : ℕ) : StepFailsAtComponentMin.Joined (shortcutStep^[k] z) y ↔ StepFailsAtComponentMin.Joined z y := by
  constructor
  · rintro ⟨i,j,e⟩
    exact ⟨i+k,j,by rwa [iterate_add_apply]⟩
  · rintro ⟨i,j,e⟩
    refine ⟨i,k+j,?_⟩
    rw [← iterate_add_apply, Nat.add_comm i k, iterate_add_apply, e, iterate_add_apply]

/-- Exact ordinary receipt at an owned label. The lower arm supplies itself. -/
theorem row_zero_partners_iff {V : ℕ → ℕ} {B : ℕ} (pos : 0<B) (owner : V B=4*B-1) :
    Partners V B ↔ ∃ y, 0<y ∧ y<4*B-1 ∧ StepFailsAtComponentMin.Joined (4*B-1) y := by
  have same (y : ℕ) : StepFailsAtComponentMin.Joined (9*B-1) y ↔ StepFailsAtComponentMin.Joined (4*B-1) y := by
    rw [← two_steps B pos]
    exact joined_iter_left _ _ 2
  unfold Partners
  rw [owner]
  constructor
  · rintro ⟨_,y,py,lt,meets⟩
    exact ⟨y,py,lt,(same y).mp meets⟩
  · rintro ⟨y,py,lt,meets⟩
    exact ⟨⟨B,pos,by omega,0,0,rfl⟩,y,py,lt,(same y).mpr meets⟩

private abbrev rowZero : RequestRay := ⟨615,576,154,144⟩
private abbrev rowFour : RequestRay := ⟨21735,13824,55018,34992⟩

private theorem first_mem : rowZero ∈ paperRequests :=
  List.mem_of_getElem? (show paperRequests[0]?=some rowZero from rfl)

set_option maxRecDepth 20000 in
private theorem fourth_mem : rowFour ∈ paperRequests :=
  List.mem_of_getElem? (show paperRequests[4]?=some rowFour by decide +kernel)

/-- Row zero lives at this original paper parent, but its rank is below even its lower arm. -/
theorem row_zero_live_competitor :
    S 369946 ∧
      LiveFor Nat.size paperRequests 369946 (4*369946-1) ∧
      LiveFor Nat.size paperRequests 369946 146151 ∧
      tau Nat.size paperRequests 369946 ≤ 146151 ∧
      rank Nat.size paperRequests 369946 ≤ 146151 ∧ 146151 < 369946 := by
  have large : liveRay Nat.size rowZero 369946=true := by decide +kernel
  have small : liveRay Nat.size rowFour 369946=true := by decide +kernel
  have live := recorded first_mem large
  have live' := recorded fourth_mem small
  have price := tau_le fourth_mem
    (t := 9) (fuel := Nat.size) (by decide +kernel)
  have cap := ((le_wallet_iff Nat.size 369946 _ paperRequests).mp le_rfl).2 rowFour fourth_mem small
  exact ⟨List.any_eq_true.mpr ⟨rowZero,first_mem,large⟩,live,live',price,cap,by decide⟩

#print axioms wallet_eq
#print axioms agreement
#print axioms reachesOne_iff_step
#print axioms step_of_partners
#print axioms owner_iff
#print axioms row_zero_partners_iff
#print axioms row_zero_live_competitor
end CollatzConjecture.OriginalCappedSourceRank
