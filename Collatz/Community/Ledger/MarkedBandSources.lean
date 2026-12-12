import Collatz.Community.Ledger.SameSourceBandReduction
import Collatz.Community.Ledger.OneFamilyComponentMinimum
import Collatz.Community.Ledger.StepFailsAtComponentMin
import Collatz.Community.Ledger.AdaptiveMixedSourceRule
import Collatz.Community.Ledger.TiedPaperSourceResidue
import Collatz.Community.Ledger.ForwardSourceReduction

/-! The source, ordinary orbit meeting and ResidualBand test refer to the same physical request. -/
namespace CollatzConjecture.MarkedBandSources
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyComponentMinimum (Joined HasSmaller ComponentMin joined_step joined_label)
open TriplingForwardBandResidual (ResidualBand)
open OneFamilyChainEndToEnd (StepOnS V)

/-- A genuine occurrence live through the original binary-length horizon. -/
def LiveAt (rays : List RequestRay) (n C : ℕ) : Prop :=
  ∃ r ∈ rays, ∃ t, source r t=n ∧ parent r t=C ∧ drops n n.size n=false

/-- A finite ordinary meeting with at least one physical arm. -/
def Touches (n C : ℕ) : Prop := OneFamilyComponentMinimum.Joined n C ∨ OneFamilyComponentMinimum.Joined n (9*C-1)

/-- An actual live source at a ResidualBand parent, marked by an ordinary meeting at that parent. -/
def MarkedAt (rays : List RequestRay) (n C : ℕ) : Prop :=
  LiveAt rays n C ∧ S C ∧ ResidualBand C ∧ Touches n C ∧ n≤4*C-1 ∧ C<196609*n

def MarkedSource (rays : List RequestRay) (n : ℕ) : Prop := 1<n ∧ ∃ C, MarkedAt rays n C

def Oriented (n C : ℕ) : Prop :=
  (OneFamilyComponentMinimum.Joined n C ∧ 3*n+1≤ C) ∨ (OneFamilyComponentMinimum.Joined n (9*C-1) ∧ n≤4*C-1)

def OrientedSource (rays : List RequestRay) (n : ℕ) : Prop :=
  1<n ∧ ∃ C, LiveAt rays n C ∧ S C ∧ ResidualBand C ∧ Oriented n C ∧ C<196609*n

theorem sparse_iff_live_source (C : ℕ) : S C ↔ ∃ n, LiveAt paperRequests n C := by
  constructor
  · intro hit
    obtain ⟨r,mem,t,_,eq,_,live⟩ := sparse_iff.mp hit
    exact ⟨source r t,r,mem,t,rfl,eq,live⟩
  · rintro ⟨n,r,mem,t,src,par,live⟩
    obtain ⟨stride,price⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
    apply sparse_iff.mpr
    exact ⟨r,mem,t,stride,par,par ▸ (price t).2.1,by simpa only [src] using live⟩

theorem full_band_image (C : ℕ) : S C ∧ ResidualBand C ↔
    ∃ n, LiveAt paperRequests n C ∧ ResidualBand C := by
  rw [sparse_iff_live_source]
  exact ⟨fun ⟨⟨n,hit⟩,band⟩ => ⟨n,hit,band⟩,fun ⟨n,hit,band⟩ => ⟨⟨n,hit⟩,band⟩⟩

theorem marked_passes_bandSource {rays : List RequestRay} (bounds : RayBounds rays 196609)
    {n : ℕ} (hit : MarkedSource rays n) : SameSourceBandReduction.bandSource rays n = true := by
  obtain ⟨large,C,⟨r,mem,t,src,par,live⟩,_,band,_,_,_⟩ := hit
  exact (SameSourceBandReduction.bandSource_iff bounds n).mpr
    ⟨large,live,r,mem,t,src,by simpa only [par] using band⟩

private theorem joined_symm {a b : ℕ} (h : OneFamilyComponentMinimum.Joined a b) : OneFamilyComponentMinimum.Joined b a := by
  obtain ⟨i,j,eq⟩ := h
  exact ⟨j,i,eq.symm⟩

/-- Pricing an arm tied to the source is exactly giving the source a smaller ordinary mate. -/
theorem paid_tied_iff {n a : ℕ} (tie : OneFamilyComponentMinimum.Joined n a) :
    (∃ y, 0<y ∧ y<n ∧ OneFamilyComponentMinimum.Joined a y) ↔ HasSmaller n := by
  constructor
  · rintro ⟨y,py,lt,ay⟩
    have eq := joined_label (joined_step y) tie
    exact ⟨y,py,lt,joined_symm (eq.mpr (joined_symm ay))⟩
  · rintro ⟨y,py,lt,ny⟩
    have eq := joined_label (joined_step y) tie
    exact ⟨y,py,lt,joined_symm (eq.mp (joined_symm ny))⟩

/-- Both orientations of the one-paid, one-source-tied case, at the actual cofactor. -/
theorem atSource_of_one_paid_iff {r : RequestRay} {t : ℕ}
    (arms : (OneFamilyComponentMinimum.Joined (source r t) (parent r t) ∧
      ∃ y, 0<y ∧ y<source r t ∧ OneFamilyComponentMinimum.Joined (9*parent r t-1) y) ∨
      (OneFamilyComponentMinimum.Joined (source r t) (9*parent r t-1) ∧
      ∃ x, 0<x ∧ x<source r t ∧ OneFamilyComponentMinimum.Joined (parent r t) x)) :
    AdaptiveMixedSourceRule.AtSource r t ↔ HasSmaller (source r t) := by
  rcases arms with ⟨tie,z,pz,sz,zj⟩ | ⟨tie,z,pz,sz,zj⟩
  · constructor
    · rintro ⟨x,_,px,sx,_,_,xj,_⟩
      exact (paid_tied_iff tie).mp ⟨x,px,sx,xj⟩
    · intro sm
      obtain ⟨x,px,sx,xj⟩ := (paid_tied_iff tie).mpr sm
      exact ⟨x,z,px,sx,pz,sz,xj,zj⟩
  · constructor
    · rintro ⟨_,y,_,_,py,sy,_,yj⟩
      exact (paid_tied_iff tie).mp ⟨y,py,sy,yj⟩
    · intro sm
      obtain ⟨y,py,sy,yj⟩ := (paid_tied_iff tie).mpr sm
      exact ⟨z,y,pz,sz,py,sy,zj,yj⟩

/-- A separating parent under the paper price belongs to ResidualBand itself. -/
theorem band_of_separating {n C : ℕ} (minimal : ComponentMin n) (phase : C%144=10)
    (cost : C<196609*n) (fails : ¬ Q (OneFamilyComponentMinimum.Joined n) C) : ResidualBand C := by
  by_contra off
  obtain ⟨⟨y,py,cy,ey⟩,⟨z,pz,cz,ez⟩⟩ :=
    SameSourceBandReduction.outside_wallet_labels (joined_step n) phase off
  have noY : ¬ OneFamilyComponentMinimum.Joined n y := fun h => (by have := minimal y py h; omega)
  have noZ : ¬ OneFamilyComponentMinimum.Joined n z := fun h => (by have := minimal z pz h; omega)
  exact fails ⟨fun arm => False.elim (noY (ey.mp arm)), fun arm => False.elim (noZ (ez.mp arm))⟩

private theorem xor_of_separating {n C : ℕ} (fails : ¬Q (OneFamilyComponentMinimum.Joined n) C) :
    (OneFamilyComponentMinimum.Joined n C ∧ ¬ OneFamilyComponentMinimum.Joined n (9*C-1)) ∨ (¬ OneFamilyComponentMinimum.Joined n C ∧ OneFamilyComponentMinimum.Joined n (9*C-1)) := by
  classical
  change ¬(OneFamilyComponentMinimum.Joined n C ↔ OneFamilyComponentMinimum.Joined n (9*C-1)) at fails
  tauto

private theorem cap_of_touch {n C : ℕ} (minimal : ComponentMin n) (pc : 0<C)
    (hit : Touches n C) : n≤4*C-1 := by
  rcases hit with low | high
  · have := minimal C pc low
    omega
  · have pair : OneFamilyComponentMinimum.Joined (9*C-1) (4*C-1) :=
      ⟨0,2,(StepFailsAtComponentMin.two_steps C pc).symm⟩
    exact minimal _ (by omega) ((joined_label (joined_step n) pair).mp high)

/-- At a physical parent 10+144k, the lower arm and 3+48k have the same first shortcut. -/
theorem lower_mate (k : ℕ) : OneFamilyComponentMinimum.Joined (10+144*k) (3+48*k) := by
  refine ⟨1,1,?_⟩
  change shortcutStep (10+144*k) = shortcutStep (3+48*k)
  rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega),
      shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
  omega

theorem oriented_at_min {n C : ℕ} (minimal : ComponentMin n) (phase : C%144=10)
    (hit : Touches n C) : Oriented n C := by
  rcases hit with low | high
  · let k := C/144
    have shape : C=10+144*k := by dsimp [k]; omega
    have peer : OneFamilyComponentMinimum.Joined C (3+48*k) := (congrArg (fun a => OneFamilyComponentMinimum.Joined a (3+48*k)) shape).mpr (lower_mate k)
    have le := minimal (3+48*k) (by omega) ((joined_label (joined_step n) peer).mp low)
    exact Or.inl ⟨low,by omega⟩
  · exact Or.inr ⟨high,cap_of_touch minimal (by omega) (Or.inr high)⟩

/-- Every own separating request at a nontrivial component minimum is live and marked. -/
theorem own_separation {n : ℕ} (minimal : ComponentMin n) {r : RequestRay}
    (listed : r ∈ paperRequests) (t : ℕ) (src : source r t=n)
    (fails : ¬Q (OneFamilyComponentMinimum.Joined n) (parent r t)) :
    drops n n.size n=false ∧ S (parent r t) ∧ ResidualBand (parent r t) ∧
      ((OneFamilyComponentMinimum.Joined n (parent r t) ∧ ¬OneFamilyComponentMinimum.Joined n (9*parent r t-1)) ∨
       (¬OneFamilyComponentMinimum.Joined n (parent r t) ∧ OneFamilyComponentMinimum.Joined n (9*parent r t-1))) ∧
      n≤4*parent r t-1 ∧ parent r t<196609*n := by
  obtain ⟨stride,price⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r listed
  obtain ⟨positive,phase,cost⟩ := price t
  rw [src] at cost
  have live : drops n n.size n=false := by
    cases h : drops n n.size n with
    | false => rfl
    | true =>
      obtain ⟨y,py,lt,labels⟩ := drops_sound (joined_step n) n n.size n h
      have lower := minimal y py (labels.mp ⟨0,0,rfl⟩)
      omega
  have physical : S (parent r t) :=
    sparse_of_request (fuel:=Nat.size) listed stride phase (by simpa only [src] using live)
  have side := xor_of_separating fails
  have touched : Touches n (parent r t) := side.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  exact ⟨live,physical,band_of_separating minimal phase cost fails,side,cap_of_touch minimal positive touched,cost⟩

/-- Each hypothetical positive component minimum above one occurs among the marked sources.
    The witnessing row belongs to the specified source rule. -/
theorem minimum_marked {rays : List RequestRay} (rule : SourceRule rays)
    (paper : ∀ {r}, r ∈ rays → r ∈ paperRequests) {n : ℕ} (large : 1<n)
    (minimal : ComponentMin n) : MarkedSource rays n := by
  obtain ⟨r,mem,t,src,fails⟩ := OneFamilyComponentMinimum.request_fails_at_min rule large minimal
  obtain ⟨live,physical,band,side,cap,cost⟩ := own_separation minimal (paper mem) t src fails
  exact ⟨large,parent r t,⟨r,mem,t,src,rfl,live⟩,physical,band,
    side.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2),cap,cost⟩

theorem minimum_oriented {rays : List RequestRay} (rule : SourceRule rays)
    (paper : ∀ {r}, r ∈ rays → r ∈ paperRequests) {n : ℕ} (large : 1<n)
    (minimal : ComponentMin n) : OrientedSource rays n := by
  obtain ⟨_,C,hit,physical,band,touched,_,cost⟩ := minimum_marked rule paper large minimal
  have phase : C%144=10 := sparse_profile physical
  exact ⟨large,C,hit,physical,band,oriented_at_min minimal phase touched,cost⟩

/-- The occurrence witnessing the source in this test is itself live; in
@mali's published mark, the physical parent is sparse. -/
theorem published_of_marked {n : ℕ} (h : MarkedSource paperRequests n) :
    OriginalWalletBandSources.MarkedSource n := by
  obtain ⟨large,C,⟨r,mem,t,src,par,_⟩,sparse,band,touch,cap,cost⟩ := h
  subst C
  exact ⟨large,r,mem,t,src,sparse,band,touch,cap,cost⟩

private theorem smaller_of_step (step : StepOnS) {n : ℕ} (large : 1<n) : HasSmaller n :=
  OriginalWalletBandSources.hasSmaller_of_collatz
    (OneFamilyPaperSourceRule.collatz_iff_stepOnS.mpr step) large

private theorem step_of_smaller (all : ∀ n, 1<n → HasSmaller n) : StepOnS :=
  OriginalWalletBandSources.stepOnS_iff_markedSource.mpr (fun n h => all n h.1)

/-- The open target uses only genuine live sources at band parents tied to their own source. -/
theorem step_iff_marked {rays : List RequestRay} (rule : SourceRule rays)
    (paper : ∀ {r}, r ∈ rays → r ∈ paperRequests) :
    StepOnS ↔ ∀ n, MarkedSource rays n → HasSmaller n := by
  refine ⟨fun step _ named => smaller_of_step step named.1,?_⟩
  intro covered
  apply step_of_smaller
  intro n large
  by_contra missing
  exact missing (covered n (minimum_marked rule paper large
    (OneFamilyComponentMinimum.not_hasSmaller_iff.mp missing)))

theorem paper_step_iff_marked : StepOnS ↔ ∀ n, MarkedSource paperRequests n → HasSmaller n :=
  step_iff_marked OneFamilyPaperSourceRule.sourceRule_paperRequests (fun h => h)

theorem step_iff_oriented {rays : List RequestRay} (rule : SourceRule rays)
    (paper : ∀ {r}, r ∈ rays → r ∈ paperRequests) :
    StepOnS ↔ ∀ n, OrientedSource rays n → HasSmaller n := by
  refine ⟨fun step _ named => smaller_of_step step named.1,?_⟩
  intro covered
  apply step_of_smaller
  intro n large
  by_contra missing
  exact missing (covered n (minimum_oriented rule paper large
    (OneFamilyComponentMinimum.not_hasSmaller_iff.mp missing)))

theorem paper_step_iff_oriented : StepOnS ↔ ∀ n, OrientedSource paperRequests n → HasSmaller n :=
  step_iff_oriented OneFamilyPaperSourceRule.sourceRule_paperRequests (fun h => h)

#print axioms paper_step_iff_oriented
#print axioms own_separation
#print axioms minimum_marked
#print axioms atSource_of_one_paid_iff
#print axioms paper_step_iff_marked
end CollatzConjecture.MarkedBandSources

/-! A single physical upper-arm receipt strengthens the price of an upper-oriented
request. The same live paper source witnesses strictness of the source criterion. -/
namespace CollatzConjecture.OrientedUpperReceipt

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyComponentMinimum (Joined HasSmaller ComponentMin joined_label joined_step)
open MarkedBandSources (LiveAt Oriented OrientedSource)
open TriplingForwardBandResidual (ResidualBand)
open OneFamilyChainEndToEnd (StepOnS)

theorem upper_identity (v : ℕ) :
    shortcutStep^[7] (9*(122+128*v)-1) = shortcutStep (463+486*v) := by
  rw [show 9*(122+128*v)-1=1097+1152*v by omega,
      ForwardSourceReduction.iterate_on_ray (by decide : 2^7 ∣ 1152)]
  change 695+729*v=shortcutStep^[1] (463+486*v)
  rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^1 ∣ 486)]
  rfl

theorem tied_identity (v : ℕ) :
    shortcutStep^[9] (4*(122+128*v)-1) = shortcutStep (463+486*v) := by
  rw [show 4*(122+128*v)-1=487+512*v by omega,
      ForwardSourceReduction.iterate_on_ray (by decide : 2^9 ∣ 512)]
  change 695+729*v=shortcutStep^[1] (463+486*v)
  rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^1 ∣ 486)]
  rfl

/-- The actual smaller representative and its exact physical price. -/
theorem receipt {C : ℕ} (phase : C%128=122) :
    ∃ y, 0<y ∧ 64*y+14=243*C ∧ y<4*C-1 ∧ OneFamilyComponentMinimum.Joined (9*C-1) y ∧ OneFamilyComponentMinimum.Joined (4*C-1) y := by
  obtain ⟨v,rfl⟩ : ∃ v,C=122+128*v := ⟨C/128,by omega⟩
  exact ⟨463+486*v,by omega,by omega,by omega,⟨7,1,upper_identity v⟩,⟨9,1,tied_identity v⟩⟩

theorem upper_price_at_min {n C : ℕ} (minimal : ComponentMin n) (phase : C%128=122)
    (tied : OneFamilyComponentMinimum.Joined n (9*C-1)) : 64*n+14≤243*C := by
  obtain ⟨y,py,price,_,meeting,_⟩ := receipt phase
  have toY := (joined_label (joined_step n) meeting).mp tied
  have lower := minimal y py toY
  omega

/-- The lower orientation keeps its existing bound. On the receipt's physical
residue the upper orientation must pay the smaller price as well. -/
def Priced (n C : ℕ) : Prop :=
  (OneFamilyComponentMinimum.Joined n C ∧ 3*n+1≤ C) ∨
    (OneFamilyComponentMinimum.Joined n (9*C-1) ∧ n≤4*C-1 ∧ (C%128≠122 ∨ 64*n+14≤243*C))

def PricedSource (rays : List RequestRay) (n : ℕ) : Prop :=
  1<n ∧ ∃ C, LiveAt rays n C ∧ S C ∧ ResidualBand C ∧ Priced n C ∧ C<196609*n

theorem priced_at_min {n C : ℕ} (minimal : ComponentMin n) (old : Oriented n C) :
    Priced n C := by
  rcases old with lower | ⟨tied,cut⟩
  · exact Or.inl lower
  · by_cases phase : C%128=122
    · exact Or.inr ⟨tied,cut,Or.inr (upper_price_at_min minimal phase tied)⟩
    · exact Or.inr ⟨tied,cut,Or.inl phase⟩

theorem stronger_orientation {n C : ℕ} (minimal : ComponentMin n) (old : Oriented n C)
    (phase : C%128=122) (above : 243*C<64*n+14) : OneFamilyComponentMinimum.Joined n C ∧ 3*n+1≤ C := by
  rcases priced_at_min minimal old with lower | ⟨_,_,no|cheap⟩
  · exact lower
  · exact False.elim (no phase)
  · omega

theorem priced_sub {rays : List RequestRay} {n : ℕ} (h : PricedSource rays n) :
    OrientedSource rays n := by
  obtain ⟨large,C,live,sp,band,priced,fee⟩ := h
  refine ⟨large,C,live,sp,band,?_,fee⟩
  rcases priced with lo | ⟨tie,upper,_⟩
  · exact Or.inl lo
  · exact Or.inr ⟨tie,upper⟩

theorem source_criteria_iff (rays : List RequestRay) :
    (∀ n, OrientedSource rays n → HasSmaller n) ↔ ∀ n, PricedSource rays n → HasSmaller n := by
  refine ⟨fun f n h => f n (priced_sub h),?_⟩
  intro f n old
  by_contra missing
  obtain ⟨large,C,live,physical,band,tie,fee⟩ := old
  exact missing (f n ⟨large,C,live,physical,band,
    priced_at_min (OneFamilyComponentMinimum.not_hasSmaller_iff.mp missing) tie,fee⟩)

theorem paper_step_iff_priced : StepOnS ↔ ∀ n, PricedSource paperRequests n → HasSmaller n :=
  MarkedBandSources.paper_step_iff_oriented.trans (source_criteria_iff paperRequests)

private theorem no_wallet_band {C : ℕ} (phase : C%144=10) (small : C<196609) : ResidualBand C := by
  by_contra off
  obtain ⟨⟨y,yp,paid,_⟩,_⟩ := SameSourceBandReduction.outside_wallet_labels
    (P:=fun _ => True) (fun _ => Iff.rfl) phase off
  omega

private theorem live_8679 : LiveAt paperRequests 8679 2170 :=
  ⟨TiedPaperSourceResidue.rowZero,TiedPaperSourceResidue.row_zero_paper,14,rfl,rfl,by decide +kernel⟩

theorem oriented_8679 : OrientedSource paperRequests 8679 := by
  have physical : S 2170 := by
    exact List.any_eq_true.mpr ⟨TiedPaperSourceResidue.rowZero,TiedPaperSourceResidue.row_zero_paper,
      by decide +kernel⟩
  exact ⟨by decide,2170,live_8679,physical,no_wallet_band (by decide) (by decide),
    Or.inr ⟨⟨2,0,by decide +kernel⟩,by decide⟩,by decide⟩

/-- The only own parent is 2170. It belongs to the physical band, while its
upper price is 8239 and its lower orientation is arithmetically impossible. -/
theorem outside_priced_8679 : ¬ PricedSource paperRequests 8679 := by
  rintro ⟨_,C,⟨r,mem,j,sourceHit,parentHit,_⟩,_,_,priced,_⟩
  obtain ⟨rfl,rfl⟩ := TiedPaperSourceResidue.only_source (t:=14) mem sourceHit
  have id : C=2170 := parentHit.symm
  subst C
  rcases priced with ⟨_,bound⟩ | ⟨_,_,bad | bound⟩
  · omega
  · exact bad (by decide)
  · omega

theorem strict_on_paper_source :
    ∃ n, OrientedSource paperRequests n ∧ ¬ PricedSource paperRequests n :=
  ⟨8679,oriented_8679,outside_priced_8679⟩

theorem smaller_8679 : HasSmaller 8679 :=
  ⟨8239,by decide,by decide,9,1,tied_identity 16⟩

#print axioms paper_step_iff_priced
#print axioms strict_on_paper_source
#print axioms stronger_orientation
end CollatzConjecture.OrientedUpperReceipt

/-! Lower-arm prices for a live paper source at its own ResidualBand parent.
    Both inequalities come from explicit ordinary orbit representatives. -/
namespace CollatzConjecture.JointBandPrices

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyComponentMinimum (Joined HasSmaller ComponentMin joined_label joined_step)
open MarkedBandSources (LiveAt)
open TriplingForwardBandResidual (ResidualBand)
open OneFamilyChainEndToEnd (StepOnS)

/-- The endpoint of both paths is 2+27k. -/
theorem lower_clock (k : ℕ) : shortcutStep^[4] (10+144*k) = shortcutStep^[1] (1+18*k) := by
  rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^4 ∣ 144),
    ForwardSourceReduction.iterate_on_ray (by decide : 2^1 ∣ 18)]
  rfl

theorem lower_receipt {C : ℕ} (phase : C%144=10) :
    ∃ y, 0<y ∧ 8*y+2=C ∧ OneFamilyComponentMinimum.Joined C y := by
  obtain ⟨k,rfl⟩ : ∃ k,C=10+144*k := ⟨C/144,by omega⟩
  exact ⟨1+18*k,by omega,by omega,4,1,lower_clock k⟩

theorem lower_price_at_min {n C : ℕ} (minimal : ComponentMin n) (phase : C%144=10)
    (tied : OneFamilyComponentMinimum.Joined n C) : 8*n+2≤ C := by
  obtain ⟨y,pos,price,peer⟩ := lower_receipt phase
  have lo := minimal y pos ((joined_label (joined_step n) peer).mp tied)
  omega

/-- On the even cofactor half, two more ordinary steps from the lower receipt
    give a further positive representative 1+27v. -/
theorem half_receipt {C : ℕ} (phase : C%288=10) :
    ∃ y, 0<y ∧ 32*y=3*C+2 ∧ OneFamilyComponentMinimum.Joined C y := by
  obtain ⟨v,rfl⟩ : ∃ v,C=10+288*v := ⟨C/288,by omega⟩
  refine ⟨1+27*v,by omega,by omega,5,0,?_⟩
  rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^5 ∣ 288)]
  rfl

theorem half_price_at_min {n C : ℕ} (minimal : ComponentMin n) (phase : C%288=10)
    (tied : OneFamilyComponentMinimum.Joined n C) : 32*n≤3*C+2 := by
  obtain ⟨y,pos,price,peer⟩ := half_receipt phase
  have lo := minimal y pos ((joined_label (joined_step n) peer).mp tied)
  omega

/-- A sufficient purely numerical condition for the literal lower arm to be paid
    strictly below the source n, without any information about the upper arm. -/
def LowerPaid (n C : ℕ) : Prop := C < 8*n+2 ∨ (C%288=10 ∧ 3*C+2 < 32*n)

theorem lower_paid {n C : ℕ} (phase : C%144=10) (cheap : LowerPaid n C) :
    ∃ y, 0<y ∧ y<n ∧ OneFamilyComponentMinimum.Joined C y := by
  rcases cheap with cheap | ⟨res,cheap⟩
  · obtain ⟨y,pos,price,meet⟩ := lower_receipt phase
    exact ⟨y,pos,by omega,meet⟩
  · obtain ⟨y,pos,price,meet⟩ := half_receipt res
    exact ⟨y,pos,by omega,meet⟩

theorem smaller_of_lower_tie {n C : ℕ} (phase : C%144=10) (cheap : LowerPaid n C)
    (tied : OneFamilyComponentMinimum.Joined n C) : HasSmaller n :=
  (MarkedBandSources.paid_tied_iff tied).mp (lower_paid phase cheap)

/-- For this actual request and cofactor, a paid lower arm leaves exactly the
    positive smaller representative of the upper arm to be found. -/
theorem atSource_iff_upper {r : RequestRay} {t : ℕ} (phase : parent r t%144=10)
    (cheap : LowerPaid (source r t) (parent r t)) : AdaptiveMixedSourceRule.AtSource r t ↔
      ∃ y, 0<y ∧ y<source r t ∧ OneFamilyComponentMinimum.Joined (9*parent r t-1) y := by
  constructor
  · rintro ⟨_,y,_,_,py,sy,_,meet⟩
    exact ⟨y,py,sy,meet⟩
  · rintro ⟨y,py,sy,hi⟩
    obtain ⟨x,px,sx,lo⟩ := lower_paid phase cheap
    exact ⟨x,y,px,sx,py,sy,lo,hi⟩

/-- Both prices concern the same parent of this particular source. -/
def Priced (n C : ℕ) : Prop :=
  (OneFamilyComponentMinimum.Joined n C ∧ 8*n+2≤ C ∧ (C%288≠10 ∨ 32*n≤3*C+2)) ∨
    (OneFamilyComponentMinimum.Joined n (9*C-1) ∧ n≤4*C-1 ∧ (C%128≠122 ∨ 64*n+14≤243*C))

def PricedSource (rays : List RequestRay) (n : ℕ) : Prop :=
  1<n ∧ ∃ C, LiveAt rays n C ∧ S C ∧ ResidualBand C ∧ Priced n C ∧ C<196609*n

theorem at_min {n C : ℕ} (minimal : ComponentMin n) (phase : C%144=10)
    (old : OrientedUpperReceipt.Priced n C) : Priced n C := by
  rcases old with ⟨tied,_⟩ | upper
  · refine Or.inl ⟨tied,lower_price_at_min minimal phase tied,?_⟩
    by_cases half : C%288=10
    · exact Or.inr (half_price_at_min minimal half tied)
    · exact Or.inl half
  · exact Or.inr upper

theorem source_refines {rays : List RequestRay} {n : ℕ} (h : PricedSource rays n) :
    OrientedUpperReceipt.PricedSource rays n := by
  obtain ⟨large,C,live,sparse,band,prices,cost⟩ := h
  refine ⟨large,C,live,sparse,band,?_,cost⟩
  rcases prices with ⟨tie,price,_⟩ | upper
  · exact Or.inl ⟨tie,by omega⟩
  · exact Or.inr upper

theorem source_criteria_iff (rays : List RequestRay) :
    (∀ n, OrientedUpperReceipt.PricedSource rays n → HasSmaller n) ↔
      ∀ n, PricedSource rays n → HasSmaller n := by
  refine ⟨fun all n h => all n (source_refines h),?_⟩
  intro covered n mark
  by_contra missing
  obtain ⟨large,C,live,sparse,band,old,cost⟩ := mark
  exact missing (covered n ⟨large,C,live,sparse,band,
    at_min (OneFamilyComponentMinimum.not_hasSmaller_iff.mp missing) (sparse_profile sparse) old,cost⟩)

theorem paper_step_iff_joint_prices : StepOnS ↔ ∀ n, PricedSource paperRequests n → HasSmaller n :=
  OrientedUpperReceipt.paper_step_iff_priced.trans (source_criteria_iff paperRequests)

#print axioms lower_price_at_min
#print axioms half_price_at_min
#print axioms atSource_iff_upper
#print axioms paper_step_iff_joint_prices
end CollatzConjecture.JointBandPrices

/-! On the first paper source progression the physical parent of every occurrence
is uniquely determined. Two live sources give opposite outcomes of its band test. -/
namespace CollatzConjecture.TiedSourceBandExamples
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open TiedPaperSourceResidue (sourceAt parentAt rowZero only_source row_zero_paper)
open SameSourceBandReduction (bandSource)
open TriplingForwardBandResidual (ResidualBand bandPair bandSearch_iff)
open OneFamilyComponentMinimum (HasSmaller)

/-- The physical test is applied to the unique paper parent of this source. -/
theorem tied_band_iff (t : ℕ) : bandSource paperRequests (sourceAt t) = true ↔
    drops (sourceAt t) (sourceAt t).size (sourceAt t) = false ∧ ResidualBand (parentAt t) := by
  rw [SameSourceBandReduction.bandSource_iff OneFamilyPaperRequestBounds.paper_ray_bounds]
  constructor
  · rintro ⟨_,live,r,mem,j,hit,band⟩
    obtain ⟨row,offset⟩ := only_source mem hit
    subst r
    subst j
    exact ⟨live,band⟩
  · rintro ⟨live,band⟩
    exact ⟨by unfold sourceAt; omega,live,rowZero,row_zero_paper,t,rfl,band⟩

/-- The two shortcut steps tying the source to the upper arm put this live
source in the stronger oriented test at the very same physical parent. -/
theorem tied_oriented_iff (t : ℕ) :
    MarkedBandSources.OrientedSource paperRequests (sourceAt t) ↔
      bandSource paperRequests (sourceAt t) = true := by
  let n := sourceAt t
  let B := parentAt t
  have pos : 0<B := by dsimp [B,parentAt]; omega
  have identity : n=4*B-1 := by dsimp [n,B,sourceAt,parentAt]; omega
  have price : B<196609*n := by dsimp [n,B,sourceAt,parentAt]; omega
  constructor
  · rintro ⟨_,C,⟨r,mem,j,hit,physical,live⟩,_,band,_,_⟩
    obtain ⟨row,offset⟩ := only_source mem hit
    subst r
    subst j
    change parentAt t = C at physical
    exact (tied_band_iff t).mpr ⟨live,physical.symm ▸ band⟩
  · intro hit
    obtain ⟨live,band⟩ := (tied_band_iff t).mp hit
    have occurs : MarkedBandSources.LiveAt paperRequests n B := ⟨rowZero,row_zero_paper,t,rfl,rfl,live⟩
    have tied : OneFamilyComponentMinimum.Joined n (9*B-1) :=
      ⟨2,0,by rw [identity]; exact StepFailsAtComponentMin.two_steps B pos⟩
    exact ⟨by unfold sourceAt; omega,B,occurs,(MarkedBandSources.sparse_iff_live_source B).mpr ⟨n,occurs⟩,
      band,Or.inr ⟨tied,identity.le⟩,price⟩

/-- At a profiled parent below the wallet unit, no positive wallet entry exists. -/
theorem small_parent_in_band {B : ℕ} (phase : B%144=10) (small : B<196609) : ResidualBand B := by
  by_contra outside
  obtain ⟨⟨y,pos,paid,_⟩,_⟩ := SameSourceBandReduction.outside_wallet_labels
    (P:=fun _ => True) (fun _ => Iff.rfl) phase outside
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem band_paid_at_197146 : bandPair 197146 = true := by
  let B : ℕ := 197146
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply (bandSearch_iff B (B^2) shortcutStep (B^2) B).mpr
    obtain ⟨j,bound,hit⟩ := (bandSearch_iff B (B^2) shortcutStep 105 B).mp (by decide +kernel)
    exact ⟨j,bound.trans (by decide),hit⟩
  · apply (bandSearch_iff B (B^2) shortcutStep (B^2) (9*B-1)).mpr
    obtain ⟨j,bound,hit⟩ := (bandSearch_iff B (B^2) shortcutStep 189 (9*B-1)).mp (by decide +kernel)
    exact ⟨j,bound.trans (by decide),hit⟩

theorem live_selected : bandSource paperRequests 615 = true :=
  (tied_band_iff 0).mpr ⟨by decide +kernel,small_parent_in_band (B:=154) (by decide) (by decide)⟩

theorem live_omitted : drops 788583 (Nat.size 788583) 788583 = false ∧
    bandSource paperRequests 788583 = false := by
  refine ⟨by decide +kernel,?_⟩
  cases hit : bandSource paperRequests 788583 with
  | false => rfl
  | true =>
    have band := ((tied_band_iff 1368).mp hit).2.2
    change bandPair 197146 = false at band
    exact Bool.noConfusion (band_paid_at_197146.symm.trans band)

theorem selected_has_smaller : HasSmaller 615 := ⟨329,by decide,by decide,12,0,by decide +kernel⟩

#print axioms tied_oriented_iff
#print axioms live_selected
#print axioms live_omitted
end CollatzConjecture.TiedSourceBandExamples

namespace CollatzConjecture.JointBandPrices

/-- The paper source 8679 passes the old oriented mark and fails the joint prices. -/
theorem strict_at_8679 : MarkedBandSources.OrientedSource TriplingMersenneSupport.paperRequests 8679 ∧
    ¬PricedSource TriplingMersenneSupport.paperRequests 8679 ∧ OneFamilyComponentMinimum.HasSmaller 8679 :=
  ⟨OrientedUpperReceipt.oriented_8679,fun h => OrientedUpperReceipt.outside_priced_8679 (source_refines h),
    OrientedUpperReceipt.smaller_8679⟩

#print axioms strict_at_8679
end CollatzConjecture.JointBandPrices
