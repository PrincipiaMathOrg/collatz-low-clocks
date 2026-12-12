import Collatz.Community.Ledger.HardSquareReceiptFamily
import Collatz.Community.Ledger.AffineSourceCapCut
import Collatz.Community.Ledger.HardSquareCheapThreshold

/-! Two disjoint, positive-share classes of genuine row-zero parents. The class with
    s=6 mod 8 has an explicit ordinary source price below 23C. The s=0 mod 8 share
    transports any uniform minimum-height theorem to the original physical population. -/
namespace CollatzConjecture.HardSquareHeightShare

open Function Finset FullHorizonOccupancy TriplingOrbitComponentResidual
open HardSquareReceiptFamily (origin parentAt)
open HardSquareReceiptShare (membersUpTo mem_membersUpTo)
open SourceWalletOrbit (Accept)

abbrev cheapCap (t : ℕ) := 6426728+6377292*t
abbrev cheapMate (t : ℕ) := 1071121+1062882*t

/-- The two honest clocks are seven on the upper arm and one on its smaller representative. -/
theorem cheap_clocks (t : ℕ) :
    shortcutStep^[7] (upper (parentAt (6+8*t)))=1606682+1594323*t ∧
    shortcutStep^[1] (cheapMate t)=1606682+1594323*t := by
  have u : upper (parentAt (6+8*t))=2538953+2519424*t := by unfold upper parentAt; omega
  unfold cheapMate
  rw [u,ForwardSourceReduction.iterate_on_ray (by decide : 2^7 ∣ 2519424),
    ForwardSourceReduction.iterate_on_ray (by decide : 2^1 ∣ 1062882)]
  exact ⟨rfl,rfl⟩

theorem cheap_geometry (t : ℕ) : 32*cheapCap t=729*parentAt (6+8*t)+22 ∧
    cheapCap t<23*parentAt (6+8*t) := by unfold cheapCap parentAt; omega

private theorem cheap_prefix {k a d : ℕ} (div : 2^k ∣ d)
    (checks : ∀ j : Fin (k+1), shortcutStep^[j.val] a≤6426728 ∧ shortcutSlope j.val a*(d/2^j.val)≤6377292)
    (t i : ℕ) (before : i≤ k) : shortcutStep^[i] (a+d*t)≤ cheapCap t := by
  obtain ⟨base,stride⟩ := checks ⟨i,by omega⟩
  rw [ForwardSourceReduction.iterate_on_ray ((Nat.pow_dvd_pow 2 before).trans div)]
  exact Nat.add_le_add base (Nat.mul_le_mul_right t stride)

/-- The seventh upper shortcut is also the first shortcut of a positive smaller vertex.
    Their maximum is the upper arm's fifth shortcut and equals the displayed cap. -/
theorem cheap_admits (t : ℕ) : Accept (origin (6+8*t)) (parentAt (6+8*t)) (cheapCap t) := by
  let C := parentAt (6+8*t)
  have up : upper C=2538953+2519424*t := by dsimp [C,upper,parentAt]; omega
  have p : 0<C := by dsimp [C,parentAt]; omega
  have lower : C≤ cheapCap t := by dsimp [C,parentAt,cheapCap]; omega
  have small : cheapMate t<origin (6+8*t) := by unfold cheapMate origin; omega
  have cp : C<origin (6+8*t) := by dsimp [C,parentAt,origin]; omega
  let a := vertex C p lower
  have l : ∀ i, i≤7 → shortcutStep^[i] (upper C)≤ cheapCap t := by
    rw [up]
    exact cheap_prefix (by decide : 2^7∣2519424) (by decide +kernel) t
  have r : ∀ i, i≤1 → shortcutStep^[i] (cheapMate t)≤ cheapCap t :=
    cheap_prefix (by decide : 2^1∣1062882) (by decide +kernel) t
  obtain ⟨q,y,qU,yv,reach⟩ := AffineSourceWalletShare.capped_ordinary
    (by rw [up]; omega) (by unfold cheapMate; omega) l r ((cheap_clocks t).1.trans (cheap_clocks t).2.symm)
  exact ⟨a,q,value_vertex p lower,qU,Or.inr ⟨⟨a,(value_vertex p lower) ▸ cp,SimpleGraph.Reachable.refl a⟩,
    y,yv ▸ small,reach⟩⟩

theorem fifth_is_peak (t : ℕ) : shortcutStep^[5] (upper (parentAt (6+8*t)))=cheapCap t := by
  rw [show upper (parentAt (6+8*t))=2538953+2519424*t by unfold upper parentAt; omega,
    ForwardSourceReduction.iterate_on_ray (by decide : 2^5 ∣ 2519424)]
  rfl

/-- Distinct counted parents have the indicated original cofactor and a live source. -/
noncomputable def branchUpTo (a X : ℕ) : Finset ℕ := by
  classical
  exact (membersUpTo X).filter (fun C => ∃ t, C=parentAt (a+8*t))

theorem mem_branch {a B X : ℕ} : B∈branchUpTo a X ↔ 0<B ∧ B≤ X ∧
    ∃ t, B=parentAt (a+8*t) ∧ Live (origin (a+8*t)) := by
  classical
  constructor
  · intro hit
    obtain ⟨mem,t,repr⟩ := mem_filter.mp hit
    obtain ⟨pos,cap,s,rep,live⟩ := mem_membersUpTo.mp mem
    have inj : s=a+8*t := by unfold parentAt at rep repr; omega
    exact ⟨pos,cap,t,repr,inj ▸ live⟩
  · rintro ⟨pos,cap,t,rfl,live⟩
    exact mem_filter.mpr ⟨mem_membersUpTo.mpr ⟨pos,cap,_,rfl,live⟩,t,rfl⟩

private theorem zero_bounds : AffinePhysicalShare.Bounds (origin 0) 9 2187 13 22 (parentAt 0) 279936 43 := by
  refine ⟨⟨1093,by decide⟩,?_,by decide,by decide,by decide,by decide⟩
  have good : ∀ i : Fin 10, 2^i.val≤ shortcutSlope i.val (origin 0) := by decide +kernel
  exact fun i size => good ⟨i,by omega⟩

private theorem six_bounds : AffinePhysicalShare.Bounds (origin 6) 9 2187 13 22 (parentAt 6) 279936 43 := by
  refine ⟨⟨1093,by decide⟩,?_,by decide,by decide,by decide,by decide⟩
  have good : ∀ i : Fin 10, 2^i.val≤ shortcutSlope i.val (origin 6) := by decide +kernel
  exact fun i size => good ⟨i,by omega⟩

private theorem branch_share {a X : ℕ} (bounds : AffinePhysicalShare.Bounds (origin a) 9 2187 13 22 (parentAt a) 279936 43)
    (large : 2^43≤ X) : (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^48*(branchUpTo a X).card := by
  apply AffinePhysicalShare.sparse_share_finset bounds _ _ large ((by decide : 51208120046≤2^43).trans large)
  intro t live pos cap
  have n : origin a+2^9*2187*t=origin (a+8*t) := by unfold origin; ring
  have c : parentAt a+279936*t=parentAt (a+8*t) := by unfold parentAt; ring
  exact mem_branch.mpr ⟨pos,cap,t,c,n ▸ live⟩

theorem sharp_class_share (X : ℕ) (large : 2^43≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^48*(branchUpTo 0 X).card :=
  branch_share zero_bounds large

theorem cheap_class_share (X : ℕ) (large : 2^43≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^48*(branchUpTo 6 X).card :=
  branch_share six_bounds large

theorem branch_disjoint (X : ℕ) : Disjoint (branchUpTo 0 X) (branchUpTo 6 X) := by
  apply Finset.disjoint_left.mpr
  intro B left right
  obtain ⟨_,_,i,lo,_⟩ := mem_branch.mp left
  obtain ⟨_,_,j,hi,_⟩ := mem_branch.mp right
  unfold parentAt at lo hi
  omega

/-- The combined two disjoint classes have twice the individual guaranteed share. -/
theorem combined_share (X : ℕ) (large : 2^43≤ X) : (SymmetricShare.sparseUpTo X).card ≤
    18822*24*2^47*((branchUpTo 0 X) ∪ (branchUpTo 6 X)).card := by
  have a := sharp_class_share X large
  have b := cheap_class_share X large
  rw [Finset.card_union_of_disjoint (branch_disjoint X)]
  omega

/-- Every member of the counted second branch pays below 23C at its own source. -/
theorem cheap_of_mem {B X : ℕ} (inClass : B∈branchUpTo 6 X) :
    ∃ t, B=parentAt (6+8*t) ∧ Accept (4*B-1) B (cheapCap t) ∧ cheapCap t<23*B := by
  obtain ⟨_,_,t,rfl,_⟩ := mem_branch.mp inClass
  have source := (HardSquareReceiptFamily.paper_coordinates (6+8*t)).2.2
  exact ⟨t,rfl,source ▸ cheap_admits t,(cheap_geometry t).2⟩

/-- The given all-path lower bound on the first branch transfers to every counted parent.
    The opposite direction uses the known explicit 3/16 receipt at this height or above. -/
theorem exact_of_mem (minimal : ∀ t H, Accept (origin (8*t)) (parentAt (8*t)) H → 48*parentAt (8*t)-4≤ H)
    {B X : ℕ} (inClass : B∈branchUpTo 0 X) (H : ℕ) : Accept (4*B-1) B H ↔ 48*B-4≤ H := by
  obtain ⟨_,_,t,rep,_⟩ := mem_branch.mp inClass
  rw [Nat.zero_add] at rep
  subst B
  rw [← (HardSquareReceiptFamily.paper_coordinates (8*t)).2.2]
  exact ⟨minimal t H,HardSquareReceiptFamily.accepts_at_cap (8*t) H⟩

/-- The row-zero source at s=1 mod 4 drops strictly by its eighth shortcut. -/
theorem one_mod_four_dead (t : ℕ) : ¬Live (origin (1+4*t)) := by
  have n : origin (1+4*t)=428583+559872*t := by unfold origin; ring
  have clock : shortcutStep^[8] (428583+559872*t)=406820+531441*t := by
    rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^8∣559872)]
    rfl
  rw [n]
  intro live
  have l : 8≤(428583+559872*t).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have stay := live.2 8 (by omega)
  rw [clock] at stay
  omega

theorem witnesses : 72154∈branchUpTo 0 72154 ∧ 2241658∈branchUpTo 6 2241658 := by
  constructor
  · apply mem_branch.mpr
    exact ⟨by decide,le_rfl,0,rfl,(live_iff_drops (by decide)).mpr (by decide +kernel)⟩
  · apply mem_branch.mpr
    exact ⟨by decide,le_rfl,7,rfl,(live_iff_drops (by decide)).mpr (by decide +kernel)⟩

#print axioms cheap_admits
#print axioms sharp_class_share
#print axioms cheap_class_share
#print axioms combined_share
#print axioms cheap_of_mem
#print axioms exact_of_mem
#print axioms one_mod_four_dead
end CollatzConjecture.HardSquareHeightShare

/-! Two exact minimum heights for the ordinary source wallet, each holding on a
    positive original-relative population of live row-zero parents. -/
namespace CollatzConjecture.HardSquareExactHeightPopulation

open Finset FullHorizonOccupancy
open HardSquareReceiptFamily (origin parentAt)
open HardSquareReceiptShare (membersUpTo mem_membersUpTo)
open HardSquareHeightShare (cheapCap cheap_geometry cheap_admits branchUpTo mem_branch)
open SourceWalletOrbit (Accept)

abbrev high (B : ℕ) := 48*B-4
abbrev low (B : ℕ) := (729*B+22)/32

def ExactAt (B H : ℕ) : Prop := ∀ M, Accept (4*B-1) B M ↔ H≤ M

/-- The shorter upper receipt has the least possible cap over every ordinary path. -/
theorem six_iff (t M : ℕ) : Accept (origin (6+8*t)) (parentAt (6+8*t)) M ↔ cheapCap t≤ M :=
  ⟨HardSquareCheapThreshold.six_necessary t M,fun cap => HardSquareCheapThreshold.accept_mono cap (cheap_admits t)⟩

theorem high_on_ray (t : ℕ) : ExactAt (parentAt (8*t)) (high (parentAt (8*t))) := by
  intro M
  rw [← (HardSquareReceiptFamily.paper_coordinates (8*t)).2.2]
  exact HardSquareSharpHeight.least_height t M

theorem low_on_ray (t : ℕ) : ExactAt (parentAt (6+8*t)) (low (parentAt (6+8*t))) := by
  have shape := (cheap_geometry t).1
  have eq : low (parentAt (6+8*t))=cheapCap t := by unfold low; omega
  intro M
  rw [eq,← (HardSquareReceiptFamily.paper_coordinates (6+8*t)).2.2]
  exact six_iff t M

/-- Compute the ordinary source-wallet minimum from the physical parent alone on
    these two classes. An empty result leaves the cap undetermined by this test. -/
def price? (B : ℕ) : Option ℕ :=
  if B%279936=72154 then some (high B) else
  if 72154≤ B ∧ B%279936=2170 then some (low B) else none

theorem price_exact {B H : ℕ} (selected : price? B=some H) : ExactAt B H := by
  by_cases highResidue : B%279936=72154
  · have cap : high B=H := by simpa [price?,highResidue] using selected
    have repr : B=parentAt (8*(B/279936)) := by unfold parentAt; omega
    rw [← cap,repr]
    exact high_on_ray _
  · by_cases lowResidue : 72154≤ B ∧ B%279936=2170
    · have cap : low B=H := by simpa [price?,highResidue,lowResidue] using selected
      have repr : B=parentAt (6+8*((B/279936)-1)) := by unfold parentAt; omega
      rw [← cap,repr]
      exact low_on_ray _
    · simp [price?,highResidue,lowResidue] at selected

/-- Count only live row-zero parents from the specified original affine family. -/
noncomputable def exactUpTo (height : ℕ → ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (membersUpTo X).filter (fun B => ExactAt B (height B))

private theorem include_high (X : ℕ) : branchUpTo 0 X ⊆ exactUpTo high X := by
  classical
  intro B inClass
  obtain ⟨_,_,t,repr,_⟩ := mem_branch.mp inClass
  rw [Nat.zero_add] at repr
  exact mem_filter.mpr ⟨(mem_filter.mp inClass).1,repr.symm ▸ high_on_ray t⟩

private theorem include_low (X : ℕ) : branchUpTo 6 X ⊆ exactUpTo low X := by
  classical
  intro B inClass
  obtain ⟨_,_,t,repr,_⟩ := mem_branch.mp inClass
  exact mem_filter.mpr ⟨(mem_filter.mp inClass).1,repr.symm ▸ low_on_ray t⟩

/-- At one cutoff, each of the two all-path minimum formulas holds for a positive
    fraction of every original sparse physical parent at that cutoff. -/
theorem both_shares (X : ℕ) (large : 2^43≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^48*(exactUpTo high X).card ∧
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^48*(exactUpTo low X).card := by
  exact ⟨(HardSquareHeightShare.sharp_class_share X large).trans (Nat.mul_le_mul_left _ (card_le_card (include_high X))),
    (HardSquareHeightShare.cheap_class_share X large).trans (Nat.mul_le_mul_left _ (card_le_card (include_low X)))⟩

theorem exact_disjoint (X : ℕ) : Disjoint (exactUpTo high X) (exactUpTo low X) := by
  classical
  apply Finset.disjoint_left.mpr
  intro B hi lo
  obtain ⟨orig,hi_exact⟩ := mem_filter.mp hi
  have lo_exact := (mem_filter.mp lo).2
  have pos := (mem_membersUpTo.mp orig).1
  have impossible := (hi_exact (low B)).mp ((lo_exact (low B)).mpr le_rfl)
  unfold high low at impossible
  omega

theorem combined_share (X : ℕ) (large : 2^43≤ X) : (SymmetricShare.sparseUpTo X).card ≤
    18822*24*2^47*((exactUpTo high X) ∪ (exactUpTo low X)).card := by
  obtain ⟨highCount,lowCount⟩ := both_shares X large
  rw [Finset.card_union_of_disjoint (exact_disjoint X)]
  omega

#print axioms six_iff
#print axioms price_exact
#print axioms both_shares
#print axioms exact_disjoint
#print axioms combined_share
end CollatzConjecture.HardSquareExactHeightPopulation

/-! Choose the height from the actual live source and its own parent. The remaining-source
statement retains the original paper data. A range of linear-height policies has both
successful and unsuccessful tests on counted fractions of the original sparse set. -/
namespace CollatzConjecture.LinearSourceWalletPolicy
open Finset TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd
open FullHorizonOccupancy HardSquareReceiptFamily HardSquareExactHeightPopulation
open OneFamilyComponentMinimum (ComponentMin HasSmaller)
open SourceWalletOrbit (Accept)

/-- A failed paper occurrence after the caller chooses its height as a function of the actual
source and parent. The height only bounds the ordinary source-induction comparison. -/
def Remaining (height : ℕ → ℕ → ℕ) (n : ℕ) : Prop :=
  1<n ∧ ∃ C, MarkedBandSources.LiveAt paperRequests n C ∧ S C ∧
    TriplingForwardBandResidual.ResidualBand C ∧ OrientedUpperReceipt.Priced n C ∧
    C<196609*n ∧ ¬Accept n C (height n C)

theorem step_iff (height : ℕ → ℕ → ℕ) : StepOnS ↔ ∀ n, Remaining height n → HasSmaller n := by
  constructor
  · intro step n hit
    exact OriginalWalletBandSources.hasSmaller_of_collatz
      (OneFamilyPaperSourceRule.collatz_iff_stepOnS.mpr step) hit.1
  · intro enough
    apply SourceWalletOrbit.paper_step_iff.mpr
    intro n previous
    by_contra no
    have minimal := OneFamilyComponentMinimum.not_hasSmaller_iff.mp no
    obtain ⟨r,mem,t,src,cut⟩ := OneFamilyComponentMinimum.request_fails_at_min
      OneFamilyPaperSourceRule.sourceRule_paperRequests previous.1 minimal
    obtain ⟨live,phys,band,side,_,cost⟩ := MarkedBandSources.own_separation minimal mem t src cut
    have tied : MarkedBandSources.Touches n (parent r t) := side.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    have price := OrientedUpperReceipt.priced_at_min minimal
      (MarkedBandSources.oriented_at_min minimal (sparse_profile phys) tied)
    exact no (enough n ⟨previous.1,parent r t,⟨r,mem,t,src,rfl,live⟩,phys,band,price,cost,
      fun yes => no (SourceWalletOrbit.smaller_of_separating cut yes)⟩)

/-- Tied, actually live original sources with the indicated outcome of the policy. -/
noncomputable def liveWhere (A : ℕ → Prop) (X : ℕ) : Finset ℕ := by
  classical
  exact (SymmetricShare.sparseUpTo X).filter (fun C => Live (4*C-1) ∧ A C)

private theorem counted_subset {F : ℕ → ℕ} {A : ℕ → Prop} {X : ℕ}
    (h : ∀ C,5 ≤ C → ExactAt C (F C) → A C) : exactUpTo F X ⊆ liveWhere A X := by
  classical
  intro C mem
  obtain ⟨family,precise⟩ := mem_filter.mp mem
  have paper : C∈SymmetricShare.sparseUpTo X := (mem_filter.mp family).1
  obtain ⟨_,_,s,par,live⟩ := HardSquareReceiptShare.mem_membersUpTo.mp family
  have tie : 4*C-1=origin s := par ▸ (paper_coordinates s).2.2.symm
  have minC : 5 ≤ C := by rw [par]; unfold parentAt; omega
  exact mem_filter.mpr ⟨paper,tie.symm ▸ live,h C minC precise⟩

/-- Every multiple K from 23 through 47 sees two positive populations at the same cutoff.
The denominator counts every original sparse parent, and both numerators require its own
row-zero occurrence to be live. -/
theorem two_sided (K X : ℕ) (start : 23 ≤ K) (stop : K ≤ 47) (large : 2^43 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^48*(liveWhere (fun C => Accept (4*C-1) C (K*C)) X).card ∧
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^48*(liveWhere (fun C => ¬Accept (4*C-1) C (K*C)) X).card := by
  have yes := counted_subset (F:=low) (X:=X) (A:=fun C => Accept (4*C-1) C (K*C)) (fun C pos criterion => by
    apply (criterion _).mpr
    have bound := Nat.mul_le_mul_right C start
    unfold low
    omega)
  have miss := counted_subset (F:=high) (X:=X) (A:=fun C => ¬Accept (4*C-1) C (K*C)) (fun C pos criterion yes => by
    have bound := Nat.mul_le_mul_right C stop
    have h := (criterion _).mp yes
    unfold high at h
    omega)
  obtain ⟨highCount,lowCount⟩ := both_shares X large
  exact ⟨lowCount.trans (Nat.mul_le_mul_left _ (card_le_card yes)),
    highCount.trans (Nat.mul_le_mul_left _ (card_le_card miss))⟩

/-- The full 48-multiple succeeds for every cofactor of the named family. -/
theorem family48 (s : ℕ) : Accept (origin s) (parentAt s) (48*parentAt s) :=
  accepts_at_cap s _ (Nat.sub_le _ _)

private theorem cofinal_sharp (K : ℕ) : ∃ t, K < parentAt (8*t) ∧ Live (origin (8*t)) ∧ S (parentAt (8*t)) := by
  have good : ∀ i : Fin 10, 2^i.val ≤ shortcutSlope i.val 288615 := by decide +kernel
  have pre : ∀ i ≤ (1119744:ℕ).factorization 2, 2^i ≤ shortcutSlope i 288615 := by
    rw [show (1119744:ℕ).factorization 2=9 by decide +kernel]
    exact fun i hi => good ⟨i,by omega⟩
  obtain ⟨n,far,phase,live⟩ := (progression_iff 288615 1119744 (by decide)).mpr pre (288615+1119744*K)
  let t := (n-288615)/1119744
  have d : 1119744 ∣ n-288615 := (Nat.modEq_iff_dvd' (by omega : 288615 ≤ n)).mp phase.symm
  have eq : n=origin (8*t) := by
    have product := Nat.mul_div_cancel' d
    dsimp [origin,t]
    omega
  rw [eq] at live far
  have member : parentAt (8*t) ∈ HardSquareReceiptShare.membersUpTo (parentAt (8*t)) :=
    HardSquareReceiptShare.mem_membersUpTo.mpr ⟨by dsimp [parentAt]; omega,le_rfl,8*t,rfl,live⟩
  classical
  have paper : parentAt (8*t) ∈ SymmetricShare.sparseUpTo (parentAt (8*t)) := (mem_filter.mp member).1
  exact ⟨t,by dsimp [origin] at far; dsimp [parentAt]; omega,live,(mem_filter.mp paper).2⟩

/-- The coefficient 48 is optimal even after discarding any finite prefix, allowing an
arbitrary additive offset, and restricting to genuine live row-zero parents. -/
theorem smaller_slope_fails (p q a K : ℕ) (den : 0<q) (less : p<48*q) :
    ∃ t, K < parentAt (8*t) ∧ Live (origin (8*t)) ∧ S (parentAt (8*t)) ∧
      ¬Accept (origin (8*t)) (parentAt (8*t)) ((p*parentAt (8*t)+a)/q) := by
  obtain ⟨t,large,live,physical⟩ := cofinal_sharp (K+a+4*q)
  let C := parentAt (8*t)
  have big : K+a+4*q<C := large
  have ample : 4 ≤ 48*C := by dsimp [C,parentAt]; omega
  have rate := Nat.mul_le_mul_right C (show p+1 ≤ 48*q by omega)
  rw [Nat.add_mul,one_mul] at rate
  have order : p*C+a < (48*C-4)*q := by
    rw [Nat.sub_mul]
    have form : 48*q*C = 48*C*q := by ring
    omega
  have drop := (Nat.div_lt_iff_lt_mul den).mpr order
  exact ⟨t,by omega,live,physical,fun yes => (Nat.not_le_of_gt drop) ((HardSquareSharpHeight.least_height t _).mp yes)⟩

#print axioms smaller_slope_fails
#print axioms step_iff
#print axioms two_sided
#print axioms family48
end CollatzConjecture.LinearSourceWalletPolicy
