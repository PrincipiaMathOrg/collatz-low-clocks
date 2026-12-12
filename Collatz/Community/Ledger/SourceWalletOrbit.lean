import Collatz.Community.Ledger.MarkedBandSources
import Collatz.Community.Ledger.TriplingOrbitComponentResidual

/-! Find the specific earlier physical comparison, or actual wallet vertex, on an accepting walk. -/
namespace CollatzConjecture.OrbitWalkCut
open TriplingOrbitComponentResidual TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyComponentMinimum (HasSmaller ComponentMin joined_step joined_label)
open MarkedBandSources (Touches)
open TriplingForwardBandResidual (ResidualBand)

def WalletMate (n C : ℕ) : Prop := ∃ y, 0<y ∧ 196609*y≤ C ∧ OneFamilyComponentMinimum.Joined n y

def Earlier (n C d : ℕ) : Prop := 0<d ∧ S d ∧ d<C ∧ ¬Q (OneFamilyComponentMinimum.Joined n) d

/-- The numerical earlier gate is an actual undirected edge of this particular walk. -/
def Uses {C M : ℕ} {a b : Fin M} (w : (boundedGraph C M).Walk a b) (d : ℕ) : Prop :=
  ∃ x y : Fin M, s(x,y) ∈ w.edges ∧ value x=d ∧ value y=upper d

def TouchesWallet {C M : ℕ} {a b : Fin M} (w : (boundedGraph C M).Walk a b) (n : ℕ) : Prop :=
  ∃ v ∈ w.support, 196609*value v≤ C ∧ OneFamilyComponentMinimum.Joined n (value v)

private theorem wallet_on_edge {n C M : ℕ} {a b : Fin M} (one : value a=1)
    (paid : 196609*value b≤ C) (bad : ¬(OneFamilyComponentMinimum.Joined n (value a) ↔ OneFamilyComponentMinimum.Joined n (value b))) :
    ∃ v : Fin M, (v=a ∨ v=b) ∧ 196609*value v≤ C ∧ OneFamilyComponentMinimum.Joined n (value v) := by
  classical
  by_cases inA : OneFamilyComponentMinimum.Joined n (value a)
  · have positive := value_pos b
    exact ⟨a,Or.inl rfl,by omega,inA⟩
  · have inB : OneFamilyComponentMinimum.Joined n (value b) := by
      by_contra no
      exact bad ⟨fun h => False.elim (inA h),fun h => False.elim (no h)⟩
    exact ⟨b,Or.inr rfl,paid,inB⟩

private theorem directed_boundary {n C M : ℕ} {a b : Fin M} (edge : Ordinary a b ∨ Special C a b)
    (bad : ¬(OneFamilyComponentMinimum.Joined n (value a) ↔ OneFamilyComponentMinimum.Joined n (value b))) :
    (∃ v : Fin M, (v=a ∨ v=b) ∧ 196609*value v≤ C ∧ OneFamilyComponentMinimum.Joined n (value v)) ∨
    (Earlier n C (value a) ∧ value b=upper (value a)) := by
  rcases edge with ordinary | (⟨physical,smaller,endpoint⟩ | ⟨one,paid⟩)
  · change shortcutStep (value a)=value b at ordinary
    exact False.elim (bad (ordinary ▸ joined_step n (value a)))
  · exact Or.inr ⟨⟨value_pos a,physical,smaller,fun agree => bad (endpoint ▸ agree)⟩,endpoint⟩
  · exact Or.inl (wallet_on_edge one paid bad)

/-- Every supplied walk separating the source component contains a wallet mate on its vertex list
    or a strictly earlier separating comparison on its edge list. -/
theorem boundary_on_walk {n C M : ℕ} {a b : Fin M} (w : (boundedGraph C M).Walk a b)
    (bad : ¬(OneFamilyComponentMinimum.Joined n (value a) ↔ OneFamilyComponentMinimum.Joined n (value b))) :
    TouchesWallet w n ∨ ∃ d, Uses w d ∧ Earlier n C d := by
  classical
  induction w with
  | nil => exact False.elim (bad Iff.rfl)
  | @cons a b c edge tail ih =>
    by_cases same : OneFamilyComponentMinimum.Joined n (value a) ↔ OneFamilyComponentMinimum.Joined n (value b)
    · rcases ih (fun h => bad (same.trans h)) with ⟨v,mem,pay,join⟩ | ⟨d,⟨x,y,mem,xv,yv⟩,earlier⟩
      · exact Or.inl ⟨v,List.mem_cons_of_mem _ mem,pay,join⟩
      · exact Or.inr ⟨d,⟨x,y,by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ mem,xv,yv⟩,earlier⟩
    · have vertex_result (v : Fin M) (mem : v=a ∨ v=b) (pay : 196609*value v≤ C)
          (join : OneFamilyComponentMinimum.Joined n (value v)) : TouchesWallet (.cons edge tail) n := by
        refine ⟨v,?_,pay,join⟩
        rcases mem with rfl | rfl
        · exact (SimpleGraph.Walk.cons edge tail).start_mem_support
        · exact List.mem_cons_of_mem _ tail.start_mem_support
      rcases edge.2 with forward | backward
      · rcases directed_boundary forward same with ⟨v,mem,pay,tie⟩ | ⟨early,endpt⟩
        · exact Or.inl (vertex_result v mem pay tie)
        · exact Or.inr ⟨value a,⟨a,b,by simp only [SimpleGraph.Walk.edges_cons,List.mem_cons_self],rfl,endpt⟩,early⟩
      · rcases directed_boundary backward (fun h => same h.symm) with ⟨v,mem,pay,tie⟩ | ⟨early,endpt⟩
        · exact Or.inl (vertex_result v mem.symm pay tie)
        · refine Or.inr ⟨value b,⟨b,a,?_,rfl,endpt⟩,early⟩
          rw [SimpleGraph.Walk.edges_cons]
          exact List.mem_cons.mpr (Or.inl Sym2.eq_swap)

/-- A genuine earlier purchase on some exhibited accepting walk at the specified height. -/
def Traversed (n C M d : ℕ) : Prop :=
  Earlier n C d ∧ ∃ a b : Fin M, ∃ w : (boundedGraph C M).Walk a b,
    value a=C ∧ value b=upper C ∧ Uses w d

theorem wallet_or_traversed {n C M : ℕ} (bad : ¬Q (OneFamilyComponentMinimum.Joined n) C) (walk : Join C M) :
    WalletMate n C ∨ ∃ d, Traversed n C M d := by
  obtain ⟨a,b,lo,hi,⟨w⟩⟩ := walk
  have cut : ¬(OneFamilyComponentMinimum.Joined n (value a) ↔ OneFamilyComponentMinimum.Joined n (value b)) := by simpa only [lo,hi] using bad
  rcases boundary_on_walk w cut with ⟨v,_,pay,tie⟩ | ⟨d,used,earlier⟩
  · exact Or.inl ⟨value v,value_pos v,pay,tie⟩
  · exact Or.inr ⟨d,earlier,a,b,w,lo,hi,used⟩

theorem wallet_smaller {n C : ℕ} (cost : C<196609*n) (paid : WalletMate n C) : HasSmaller n := by
  obtain ⟨y,pos,fee,tie⟩ := paid
  exact ⟨y,pos,by omega,tie⟩

private theorem wallet_outside {n C : ℕ} (phase : C%144=10) (miss : ¬ResidualBand C)
    (tie : Touches n C) : WalletMate n C := by
  obtain ⟨⟨x,px,fx,lo⟩,⟨y,py,fy,hi⟩⟩ :=
    SameSourceBandReduction.outside_wallet_labels (joined_step n) phase miss
  exact tie.elim (fun h => ⟨x,px,fx,lo.mp h⟩) (fun h => ⟨y,py,fy,hi.mp h⟩)

private theorem touch_of_cut {n C : ℕ} (bad : ¬Q (OneFamilyComponentMinimum.Joined n) C) : Touches n C := by
  classical
  change OneFamilyComponentMinimum.Joined n C ∨ OneFamilyComponentMinimum.Joined n (9*C-1)
  change ¬(OneFamilyComponentMinimum.Joined n C ↔ OneFamilyComponentMinimum.Joined n (9*C-1)) at bad
  tauto

/-- For a positive arm tie, the two physical arms can already meet ordinarily.
    A separating accepting walk gives exactly the constructive alternatives above. -/
theorem classify_tied {n C M : ℕ} (tie : Touches n C) (walk : Join C M) :
    OneFamilyComponentMinimum.Joined C (upper C) ∨ WalletMate n C ∨ ∃ d, Traversed n C M d := by
  classical
  by_cases agree : Q (OneFamilyComponentMinimum.Joined n) C
  · have low := tie.elim id agree.mpr
    have high := agree.mp low
    obtain ⟨i,j,eq⟩ := low
    exact Or.inl ((joined_label (joined_step C) high).mp ⟨j,i,eq.symm⟩)
  · exact Or.inr (wallet_or_traversed agree walk)

inductive Chain (n : ℕ) : ℕ → ℕ → Prop
  | refl (C : ℕ) : Chain n C C
  | next {C d E : ℕ} : Traversed n C (C^2) d → Chain n d E → Chain n C E

theorem Chain.le {n C E : ℕ} (chain : Chain n C E) : E≤ C := by
  induction chain with
  | refl => exact le_rfl
  | next hit _ ih => exact ih.trans hit.1.2.2.1.le

/-- Strictly descending, actually traversed comparisons end at a paid orbit-mate or an
    unresolved physical parent in the square-height orbit-component residual. -/
theorem terminate {n C : ℕ} (sC : S C) (bad : ¬Q (OneFamilyComponentMinimum.Joined n) C) :
    ∃ E, Chain n C E ∧ S E ∧ ¬Q (OneFamilyComponentMinimum.Joined n) E ∧ (WalletMate n E ∨ ResidualOrbitComponents E) := by
  classical
  induction C using Nat.strong_induction_on with
  | ind C ih =>
    by_cases band : ResidualBand C
    · by_cases join : Join C (C^2)
      · rcases wallet_or_traversed bad join with paid | ⟨d,actual⟩
        · exact ⟨C,.refl C,sC,bad,Or.inl paid⟩
        · obtain ⟨E,tail,sE,cut,last⟩ := ih d actual.1.2.2.1 actual.1.2.1 actual.1.2.2.2
          exact ⟨E,.next actual tail,sE,cut,last⟩
      · exact ⟨C,.refl C,sC,bad,Or.inr ⟨band.1,join⟩⟩
    · exact ⟨C,.refl C,sC,bad,Or.inl (wallet_outside (sparse_profile sC) band (touch_of_cut bad))⟩

/-- For a separated minimum, acceptance at its own square height forces a strict first purchase.
    The earlier source component persists through the entire chain. -/
theorem strict_terminal {n C : ℕ} (minimal : ComponentMin n) (cost : C<196609*n)
    (bad : ¬Q (OneFamilyComponentMinimum.Joined n) C) (accept : Join C (C^2)) :
    ∃ d E, Traversed n C (C^2) d ∧ Chain n d E ∧ E≤ d ∧ d<C ∧ S E ∧
      ¬Q (OneFamilyComponentMinimum.Joined n) E ∧ ResidualOrbitComponents E := by
  have no {D : ℕ} (fee : D≤ C) (pay : WalletMate n D) : False :=
    (OneFamilyComponentMinimum.not_hasSmaller_iff.mpr minimal) (wallet_smaller (fee.trans_lt cost) pay)
  rcases wallet_or_traversed bad accept with pay | ⟨d,hit⟩
  · exact False.elim (no le_rfl pay)
  · obtain ⟨E,tail,sE,cut,paid | residual⟩ := terminate hit.1.2.1 hit.1.2.2.2
    · exact False.elim (no (tail.le.trans hit.1.2.2.1.le) paid)
    · exact ⟨d,E,hit,tail,tail.le,hit.1.2.2.1,sE,cut,residual⟩

/-- Every separated gate has an ordinary representative of the source of size at most 4d−1.
    The representative need not be a vertex of the bounded accepting walk. -/
theorem arm_mate {n d : ℕ} (pos : 0<d) (hit : Touches n d) :
    ∃ y, 0<y ∧ y≤4*d-1 ∧ OneFamilyComponentMinimum.Joined n y := by
  rcases hit with lo | hi
  · exact ⟨d,pos,by omega,lo⟩
  · have receipt : OneFamilyComponentMinimum.Joined (upper d) (4*d-1) := ⟨0,2,(StepFailsAtComponentMin.two_steps d pos).symm⟩
    exact ⟨4*d-1,by omega,le_rfl,(joined_label (joined_step n) receipt).mp hi⟩

/-- The 144-spaced physical parents make the previous source mate strictly affordable throughout
    this explicit same-parent strip. -/
theorem earlier_smaller_of_strip {n C d : ℕ} (physical : S C) (strip : 4*C<n+577)
    (early : Earlier n C d) : HasSmaller n := by
  obtain ⟨pos,sd,lt,cut⟩ := early
  have pc := sparse_profile physical
  have pd := sparse_profile sd
  obtain ⟨y,py,upper,tie⟩ := arm_mate pos (touch_of_cut cut)
  exact ⟨y,py,by omega,tie⟩

/-- The gate itself is in the square-height orbit residual whenever its separating minimum
    is in the strip; it is unnecessary to move to a different physical parent. -/
theorem own_orbit_residual_of_strip {n C : ℕ} (minimal : ComponentMin n) (physical : S C)
    (cost : C<196609*n) (cut : ¬Q (OneFamilyComponentMinimum.Joined n) C) (strip : 4*C<n+577) :
    ResidualOrbitComponents C := by
  have band := MarkedBandSources.band_of_separating minimal (sparse_profile physical) cost cut
  refine ⟨band.1,fun walk => ?_⟩
  apply OneFamilyComponentMinimum.not_hasSmaller_iff.mpr minimal
  rcases wallet_or_traversed cut walk with paid | ⟨_,hit⟩
  · exact wallet_smaller cost paid
  · exact earlier_smaller_of_strip physical strip hit.1

/-- A tie to one arm and an ordinary price below n on the other suffice in the strip.
    The finite graph can use earlier purchases; each possible separating one is itself paid. -/
theorem paid_tied_on_strip {n C : ℕ} (physical : S C) (strip : 4*C<n+577) (cost : C<196609*n)
    (arms : (OneFamilyComponentMinimum.Joined n C ∧ ∃ y, 0<y ∧ y<n ∧ OneFamilyComponentMinimum.Joined (upper C) y) ∨
            (OneFamilyComponentMinimum.Joined n (upper C) ∧ ∃ y, 0<y ∧ y<n ∧ OneFamilyComponentMinimum.Joined C y))
    (outside : ¬ResidualOrbitComponents C) : HasSmaller n := by
  have tie : Touches n C := arms.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  by_cases band : ResidualBand C
  · have walk : Join C (C^2) := by by_contra no; exact outside ⟨band.1,no⟩
    rcases classify_tied tie walk with meet | paid | ⟨_,hit⟩
    · have same := joined_label (joined_step n) meet
      rcases arms with ⟨a,price⟩ | ⟨b,price⟩
      · exact (MarkedBandSources.paid_tied_iff (same.mp a)).mp price
      · exact (MarkedBandSources.paid_tied_iff (same.mpr b)).mp price
    · exact wallet_smaller cost paid
    · exact earlier_smaller_of_strip physical strip hit.1
  · exact wallet_smaller cost (wallet_outside (sparse_profile physical) band tie)

/-- In particular the full tied first-row geometry can use the actual square-height orbit test. -/
theorem row_zero_outside {C : ℕ} (physical : S C) (outside : ¬ResidualOrbitComponents C) :
    HasSmaller (4*C-1) := by
  have phase := sparse_profile physical
  have pos : 0<C := by omega
  apply paid_tied_on_strip physical (by omega) (by omega) _ outside
  exact Or.inr ⟨⟨2,0,StepFailsAtComponentMin.two_steps C pos⟩,C,pos,by omega,0,0,rfl⟩

#print axioms own_orbit_residual_of_strip
#print axioms paid_tied_on_strip
#print axioms row_zero_outside
#print axioms boundary_on_walk
#print axioms classify_tied
#print axioms terminate
#print axioms strict_terminal
end CollatzConjecture.OrbitWalkCut

/-! A square-height orbit test applies to the very same physical parent when
    the 144-spaced previous gates all have representatives strictly below its source. -/
namespace CollatzConjecture.OrbitStripSources
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyComponentMinimum (ComponentMin HasSmaller)
open TriplingOrbitComponentResidual (ResidualOrbitComponents)
open TriplingForwardBandResidual (ResidualBand)
open MarkedBandSources (LiveAt Touches)
open OneFamilyChainEndToEnd (StepOnS)
open TiedPaperSourceResidue (sourceAt parentAt rowZero row_zero_paper only_source)

/-- The two alternatives are disjoint. In the strip, the square-height graph concerns this C. -/
def ParentCase (n C : ℕ) : Prop :=
  (4*C<n+577 ∧ ResidualOrbitComponents C) ∨ n+577≤4*C

/-- The physical gate, price, and graph test all belong to the same live occurrence. -/
def SourceWith (price : ℕ → ℕ → Prop) (rays : List RequestRay) (n : ℕ) : Prop :=
  1<n ∧ ∃ C, LiveAt rays n C ∧ S C ∧ ResidualBand C ∧ price n C ∧ C<196609*n ∧ ParentCase n C

/-- An ordinary component minimum supplies its own separating paper occurrence. -/
theorem minimum_source {price : ℕ → ℕ → Prop}
    (atMin : ∀ {n C}, ComponentMin n → S C → Touches n C → price n C)
    {rays : List RequestRay} (rule : SourceRule rays) (sub : ∀ {r}, r∈rays → r∈paperRequests)
    {n : ℕ} (large : 1<n) (minimal : ComponentMin n) : SourceWith price rays n := by
  obtain ⟨r,mem,t,src,cut⟩ := OneFamilyComponentMinimum.request_fails_at_min rule large minimal
  obtain ⟨live,phys,band,side,_,cost⟩ := MarkedBandSources.own_separation minimal (sub mem) t src cut
  have tied : Touches n (parent r t) := side.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  refine ⟨large,parent r t,⟨r,mem,t,src,rfl,live⟩,phys,band,atMin minimal phys tied,cost,?_⟩
  by_cases strip : 4*parent r t<n+577
  · exact Or.inl ⟨strip,OrbitWalkCut.own_orbit_residual_of_strip minimal phys cost cut strip⟩
  · exact Or.inr (by omega)

/-- Any valid ordinary-arm prices at component minima can be retained in the same-parent gate rule. -/
theorem step_iff {price : ℕ → ℕ → Prop}
    (atMin : ∀ {n C}, ComponentMin n → S C → Touches n C → price n C)
    {rays : List RequestRay} (rule : SourceRule rays) (sub : ∀ {r}, r∈rays → r∈paperRequests) :
    StepOnS ↔ ∀ n, SourceWith price rays n → HasSmaller n := by
  constructor
  · intro step n hit
    have positive : 0<n := (Nat.zero_lt_one.trans hit.1)
    obtain ⟨i,eq⟩ := (reachesOne_iff_shortcut n).mp
      (OneFamilyPaperSourceRule.collatz_iff_stepOnS.mpr step n positive)
    exact ⟨1,Nat.zero_lt_one,hit.1,i,0,eq⟩
  · intro covered
    apply (MarkedBandSources.step_iff_oriented rule sub).mpr
    intro n old
    by_contra missing
    exact missing (covered n (minimum_source atMin rule sub old.1
      (OneFamilyComponentMinimum.not_hasSmaller_iff.mp missing)))

abbrev PricedSource := SourceWith OrientedUpperReceipt.Priced

theorem paper_step_iff_strip : StepOnS ↔ ∀ n, PricedSource paperRequests n → HasSmaller n :=
  step_iff (fun m s t => OrientedUpperReceipt.priced_at_min m
    (MarkedBandSources.oriented_at_min m (sparse_profile s) t))
    OneFamilyPaperSourceRule.sourceRule_paperRequests (fun h => h)

theorem refines {rays : List RequestRay} {n : ℕ} (h : PricedSource rays n) :
    OrientedUpperReceipt.PricedSource rays n := by
  obtain ⟨large,C,live,phys,band,price,cost,_⟩ := h
  exact ⟨large,C,live,phys,band,price,cost⟩

private theorem zero_price (t : ℕ) :
    OrientedUpperReceipt.Priced (sourceAt t) (parentAt t) ↔ t%8≠6 := by
  have pos : 0<parentAt t := by unfold parentAt; omega
  have eq : sourceAt t = 4*parentAt t-1 := by unfold sourceAt parentAt; omega
  have hi : OneFamilyComponentMinimum.Joined (sourceAt t) (9*parentAt t-1) := ⟨2,0,eq ▸ StepFailsAtComponentMin.two_steps _ pos⟩
  constructor
  · rintro (⟨_,low⟩ | ⟨_,_,phase|bound⟩) <;> unfold sourceAt parentAt at * <;> omega
  · intro phase
    exact Or.inr ⟨hi,eq.le,Or.inl (by unfold parentAt; omega)⟩

/-- On the entire tied paper-source progression, the residual is the actual square-height graph
    at its unique parent, and the retained upper price omits just the specified cofactor class. -/
theorem first_row_iff (t : ℕ) : PricedSource paperRequests (sourceAt t) ↔
    drops (sourceAt t) (sourceAt t).size (sourceAt t)=false ∧
    ResidualOrbitComponents (parentAt t) ∧ t%8≠6 := by
  constructor
  · rintro ⟨_,C,⟨r,mem,j,src,par,live⟩,_,_,priced,_,which⟩
    obtain ⟨row,offset⟩ := only_source mem src
    subst r
    subst j
    change parentAt t = C at par
    subst C
    have strip : 4*parentAt t<sourceAt t+577 := by unfold parentAt sourceAt; omega
    exact ⟨live,which.elim (fun h => h.2) (fun h => False.elim ((not_le_of_gt strip) h)),
      (zero_price t).mp priced⟩
  · rintro ⟨live,orbit,price⟩
    have occurs : LiveAt paperRequests (sourceAt t) (parentAt t) := ⟨rowZero,row_zero_paper,t,rfl,rfl,live⟩
    have phys : S (parentAt t) := (MarkedBandSources.sparse_iff_live_source _).mpr ⟨_,occurs⟩
    exact ⟨by unfold sourceAt; omega,parentAt t,occurs,phys,
      TriplingOrbitComponentResidual.residual_subset_on_sparse phys orbit,(zero_price t).mpr price,
      by unfold parentAt sourceAt; omega,Or.inl ⟨by unfold parentAt sourceAt; omega,orbit⟩⟩

/-- This removes a genuine source, even after requiring its old upper-arm price and live gate. -/
theorem strict_at_615 : OrientedUpperReceipt.PricedSource paperRequests 615 ∧
    ¬PricedSource paperRequests 615 ∧ HasSmaller 615 := by
  have occurs : LiveAt paperRequests 615 154 := ⟨rowZero,row_zero_paper,0,rfl,rfl,by decide +kernel⟩
  refine ⟨⟨by decide,154,occurs,(MarkedBandSources.sparse_iff_live_source _).mpr ⟨_,occurs⟩,
    TriplingOrbitComponentResidual.residual_band_154,(zero_price 0).mpr (by decide),by decide⟩,?_,
    ⟨329,by decide,by decide,12,0,by decide +kernel⟩⟩
  intro new
  exact ((first_row_iff 0).mp new).2.1.2 TriplingOrbitComponentResidual.join_154

#print axioms minimum_source
#print axioms paper_step_iff_strip
#print axioms first_row_iff
#print axioms strict_at_615
end CollatzConjecture.OrbitStripSources

/-! At a fixed physical parent, use bounded ordinary paths to representatives strictly below
    the actual paper source. A successful test proves the source-induction callback directly. -/
namespace CollatzConjecture.SourceWalletOrbit
open Function TriplingOrbitComponentResidual TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyComponentMinimum (ComponentMin HasSmaller joined_step)
open OneFamilyChainEndToEnd (StepOnS)
open MarkedBandSources (LiveAt Touches)
open TriplingForwardBandResidual (ResidualBand)

/-- The specified physical arm meets an actual smaller positive vertex along ordinary edges
    inside the original height band. -/
def Paid {M : ℕ} (n : ℕ) (a : Fin M) : Prop :=
  ∃ y : Fin M, value y<n ∧ (ordinaryGraph M).Reachable a y

/-- Ordinary connectivity or two honest smaller ordinary representatives. -/
def Compare {M : ℕ} (n : ℕ) (a b : Fin M) : Prop :=
  (ordinaryGraph M).Reachable a b ∨ Paid n a ∧ Paid n b

/-- Run the comparison on the two arms of C at a specified cap. -/
def Accept (n C M : ℕ) : Prop :=
  ∃ a b : Fin M, value a=C ∧ value b=upper C ∧ Compare n a b

instance {M : ℕ} (n : ℕ) (a : Fin M) : Decidable (Paid n a) := by
  letI : DecidableRel (ordinaryGraph M).Adj := by unfold ordinaryGraph; infer_instance
  unfold Paid
  infer_instance

instance {M : ℕ} (n : ℕ) (a b : Fin M) : Decidable (Compare n a b) := by
  letI : DecidableRel (ordinaryGraph M).Adj := by unfold ordinaryGraph; infer_instance
  unfold Compare
  infer_instance

instance (n C M : ℕ) : Decidable (Accept n C M) := by unfold Accept; infer_instance

private theorem paid_prepend {M n : ℕ} {a b : Fin M} (edge : (ordinaryGraph M).Reachable a b)
    (pay : Paid n b) : Paid n a := by
  obtain ⟨y,small,there⟩ := pay
  exact ⟨y,small,edge.trans there⟩

private theorem compare_symm {M n : ℕ} {a b : Fin M} (h : Compare n a b) : Compare n b a :=
  h.elim (fun edge => Or.inl edge.symm) (fun pay => Or.inr pay.symm)

private theorem compare_trans {M n : ℕ} {a b c : Fin M} (h : Compare n a b) (j : Compare n b c) :
    Compare n a c := by
  rcases h with h | ⟨p,q⟩ <;> rcases j with j | ⟨r,s⟩
  · exact Or.inl (h.trans j)
  · exact Or.inr ⟨paid_prepend h r,s⟩
  · exact Or.inr ⟨p,paid_prepend j.symm q⟩
  · exact Or.inr ⟨p,s⟩

private theorem labels_ordinary {M : ℕ} {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {a b : Fin M} (reach : (ordinaryGraph M).Reachable a b) : P (value a) ↔ P (value b) := by
  obtain ⟨w⟩ := reach
  induction w with
  | nil => exact Iff.rfl
  | cons e _ tail =>
    rcases e.2 with f|b
    · exact (f ▸ inv _).trans tail
    · exact (b ▸ inv _).symm.trans tail

/-- No earlier physical comparison is assumed. Only ordinary invariance and source induction
    occur in the premises. -/
theorem compare_below_source {P : ℕ → Prop} {n C M : ℕ} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (settled : ∀ y, 0<y → y<n → (P y ↔ P 1)) (yes : Accept n C M) : Q P C := by
  obtain ⟨a,b,lo,hi,choice⟩ := yes
  have leg {x : Fin M} (pay : Paid n x) : P (value x) ↔ P 1 := by
    obtain ⟨y,small,ordinary⟩ := pay
    exact (labels_ordinary inv ordinary).trans (settled (value y) (value_pos y) small)
  have h : P (value a) ↔ P (value b) := choice.elim (labels_ordinary inv) (fun p => (leg p.1).trans (leg p.2).symm)
  simpa only [lo,hi] using h

/-- At a separated component the physical search either fails or actually exhibits a smaller
    ordinary mate for the component of n. -/
theorem smaller_of_separating {n C M : ℕ} (cut : ¬Q (OneFamilyComponentMinimum.Joined n) C) (yes : Accept n C M) : HasSmaller n := by
  obtain ⟨a,b,lo,hi,choice⟩ := yes
  rcases choice with together | ⟨loPay,hiPay⟩
  · exact False.elim (cut (by simpa only [lo,hi] using labels_ordinary (joined_step n) together))
  · have via {x : Fin M} (pay : Paid n x) (tied : OneFamilyComponentMinimum.Joined n (value x)) : HasSmaller n := by
      obtain ⟨y,small,ordinary⟩ := pay
      exact ⟨value y,value_pos y,small,(labels_ordinary (joined_step n) ordinary).mp tied⟩
    by_contra no
    apply cut
    have eq : OneFamilyComponentMinimum.Joined n (value a) ↔ OneFamilyComponentMinimum.Joined n (value b) :=
      ⟨fun h => False.elim (no (via loPay h)),fun h => False.elim (no (via hiPay h))⟩
    simpa only [lo,hi] using eq

private theorem short_step (d : ℕ) (pos : 0<d) : shortcutStep (4*d-1)=6*d-1 := by
  rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
  omega

/-- At every affordable earlier physical edge both representatives occur within the same cap:
    the lower arm is itself, and the upper arm is reached in two shortcuts from 4d−1. -/
theorem cheap_earlier {n M : ℕ} {a b : Fin M} (edge : value b=upper (value a))
    (cheap : 4*value a≤ n) : Paid n a ∧ Paid n b := by
  let d := value a
  have pos : 0<d := value_pos a
  have cap : 9*d-1≤ M := by
    change upper (value a)≤ M
    rw [←edge]
    exact value_le b
  have affordable : 4*d≤ n := cheap
  let y := vertex (M:=M) (4*d-1) (by omega) (by omega)
  have h : ∀ i ≤ 2, shortcutStep^[i] (value y) ≤ M := by
    intro i hi
    simp only [y,value_vertex]
    have choices : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases choices with rfl|rfl|rfl
    · change 4*d-1≤ M; omega
    · change shortcutStep (4*d-1)≤ M; rw [short_step d pos]; omega
    · rw [StepFailsAtComponentMin.two_steps d pos]; exact cap
  have endpt : stopped^[2] y=b := by
    apply value_injective
    rw [value_iterate_stopped y 2 h]
    simpa only [y,value_vertex,StepFailsAtComponentMin.two_steps d pos,d] using edge.symm
  refine ⟨⟨a,by change d<n; omega,SimpleGraph.Reachable.refl _⟩,y,by simp only [y,value_vertex]; omega,?_⟩
  exact endpt ▸ (reaches_iterate_stopped y 2).symm

/-- Every ordinary and wallet edge is available. An earlier purchase need only have an
    ordinary comparison at the same cap whenever this particular walk uses it. -/
theorem simulate_walk {C M n : ℕ} (cost : C<196609*n) {a b : Fin M}
    (w : (boundedGraph C M).Walk a b)
    (earlier : ∀ x y : Fin M, S (value x) → value x<C → value y=upper (value x) →
      s(x,y)∈w.edges → Compare n x y) : Compare n a b := by
  induction w with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons a b c e tail ih =>
    have recur := ih (fun x y live lt endpoint mem => earlier x y live lt endpoint
      (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ mem))
    apply compare_trans _ recur
    have head {x y : Fin M} (ab : Ordinary x y ∨ Special C x y) (mem : s(x,y)=s(a,b)) : Compare n x y := by
      rcases ab with ordinary | ⟨live,lt,endpoint⟩ | ⟨one,paid⟩
      · exact Or.inl (reaches_edge ordinary)
      · apply earlier x y live lt endpoint
        rw [SimpleGraph.Walk.edges_cons]
        exact List.mem_cons.mpr (Or.inl mem)
      · have pos := value_pos y
        exact Or.inr ⟨⟨x,by omega,SimpleGraph.Reachable.refl _⟩,y,by omega,SimpleGraph.Reachable.refl _⟩
    rcases e.2 with f | bwd
    · exact head f rfl
    · exact compare_symm (head bwd Sym2.eq_swap)

/-- Throughout the strip this finite ordinary comparison simulates the actual published graph,
    including every wallet edge and every strictly earlier sparse purchase. -/
theorem original_on_strip {n C M : ℕ} (live : S C) (cost : C<196609*n) (strip : 4*C<n+577)
    (yes : Join C M) : Accept n C M := by
  obtain ⟨a,b,lo,hi,⟨w⟩⟩ := yes
  refine ⟨a,b,lo,hi,simulate_walk cost w ?_⟩
  intro x y sparse lt endpoint _
  have current := sparse_profile live
  have prev := sparse_profile sparse
  exact Or.inr (cheap_earlier endpoint (by omega))

/-- Every remaining source has an actual own parent in ResidualBand at which the finite
    ordinary comparison fails, regardless of its ratio to the parent. -/
def SourceWith (price : ℕ → ℕ → Prop) (rays : List RequestRay) (n : ℕ) : Prop :=
  1<n ∧ ∃ C, LiveAt rays n C ∧ S C ∧ ResidualBand C ∧ price n C ∧ C<196609*n ∧ ¬Accept n C (C^2)

theorem refines_strip {price : ℕ → ℕ → Prop} {rays : List RequestRay} {n : ℕ}
    (new : SourceWith price rays n) : OrbitStripSources.SourceWith price rays n := by
  obtain ⟨large,C,live,sparse,band,fee,cost,miss⟩ := new
  refine ⟨large,C,live,sparse,band,fee,cost,?_⟩
  by_cases strip : 4*C<n+577
  · exact Or.inl ⟨strip,⟨band.1,fun yes => miss (original_on_strip sparse cost strip yes)⟩⟩
  · exact Or.inr (by omega)

theorem step_iff {price : ℕ → ℕ → Prop}
    (atMin : ∀ {n C}, ComponentMin n → S C → Touches n C → price n C)
    {rays : List RequestRay} (raw : SourceRule rays) (sub : ∀ {r}, r∈rays → r∈paperRequests) :
    StepOnS ↔ ∀ n, SourceWith price rays n → HasSmaller n := by
  rw [OrbitStripSources.step_iff atMin raw sub]
  constructor
  · exact fun old n hit => old n (refines_strip hit)
  · intro enough n old
    by_contra no
    have minimal := OneFamilyComponentMinimum.not_hasSmaller_iff.mp no
    obtain ⟨r,mem,t,src,cut⟩ := OneFamilyComponentMinimum.request_fails_at_min raw old.1 minimal
    obtain ⟨live,phys,band,side,_,cost⟩ := MarkedBandSources.own_separation minimal (sub mem) t src cut
    have tied : Touches n (parent r t) := side.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    exact no (enough n ⟨old.1,parent r t,⟨r,mem,t,src,rfl,live⟩,phys,band,atMin minimal phys tied,cost,
      fun yes => no (smaller_of_separating cut yes)⟩)

theorem paper_step_iff : StepOnS ↔ ∀ n, SourceWith OrientedUpperReceipt.Priced paperRequests n → HasSmaller n :=
  step_iff (fun m s t => OrientedUpperReceipt.priced_at_min m
    (MarkedBandSources.oriented_at_min m (sparse_profile s) t))
    OneFamilyPaperSourceRule.sourceRule_paperRequests (fun h => h)

#print axioms compare_below_source
#print axioms smaller_of_separating
#print axioms original_on_strip
#print axioms paper_step_iff
end CollatzConjecture.SourceWalletOrbit

/-! Exactly which same-parent comparisons follow solely from source induction and ordinary
    invariance. The two alternatives have finite witnesses in the published ordinary graph. -/
namespace CollatzConjecture.SourceCallbackSemantics
open Function TriplingOrbitComponentResidual SourceWalletOrbit
open TriplingOneFamilySparseRequests
open OneFamilyComponentMinimum (HasSmaller joined_label joined_step)

/-- A genuine ordinary orbit-mate strictly below the named source. -/
def BelowSource (n x : ℕ) : Prop := ∃ y, 0<y ∧ y<n ∧ OneFamilyComponentMinimum.Joined x y

/-- The comparison follows for every ordinary-invariant label after induction below this source. -/
def Callback (n C : ℕ) : Prop := ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) →
  (∀ y, 0<y → y<n → (P y ↔ P 1)) → Q P C

private theorem flip {a b : ℕ} (h : OneFamilyComponentMinimum.Joined a b) : OneFamilyComponentMinimum.Joined b a := by
  obtain ⟨i,j,eq⟩ := h
  exact ⟨j,i,eq.symm⟩

private theorem relay {a b c : ℕ} (ab : OneFamilyComponentMinimum.Joined a b) (bc : OneFamilyComponentMinimum.Joined b c) : OneFamilyComponentMinimum.Joined a c :=
  (joined_label (joined_step a) bc).mp ab

private theorem lower_relay {n a b : ℕ} (ab : OneFamilyComponentMinimum.Joined a b) (pay : BelowSource n b) : BelowSource n a := by
  obtain ⟨y,pos,small,peer⟩ := pay
  exact ⟨y,pos,small,relay ab peer⟩

private def Collapsed (n a b : ℕ) : Prop := OneFamilyComponentMinimum.Joined a b ∨ BelowSource n a ∧ BelowSource n b

private theorem collapsed_symm {n a b : ℕ} (h : Collapsed n a b) : Collapsed n b a :=
  h.elim (fun eq => Or.inl (flip eq)) (fun pay => Or.inr pay.symm)

private theorem collapsed_trans {n a b c : ℕ} (h : Collapsed n a b) (j : Collapsed n b c) : Collapsed n a c := by
  rcases h with h|⟨p,q⟩ <;> rcases j with j|⟨r,s⟩
  · exact Or.inl (relay h j)
  · exact Or.inr ⟨lower_relay h r,s⟩
  · exact Or.inr ⟨p,lower_relay (flip j) q⟩
  · exact Or.inr ⟨p,s⟩

private theorem same_label {n a b : ℕ} (h : Collapsed n a b) (x : ℕ) :
    Collapsed n x a ↔ Collapsed n x b := ⟨fun j => collapsed_trans j h,fun j => collapsed_trans j (collapsed_symm h)⟩

/-- This describes the strongest callback implied by the source-induction premises. -/
theorem callback_iff (n C : ℕ) : Callback n C ↔
    OneFamilyComponentMinimum.Joined C (upper C) ∨ BelowSource n C ∧ BelowSource n (upper C) := by
  constructor
  · intro all
    let P := Collapsed n C
    have stable (x : ℕ) : P x ↔ P (shortcutStep x) :=
      same_label (Or.inl (show OneFamilyComponentMinimum.Joined x (shortcutStep x) from ⟨1,0,rfl⟩)) C
    have small (y : ℕ) (pos : 0<y) (lt : y<n) : P y ↔ P 1 := by
      apply same_label _ C
      exact Or.inr ⟨⟨y,pos,lt,0,0,rfl⟩,1,by decide,by omega,0,0,rfl⟩
    exact (all P stable small).mp (Or.inl ⟨0,0,rfl⟩)
  · intro h P hp low
    have paid {x : ℕ} (pay : BelowSource n x) : P x ↔ P 1 := by
      obtain ⟨y,pos,small,peer⟩ := pay
      exact (joined_label hp peer).trans (low y pos small)
    exact h.elim (joined_label hp) (fun v => (paid v.1).trans (paid v.2).symm)

private theorem genuine_joined {M : ℕ} {a b : Fin M} (reach : (ordinaryGraph M).Reachable a b) :
    OneFamilyComponentMinimum.Joined (value a) (value b) := by
  obtain ⟨w⟩ := reach
  induction w with
  | nil => exact ⟨0,0,rfl⟩
  | cons e _ tail =>
    rcases e.2 with f|b
    · exact relay ⟨1,0,f⟩ tail
    · exact relay (flip ⟨1,0,b⟩) tail

private def peak (x k : ℕ) : ℕ := (Finset.range (k+1)).sup (fun i => shortcutStep^[i] x)

private theorem le_peak {x k i : ℕ} (bound : i≤ k) : shortcutStep^[i] x≤ peak x k :=
  Finset.le_sup (f:=fun j => shortcutStep^[j] x) (Finset.mem_range.mpr (by omega))

private theorem eventually_connected {x y : ℕ} (xp : 0<x) (yp : 0<y) (join : OneFamilyComponentMinimum.Joined x y) :
    ∃ H, ∀ M, H≤ M → ∃ a b : Fin M, value a=x ∧ value b=y ∧ (ordinaryGraph M).Reachable a b := by
  obtain ⟨i,j,meet⟩ := join
  refine ⟨peak x i+peak y j,?_⟩
  intro M room
  have xlim : peak x i≤ M := by omega
  have ylim : peak y j≤ M := by omega
  have xcap : x≤ M := (le_peak (x:=x) (i:=0) (k:=i) (by omega)).trans xlim
  have ycap : y≤ M := (le_peak (x:=y) (i:=0) (k:=j) (by omega)).trans ylim
  let a := vertex x xp xcap
  let b := vertex y yp ycap
  have ha : value (stopped^[i] a)=shortcutStep^[i] x := by
    rw [value_iterate_stopped a i (fun k hk => by simpa only [a,value_vertex] using (le_peak (x:=x) hk).trans xlim)]
    simp [a]
  have hb : value (stopped^[j] b)=shortcutStep^[j] y := by
    rw [value_iterate_stopped b j (fun k hk => by simpa only [b,value_vertex] using (le_peak (x:=y) hk).trans ylim)]
    simp [b]
  have equal := value_injective (ha.trans (meet.trans hb.symm))
  exact ⟨a,b,by simp [a],by simp [b],(reaches_iterate_stopped a i).trans (equal.symm ▸ (reaches_iterate_stopped b j).symm)⟩

/-- Every honest ordinary comparison has a finite height and succeeds at every larger cap. -/
theorem eventually_accept_iff {n C : ℕ} (pos : 0<C) :
    (∃ H, ∀ M, H≤ M → Accept n C M) ↔ Callback n C := by
  constructor
  · rintro ⟨H,more⟩ P inv small
    exact compare_below_source inv small (more H le_rfl)
  · intro cb
    have up : 0<upper C := by unfold upper; omega
    rcases (callback_iff n C).mp cb with joined | ⟨⟨x,xp,xlt,xlo⟩,⟨y,yp,ylt,yhi⟩⟩
    · obtain ⟨H,all⟩ := eventually_connected pos up joined
      refine ⟨H,?_⟩
      intro M cap
      obtain ⟨a,b,lo,hi,path⟩ := all M cap
      exact ⟨a,b,lo,hi,Or.inl path⟩
    · obtain ⟨L,lower⟩ := eventually_connected pos xp xlo
      obtain ⟨U,higher⟩ := eventually_connected up yp yhi
      refine ⟨L+U,?_⟩
      intro M cap
      obtain ⟨a,z,l,zx,ap⟩ := lower M (by omega)
      obtain ⟨b,w,h,wy,bp⟩ := higher M (by omega)
      exact ⟨a,b,l,h,Or.inr ⟨⟨z,zx ▸ xlt,ap⟩,w,wy ▸ ylt,bp⟩⟩

theorem some_cap_iff {n C : ℕ} (pos : 0<C) : (∃ M, Accept n C M) ↔ Callback n C := by
  constructor
  · rintro ⟨_,yes⟩ P inv small
    exact compare_below_source inv small yes
  · intro cb
    obtain ⟨H,ready⟩ := (eventually_accept_iff pos).mpr cb
    exact ⟨H,ready H le_rfl⟩

/-- Once one arm is paid and the other is tied, ordinary source descent is both necessary
    and sufficient for *every* callback derivable from the source-induction premises. -/
theorem paid_tied_callback_iff {n C : ℕ}
    (arms : (OneFamilyComponentMinimum.Joined n C ∧ BelowSource n (upper C)) ∨ (OneFamilyComponentMinimum.Joined n (upper C) ∧ BelowSource n C)) :
    Callback n C ↔ HasSmaller n := by
  rw [callback_iff]
  constructor
  · intro h
    rcases arms with ⟨tie,pay⟩|⟨tie,pay⟩ <;> rcases h with already|both
    · exact (MarkedBandSources.paid_tied_iff (relay tie already)).mp pay
    · exact (MarkedBandSources.paid_tied_iff tie).mp both.1
    · exact (MarkedBandSources.paid_tied_iff (relay tie (flip already))).mp pay
    · exact (MarkedBandSources.paid_tied_iff tie).mp both.2
  · intro smaller
    rcases arms with ⟨tie,pay⟩|⟨tie,pay⟩
    · exact Or.inr ⟨(MarkedBandSources.paid_tied_iff tie).mpr smaller,pay⟩
    · exact Or.inr ⟨pay,(MarkedBandSources.paid_tied_iff tie).mpr smaller⟩

/-- For the whole tied original geometry, a sufficiently high finite ordinary comparison exists
    exactly when the genuine source has a smaller ordinary orbit-mate. -/
theorem first_geometry {C : ℕ} (pos : 1<C) :
    (Callback (4*C-1) C ↔ HasSmaller (4*C-1)) ∧
    ((∃ M, Accept (4*C-1) C M) ↔ HasSmaller (4*C-1)) := by
  have positive : 0<C := by omega
  have tied : OneFamilyComponentMinimum.Joined (4*C-1) (upper C) := ⟨2,0,StepFailsAtComponentMin.two_steps _ positive⟩
  have paid : BelowSource (4*C-1) C := ⟨C,positive,by omega,0,0,rfl⟩
  have key := paid_tied_callback_iff (Or.inr ⟨tied,paid⟩)
  exact ⟨key,(some_cap_iff positive).trans key⟩

#print axioms callback_iff
#print axioms eventually_accept_iff
#print axioms paid_tied_callback_iff
#print axioms first_geometry
end CollatzConjecture.SourceCallbackSemantics
