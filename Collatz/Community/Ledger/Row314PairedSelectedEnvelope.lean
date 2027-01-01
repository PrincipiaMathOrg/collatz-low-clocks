import Collatz.Community.Ledger.Row314SelectedEnvelope
import Collatz.Community.Ledger.Row314BatchAffordableForest

namespace CollatzConjecture.Row314PairedSelectedEnvelope
open ThreeHeightSixGateCertificates (value)
open Row314Selected (Ray atN push at_push rays Has plan46 correct46)
open Row314CompFiveData (header)
open Row314CompFiveGraph (book Used)
open Row314CompFiveLocate (pick pick_spec)
open Row314EnvelopePaths (Claim)
open private edgeRays header_matches_iff earlier from Collatz.Community.Ledger.Row314SelectedEnvelope
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def PointAt (xs : List Ray) (v c : ℕ) : Prop := ∃ q∈xs, atN q v=c

private theorem point_flatMap {α : Type} {xs : List α} {f : α → List Ray} {v c : ℕ} :
    PointAt (xs.flatMap f) v c ↔ ∃ a∈xs, PointAt (f a) v c := by
  constructor
  · rintro ⟨q,mem,hit⟩
    obtain ⟨a,ha,hq⟩ := List.mem_flatMap.mp mem
    exact ⟨a,ha,q,hq,hit⟩
  · rintro ⟨a,ha,q,hq,hit⟩
    exact ⟨q,List.mem_flatMap.mpr ⟨a,ha,hq⟩,hit⟩

/-- The terminal ray uses the very same parameter as the graph node. -/
theorem rays_pointwise {fuel i : ℕ} (bound : i < fuel) (r : Ray) (v c : ℕ) :
    PointAt (rays fuel i r) v c ↔ Used i (atN r v) c := by
  induction fuel generalizing i r with
  | zero => omega
  | succ fuel ih =>
    cases found : book.get i with
    | none =>
      rw [rays,found]
      constructor
      · simp [PointAt]
      · intro used
        cases used with
        | primitive hit => simp [found] at hit
        | via hit => simp [found] at hit
    | some n =>
      rw [rays,found,point_flatMap]
      constructor
      · rintro ⟨e,mem,pos⟩
        cases ep : e.prior with
        | none =>
          simp only [edgeRays,ep] at pos
          obtain ⟨q,hq,eq⟩ := pos
          obtain rfl := List.mem_singleton.mp hq
          rw [at_push] at eq
          exact eq ▸ .primitive found mem ep
        | some k =>
          cases dep : (n.claims header)[k]? with
          | none => simp [edgeRays,ep,dep,PointAt] at pos
          | some d =>
            simp only [edgeRays,ep,dep,point_flatMap] at pos
            obtain ⟨j,inFilter,sub⟩ := pos
            obtain ⟨member,matchHit⟩ := List.mem_filter.mp inFilter
            have lt : j < fuel := by
              have smaller : j < i := earlier found member
              omega
            have used := (ih lt _).mp sub
            rw [at_push] at used
            exact .via found mem ep dep member (header_matches_iff.mp matchHit) used
      · intro used
        cases used with
        | @primitive _ _ node e hit mem bare =>
          have : node=n := Option.some.inj (hit.symm.trans found)
          subst node
          refine ⟨e,mem,push e.gate.form.constant e.gate.form.slope r,?_,at_push _ _ _ _⟩
          simp [edgeRays,bare]
        | @via _ _ node e k d j _ hit mem ep dep member index used =>
          have : node=n := Option.some.inj (hit.symm.trans found)
          subst node
          have lt : j < fuel := by
            have smaller : j < i := earlier found member
            omega
          refine ⟨e,mem,?_⟩
          simp only [edgeRays,ep,dep,point_flatMap]
          refine ⟨j,List.mem_filter.mpr ⟨member,header_matches_iff.mpr index⟩,(ih lt _).mpr ?_⟩
          rwa [at_push]

structure Entry where
  source : Ray
  terminal : Ray
  fee : ℕ
  deriving DecidableEq, Repr

private def physical (d : Claim) (r : Ray) : Ray :=
  push d.form.constant d.form.slope r

private def sourceRay (d : Claim) (r : Ray) : Ray :=
  ((physical d r).1/2304,(physical d r).2/2304)

private theorem picked_site {seed r : Ray} {i : ℕ} {d : Claim}
    (mem : (i,r)∈plan46 seed) (head : header i=some d) (v : ℕ) :
    ∃ u z, pick (atN seed u)=some z ∧ z.index=i ∧ z.parameter=atN r v ∧
      z.claim=d ∧ value d.form (atN r v)=2098+2304*atN seed u := by
  obtain ⟨u,z,chosen,idx,param⟩ :=
    (correct46 seed i (atN r v)).mp ⟨r,mem,v,rfl⟩
  obtain ⟨w,hpicked,hdr,hval,_⟩ := pick_spec (atN seed u)
  have same : w=z := Option.some.inj (hpicked.symm.trans chosen)
  subst w
  rw [idx] at hdr
  have claim : z.claim=d := Option.some.inj (hdr.symm.trans head)
  exact ⟨u,z,chosen,idx,param,claim,by simpa only [claim,param] using hval⟩

private theorem physical_at (d : Claim) (r : Ray) (v : ℕ) :
    atN (physical d r) v=value d.form (atN r v) := at_push _ _ _ _

/-- The selected site lies at row 2098 for each of its parameters, so the
quotient by 2304 is affine even for an arbitrary input seed. -/
private theorem source_at {seed r : Ray} {i : ℕ} {d : Claim}
    (mem : (i,r)∈plan46 seed) (head : header i=some d) (v : ℕ) :
    value d.form (atN r v)=2098+2304*atN (sourceRay d r) v := by
  let f := physical d r
  have phase (w : ℕ) : atN f w%2304=2098 := by
    obtain ⟨u,_,_,_,_,_,eq⟩ := picked_site mem head w
    rw [physical_at,eq]
    omega
  have base := phase 0
  have step := phase 1
  change (f.1+f.2*0)%2304=2098 at base
  change (f.1+f.2*1)%2304=2098 at step
  have b : f.1=2098+2304*(f.1/2304) := by omega
  have s : f.2=2304*(f.2/2304) := by omega
  rw [←physical_at]
  change f.1+f.2*v=2098+2304*(f.1/2304+f.2/2304*v)
  calc
    f.1+f.2*v = (2098+2304*(f.1/2304))+(2304*(f.2/2304))*v :=
      congrArg₂ (·+·) b (congrArg (·*v) s)
    _ = _ := by ring

/-- Each entry represents source and terminal at one shared natural parameter. -/
def envelope (seed : Ray) : List Entry :=
  (plan46 seed).flatMap fun p =>
    match header p.1 with
    | none => []
    | some d => (rays (p.1+1) p.1 p.2).map fun q => ⟨sourceRay d p.2,q,d.fee⟩

def PairedAt (seed : Ray) (t c K : ℕ) : Prop :=
  ∃ entry∈envelope seed, ∃ v, atN entry.source v=t ∧ atN entry.terminal v=c ∧ entry.fee=K

theorem paired_exact (seed : Ray) (t c K : ℕ) : PairedAt seed t c K ↔
    ∃ u z, atN seed u=t ∧ pick t=some z ∧ Used z.index z.parameter c ∧ z.claim.fee=K := by
  constructor
  · rintro ⟨entry,mem,v,source,term,fee⟩
    obtain ⟨⟨i,r⟩,hs,he⟩ := List.mem_flatMap.mp mem
    cases head : header i with
    | none => simp [head] at he
    | some d =>
      simp only [head] at he
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
      obtain ⟨u,z,picked,idx,param,claim,phys⟩ := picked_site hs head v
      have used := (rays_pointwise (Nat.lt_succ_self i) r v c).mp ⟨q,hq,term⟩
      have ht : atN seed u=t := by
        have localSource := source_at hs head v
        change atN (sourceRay d r) v=t at source
        omega
      refine ⟨u,z,ht,ht ▸ picked,?_,?_⟩
      · rw [idx,param]
        exact used
      · rw [claim]
        exact fee
  · rintro ⟨u,z,rfl,picked,used,fee⟩
    obtain ⟨w,hpicked,head,phys,_⟩ := pick_spec (atN seed u)
    have : w=z := Option.some.inj (hpicked.symm.trans picked)
    subst w
    obtain ⟨r,hs,v,hparam⟩ :=
      (correct46 seed z.index z.parameter).mpr ⟨u,z,picked,rfl,rfl⟩
    have atNode : Used z.index (atN r v) c := by rwa [hparam]
    obtain ⟨q,hq,hc⟩ := (rays_pointwise (Nat.lt_succ_self z.index) r v c).mpr atNode
    have ht : atN (sourceRay z.claim r) v=atN seed u := by
      have localSource := source_at hs head v
      rw [hparam,phys] at localSource
      omega
    refine ⟨⟨sourceRay z.claim r,q,z.claim.fee⟩,?_,v,ht,hc,fee⟩
    apply List.mem_flatMap.mpr ⟨(z.index,r),hs,?_⟩
    simp only [head]
    exact List.mem_map.mpr ⟨q,hq,rfl⟩

private def parameter (r : Ray) (x : ℕ) : ℕ := (x-r.1)/r.2

private theorem parameter_at {r : Ray} {u : ℕ} (positive : 0<r.2) :
    parameter r (atN r u)=u := by
  unfold parameter atN
  rw [Nat.add_sub_cancel_left,Nat.mul_comm]
  exact Nat.mul_div_cancel _ positive

private theorem at_constant {r : Ray} (constant : r.2=0) (u : ℕ) : atN r u=r.1 := by
  simp [atN,constant]

private def chooseParameter (p : Entry) (t c : ℕ) : ℕ :=
  if p.source.2=0 then parameter p.terminal c else parameter p.source t

private theorem choose_correct {p : Entry} {t c u : ℕ}
    (src : atN p.source u=t) (dst : atN p.terminal u=c) :
    atN p.source (chooseParameter p t c)=t ∧ atN p.terminal (chooseParameter p t c)=c := by
  by_cases first : p.source.2=0
  · rw [chooseParameter,ite_eq_left first]
    constructor
    · exact (at_constant first _).trans ((at_constant first u).symm.trans src)
    · by_cases second : p.terminal.2=0
      · exact (at_constant second _).trans ((at_constant second u).symm.trans dst)
      · rw [←dst,parameter_at (Nat.pos_of_ne_zero second)]
  · rw [chooseParameter,ite_eq_right first,←src,parameter_at (Nat.pos_of_ne_zero first)]
    exact ⟨rfl,dst⟩

/-- An executable query for one source, one terminal, and one claim fee. -/
def contains (seed : Ray) (t c K : ℕ) : Bool :=
  (envelope seed).any fun p =>
    let u := chooseParameter p t c
    decide (atN p.source u=t ∧ atN p.terminal u=c ∧ p.fee=K)

theorem contains_exact (seed : Ray) (t c K : ℕ) :
    contains seed t c K=true ↔ PairedAt seed t c K := by
  simp only [contains,List.any_eq_true,decide_eq_true_eq,PairedAt]
  constructor
  · rintro ⟨p,mem,hit⟩
    exact ⟨p,mem,chooseParameter p t c,hit⟩
  · rintro ⟨p,mem,u,src,dst,fee⟩
    have found := choose_correct src dst
    exact ⟨p,mem,found.1,found.2,fee⟩

open Row314CommonRank (parent Below)

/-- Check the companion-five owner and its actual selected claim bound. -/
def ownerHit (seed : Ray) (h c K : ℕ) : Bool :=
  decide (h%8=7 ∧ c≤K*parent h) && contains seed (h/8) c K

theorem owner_exact (seed : Ray) (h c K : ℕ) : ownerHit seed h c K=true ↔
    ∃ t, h=7+8*t ∧ PairedAt seed t c K ∧ c≤K*(2098+2304*t) := by
  rw [ownerHit,Bool.and_eq_true,decide_eq_true_eq,contains_exact]
  constructor
  · rintro ⟨⟨row,budget⟩,hit⟩
    refine ⟨h/8,by omega,hit,?_⟩
    have eq : parent h=2098+2304*(h/8) := by unfold parent; omega
    simpa only [eq] using budget
  · rintro ⟨t,rfl,hit,budget⟩
    have div : (7+8*t)/8=t := by omega
    have row : (7+8*t)%8=7 := by omega
    have eq : parent (7+8*t)=2098+2304*t := by unfold parent; omega
    exact ⟨⟨row,eq.symm ▸ budget⟩,by rwa [div]⟩

private def ceilingAt (p : Entry) (v : ℕ) : ℕ :=
  p.fee*(2098+2304*atN p.source v)

private def terminalBudget (p : Entry) (c : ℕ) : Bool :=
  if p.terminal.2=0 then
    decide (p.terminal.1=c ∧ (c≤ceilingAt p 0 ∨ (0<p.fee ∧ 0<p.source.2)))
  else
    let v := parameter p.terminal c
    decide (atN p.terminal v=c ∧ c≤ceilingAt p v)

private theorem ceiling_grows {p : Entry} (grow : 0<p.fee ∧ 0<p.source.2) (c : ℕ) :
    c≤ceilingAt p c := by
  calc
    c ≤ p.source.2*c := Nat.le_mul_of_pos_left _ grow.2
    _ ≤ atN p.source c := Nat.le_add_left _ _
    _ ≤ 2304*atN p.source c := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ 2098+2304*atN p.source c := Nat.le_add_left _ _
    _ ≤ ceilingAt p c := Nat.le_mul_of_pos_left _ grow.1

private theorem ceiling_constant {p : Entry} (noGrowth : ¬(0<p.fee ∧ 0<p.source.2)) (v : ℕ) :
    ceilingAt p v=ceilingAt p 0 := by
  by_cases fee : p.fee=0
  · simp [ceilingAt,fee]
  · have stride : p.source.2=0 := by
      by_contra h
      exact noGrowth ⟨Nat.pos_of_ne_zero fee,Nat.pos_of_ne_zero h⟩
    simp only [ceilingAt,at_constant stride]

private theorem terminalBudget_exact (p : Entry) (c : ℕ) :
    terminalBudget p c=true ↔ ∃ v, atN p.terminal v=c ∧ c≤ceilingAt p v := by
  by_cases zero : p.terminal.2=0
  · simp only [terminalBudget,ite_eq_left zero,decide_eq_true_eq,at_constant zero]
    constructor
    · rintro ⟨shape,low | grow⟩
      · exact ⟨0,shape,low⟩
      · exact ⟨c,shape,ceiling_grows grow c⟩
    · rintro ⟨v,shape,within⟩
      refine ⟨shape,?_⟩
      by_cases grow : 0<p.fee ∧ 0<p.source.2
      · exact Or.inr grow
      · exact Or.inl (by rwa [ceiling_constant grow v] at within)
  · simp only [terminalBudget,ite_eq_right zero,decide_eq_true_eq]
    constructor
    · intro hit
      exact ⟨parameter p.terminal c,hit⟩
    · rintro ⟨v,atC,within⟩
      rw [←atC,parameter_at (Nat.pos_of_ne_zero zero)]
      exact ⟨rfl,atC.symm ▸ within⟩

/-- Search for a joint terminal and budget hit over the chosen source seed. -/
def budgetHit (seed : Ray) (c : ℕ) : Bool :=
  (envelope seed).any fun p => terminalBudget p c

theorem budget_exact (seed : Ray) (c : ℕ) : budgetHit seed c=true ↔
    ∃ t K, PairedAt seed t c K ∧ c≤K*(2098+2304*t) := by
  simp only [budgetHit,List.any_eq_true,terminalBudget_exact]
  constructor
  · rintro ⟨p,mem,v,hit,fee⟩
    exact ⟨atN p.source v,p.fee,⟨p,mem,v,rfl,hit,rfl⟩,fee⟩
  · rintro ⟨t,K,⟨p,mem,v,rfl,hit,rfl⟩,fee⟩
    exact ⟨p,mem,v,hit,fee⟩

open Row314BatchPointed (Discounted weight)

/-- Every discounted terminal passes the joint necessary test. The actual
residual and stock-order guards still enter the defining discount witness. -/
theorem discounted_hit {c : ℕ} (hit : Discounted c) : budgetHit (0,1) c=true := by
  obtain ⟨_,h,_,_,row,⟨z,picked,used,fit⟩,_⟩ := hit
  have chart : parent h=2098+2304*(h/8) := by unfold parent; omega
  apply (budget_exact _ _).mpr
  refine ⟨h/8,z.claim.fee,(paired_exact _ _ _ _).mpr ?_,?_⟩
  · exact ⟨h/8,z,by simp [atN],picked,used,rfl⟩
  · simpa only [chart] using fit

theorem unmarked {c : ℕ} (noHit : budgetHit (0,1) c=false) : ¬Discounted c :=
  fun hit => Bool.noConfusion (noHit.symm.trans (discounted_hit hit))

theorem stock_below {P : ℕ → Prop} {b : ℕ} (noHit : budgetHit (0,1) b=false)
    (below : Below weight P b) : Below Row314BatchQuarterTransport.stock P b :=
  Row314BatchQuarterTransport.stock_below (unmarked noHit) below

theorem omitted_at_stock {h : ℕ} (noHit : budgetHit (0,1) (parent h)=false)
    (paid : TriplingRankWall.Uniform Row314BatchQuarterTransport.stock (parent h)) :
    ¬Row314BatchAffordableForest.Edge h :=
  Row314BatchAffordableForest.omitted_at_stock (unmarked noHit) paid

#print axioms rays_pointwise
#print axioms paired_exact
#print axioms contains_exact
#print axioms owner_exact
#print axioms budget_exact
#print axioms discounted_hit
#print axioms stock_below
#print axioms omitted_at_stock
end CollatzConjecture.Row314PairedSelectedEnvelope
