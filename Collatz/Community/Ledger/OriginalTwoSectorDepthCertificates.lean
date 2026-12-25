import Collatz.Community.Ledger.OriginalIntrinsicTwoDonorDepth
import Collatz.Community.Ledger.OriginalOptimalDonorTransfer
import Collatz.Community.Ledger.OriginalTwoDonorInterval

/-! # Intrinsic two-block payment in both terminal sectors at price two

Each center's unique least one-block source lies above half the center.
A second decreasing block and a separate upper ordinary word pay both
components. The same proof lifts these data on their ternary cylinders
and applies the genuine original sparse center transfer.
-/
namespace CollatzConjecture.OriginalTwoSectorDepthCertificates

open Function
open OriginalPositiveCenterTwoBlock (word word_counts)
open OriginalPositiveCenterTwoBlockBarrier (block_iff)
open OriginalOddEvenDonorMinimum (accepts accepts_iff least height tails)
open OriginalSinglePairReduction (upper Coupled Invariant Q)
open OriginalParentReturnWords (Meet)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (grade TerminalRun)
open OriginalSignedWallFixedGradeDelay (Apart)
open OriginalTwoDonorInterval (Affordable)
open TriplingPhysicalBitHorizonWords (Route itinerary)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open private grade_centers from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
open private grade_of_class from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
open private lift_block affine_lt affine_paid affine_admitted from Collatz.Community.Ledger.OriginalIntrinsicTwoDonorDepth
local notation "T" => shortcutStep

structure Chart where
  b : ℕ
  a : ℕ
  c : ℕ
  u : ℕ
  n : ℕ
  m : ℕ
  h : ℕ
  j : ℕ
  clock : ℕ
  odds : ℕ

/-- False selects residue 1, true selects residue 19 modulo 27. -/
def chart : Bool → Chart
  | false => ⟨495385570476430793882744743673588495547698749552194374143,
      386147447521789282766614778276674206377706688700729065471,
      2121529565727516759313282028037039495831352304992255,
      1004797478955250002346508287713024688780249772589055,16,9,35,3,138,101⟩
  | true => ⟨507405775664337839346409025738936742040083248304588323703295,
      438967741039579207980091849378126585555785141982719037669375,
      2411729112785441021718203876415384004672818639194292223,
      963766352722667154874924388740548110718912677795594239,26,15,35,3,149,108⟩

theorem positive (s : Bool) : 0<(chart s).b := by cases s <;> decide +kernel
theorem unit (s : Bool) : ¬3∣(chart s).b := by cases s <;> decide +kernel
theorem location (s : Bool) : (chart s).b%27=(if s then 19 else 1) ∧
    (chart s).b%2^30=328092159 := by cases s <;> decide +kernel
theorem grade_two (s : Bool) : grade (chart s).b=2 := by
  cases s
  · exact grade_of_class (s:=3) le_rfl (grade_centers (.inl rfl)) (by decide +kernel)
  · exact grade_of_class (s:=3) le_rfl (grade_centers (.inr rfl)) (by decide +kernel)

theorem center_paths (s : Bool) :
    Route (word (chart s).n (chart s).m) (chart s).a (chart s).b ∧
    Route (word (chart s).h (chart s).j) (chart s).c (chart s).a ∧
    T^[(chart s).clock] (chart s).u=upper (chart s).b ∧
    shortcutSlope (chart s).clock (chart s).u=3^(chart s).odds := by
  refine ⟨block_iff.mpr ⟨((chart s).a+1)/2^(chart s).n,?_,?_,?_⟩,
    block_iff.mpr ⟨((chart s).c+1)/2^(chart s).h,?_,?_,?_⟩,?_,?_⟩ <;> cases s <;> decide +kernel

theorem minimum {s : Bool} {C n m : ℕ} (cp : 0<C) (path : Route (word n m) C (chart s).b) :
    (chart s).a≤C := by
  have absent : accepts false ((chart s).a-1) (chart s).b=false := by cases s <;> decide +kernel
  by_contra! bad
  have yes:=(accepts_iff false ((chart s).a-1) (positive s)).mpr ⟨C,cp,by omega,by simp,n,m,path⟩
  rw [absent] at yes;contradiction

theorem unique_first {s : Bool} {n m : ℕ} (path : Route (word n m) (chart s).a (chart s).b) :
    n=(chart s).n ∧ m=(chart s).m := by
  have range:=OriginalOddEvenDonorMinimum.in_range (positive s) (L:=(chart s).a) le_rfl path
  have phase : (chart s).a%3=1 := by cases s <;> decide +kernel
  rcases OriginalOddEvenDonorMinimum.minimum path with ⟨hn,ha⟩|⟨_,impossible⟩
  · have table : ∀ i : Fin (tails (chart s).a (chart s).b),
        least i.val (chart s).b=(chart s).a → i.val=(chart s).m := by cases s <;> decide +kernel
    have eq : m=(chart s).m := table ⟨m,range⟩ ha.symm
    have counted : height (chart s).m (chart s).b=(chart s).n := by cases s <;> decide +kernel
    exact ⟨hn.trans (eq ▸ counted),eq⟩
  · omega

private theorem select (s : Bool) {u i j : ℕ} (pos : 0<u) (path : Route (word i j) u (chart s).b) :
    (chart s).a<u ∨ ((chart s).a=u ∧ (chart s).n ≤ i) := by
  rcases lt_or_eq_of_le (minimum pos path) with lt|eq
  · exact .inl lt
  · rw [←eq] at path
    exact .inr ⟨eq,(unique_first path).1.ge⟩

theorem reject_two (s : Bool) : accepts false ((chart s).b/2) (chart s).b=false := by
  have half : (chart s).b/2<(chart s).a := by cases s <;> decide +kernel
  cases h:accepts false ((chart s).b/2) (chart s).b with
  | false => rfl
  | true =>
    obtain ⟨C,cp,lim,_,n,m,path⟩:=(accepts_iff false _ (positive s)).mp h
    exact False.elim ((Nat.not_lt_of_ge (minimum cp path)) (lim.trans_lt half))

private def Chart.f₁ (x : Chart) := 3^(x.odds-x.n)
private def Chart.sa (x : Chart) := 2^(x.n+x.m)*x.f₁
private def Chart.f₂ (x : Chart) := 2^(x.n+x.m)*3^(x.odds-x.n-x.h)
private def Chart.sc (x : Chart) := 2^(x.h+x.j)*x.f₂
private def Chart.su (x : Chart) := 9*2^x.clock

structure Payment (x : Chart) (Y A C U : ℕ) : Prop where
  positive : 0<A ∧ 0<C ∧ 0<U
  admitted : A%9=1 ∧ C%9=1 ∧ U%9=1
  smaller : A<Y ∧ C<A
  first_block : Route (word x.n x.m) A Y
  second_block : Route (word x.h x.j) C A
  upper_path : T^[x.clock] U=upper Y
  paid : 196609*C≤Y ∧ 196609*U≤Y
  middle_floor : Y<2*A

theorem progression (s : Bool) (t : ℕ) : let x:=chart s
    Payment x (x.b+3^x.odds*t) (x.a+x.sa*t) (x.c+x.sc*t) (x.u+x.su*t) := by
  let x:=chart s
  obtain ⟨low,next,up,slope⟩:=center_paths s
  change Payment x (x.b+3^x.odds*t) (x.a+x.sa*t) (x.c+x.sc*t) (x.u+x.su*t)
  have eq₁ : 3^x.n*x.f₁=3^x.odds := by cases s <;> decide +kernel
  have eq₂ : 3^x.h*x.f₂=x.sa := by cases s <;> decide +kernel
  have l:=lift_block low (x.f₁*t)
  have r:=lift_block next (x.f₂*t)
  change Route (word x.n x.m) (x.a+2^(x.n+x.m)*(x.f₁*t)) (x.b+3^x.n*(x.f₁*t)) at l
  change Route (word x.h x.j) (x.c+2^(x.h+x.j)*(x.f₂*t)) (x.a+3^x.h*(x.f₂*t)) at r
  rw [←Nat.mul_assoc,←Nat.mul_assoc,eq₁] at l
  rw [←Nat.mul_assoc,←Nat.mul_assoc,eq₂] at r
  refine ⟨⟨Nat.add_pos_left ?_ _,Nat.add_pos_left ?_ _,Nat.add_pos_left ?_ _⟩,
    ⟨affine_admitted ?_ ?_ t,affine_admitted ?_ ?_ t,affine_admitted ?_ ?_ t⟩,
    ⟨affine_lt ?_ ?_ t,affine_lt ?_ ?_ t⟩,l,r,?_,⟨affine_paid ?_ ?_ t,affine_paid ?_ ?_ t⟩,?_⟩
  all_goals try (cases s <;> decide +kernel)
  · rw [show x.u+x.su*t=x.u+2^x.clock*(9*t) by unfold Chart.su;ring,shortcutIterate_add_pow]
    change T^[x.clock] x.u=upper x.b at up
    change shortcutSlope x.clock x.u=3^x.odds at slope
    rw [up,slope]
    unfold upper;rw [Nat.mul_add,show 3^x.odds*(9*t)=9*(3^x.odds*t) by ring]
    have pos : 0<x.b := positive s
    omega
  · rw [Nat.mul_add,←Nat.mul_assoc]
    apply affine_lt <;> cases s <;> decide +kernel

theorem cylinder (s : Bool) {Y : ℕ} (near : Y ≡ (chart s).b [MOD 3^(chart s).odds])
    (scope : (chart s).b≤Y) : ∃ A C U, Payment (chart s) Y A C U := by
  obtain ⟨t,rfl⟩:=(Nat.modEq_iff_exists_eq_add scope).mp near.symm
  exact ⟨_,_,_,progression s t⟩

theorem Payment.affordable {x : Chart} {B Y A C U : ℕ} (p : Payment x Y A C U)
    (yb : Y≤B) (original : Coupled B Y) : Affordable B B ∧ Affordable B (upper B) := by
  have l:=(itinerary p.first_block).1
  have next:=(itinerary p.second_block).1
  have route : T^[(word x.n x.m).length+(word x.h x.j).length] C=Y := by
    rw [iterate_add_apply,next,l]
  exact OriginalTwoDonorInterval.transport_pair original
    ⟨C,p.positive.2.1,p.paid.1.trans yb,⟨_,0,route⟩⟩
    ⟨U,p.positive.2.2,p.paid.2.trans yb,⟨_,0,p.upper_path⟩⟩

theorem Payment.callback {x : Chart} {B Y A C U : ℕ} (p : Payment x Y A C U)
    (yb : Y≤B) (original : Coupled B Y) (sB : S B) {P : ℕ→Prop}
    (inv : Invariant P) (below : TriplingAgreementBelowWith V P B) :
    (P B ↔ P 1) ∧ (P (upper B) ↔ P 1) ∧ Q P B := by
  obtain ⟨left,right⟩:=p.affordable yb original
  have l:=left.label sB inv below
  have r:=right.label sB inv below
  exact ⟨l,r,l.trans r.symm⟩

theorem Payment.ordinary {x : Chart} {B Y A C U : ℕ} (p : Payment x Y A C U)
    (yb : Y≤B) (original : Coupled B Y) (sB : S B)
    (earlier : ∀ a, 0<a → a%9=1 → V a<V B → Meet a (upper a)) :
    Meet 1 B ∧ Meet 1 (upper B) ∧ Meet B (upper B) := by
  obtain ⟨left,right⟩:=p.affordable yb original
  exact OriginalTwoDonorInterval.ordinary sB left right earlier

/-- Under this outer-to-terminal size ratio, the terminal half-price
exclusion covers the literal original paper interval. -/
theorem no_original_price {B Y : ℕ} (ratio : B≤98304*Y)
    (no_half : ∀ {c n m}, 0<c → 2*c≤Y → ¬Route (word n m) c Y)
    {c n m : ℕ} (pos : 0<c) (cash : 196609*c≤B) : ¬Route (word n m) c Y :=
  no_half pos (by omega)

/-- On the genuine original family the selected physical first donor
is the absolute minimum over all positive sources and all block clocks. -/
theorem cofinal_least (s : Bool) (d k r N L H₀ : ℕ) (deep : 244≤d) :
    ∃ H≥H₀, ∃ w B C₀ Z Y A C U, L<w ∧ L<Y ∧ Y<B ∧ S B ∧ S C₀ ∧
      ExactChain d k w B C₀ Z ∧ Apart B N ∧ TerminalRun r Z Y ∧
      Y ≡ (chart s).b [MOD 3^(H+2)] ∧ Payment (chart s) Y A C U ∧
      (∀ {c n m}, 0<c → Route (word n m) c Y → A≤c) := by
  obtain ⟨H,large,w,B,C₀,Z,Y,wp,yp,small,sB,sC,chain,late,terminal,near,scope,short⟩:=
    OriginalOddEvenDonorCenterTransfer.cofinal_short d k r (chart s).b N L (max H₀ (chart s).odds)
      deep (positive s) (unit s) (grade_two s)
  have prec : (chart s).odds≤H+2 := ((le_max_right ..).trans large).trans (Nat.le_add_right ..)
  obtain ⟨A,C,U,p⟩:=cylinder s (near.of_dvd (pow_dvd_pow 3 prec)) scope
  refine ⟨H,(le_max_left ..).trans large,w,B,C₀,Z,Y,A,C,U,wp,yp,small,sB,sC,chain,late,terminal,near,p,?_⟩
  exact OriginalOptimalDonorTransfer.least (positive s) scope near (center_paths s).1
    (fun pos path => select s pos path) p.first_block (fun lower path => short lower path)

theorem cofinal (s : Bool) (d k r N L H₀ : ℕ) (deep : 244≤d) :
    ∃ H≥H₀, ∃ w B C₀ Z Y A C U, L<w ∧ L<Y ∧ Y<B ∧ S B ∧ S C₀ ∧
      ExactChain d k w B C₀ Z ∧ Apart B N ∧ TerminalRun r Z Y ∧
      Y ≡ (chart s).b [MOD 3^(H+2)] ∧ Payment (chart s) Y A C U ∧
      (∀ {c n m}, 0<c → 2*c≤Y → ¬Route (word n m) c Y) := by
  obtain ⟨H,large,w,B,C₀,Z,Y,A,C,U,wp,yp,small,sB,sC,chain,late,terminal,near,p,least⟩:=
    cofinal_least s d k r N L H₀ deep
  refine ⟨H,large,w,B,C₀,Z,Y,A,C,U,wp,yp,small,sB,sC,chain,late,terminal,near,p,?_⟩
  intro c n m pos cash path
  have best:=least pos path
  have expensive:=p.middle_floor
  omega

#print axioms unique_first
#print axioms cylinder
#print axioms cofinal_least
#print axioms cofinal
#print axioms Payment.callback
end CollatzConjecture.OriginalTwoSectorDepthCertificates
