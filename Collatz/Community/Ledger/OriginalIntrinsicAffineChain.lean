import Collatz.Community.Ledger.OriginalExpandingPairDescent
import Collatz.Community.Ledger.OriginalRemainingPairAlternative

/-! # Recovering an original comparison chain from its outer label

One congruence and one size inequality decide when the inverse affine
map has a positive admitted terminal at the requested depth. Every
intermediate label is recovered as an integer. Survival of the outer
row-zero source propagates to all of them whenever the two fixed
ordinary returns and the raw prefix bound have been certified.
-/
namespace CollatzConjecture.OriginalIntrinsicAffineChain

open Function
open OriginalSeparatedCycleBlocks (Parameters Certified)
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalRowZeroPrimitiveChains (RowLive)
open OriginalSinglePairReduction (Coupled upper)
open OriginalFiniteGateReduction (Earlier)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open private deeper from Collatz.Community.Ledger.OriginalExpandingPairDescent
open private dyadic_ten raw_return from Collatz.Community.Ledger.OriginalSeparatedCycleBlocks
open private membership from Collatz.Community.Ledger.OriginalRowZeroInheritedCallback
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 12000

private abbrev A (f : Parameters) := 2^f.period
private abbrev G (f : Parameters) := 3^f.odds

def offset (f : Parameters) : ℕ→ℕ
  | 0 => 0
  | k+1 => A f^k*f.intercept+G f*offset f k

def Balance (f : Parameters) (k P Z : ℕ) :=
  A f^k*P=G f^k*Z+offset f k

/-- The two tests depend only on the outer integer and the requested depth. -/
def Fits (f : Parameters) (k P : ℕ) : Prop :=
  154*G f^k+offset f k ≤ A f^k*P ∧
  A f^k*P ≡ G f^k+offset f k [MOD 9*G f^k]

def Admitted (Z : ℕ) : Prop := 154≤Z ∧ Z%9=1

theorem fits_iff (f : Parameters) (k P : ℕ) : Fits f k P ↔ ∃ Z, Admitted Z ∧ Balance f k P Z := by
  let g:=G f^k
  let d:=offset f k
  have gp : 0<g := by dsimp only [g,G];positivity
  constructor
  · rintro ⟨size,tern⟩
    change 154*g+d≤A f^k*P at size
    change A f^k*P ≡ g+d [MOD 9*g] at tern
    let x:=A f^k*P-d
    have sum : x+d=A f^k*P := Nat.sub_add_cancel (by omega)
    rw [←sum] at tern
    have near:=Nat.ModEq.add_right_cancel' d tern
    have narrow:=near.of_dvd (dvd_mul_left g 9)
    obtain ⟨Z,eqn⟩:=Nat.modEq_zero_iff_dvd.mp (narrow.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl g)))
    rw [eqn,Nat.mul_comm 9 g] at near
    have admit : Z ≡ 1 [MOD 9] := Nat.ModEq.mul_left_cancel' gp.ne' (by simpa only [Nat.mul_one] using near)
    refine ⟨Z,⟨Nat.le_of_mul_le_mul_left (c:=g) (by rw [←eqn,Nat.mul_comm g 154];omega) gp,admit⟩,?_⟩
    change A f^k*P=g*Z+d
    rw [←eqn,sum]
  · rintro ⟨Z,⟨big,phase⟩,balance⟩
    have reduced : Z≡1 [MOD 9] := phase
    have tern:=(reduced.mul_left' g).add_right d
    change A f^k*P=g*Z+d at balance
    change 154*g+d≤A f^k*P ∧ A f^k*P ≡ g+d [MOD 9*g]
    rw [balance,Nat.mul_comm 154 g]
    exact ⟨Nat.add_le_add_right (Nat.mul_le_mul_left g big) d,by simpa only [Nat.mul_one,Nat.mul_comm g 9] using tern⟩

private theorem unroll {f : Parameters} {k P Z : ℕ} (full : Balance f (k+1) P Z) :
    ∃ C, f.Edge P C ∧ Balance f k C Z := by
  let a:=A f
  let g:=G f
  let u:=a^k
  let v:=g^k*Z+offset f k
  have ap : 0<u := by dsimp only [u,a,A];positivity
  have gp : 0<g := by dsimp only [g,G];positivity
  have scale : u*(a*P)=g*v+u*f.intercept := by
    change a^(k+1)*P=g^(k+1)*Z+(a^k*f.intercept+g*offset f k) at full
    dsimp only [u,v]
    linear_combination full
  have pos : f.intercept≤a*P := Nat.le_of_mul_le_mul_left
    ((Nat.le_add_left (u*f.intercept) (g*v)).trans_eq scale.symm) ap
  let x:=a*P-f.intercept
  have sum : x+f.intercept=a*P := Nat.sub_add_cancel pos
  have prod:=congrArg (u*·) sum
  rw [Nat.mul_add,scale] at prod
  have eqn:=Nat.add_right_cancel prod
  have cop : Nat.Coprime g u := ((by decide : Nat.Coprime 3 2).pow f.odds f.period).pow_right k
  obtain ⟨C,rep⟩:=cop.dvd_of_dvd_mul_left (show g∣u*x from ⟨v,eqn⟩)
  refine ⟨C,by change g*C+f.intercept=a*P;rw [←rep,sum],?_⟩
  apply Nat.eq_of_mul_eq_mul_left gp
  change g*(u*C)=g*v
  rw [Nat.mul_left_comm,←rep,eqn]

inductive Trace (f : Parameters) (atNode : ℕ→Prop) : ℕ→ℕ→ℕ→Prop where
  | zero {Z} (last : atNode Z) : Trace f atNode 0 Z Z
  | succ {k P C Z} (head : atNode P) (edge : f.Edge P C) (tail : Trace f atNode k C Z) :
      Trace f atNode (k+1) P Z

theorem Trace.first {f atNode k P Z} (way : Trace f atNode k P Z) : atNode P := by cases way <;> assumption
theorem Trace.last {f atNode k P Z} (way : Trace f atNode k P Z) : atNode Z := by induction way <;> assumption

theorem arithmetic {f : Parameters} {lo up k P Z : ℕ} (cert : Certified f lo up)
    (last : Admitted Z) (full : Balance f k P Z) : Trace f Admitted k P Z := by
  induction k generalizing P with
  | zero =>
    have same : P=Z := by simpa [Balance,offset] using full
    subst P
    exact .zero last
  | succ k ih =>
    obtain ⟨C,edge,balance⟩:=unroll full
    have tail:=ih balance
    have size:=tail.first.1
    exact .succ ⟨size.trans (OriginalSeparatedCycleBlocks.bounds cert edge size).1.le,cert.admitted edge⟩ edge tail

structure Site (f : Parameters) (d P : ℕ) : Prop where
  admitted : Admitted P
  address : f.Near d P
  live : RowLive P

theorem Site.profile {f : Parameters} {lo up P : ℕ} (cert : Certified f lo up) (node : Site f (max 4 up) P) :
    P%144=10 := by
  have bin:=dyadic_ten cert ((pow_dvd_pow 2 (le_max_left 4 up)).trans node.address)
  have nine:=node.admitted.2
  omega

theorem Site.sparse {f : Parameters} {lo up P : ℕ} (cert : Certified f lo up) (node : Site f (max 4 up) P) :
    S P := membership node.admitted.1 (node.profile cert) node.live

theorem activate {f : Parameters} {lo up k P Z : ℕ} (cert : Certified f lo up)
    (way : Trace f Admitted k P Z) (binary : f.Near (max 4 up) P) (native : RowLive P) :
    Trace f (Site f (max 4 up)) k P Z := by
  induction way with
  | zero last => exact .zero ⟨last,binary,native⟩
  | @succ k P C Z head edge tail ih =>
    have low:=tail.first.1
    have less:=(OriginalSeparatedCycleBlocks.bounds cert edge low).1
    have shift:=deeper cert edge binary
    have next:=raw_return cert edge ((pow_dvd_pow 2 (le_max_left 4 up)).trans binary) up le_rfl
    have smaller : rowSource C<rowSource P := by unfold rowSource;omega
    have size:=Nat.size_le_size smaller.le
    have block:=cert.raw_prefix shift
    have newLive : RowLive C := OriginalRowZeroInheritedCallback.inherited smaller native next
      (fun i early=>block i (by omega)) (by omega)
    exact .succ ⟨head,binary,native⟩ edge (ih ((pow_dvd_pow 2 (Nat.le_add_left ..)).trans shift) newLive)

theorem Trace.ordered {f : Parameters} {lo up k P Z : ℕ} (cert : Certified f lo up)
    (way : Trace f (Site f (max 4 up)) k P Z) : k+Z≤P := by
  induction way with
  | zero => simp
  | succ node edge tail ih =>
    have one:=(OriginalSeparatedCycleBlocks.bounds cert edge tail.first.admitted.1).1
    omega

theorem Trace.link {f : Parameters} {lo up k P Z : ℕ} (cert : Certified f lo up)
    (way : Trace f (Site f (max 4 up)) k P Z) : Coupled P Z := by
  induction way with
  | zero => exact .inl ⟨⟨0,0,rfl⟩,⟨0,0,rfl⟩⟩
  | succ node edge tail ih =>
    have four:=(pow_dvd_pow 2 (le_max_left 4 up)).trans node.address
    exact Coupled.trans (.inl ⟨⟨lo,_,(cert.lower edge four).symm⟩,
      ⟨up,_,(cert.upper_return edge four).symm⟩⟩) ih

theorem Trace.single {f : Parameters} {lo up k P Z : ℕ} (cert : Certified f lo up)
    (way : Trace f (Site f (max 4 up)) (k+1) P Z) : Earlier V P Z ∧ Coupled P Z := by
  have ord:=way.ordered cert
  have size:=way.last.admitted.1
  have small : V Z<V P := by
    have rz : V Z=Z := TriplingOneFamilySparseRequests.rank_at_sparse (way.last.sparse cert)
    have rp : V P=P := TriplingOneFamilySparseRequests.rank_at_sparse (way.first.sparse cert)
    rw [rz,rp]
    omega
  exact ⟨⟨by omega,way.last.admitted.2,small⟩,way.link cert⟩

theorem realize {f : Parameters} {lo up k P : ℕ} (cert : Certified f lo up) (fit : Fits f k P)
    (binary : f.Near (max 4 up) P) (native : RowLive P) :
    ∃ Z, Balance f k P Z ∧ Trace f (Site f (max 4 up)) k P Z := by
  obtain ⟨Z,admit,bal⟩:=(fits_iff ..).mp fit
  exact ⟨Z,bal,activate cert (arithmetic cert admit bal) binary native⟩

#print axioms fits_iff
#print axioms arithmetic
#print axioms activate
#print axioms Trace.single
#print axioms realize
end CollatzConjecture.OriginalIntrinsicAffineChain
