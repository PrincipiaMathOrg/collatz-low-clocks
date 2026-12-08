import Collatz.Community.Ledger.TriplingClockTenSecondValuation
import Collatz.Community.Ledger.TriplingClockTenPoleHalfParent
namespace CollatzConjecture.TriplingClockTenPoleSecondValuation
open Function TriplingAffineRoute TriplingAffinePriceBank
open private labels from Collatz.Community.Ledger.TriplingCrossClockSignedFold
open private link from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private fold_upper fold_lower target_step from Collatz.Community.Ledger.TriplingClockTenThirdPhaseSelector
open private coordinate from Collatz.Community.Ledger.TriplingClockTenZeroRawReturn
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
/-- A single funded gate gives both the reflected cofactor and the adjacent
pair selector. This statement is independent of the rank used to buy it. -/
theorem selector_at_gate {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {v : ℕ} (odd : Odd v) (bought : P (32*v+3) ↔ P (9*(32*v+3)-1)) :
    (P (81*v+8) ↔ P (3*v)) ∧ ((P (18*v+1) ↔ P (9*v)) ∨ (P (18*v+1) ↔ P (3*v))) := by
  have same : shortcutStep (3*v)=shortcutStep (9*v+1) := by
    have ov := Nat.odd_iff.mp odd
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega),
      shortcutStep,ite_eq_left (by rw [Nat.even_iff];omega)]
    omega
  have merge : P (9*v+1) ↔ P (3*v) := (hp _).trans (by rw [←same];exact (hp _).symm)
  have far := (labels hp (fold_upper v)).symm.trans
    (bought.symm.trans ((labels hp (fold_lower v)).trans merge))
  refine ⟨far,?_⟩
  have step := hp (18*v+1)
  rw [target_step] at step
  rcases TriplingLowerFirstHeightOneSandwich.neighbors hp (z:=9*v+1) (by omega) with edge|edge
  · left
    rw [show 9*v+1-1=9*v by omega,show 3*(9*v+1)-1=27*v+2 by omega] at edge
    exact step.trans edge.symm
  · right
    rw [show 9*(9*v+1)-1=81*v+8 by omega,show 3*(9*v+1)-1=27*v+2 by omega] at edge
    exact step.trans (edge.symm.trans far)

theorem inputs {P : ℕ→Prop} {V : ℕ→ℕ} {r : Rule}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (price : Prices r V)
    (permit : r.permit (11683,15552)=true) (fee : r.fee (11683,15552)=1)
    {B v : ℕ} (odd : Odd v) (adm : B%9=1) (shape : 27*B=1+1024*v)
    (raw : B≤V B) (below : TriplingAgreementBelowWith V P B)
    (interval : ∀ n,0<n → 38*n<V B → (P n ↔ P 1)) :
    (P v ↔ P 1) ∧ (P (81*v+8) ↔ P (3*v)) ∧
    ((P (18*v+1) ↔ P (9*v)) ∨ (P (18*v+1) ↔ P (3*v))) := by
  obtain ⟨k,vk,bk⟩ := coordinate odd adm shape
  have prior := link hp (243,324) (365,486) 1 0 (by decide) k
  dsimp only [value] at prior
  rw [←vk] at prior
  have funded := prior.symm.trans (interval _ (by omega)
    ((show 38*(243+324*k)<B by clear * -bk;omega).trans_le raw))
  have pr := price (11683,15552) k permit
  rw [fee,one_mul] at pr
  change V (11683+15552*k) ≤ 11683+15552*k at pr
  have bought := below _ (by omega : 0<11683+15552*k) (by omega)
    (pr.trans_lt ((show 11683+15552*k<B by clear * -bk;omega).trans_le raw))
  rw [show 11683+15552*k=32*v+3 by clear * -vk;omega] at bought
  exact ⟨funded,selector_at_gate hp odd bought⟩


theorem alternative {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B v : ℕ} (odd : Odd v) (adm : B%9=1) (shape : 27*B=1+1024*v)
    (below : TriplingAgreementBelowWith (TriplingClockTenPolePriceBank.rank base) P B) :
    (P (18*v+1) ↔ P (9*v)) ∨ (P (18*v+1) ↔ P (3*v)) := by
  have pr := TriplingClockTenPolePriceBank.prices hb
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 B).trans (TriplingClockTenPolePriceBank.bounds hb B).1)
  exact (inputs hp pr (by decide +kernel) (by decide +kernel) odd adm shape raw below
    (fun _ pos fee => TriplingClockTenPolePriceBank.initial_interval hp pr below pos fee)).2.2

theorem certified : TriplingClockTenSecondValuation.Certified TriplingClockTenPolePriceBank.rule := by
  decide +kernel

/-- All depth-zero cofactors with exactly two powers of two dividing v+1,
including the ternary half-parent charge, at the original pole-rank parent. -/
theorem agreement {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B v : ℕ} (odd : Odd v) (adm : B%9=1) (shape : 27*B=1+1024*v) (height : v%8=3)
    (below : TriplingAgreementBelowWith (TriplingClockTenPolePriceBank.rank base) P B) :
    P B ↔ P (9*B-1) := by
  by_cases marked : B%9795520512=5385623059
  · exact TriplingClockTenPoleHalfParent.pole hp hb marked below
  have off : (B+35)%4782969≠0 := by
    intro center
    apply marked
    apply (TriplingClockTenPolePriceBank.mark_iff B).mpr
    obtain ⟨k,_,bk⟩ := coordinate odd adm shape
    constructor
    · rw [bk,Nat.add_mul_mod_self_left]
    · clear * -center
      omega
  have oracle := TriplingClockTenPolePriceBank.prices hb
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 B).trans (TriplingClockTenPolePriceBank.bounds hb B).1)
  have interval (n : ℕ) (pos : 0<n) (size : 38*n<TriplingClockTenPolePriceBank.rank base B) :
      P n ↔ P 1 := TriplingClockTenPolePriceBank.initial_interval hp oracle below pos size
  obtain ⟨pv,far,alt⟩ := inputs hp oracle (by decide +kernel) (by decide +kernel) odd adm shape raw below interval
  exact TriplingClockTenSecondValuation.agreement_of_reducers hp oracle certified odd adm shape height
    raw below interval pv far alt (fun _ qv lo bin =>
      TriplingClockTenPoleHalfParent.nine_or_parent hp hb odd adm shape qv lo bin off below)

#print axioms certified
#print axioms agreement

#print axioms selector_at_gate
end CollatzConjecture.TriplingClockTenPoleSecondValuation
