import Collatz.Community.Ledger.Row314RankCut
import Collatz.Community.Ledger.Row314OrbitRank
import Collatz.Community.Ledger.Row314UnitContacts

namespace CollatzConjecture.Row314FirstCut
open Row314CriticalTransfer (Valid Inv Active Distinct)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old L original_distinct original_buyer)
open Row314OrbitSource (Orbit self invariant)
open Row314RankCut (Side)
open Row314UnitCore (First minimum lift_to_unit)
open Row314UnitSingle (Root)
open Row314OrbitRank (rank single Origin Agree)
open OneFamilyChainEndToEnd (label_iterate reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)

set_option maxRecDepth 60000
set_option maxHeartbeats 32000000
variable {V : ℕ → ℕ} {P : ℕ → Prop} {b c d n x k : ℕ}

abbrev Genuine (n : ℕ) := First ReachesOne n

theorem label (inv : Inv P) (r : ReachesOne x) : P x ↔ P 1 := by
  obtain ⟨j,h⟩ := (reachesOne_iff_shortcut x).mp r
  have a := label_iterate inv j x
  rw [h] at a
  exact a

theorem early (f : Genuine n) (p : 0 < x) (u : x%3≠0) (lt : x < n) : ReachesOne x :=
  (f.prior x p u lt).mpr ⟨0,rfl⟩

theorem earlier (f : Genuine n) (inv : Inv P) : Agree P n :=
  fun _ p u lt => label inv (early f p u lt)

theorem root (f : Genuine n) : Root n :=
  ⟨f.large,f.unit,f.clean reachesOne_shortcut_invariant⟩

theorem unique (f : Genuine n) (q : Genuine x) : n=x := by
  rcases lt_trichotomy n x with l|e|l
  · exact (f.differs (q.prior n (by have := f.large; omega) f.unit l)).elim
  · exact e
  exact (q.differs (f.prior x (by have := q.large; omega) q.unit l)).elim

theorem source (f : Genuine n) (s : Distinct V) : ∃! b, Origin V b n :=
  Row314OrbitRank.represented s (root f)

theorem active (q : Origin V b n) : Active V b := by
  obtain ⟨_,l,_⟩ := q
  exact l.active

/-- At the first genuine failed unit, no payment assumption at the other
order is necessary. All its earlier units actually reach 1. -/
theorem identifies (f : Genuine n) (q : Origin V b n) (inv : Inv P)
    (low : Below V P b) : Q P b ↔ (P n ↔ P 1) := by
  obtain ⟨d,p,l⟩ := q.link single
  have right : Below (rank single) P d := by
    apply (Row314OrbitRank.below_iff single inv d).mpr
    rw [(Row314OrbitRank.at_root q.root p).1]
    exact earlier f inv
  exact (l.agreement inv low right).trans (Row314OrbitRank.pinned inv q.root p right)

def Funds (V : ℕ → ℕ) (k : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ c, Valid c → V c ≤ k → Q P c

theorem threshold (f : Genuine n) (q : Origin V b n) :
    (∀ P, Row314CriticalTransfer.Inv P → Funds V k P → (P n ↔ P 1)) ↔ V b ≤ k := by
  constructor
  · intro solve
    obtain ⟨P,inv,low,_,fail⟩ := q.obstruction
    exact le_of_not_gt (fun lt => fail.differs (solve P inv
      (fun c v le => low _ v.1 v.2 (le.trans_lt lt))))
  intro le P inv all
  have low : Below V P b := fun c p u l => all c ⟨p,u⟩ (l.le.trans le)
  exact (identifies f q inv low).mp (all b (active q).1 le)

/-- Orient the separating predicate so that it contains the component of 1. -/
def Base (V : ℕ → ℕ) (b x : ℕ) : Prop := Side V b x ↔ Side V b 1

theorem one (V : ℕ → ℕ) (b : ℕ) : Base V b 1 := Iff.rfl

theorem invBase (V : ℕ → ℕ) (b : ℕ) : Inv (Base V b) :=
  fun x => iff_congr (Row314RankCut.invariant V b x) Iff.rfl

theorem prior (V : ℕ → ℕ) (b : ℕ) : Below V (Base V b) b :=
  fun c p u l => iff_congr (Row314RankCut.below V b c p u l) Iff.rfl

theorem other (a : Active V c) (ne : c≠b) : Q (Base V b) c :=
  iff_congr (Row314RankCut.outside a ne) Iff.rfl

theorem covers (r : ReachesOne x) : Base V b x :=
  label (Row314RankCut.invariant V b) r

theorem fails (s : Distinct V) (q : Origin V b n) (f : Genuine n) : ¬Base V b n :=
  fun hit => Row314RankCut.separated s (active q)
    ((identifies f q (Row314RankCut.invariant V b) (Row314RankCut.below V b)).mpr hit)

theorem simultaneous (s : Distinct V) (q : Origin V b n) (f : Genuine n) :
    First (Base V b) n ∧ ¬Q (Base V b) b ∧
    ∀ d, Active V d → d≠b → Q (Base V b) d := by
  have no : ¬(Base V b n ↔ Base V b 1) := fun h => fails s q f (h.mpr (one V b))
  exact ⟨⟨f.large,f.unit,no,earlier f (invBase V b)⟩,
    fun y => no ((identifies f q (invBase V b) (prior V b)).mp y),fun _ => other⟩

theorem guard (q : Origin old b n) : Row314CommonSparse.Guarded b :=
  Row314CommonSparse.guarded (active q)

theorem lower (s : Distinct V) (q : Origin V b n) (f : Genuine n) (v : Valid d)
    (hit : Orbit n d ∧ ReachesOne (9*d-1) ∨ Orbit n (9*d-1) ∧ ReachesOne d) :
    V b ≤ V d ∧ (Active V d → b=d) := by
  have inv := invBase V b
  have bad : ¬Q (Base V b) d := by
    intro ok
    apply fails s q f
    rcases hit with ⟨l,r⟩|⟨l,r⟩
    · exact (l.labels inv).mpr (ok.mpr (covers r))
    exact (l.labels inv).mpr (ok.mp (covers r))
  exact ⟨le_of_not_gt (fun l => bad (prior V b d v.1 v.2 l)),
    fun a => Classical.byContradiction (fun ne => bad (other a (Ne.symm ne)))⟩

theorem eliminate (finish : ∀ n, Genuine n → False) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply open_steps_of_collatz
  intro z p
  obtain ⟨w,pw,u,_,a⟩ := lift_to_unit reachesOne_shortcut_invariant p
  by_contra no
  have e : ¬(ReachesOne w ↔ ReachesOne 1) :=
    fun h => no (a.mpr (h.mpr ⟨0,rfl⟩))
  obtain ⟨m,_,f⟩ := minimum pw u e
  exact finish m f

theorem absent (done : NoNontrivialCycle ∧ NoDivergentOrbit) (f : Genuine n) : False := by
  have ok := collatz_of_open_steps done.1 done.2
  have p := f.large
  exact f.differs (iff_of_true (ok n (by omega)) ⟨0,rfl⟩)

theorem genuine_of_prior (q : Origin V b n) (r : Agree ReachesOne n) : Genuine n := by
  have h := q.root
  refine ⟨h.1,h.2.1,?_,r⟩
  intro e
  have a := e.mpr (show ReachesOne 1 from ⟨0,rfl⟩)
  exact h.2.2 1 (by decide) (by decide) h.1
    ((label (invariant n) a).mp (self n))

def Remaining : Prop :=
  ∀ n b, Agree ReachesOne n → Origin old b n → Row314CommonSparse.Guarded b → Base old b n

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining := by
  constructor
  · exact fun done _ _ r q _ => (absent done (genuine_of_prior q r)).elim
  intro solve
  apply eliminate
  intro n f
  obtain ⟨b,q,_⟩ := source f original_distinct
  exact fails original_distinct q f (solve n b f.prior q (guard q))

#print axioms identifies
#print axioms unique
#print axioms source
#print axioms threshold
#print axioms covers
#print axioms simultaneous
#print axioms lower
#print axioms open_steps_iff
end CollatzConjecture.Row314FirstCut
