import Collatz.Community.Ledger.Row314FirstCut
import Collatz.Community.Ledger.Row314UnitDown
import Collatz.Community.Ledger.Row314UnitUp

namespace CollatzConjecture.Row314SignedPair
open Row314CriticalTransfer (Active Inv Valid Link Distinct)
open Row314CriticalOriginal (old original_distinct)
open Row314CommonRank (Below)
open Row314UnitSingle (Root Early Arms)
open Row314OrbitRank (Program rank Origin Agree)
open Row314OrbitSource (Orbit)
open Row314FirstCut (Base Genuine)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)

set_option maxRecDepth 70000
set_option maxHeartbeats 54000000

def down : Program where
  plan := Row314UnitDown.spec
  pick := Row314UnitDown.choose
  right := Row314UnitDown.selected
  total := by
    intro n r
    obtain ⟨c,h,_⟩ := Row314UnitDown.issue r
    exact ⟨c,h⟩

def up : Program where
  plan := Row314UnitUp.spec
  pick := Row314UnitUp.choose
  right := Row314UnitUp.selected
  total := by
    intro n r
    obtain ⟨c,h,_⟩ := Row314UnitUp.issue r
    exact ⟨c,h⟩

variable {V : ℕ → ℕ} {n b c d x y : ℕ} {P : ℕ → Prop}

theorem lower {n d : ℕ} (h : down.pick n=some d) :
    Valid d ∧ d%72≠10 ∧ d < 4096*n ∧ Orbit n d ∧
      ∃ z, Early n z ∧ Orbit z (9*d-1) := by
  obtain ⟨i,z,r,e,face,a⟩ := down.right h
  have f : r=false := by
    change some false=none ∨ some false=some r at face
    rcases face with l|l
    · cases l
    exact (Option.some.inj l).symm
  subst r
  change Orbit n d ∧ Orbit z (9*d-1) at a
  exact ⟨i.1,i.2.1,i.2.2.1,a.1,z,e,a.2⟩

theorem upper {n c : ℕ} (h : up.pick n=some c) :
    Valid c ∧ c%72≠10 ∧ c < 8192*n ∧ Orbit n (9*c-1) ∧
      ∃ z, Early n z ∧ Orbit z c := by
  obtain ⟨i,z,r,e,face,a⟩ := up.right h
  have f : r=true := by
    change some true=none ∨ some true=some r at face
    rcases face with l|l
    · cases l
    exact (Option.some.inj l).symm
  subst r
  change Orbit n (9*c-1) ∧ Orbit z c at a
  exact ⟨i.1,i.2.1,i.2.2.1,a.1,z,e,a.2⟩

theorem paired (r : Root n) (l : down.pick n=some d) (h : up.pick n=some c) :
    d≠c ∧ Orbit d (9*c-1) ∧ Link (rank down) d (rank up) c := by
  obtain ⟨_,_,_,a,_⟩ := lower l
  obtain ⟨_,_,_,u,z,⟨p,v,k⟩,w⟩ := upper h
  refine ⟨?_,a.rev.chain u,Row314OrbitRank.exchange r l h⟩
  intro eq
  subst c
  exact r.2.2 z p v k (a.chain w.rev)

theorem both (q : Origin V b n) :
    ∃ d c, down.pick n=some d ∧ up.pick n=some c ∧ d≠c ∧
      Link V b (rank down) d ∧ Link V b (rank up) c ∧
      V b ≤ V d ∧ V b ≤ V c ∧ Orbit d (9*c-1) := by
  obtain ⟨d,l,a⟩ := q.link down
  obtain ⟨c,h,r⟩ := q.link up
  have p := paired q.root l h
  exact ⟨d,c,l,h,p.1,a,r,a.first_cost,r.first_cost,p.2.1⟩

theorem earlier (r : Agree ReachesOne n) (p : down.pick n=some d) (q : up.pick n=some c) :
    ReachesOne (9*d-1) ∧ ReachesOne c := by
  obtain ⟨_,_,_,_,u,⟨a,b,e⟩,l⟩ := lower p
  obtain ⟨_,_,_,_,v,⟨f,g,h⟩,m⟩ := upper q
  exact ⟨(l.labels reachesOne_shortcut_invariant).mp ((r _ a b e).mpr ⟨0,rfl⟩),
    (m.labels reachesOne_shortcut_invariant).mp ((r _ f g h).mpr ⟨0,rfl⟩)⟩

theorem forces (s : Distinct V) (o : Origin V b n) (r : Agree ReachesOne n)
    (p : down.pick n=some d) (q : up.pick n=some c) :
    Base V b (9*d-1) ∧ Base V b c ∧ ¬Base V b d ∧ ¬Base V b (9*c-1) ∧
      ¬ReachesOne d ∧ ¬ReachesOne (9*c-1) := by
  have f := Row314FirstCut.genuine_of_prior o r
  have bad := Row314FirstCut.fails s o f
  have g := earlier r p q
  have a := (lower p).2.2.2.1.labels (Row314FirstCut.invBase V b)
  have h := (upper q).2.2.2.1.labels (Row314FirstCut.invBase V b)
  exact ⟨Row314FirstCut.covers g.1,Row314FirstCut.covers g.2,
    fun t => bad (a.mpr t),fun t => bad (h.mpr t),
    fun t => bad (a.mpr (Row314FirstCut.covers t)),
    fun t => bad (h.mpr (Row314FirstCut.covers t))⟩

/-- Either orientation suffices at the same original buyer. It also
suffices to join the two low arms, or the two high arms, on its cut. -/
def Exit (V : ℕ → ℕ) (b d c : ℕ) :=
  (ReachesOne (9*d-1) → ReachesOne d) ∨ (ReachesOne c → ReachesOne (9*c-1)) ∨
  (Base V b d ↔ Base V b c) ∨ (Base V b (9*d-1) ↔ Base V b (9*c-1))

def Remaining (V : ℕ → ℕ) (G : ℕ → Prop) : Prop :=
  ∀ n b d c, Origin V b n → G b → Agree ReachesOne n → down.pick n=some d →
    up.pick n=some c → d≠c → V b ≤ V d → V b ≤ V c →
    Orbit d (9*c-1) → ReachesOne (9*d-1) → ReachesOne c → Exit V b d c

theorem criterion {G : ℕ → Prop} (s : Distinct V) (g : ∀ ⦃x⦄, Active V x → G x) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining V G := by
  constructor
  · intro done n b d c o _ r
    exact (Row314FirstCut.absent done (Row314FirstCut.genuine_of_prior o r)).elim
  intro solve
  apply Row314FirstCut.eliminate
  intro n f
  obtain ⟨b,o,_⟩ := Row314FirstCut.source f s
  obtain ⟨d,c,p,q,ne,l,_,a,h,m⟩ := both o
  obtain ⟨u,v⟩ := earlier f.prior p q
  obtain ⟨cl,cr,nl,nr,ld,ru⟩ := forces s o f.prior p q
  rcases solve n b d c o (g l.active) f.prior p q ne a h m u v with yes|yes|eq|eq
  · exact ld (yes u)
  · exact ru (yes v)
  · exact nl (eq.mpr cr)
  exact nr (eq.mp cl)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Remaining old Row314CommonSparse.Guarded :=
  criterion original_distinct (fun _ a => Row314CommonSparse.guarded a)

theorem sparse_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Remaining Row314CommonSparse.cost Row314CommonSparse.Needed :=
  criterion Row314CommonSparse.distinct (fun _ a => Row314CommonSparse.needed a)

#print axioms lower
#print axioms upper
#print axioms paired
#print axioms both
#print axioms earlier
#print axioms forces
#print axioms criterion
#print axioms open_steps_iff
#print axioms sparse_iff
end CollatzConjecture.Row314SignedPair
