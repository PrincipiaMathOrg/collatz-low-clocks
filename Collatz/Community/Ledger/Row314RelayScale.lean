import Collatz.Community.Ledger.Row314FirstCut
import Collatz.Community.Ledger.Row314WideRank
import Collatz.Community.Ledger.Row314DirectRank
import Collatz.Community.Ledger.Row314CommonSparse
import Collatz.Community.Ledger.Row314FirstMeet
import Collatz.Community.Ledger.Row314RankCut
import Collatz.Community.Ledger.Row314CriticalTransfer
import Collatz.Community.Ledger.Row314RelayFence
import Collatz.Community.Ledger.Row314RelayTree

namespace CollatzConjecture.Row314RelayScale
open Row314CriticalTransfer (Valid Inv Active Distinct Link exists_link)
open Row314CommonRank (Below)
open Row314FirstCut (Genuine)
open Row314CriticalOriginal (old original_distinct)
open Row314RepriceLower (DirectImages)
open Row314OrbitRank (Origin Agree single)
open Row314UnitCore (First)
open Row314UnitContacts (Near Room)
open Row314MinimumRank (Paid paid_iff)
open ThreeLowPairRank (Q)
set_option maxRecDepth 80000
set_option maxHeartbeats 56000000
set_option exponentiation.threshold 8192

variable {U : ℕ → ℕ} {P : ℕ → Prop} {b c d y z m n g : ℕ}

/-- The only licenses to introduce new comparisons. Both kinds miss
the whole active profile of each of the two preceding orders. -/
def Off (d : ℕ) := Row314WideRank.Offer d ∨ (Row314DirectPaths.Offer d ∧ d%72≠10)

def Can (U : ℕ → ℕ) (b : ℕ) :=
  ∀ P : ℕ → Prop, Inv P → Below U P b → (∀ d, Off d → d<b → Q P d) → Q P b

def Keep (U : ℕ → ℕ) (b : ℕ) :=
  Active U b ∧ ¬DirectImages b ∧ ¬Can U b

def Menu (U : ℕ → ℕ) (b : ℕ) := Off b ∨ Keep U b

noncomputable def rank (U : ℕ → ℕ) (b : ℕ) : ℕ := by
  classical
  exact if Menu U b then b else 132*b

structure Profile (U : ℕ → ℕ) : Prop where
  distinct : Distinct U
  row : ∀ b, Active U b → b%72=10
  prior : ∀ b, b%144=82 → ∀ P : ℕ → Prop, Below U P b → Below old P b

theorem original : Profile old where
  distinct := original_distinct
  row := fun b a => by have h := (Row314CriticalOriginal.two_original a).1;omega
  prior := fun _ _ _ l => l

theorem sparse : Profile Row314CommonSparse.cost where
  distinct := Row314CommonSparse.distinct
  row := by
    intro b a
    rcases Row314CommonSparse.classify a with ⟨v,_⟩|k
    · exact original.row _ v
    have h := Row314MixedRank.profile k.support
    omega
  prior := by
    intro b w _ l
    exact Row314CommonSparse.earlier (Row314CommonSparse.protected_at (by omega)) l

theorem eligible (h : Off d) : Valid d ∧ d%72≠10 := by
  rcases h with w|⟨o,n⟩
  · exact Row314WideRank.eligible w
  exact ⟨(Row314DirectPaths.safe o).1,n⟩

theorem inactive (v : Profile U) (h : Off d) : Paid U d :=
  (paid_iff (eligible h).1).mpr (fun a => (eligible h).2 (v.row d a))

theorem listed (h : Menu U d) : rank U d=d := by rw [rank,if_pos h]

theorem floor (U : ℕ → ℕ) (d : ℕ) : d≤rank U d := by
  unfold rank
  split <;> omega

theorem early (l : Below (rank U) P b) (h : Off d) (t : d < rank U b) : Q P d :=
  l _ (eligible h).1.1 (eligible h).1.2 ((listed (show Menu U d from .inl h)).trans_lt t)

theorem interval (i : Inv P) (l : Below (rank U) P b) (p : 0<z) (u : z%3≠0)
    (le : 22*z≤rank U b) : P z ↔ P 1 := by
  by_contra no
  obtain ⟨d,o,lt,bad⟩ := Row314WideRank.request i p u no
  exact bad (early l (.inl o) (lt.trans_le le))

theorem physical (a : Active (rank U) d) : Menu U d ∧ rank U d=d := by
  by_cases h : Menu U d
  · exact ⟨h,listed h⟩
  obtain ⟨v,P,i,l,no⟩ := a
  have e : rank U d=132*d := by rw [rank,if_neg h]
  exfalso
  apply no
  apply Row314OrbitRank.cheap i v
  intro z p u lt
  exact interval i l p u (by omega)

theorem distinct (U : ℕ → ℕ) : Distinct (rank U) := by
  intro x y a b e
  exact (physical a).2.symm.trans (e.trans (physical b).2)

theorem no_direct (a : Active (rank U) d) : ¬DirectImages d := by
  intro h
  rcases (physical a).1 with o|k
  · have off := (eligible o).2
    have row := Row314DirectRank.one h
    omega
  exact k.2.1 h

theorem changed (v : Profile U) (a : Active (rank U) d) :
    (Active U d ∧ ¬Can U d ∧ d%72=10) ∨ (Off d ∧ Paid U d ∧ d%72≠10) := by
  rcases (physical a).1 with h|h
  · exact .inr ⟨h,inactive v h,(eligible h).2⟩
  exact .inl ⟨h.1,h.2.2,v.row d h.1⟩

theorem retained_paid (p : Paid U d) (v : Valid d) (no : ¬Off d) : Paid (rank U) d := by
  refine (paid_iff v).mpr ?_
  intro a
  rcases (physical a).1 with h|h
  · exact no h
  exact (paid_iff v).mp p h.1

theorem prior_iff (a : Active (rank U) b) (i : Inv P) :
    Below (rank U) P b ↔ (∀ y, Menu U y → y<b → Q P y) := by
  constructor
  · intro l y g t
    have v : Valid y := g.elim (fun off => (eligible off).1) (fun k => k.1.1)
    exact l _ v.1 v.2 (by rw [listed g,(physical a).2];exact t)
  intro pay y p u lt
  by_cases g : Menu U y
  · rw [listed g,(physical a).2] at lt
    exact pay y g lt
  have high : rank U y=132*y := by rw [rank,if_neg g]
  rw [high,(physical a).2] at lt
  apply Row314OrbitRank.cheap i ⟨p,u⟩
  intro z pos unit h
  by_contra no
  obtain ⟨c,w,l,bad⟩ := Row314WideRank.request i pos unit no
  exact bad (pay c (.inl (.inl w)) (by omega))

/-- This holds at every assigned root, also when a different component
has a smaller failed unit. -/
theorem window (q : Origin (rank U) d n) : n<6*d ∧ d<22*n := by
  have a := Row314FirstCut.active q
  obtain ⟨P,i,l,no,f⟩ := q.obstruction
  have pos : 0<n := by have := f.large;omega
  constructor
  · exact lt_of_not_ge (fun t => no (Row314OrbitRank.cheap i a.1
      (fun z p u h => f.prior z p u (h.trans_le t))))
  exact lt_of_not_ge (fun t => f.differs (interval i l pos f.unit (t.trans (floor U d))))

theorem nearest (v : Profile U) (ph : b%144=82) (w : Near b g) (le : 22≤g) : Can U b := by
  obtain ⟨x,y,r,t,formula⟩ := w
  intro P i l pay
  have room (a : ℕ) (h : Room b g a) : P a ↔ P 1 := by
    by_contra no
    obtain ⟨d,o,lt,bad⟩ := Row314WideRank.request i h.1 h.2.1 no
    exact bad (pay d (.inl o) (lt.trans_le ((Nat.mul_le_mul_right a le).trans h.2.2.le)))
  exact (formula P i (v.prior _ ph P l)).mpr ((room x r).trans (room y t).symm)

theorem no_near (v : Profile U) (a : Active (rank U) b) (ph : b%144=82)
    (w : Near b g) : g<22 := by
  rcases changed v a with ⟨_,no,_⟩|⟨_,_,off⟩
  · exact lt_of_not_ge (fun h => no (nearest v ph w h))
  omega

theorem earlier_price (q : Link U b (rank U) d) (can : Can U b) : d<b := by
  obtain ⟨P,i,l,r,no⟩ := q.separated
  by_contra! le
  exact no (can P i l (fun y h t => early r h (t.trans_le (le.trans (floor _ _)))))

theorem regular (q : Link U b (rank U) d) (h : ¬DirectImages b) : d≤b := by
  by_cases p : Can U b
  · exact (earlier_price q p).le
  have k : Menu U b := .inr ⟨q.active,h,p⟩
  exact (floor U d).trans (q.flip.first_cost.trans_eq (listed k))

theorem scaled (v : Profile U) (ph : b%144=82) (w : Near b g)
    (q : Link U b (rank U) d) : g*d<22*b := by
  obtain ⟨x,y,a,c,formula⟩ := w
  obtain ⟨P,i,l,r,no⟩ := q.separated
  by_contra! le
  have ok (t : ℕ) (u : Room b g t) : P t ↔ P 1 := by
    have small : 22*t ≤ d := by
      by_contra! lt
      have low := Nat.mul_le_mul_left g lt.le
      rw [mul_left_comm g 22 t] at low
      have high := Nat.mul_lt_mul_of_pos_left u.2.2 (by decide : 0<22)
      omega
    exact interval i r u.1 u.2.1 (small.trans (floor U d))
  exact no ((formula P i (v.prior _ ph P l)).mpr ((ok x a).trans (ok y c).symm))

theorem below_root (q : Origin U b n) (i : Inv P) (l : Below U P b) (no : ¬Q P b) :
    ¬Agree P (n+1) := by
  intro a
  obtain ⟨y,w,t⟩ := q.link single
  have fee := (Row314OrbitRank.at_root q.root w).1
  have r : Below (Row314OrbitRank.rank single) P y :=
    (Row314OrbitRank.below_iff single i y).mpr
      (fun z p u lt => a _ p u (by omega))
  exact no ((t.agreement i l r).mpr ((Row314OrbitRank.pinned i q.root w r).mpr
    (a n (by have := q.root.1;omega) q.root.2.1 (Nat.lt_succ_self _))))

theorem paired (q : Origin U b n) (e : Link U b (rank U) d) : d<22*n := by
  obtain ⟨P,i,l,r,no⟩ := e.separated
  by_contra! le
  apply below_root q i l no
  intro z p u lt
  exact interval i r p u ((Nat.mul_le_mul_left 22 (Nat.lt_succ_iff.mp lt)).trans
    (le.trans (floor _ _)))

theorem limit (q : Origin U b n) (h : ¬Can U b) : b<22*n := by
  by_contra! ge
  apply h
  intro P i l pay
  by_contra no
  apply below_root q i l no
  intro z p u lt
  by_contra miss
  obtain ⟨d,o,t,bad⟩ := Row314WideRank.request i p u miss
  exact bad (pay d (.inl o) (t.trans_le ((Nat.mul_le_mul_left 22
    (Nat.lt_succ_iff.mp lt)).trans ge)))

theorem windows (v : Profile U) (a : Active (rank U) d) :
    (∃! m, Origin (rank U) d m ∧ m<6*d ∧ d<22*m) ∧
    (d%72=10 → ∃! n, Origin U d n ∧ d<22*n) := by
  obtain ⟨m,t,un⟩ := Row314OrbitRank.assigned a
  refine ⟨⟨m,⟨t,window t⟩,fun _ q => un _ q.1⟩,?_⟩
  intro ph
  rcases changed v a with ⟨old,off,_⟩|⟨_,_,no⟩
  · obtain ⟨n,y,w⟩ := Row314OrbitRank.assigned old
    exact ⟨n,⟨y,limit y off⟩,fun _ q => w _ q.1⟩
  exact (no ph).elim

#print axioms original
#print axioms sparse
#print axioms eligible
#print axioms inactive
#print axioms interval
#print axioms physical
#print axioms distinct
#print axioms no_direct
#print axioms changed
#print axioms retained_paid
#print axioms prior_iff
#print axioms window
#print axioms nearest
#print axioms no_near
#print axioms earlier_price
#print axioms regular
#print axioms scaled
#print axioms below_root
#print axioms paired
#print axioms limit
#print axioms windows
end CollatzConjecture.Row314RelayScale

namespace CollatzConjecture.Row314RelayChain
open Row314CriticalTransfer (Active Distinct Link exists_link)
set_option maxHeartbeats 40000000
set_option maxRecDepth 50000
variable {U V : ℕ → ℕ} {b c d x y z : ℕ}

def Lost (U V : ℕ → ℕ) (x : ℕ) : Prop := Active U x ∧ ¬Active V x

theorem strict (s : Distinct U) (e : Link U x V y) (ne : x≠y) : U x<U y := by
  apply lt_of_le_of_ne e.first_cost
  intro eq
  obtain ⟨P,i,l,r,no⟩ := e.separated
  have a : Active U y :=
    ⟨e.second,P,i,fun c p u h => l c p u (h.trans_eq eq.symm),
      fun yes => no ((e.agreement i l r).mpr yes)⟩
  exact ne (s e.active a eq)

/-- Follow nonidentity matches, possibly through comparisons that are
active in both orders. A run is not assumed to be a single Link. -/
inductive Run (U V : ℕ → ℕ) : ℕ → ℕ → Prop where
  | nil (x : ℕ) : Run U V x x
  | step {x y z : ℕ} : Link U x V y → x≠y → Run U V y z → Run U V x z

theorem Run.trans (a : Run U V x y) (b : Run U V y z) : Run U V x z := by
  induction a with
  | nil => exact b
  | step e ne _ ih => exact .step e ne (ih b)

theorem Run.rev (a : Run U V x y) : Run V U y x := by
  induction a with
  | nil => exact .nil _
  | step e ne _ ih => exact ih.trans (.step e.flip (Ne.symm ne) (.nil _))

theorem Run.le (a : Run U V x y) : U x ≤ U y := by
  induction a with
  | nil => exact le_rfl
  | step e _ _ ih => exact e.first_cost.trans ih

theorem Run.lt (a : Run U V x y) (s : Distinct U) (ne : x≠y) : U x<U y := by
  cases a with
  | nil => exact (ne rfl).elim
  | step e h t => exact (strict s e h).trans_le t.le

theorem Run.unique (s : Distinct V) (a : Run U V x y) (endY : ¬Active U y)
    (b : Run U V x z) (endZ : ¬Active U z) : y=z := by
  induction a with
  | nil =>
    cases b with
    | nil => rfl
    | step e _ _ => exact (endY e.active).elim
  | step e _ _ ih =>
    cases b with
    | nil => exact (endZ e.active).elim
    | step f _ t =>
      have eq := f.unique e s
      exact ih endY (eq ▸ t)

theorem finish (s : Distinct U) (t : Distinct V) (a : Active U b)
    (m : ¬Link U b V b) : ∃ d, Lost V U d ∧ Run U V b d := by
  have aux (k : ℕ) : ∀ x, V x=k → Active U x → ¬Link U x V x →
      ∃ d, Lost V U d ∧ Run U V x d := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x eq act move
      obtain ⟨y,l,_⟩ := exists_link act t
      have ne : x≠y := by
        intro e
        subst y
        exact move l
      by_cases old : Active U y
      · have step := strict t l.flip (Ne.symm ne)
        have off : ¬Link U y V y := fun f => ne (l.flip.unique f.flip s)
        obtain ⟨z,last,path⟩ := ih _ (step.trans_eq eq) y rfl old off
        exact ⟨z,last,.step l ne path⟩
      exact ⟨y,⟨l.flip.active,old⟩,.step l ne (.nil _)⟩
  exact aux _ b rfl a m

def Pair (U V : ℕ → ℕ) (b d : ℕ) : Prop := Lost U V b ∧ Lost V U d ∧ Run U V b d

theorem Pair.flip (p : Pair U V b d) : Pair V U d b := ⟨p.2.1,p.1,p.2.2.rev⟩

theorem Pair.ne (p : Pair U V b d) : b≠d :=
  fun e => p.2.1.2 (e ▸ p.1.1)

theorem Pair.bounds (p : Pair U V b d) (s : Distinct U) (t : Distinct V) :
    U b<U d ∧ V d<V b :=
  ⟨p.2.2.lt s p.ne,p.2.2.rev.lt t (Ne.symm p.ne)⟩

theorem Pair.after (p : Pair U V b d) (t : Distinct V) (e : Link U b V c) :
    Run U V c d := by
  have ne := p.ne
  have h := p.2.2
  cases h with
  | nil => exact (ne rfl).elim
  | step f _ rest =>
    have eq := f.unique e t
    exact eq ▸ rest

theorem Pair.price (p : Pair U V b d) (t : Distinct V) (e : Link U b V c) :
    V d ≤ V c := (p.after t e).rev.le

theorem exchange (s : Distinct U) (t : Distinct V) (lost : Lost U V b) :
    ∃! d, Pair U V b d := by
  obtain ⟨d,last,r⟩ := finish s t lost.1 (fun e => lost.2 e.flip.active)
  exact ⟨d,⟨lost,last,r⟩,fun _ p => p.2.2.unique t p.2.1.2 r last.2⟩

theorem reverse (s : Distinct U) (t : Distinct V) (fresh : Lost V U d) :
    ∃! b, Pair U V b d := by
  obtain ⟨b,h,unique⟩ := exchange t s fresh
  exact ⟨b,h.flip,fun _ p => unique _ p.flip⟩

#print axioms strict
#print axioms Run.trans
#print axioms Run.rev
#print axioms Run.unique
#print axioms finish
#print axioms Pair.bounds
#print axioms Pair.after
#print axioms Pair.price
#print axioms exchange
#print axioms reverse
end CollatzConjecture.Row314RelayChain

namespace CollatzConjecture.Row314RelayScaleDirect
open Row314CriticalTransfer (Valid Inv Active Distinct Link exists_link)
open Row314CommonRank (Below)
open Row314RelayScale (Profile Can rank Off Keep)
open Row314RelayChain (Lost Pair)
open Row314RelayReserve (Book Entry Bound)
open Row314DirectPaths (fifth)
open Row314RepriceLower (DirectImages)
open Row314UnitContacts (Near)
open Row314OrbitRank (Origin)
open ThreeHeightSixGateCertificates (Form value Avoids)
open ThreeLowPairRank (Q)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 75000000
set_option exponentiation.threshold 8192
variable {U : ℕ → ℕ} {b c d n x y g t : ℕ} {e : Entry}

abbrev ray36 : Form := ⟨8100570277522,4174708211712⟩

def separated (e : Entry) : Bool :=
  e.gates.all (fun g => decide (Avoids g.atIndex.constant g.atIndex.slope 72 10 ∨ e.f=ray36))

theorem audit (r : Book e) : separated e=true := by cases r <;> decide +kernel

theorem at36 (t : ℕ) : Near (value ray36 t) 1438 :=
  Row314UnitContacts.near (.row36 t)

/-- All direct gates except the one on 36 are off the two profiles.
Row 36 has small unit contacts available at its protected price. -/
theorem estimate (p : Profile U) (l : Link U b (rank U) d)
    (r : Book e) (f : b=value e.f t) :
    (b=value ray36 t ∧ 1438*d<22*b) ∨
      (e.gain*d<b ∧ (256*d<243*b ∨ (b=value fifth t ∧ 32*d≤81*b+14))) := by
  by_cases eq : e.f=ray36
  · have h : b=value ray36 t := by rw [f,eq]
    have ph : b%144=82 := by rw [h];change (8100570277522+4174708211712*t)%144=82;omega
    exact .inl ⟨h,Row314RelayScale.scaled p ph (h.symm ▸ at36 t) l⟩
  obtain ⟨P,i,_,lo,no⟩ := l.separated
  have hit : ∃ g∈e.gates, d≤value g.atIndex t := by
    by_contra empty
    apply no
    apply Row314RelayReserve.path r f i
    intro h mem
    have o := (Row314RelayReserve.gates r mem t).1
    have a := (of_decide_eq_true (List.all_eq_true.mp (audit r) _ mem)).resolve_right eq
    have off : Off (value h.atIndex t) := .inr ⟨o,avoids_at a t⟩
    have lt : value h.atIndex t<d := lt_of_not_ge (fun z => empty ⟨h,mem,z⟩)
    exact Row314RelayScale.early lo off (lt.trans_le (Row314RelayScale.floor _ _))
  obtain ⟨g,m,le⟩ := hit
  obtain ⟨_,u,v⟩ := Row314RelayReserve.gates r m t
  rw [f]
  exact .inr ⟨(Nat.mul_le_mul_left _ le).trans_lt u,
    v.imp (fun _ => by omega) (fun h => ⟨h.1,by have := h.2;omega⟩)⟩

theorem first_bound (p : Profile U) (l : Link U b (rank U) d) (h : DirectImages b) :
    Bound b d := by
  obtain ⟨e,r,t,f⟩ := Row314RelayReserve.catalogue h
  rcases estimate p l r f with ⟨_,j⟩|⟨_,j|⟨v,j⟩⟩
  · exact .inl ⟨by omega,by omega⟩
  · exact .inl ⟨j,by omega⟩
  exact .inr ⟨t,v,j⟩

theorem last_bound (p : Profile U) (w : Pair U (rank U) b d) :
    (DirectImages b → Bound b d) ∧
    (d<b ∨ ∃ t, b=value fifth t ∧ 32*d≤81*b+14) ∧
    (∀ n, Origin U b n → d<22*n) ∧
    (b%144=82 → ∀ g, Near b g → g*d<22*b) := by
  obtain ⟨x,q,_⟩ := exists_link w.1.1 (Row314RelayScale.distinct U)
  have cost := w.price (Row314RelayScale.distinct U) q
  rw [(Row314RelayScale.physical w.2.1.1).2,(Row314RelayScale.physical q.flip.active).2] at cost
  have bound (h : DirectImages b) : Bound b d := by
    rcases first_bound p q h with ⟨u,v⟩|⟨t,e,z⟩
    · exact .inl ⟨by omega,by omega⟩
    exact .inr ⟨t,e,by omega⟩
  refine ⟨bound,?_,fun n o => cost.trans_lt (Row314RelayScale.paired o q),?_⟩
  · by_cases h : DirectImages b
    · rcases bound h with ⟨z,_⟩|e
      · exact .inl (by omega)
      exact .inr e
    exact .inl (lt_of_le_of_ne (cost.trans (Row314RelayScale.regular q h)) (Ne.symm w.ne))
  intro ph k u
  exact (Nat.mul_le_mul_left k cost).trans_lt (Row314RelayScale.scaled p ph u q)

def Receipt (U : ℕ → ℕ) (b d : ℕ) : Prop :=
  Pair U (rank U) b d ∧ Off d ∧ d%72≠10 ∧ U b<U d ∧
    (DirectImages b → Bound b d) ∧
    (d<b ∨ ∃ t, b=value fifth t ∧ 32*d≤81*b+14) ∧
    (∀ n, Origin U b n → d<22*n) ∧
    (b%144=82 → ∀ g, Near b g → g*d<22*b)

theorem receipt (p : Profile U) (w : Pair U (rank U) b d) : Receipt U b d := by
  rcases Row314RelayScale.changed p w.2.1.1 with ⟨a,_⟩|⟨o,_,n⟩
  · exact (w.2.1.2 a).elim
  exact ⟨w,o,n,(w.bounds p.distinct (Row314RelayScale.distinct _)).1,last_bound p w⟩

theorem exchange (p : Profile U) (lost : Lost U (rank U) b) :
    ∃! d, Receipt U b d := by
  obtain ⟨d,h,l⟩ := Row314RelayChain.exchange p.distinct (Row314RelayScale.distinct _) lost
  exact ⟨d,receipt p h,fun _ s => l _ s.1⟩

theorem direct (p : Profile U) (a : Active U b) (r : DirectImages b) :
    ∃! d, Receipt U b d :=
  exchange p ⟨a,fun w => Row314RelayScale.no_direct w r⟩

theorem reverse (p : Profile U) (a : Active (rank U) d) (off : d%72≠10) :
    ∃! b, Receipt U b d := by
  have fresh : Lost (rank U) U d := ⟨a,fun y => off (p.row d y)⟩
  obtain ⟨b,h,l⟩ := Row314RelayChain.reverse p.distinct (Row314RelayScale.distinct _) fresh
  exact ⟨b,receipt p h,fun _ s => l _ s.1⟩

/-- A surviving old address has no one of these transfers at the
original price. All previously paid comparisons on the old profile
remain paid. Only the specified two off-profile menus can enter. -/
def Need (U : ℕ → ℕ) (G : ℕ → Prop) (d : ℕ) : Prop :=
  ¬DirectImages d ∧ (∃! m, Origin (rank U) d m ∧ m<6*d ∧ d<22*m) ∧
    ((G d ∧ d%72=10 ∧ Keep U d ∧ (∃! n, Origin U d n ∧ d<22*n) ∧
      (d%144=82 → ∀ k, Near d k → k<22)) ∨
     (Off d ∧ d%72≠10 ∧ ∃! b, Receipt U b d ∧ G b))

theorem need (p : Profile U) {G : ℕ → Prop} (guard : ∀ b, Active U b → G b)
    (a : Active (rank U) d) : Need U G d := by
  obtain ⟨new,old⟩ := Row314RelayScale.windows p a
  have no := Row314RelayScale.no_direct a
  refine ⟨no,new,?_⟩
  rcases Row314RelayScale.changed p a with ⟨v,k,r⟩|⟨o,_,r⟩
  · exact .inl ⟨guard _ v,r,⟨v,no,k⟩,old r,fun h _ w => Row314RelayScale.no_near p a h w⟩
  obtain ⟨b,w,l⟩ := reverse p a r
  exact .inr ⟨o,r,b,⟨w,guard _ w.1.1.1⟩,fun _ k => l _ k.1⟩

theorem open_steps_iff (p : Profile U) {G : ℕ → Prop} (guard : ∀ b, Active U b → G b) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Row314FirstMeet.Remaining (rank U) (Need U G) :=
  Row314FirstMeet.criterion (fun _ a => need p guard a)

theorem original : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Row314FirstMeet.Remaining (rank Row314CriticalOriginal.old)
      (Need Row314CriticalOriginal.old Row314DirectRank.Guarded) :=
  open_steps_iff Row314RelayScale.original (fun _ a => Row314DirectRank.guarded a)

theorem sparse : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Row314FirstMeet.Remaining (rank Row314CommonSparse.cost)
      (Need Row314CommonSparse.cost Row314CommonSparse.Needed) :=
  open_steps_iff Row314RelayScale.sparse (fun _ a => Row314CommonSparse.needed a)

#print axioms audit
#print axioms estimate
#print axioms first_bound
#print axioms last_bound
#print axioms receipt
#print axioms exchange
#print axioms direct
#print axioms reverse
#print axioms need
#print axioms open_steps_iff
#print axioms original
#print axioms sparse
end CollatzConjecture.Row314RelayScaleDirect

namespace CollatzConjecture.Row314RelayRange
open Row314CriticalTransfer (Valid Inv Active Distinct)
open Row314RelayTree (Along Adjacent distance)
open Row314RelayScale (Profile Off rank)
open Row314RelayEnds (Boundary)
open Row314RelayScaleDirect (Need Receipt)
open Row314CommonRank (Below)
open Row314FirstCut (Genuine)
open Row314UnitCore (First)
open Row314UnitContacts (Near)
open Row314OrbitRank (Origin Agree)
open Row314RankCut (Side)
open Row314OrbitSource (Orbit self invariant)
open Row314UpperCriterion (Moved)
open Row314WideRank (requests Offer)
open ThreeLowPairRank (Q)
open TriplingOneFamilySparseRequests (source parent)
set_option maxRecDepth 90000
set_option maxHeartbeats 64000000

variable {U : ℕ → ℕ} {P G : ℕ → Prop} {n b c d x y j a g : ℕ}

def Request (n y : ℕ) : Prop :=
  Offer y ∧ ∃ r∈requests, ∃ t, source r t=n ∧ parent r t=y

theorem enough (j : Request n y) : Valid y ∧ y%72≠10 ∧ y<22*n := by
  obtain ⟨_,r,m,t,e,rfl⟩ := j
  rw [←e]
  exact (Row314WideRank.bounds r m).2 t

theorem actual (f : Genuine n) (a : Along U n 1 b) : First (Side U b) n :=
  ⟨f.large,f.unit,a.2,Row314FirstCut.earlier f (Row314RankCut.invariant U b)⟩

/-- A crossing is required on the leaf for this exact unit n. A
cheaper source in a different component cannot pay for this test. -/
theorem at_source (f : Genuine n) (a : Along U n 1 b) :
    ∃ y, Request n y ∧ ¬Q (Side U b) y ∧ U b≤U y ∧ (Active U y → y=b) := by
  obtain ⟨r,m,t,e,w,no⟩ := (actual f a).request Row314WideRank.cover (Row314RankCut.invariant U b)
  have v := (Row314WideRank.eligible w).1
  exact ⟨_,⟨w,r,m,t,e,rfl⟩,no,le_of_not_gt
    (fun lt => no (Row314RankCut.below U b _ v.1 v.2 lt)),
    fun h => Classical.byContradiction (fun ne => no (Row314RankCut.outside h ne))⟩

theorem lower (f : Genuine n) (a : Active U d) : n<6*d := by
  obtain ⟨v,P,i,_,no⟩ := a
  exact lt_of_not_ge (fun le => no (Row314OrbitRank.cheap i v ((Row314FirstCut.earlier f i).mono le)))

theorem exact_price (f : Genuine n) (a : Along (rank U) n 1 d) :
    ∃ y, Request n y ∧ d≤y ∧ y<22*n ∧
      ¬Q (Side (rank U) d) y ∧ (Active (rank U) y → y=d) := by
  obtain ⟨y,r,no,t,ident⟩ := at_source f a
  have h : Row314RelayScale.Menu U y := .inl (.inl r.1)
  rw [(Row314RelayScale.physical a.1).2,Row314RelayScale.listed h] at t
  exact ⟨y,r,t,(enough r).2.2,no,ident⟩

theorem window (f : Genuine n) (a : Along (rank U) n 1 d) :
    n<6*d ∧ d<22*n := by
  obtain ⟨_,_,le,lt,_⟩ := exact_price f a
  exact ⟨lower f a.1,le.trans_lt lt⟩

theorem direct_request (f : Genuine n) (a : Along (rank U) n 1 d) (h : d%72=10) :
    ∃ y, Request n y ∧ d<y ∧ y<22*n ∧ ¬Active (rank U) y := by
  obtain ⟨y,r,le,lt,_,same⟩ := exact_price f a
  have off := (enough r).2.1
  exact ⟨y,r,by omega,lt,fun v => off ((same v).symm ▸ h)⟩

/-- One particular request is above every physical address on the
path, including both contacts and all intervening comparisons. -/
theorem ceiling (f : Genuine n) (q : Origin (rank U) b n) :
    ∃ y, Request n y ∧ b≤y ∧ y<22*n ∧
      ∀ d, Along (rank U) n 1 d → n<6*d ∧ d≤b := by
  obtain ⟨j,c⟩ := Row314RelayEnds.max_edge (Row314RelayScale.distinct U) f q
  obtain ⟨y,r,l,t,_⟩ := exact_price f j
  refine ⟨y,r,l,t,?_⟩
  intro d a
  have e := c d a
  rw [(Row314RelayScale.physical a.1).2,(Row314RelayScale.physical j.1).2] at e
  exact ⟨lower f a.1,e⟩

theorem compare (f : Genuine n) (a : Along (rank U) n 1 d) (h : Along (rank U) n 1 x) :
    d<132*x := by
  have p := (window f a).2
  have q := lower f h.1
  omega

def Slice (U : ℕ → ℕ) (n : ℕ) (G : ℕ → Prop) : Prop :=
  ∃ b a c y, Boundary (rank U) n b a c ∧ Request n y ∧ b≤y ∧ y<22*n ∧
    (∀ d, Along (rank U) n 1 d → Need U G d ∧ n<6*d ∧ d≤b ∧
      (d%72=10 → ∃ x, Request n x ∧ d<x ∧ x<22*n ∧ ¬Active (rank U) x)) ∧
    (a=c ∧ a=b ∧ distance (rank U) n 1=1 ∨
      a≠c ∧ (a<b ∨ c<b) ∧ (¬ReachesOne a ∧ ¬ReachesOne (9*a-1)) ∧
        (¬Orbit n c ∧ ¬Orbit n (9*c-1)))

theorem slice (p : Profile U) (guard : ∀ b, Active U b → G b) (f : Genuine n) :
    Slice U n G := by
  have s := Row314RelayScale.distinct U
  obtain ⟨b,q,_⟩ := Row314FirstCut.source f s
  obtain ⟨a,c,w⟩ := Row314RelayEnds.boundary s f q
  obtain ⟨y,r,l,t,all⟩ := ceiling f q
  refine ⟨b,a,c,y,w,r,l,t,?_,?_⟩
  · intro d g
    obtain ⟨lo,hi⟩ := all d g
    exact ⟨Row314RelayScaleDirect.need p guard g.1,lo,hi,direct_request f g⟩
  have fork := Row314RelayEnds.split s f w
  rw [(Row314RelayScale.physical w.maximum.1).2,
    (Row314RelayScale.physical w.left.1.1).2,(Row314RelayScale.physical w.right.1.1).2] at fork
  exact fork

def Remaining : Prop :=
  ∀ n b, Row314JointUnit.Source b n → Agree ReachesOne n →
    ∀ y, Moved b n y → Slice Row314CriticalOriginal.old n Row314DirectRank.Guarded →
      Slice Row314CommonSparse.cost n Row314CommonSparse.Needed →
      ∃ U, Profile U ∧ ∃ d, Along (rank U) n 1 d ∧ Row314RelayEnds.Test (rank U) n d

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining := by
  constructor
  · intro done n b src r
    exact (Row314FirstCut.absent done (Row314FirstCut.genuine_of_prior src.paired r)).elim
  intro solve
  apply Row314RelayCrown.open_steps_iff.mpr
  intro n b src r y moved _
  have f := Row314FirstCut.genuine_of_prior src.paired r
  obtain ⟨U,_,d,a,test⟩ := solve n b src r y moved
    (slice Row314RelayScale.original (fun _ h => Row314DirectRank.guarded h) f)
    (slice Row314RelayScale.sparse (fun _ h => Row314CommonSparse.needed h) f)
  exact (Row314RelayEnds.necessary (Row314RelayScale.distinct U) f a test).elim

#print axioms enough
#print axioms actual
#print axioms at_source
#print axioms lower
#print axioms exact_price
#print axioms window
#print axioms direct_request
#print axioms ceiling
#print axioms compare
#print axioms slice
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayRange
