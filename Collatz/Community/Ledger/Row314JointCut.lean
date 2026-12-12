import Collatz.Community.Ledger.Row314CriticalTransfer
import Collatz.Community.Ledger.Row314SharperInterval

namespace CollatzConjecture.Row314JointCut
open Row314CriticalTransfer (Valid Inv Active Same Link Distinct)
open Row314CommonRank (Below)
open Row314SharperInterval (Capped A)
open ThreeLowPairRank (Q)
open private same_inv same_left same_right from Collatz.Community.Ledger.Row314CriticalTransfer

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 8192

/-- Take a component away from 1 in the union of the two true
strict lower sets. Its smallest positive element is m. -/
structure Barrier (U : ℕ → ℕ) (b : ℕ) (V : ℕ → ℕ) (y m : ℕ) : Prop where
  large : 1 < m
  least : ∀ z, 0<z → Same U b V y m z → m≤z
  first : ¬Q (Same U b V y m) b
  second : ¬Q (Same U b V y m) y

variable {U V : ℕ → ℕ} {b y m c : ℕ}

theorem reflexive (U : ℕ → ℕ) (b : ℕ) (V : ℕ → ℕ) (y x : ℕ) : Same U b V y x x :=
  fun _ _ _ _ => Iff.rfl

theorem obstruction (matchup : Link U b V y) : ∃ m, Barrier U b V y m := by
  classical
  obtain ⟨P,inv,l,r,bad⟩ := matchup.separated
  have pb := matchup.first.1
  obtain ⟨x,xp,side,diff⟩ : ∃ x, 0<x ∧ (x=b ∨ x=9*b-1) ∧ ¬(P x ↔ P 1) := by
    by_cases e : P b ↔ P 1
    · exact ⟨9*b-1,by omega,.inr rfl,fun d => bad (e.trans d.symm)⟩
    exact ⟨b,pb,.inl rfl,e⟩
  have existsM : ∃ z, 0<z ∧ Same U b V y x z := ⟨x,xp,reflexive U b V y x⟩
  let m := Nat.find existsM
  have spec : 0 < m ∧ Same U b V y x m := Nat.find_spec existsM
  have ne : m≠1 := by
    intro eq
    have label := spec.2 P inv l r
    rw [eq] at label
    exact diff label
  have lo : 1 < m := by have := spec.1; omega
  have minimal : ∀ z, 0<z → Same U b V y m z → m≤z := by
    intro z zp member
    exact Nat.find_min' existsM ⟨zp,fun F i a d => (spec.2 F i a d).trans (member F i a d)⟩
  have orig : Same U b V y m x := fun F i a d => (spec.2 F i a d).symm
  have fail : ¬Q (Same U b V y m) b := by
    intro join
    rcases side with side|side
    · rw [side] at orig
      exact bad ((orig P inv l r).symm.trans ((join.mp orig) P inv l r))
    rw [side] at orig
    exact bad ((((join.mpr orig) P inv l r).symm).trans (orig P inv l r))
  exact ⟨m,lo,minimal,fail,fun ok => fail
    ((matchup.agreement (same_inv U V b y m) (same_left U V b y m)
      (same_right U V b y m)).mpr ok)⟩

/-- Crossing either boundary requires exceeding both strict budgets. -/
theorem price (cut : Barrier U b V y m) (vc : Valid c) (edge : ¬Q (Same U b V y m) c) :
    U b≤U c ∧ V y≤V c :=
  ⟨le_of_not_gt (fun lt => edge (same_left U V b y m c vc.1 vc.2 lt)),
   le_of_not_gt (fun lt => edge (same_right U V b y m c vc.1 vc.2 lt))⟩

theorem avoid (cut : Barrier U b V y m) : ¬Same U b V y m 1 :=
  fun eq => (not_le_of_gt cut.large) (cut.least 1 (by decide) eq)

theorem room (left : Capped U) (right : Capped V) (cut : Barrier U b V y m) :
    max (U b) (V y) < A*(196609*m) := by
  apply max_lt
  · apply lt_of_not_ge
    intro fit
    exact avoid cut ((Row314SharperInterval.interval left (same_inv U V b y m) fit
      (same_left U V b y m) m (by have := cut.large; omega) le_rfl).mp (reflexive U b V y m))
  apply lt_of_not_ge
  intro fit
  exact avoid cut ((Row314SharperInterval.interval right (same_inv U V b y m) fit
    (same_right U V b y m) m (by have := cut.large; omega) le_rfl).mp (reflexive U b V y m))

/-- Contacts of the two arms can be chosen independently. A contact
on the separated side gives an upper bound on the same integer m. -/
theorem contact (cut : Barrier U b V y m) {d x z : ℕ} (failure : ¬Q (Same U b V y m) d)
    (xp : 0<x) (zp : 0<z)
    (lo : Same U b V y d x) (hi : Same U b V y (9*d-1) z) :
    (Same U b V y m x ∧ m≤x) ∨ (Same U b V y m z ∧ m≤z) := by
  have shift (a c) (h : Same U b V y a c) (d : Same U b V y m a) : Same U b V y m c :=
    fun F i l r => (d F i l r).trans (h F i l r)
  by_cases hit : Same U b V y m d
  · have p := shift _ _ lo hit
    exact .inl ⟨p,cut.least _ xp p⟩
  have other : Same U b V y m (9*d-1) := by
    by_contra h
    exact failure ⟨fun p => (hit p).elim,fun p => (h p).elim⟩
  have q := shift _ _ hi other
  exact .inr ⟨q,cut.least _ zp q⟩

theorem shortcut (cut : Barrier U b V y m) {x} (hit : Same U b V y m x) :
    Same U b V y m (shortcutStep x) := (same_inv U V b y m x).mp hit

theorem position (cut : Barrier U b V y m) :
    m%4=3 ∧ m%3≠2 ∧ m%9≠4 := by
  have gt := cut.large
  have mem := reflexive U b V y m
  have even (n : ℕ) (e : n%2=0) : shortcutStep n=n/2 := by
    rw [shortcutStep,if_pos (Nat.even_iff.mpr e)]
  have odd (n : ℕ) (e : n%2=1) : shortcutStep n=(3*n+1)/2 := by
    rw [shortcutStep,if_neg (fun h => by have := Nat.even_iff.mp h; omega)]
  have om : m%2=1 := by
    by_contra e
    have p := shortcut cut mem
    rw [even m (by omega)] at p
    have := cut.least _ (by omega) p
    omega
  have step := shortcut cut mem
  rw [odd _ om] at step
  have four : m%4=3 := by
    by_contra e
    have p := shortcut cut step
    rw [even _ (by omega)] at p
    have := cut.least _ (by omega) p
    omega
  have back (n : ℕ) (e : n%3=2) (h : Same U b V y m n) :
      Same U b V y m ((2*n-1)/3) := by
    apply (same_inv U V b y m _).mpr
    rw [odd _ (by omega),show (3*((2*n-1)/3)+1)/2=n by omega]
    exact h
  refine ⟨four,?_,?_⟩
  · intro e
    have p := back m e mem
    have := cut.least _ (by omega) p
    omega
  intro e
  have twice : Same U b V y m (2*m) := by
    apply (same_inv U V b y m _).mpr
    rw [even _ (by omega),show 2*m/2=m by omega]
    exact mem
  have p := back _ (by omega) twice
  have q := back _ (by omega) p
  have := cut.least _ (by omega) q
  omega

theorem pay {P : ℕ → Prop} (inv : Inv P) (vb : Valid b) (prices : Distinct V)
    (escape : ∀ y m, Link U b V y → Barrier U b V y m →
      ∃ z, 0<z ∧ z < m ∧ Same U b V y m z)
    (below : Below U P b) : Q P b := by
  by_contra bad
  obtain ⟨y,matchup,_⟩ := Row314CriticalTransfer.exists_link (U:=U) (b:=b)
    ⟨vb,P,inv,below,bad⟩ prices
  obtain ⟨m,cut⟩ := obstruction matchup
  obtain ⟨z,zp,zs,hit⟩ := escape y m matchup cut
  exact (not_le_of_gt zs) (cut.least z zp hit)

#print axioms obstruction
#print axioms price
#print axioms room
#print axioms contact
#print axioms position
#print axioms pay
end CollatzConjecture.Row314JointCut
