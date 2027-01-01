import Collatz.Community.Ledger.Row314PathBuyer
import Collatz.Community.Ledger.Row314MinimumRank
import Collatz.Community.Ledger.Row314PartialRequests

namespace CollatzConjecture.Row314PathJoint

open Row314CriticalOriginal (old L lp original_buyer original_distinct two_original)
open Row314CriticalTransfer (Link Active Distinct Inv Valid)
open Row314MinimumRank (price winner Paid)
open Row314PathRank (rank level mark Best Rim allowed)
open Row314PathBuyer (Fits fit29 fit40)
open Row314CommonRank (Below parent)
open Row314FilteredPairs (Filtered)
open Row314Ray29Transfer (B)
open Row314Ray40Price (buyer)
open Row314UnitContacts (price29)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)
set_option maxRecDepth 78000
set_option maxHeartbeats 72000000
set_option exponentiation.threshold 8192

def face (U : ℕ → ℕ) (b : ℕ) := mark (100*U b)
noncomputable abbrev cost (U : ℕ → ℕ) (M : ℕ) := price (face U) rank (M*M)

variable {U : ℕ → ℕ} {M b d c x y g t : ℕ} {P : ℕ → Prop}

theorem rise (h : x < y) : mark x < mark y :=
  lt_of_le_of_lt (by omega) (Row314PathRank.spacing h)

theorem earlier : face U x < face U y ↔ U x < U y := by
  constructor
  · intro l
    by_contra! no
    rcases no.eq_or_lt with e|e
    · unfold face at l
      rw [e] at l
      exact (lt_irrefl _) l
    exact (not_le_of_gt l) (rise (Nat.mul_lt_mul_of_pos_left e (by decide : 0 < (100:ℕ)))).le
  intro l
  exact rise (Nat.mul_lt_mul_of_pos_left l (by decide : 0 < (100:ℕ)))

theorem wallet : Below (face U) P b ↔ Below U P b :=
  ⟨fun l c p u a => l _ p u (earlier.mpr a),fun l c p u a => l _ p u (earlier.mp a)⟩

theorem actual (a : Active (face U) b) : Active U b := by
  obtain ⟨v,F,inv,l,no⟩ := a
  exact ⟨v,F,inv,wallet.mp l,no⟩

theorem sep (s : Distinct U) : Distinct (face U) := by
  intro x y a b e
  apply s (actual a) (actual b)
  exact le_antisymm (le_of_not_gt (fun h => (ne_of_lt (earlier.mpr h)) e.symm))
    (le_of_not_gt (fun h => (ne_of_lt (earlier.mpr h)) e))

theorem unscale (q : Link (face U) b rank d) : Link U b rank d := by
  obtain ⟨F,inv,l,r,bad⟩ := q.separated
  refine ⟨q.first,q.second,⟨F,inv,wallet.mp l,r,bad⟩,?_⟩
  rcases q.matchArms with ⟨a,h⟩|⟨a,h⟩
  · exact .inl ⟨fun _ v x y => a _ v (wallet.mpr x) y,fun _ v x y => h _ v (wallet.mpr x) y⟩
  exact .inr ⟨fun _ v x y => a _ v (wallet.mpr x) y,fun _ v x y => h _ v (wallet.mpr x) y⟩

theorem distinct (s : Distinct U) (mp : 0 < M) : Distinct (cost U M) :=
  Row314MinimumRank.distinct (sep s) Row314PathRank.distinct (Nat.mul_pos mp mp)

theorem replay (mp : 0 < M) (v : Valid b) (r : b%72=10) (inv : Inv P)
    (known : Below U P b → Q P b) (low : Below (cost U M) P b) : Q P b := by
  apply Row314MinimumRank.replay (U:=face U) (V:=rank)
    (Nat.mul_pos mp mp) (fun l => known (wallet.mp l)) _ low
  intro l
  by_contra no
  exact (allowed ⟨v,P,inv,l,no⟩).1 r

theorem replay_head (mp : 0 < M) (h : ℕ) (inv : Inv P)
    (known : Below Row314ResidualBuyerRank.rank P (parent h) → Q P (parent h))
    (low : Below (cost old M) P (parent h)) : Q P (parent h) :=
  replay (U:=old) (b:=parent h) mp ⟨by unfold parent; omega,by unfold parent; omega⟩
    (by unfold parent; omega) inv ((Row314CriticalHead.step inv _).mpr known) low

theorem replay_common (mp : 0 < M) (v : Valid b) (r : b%72=10)
    (known : Row314CommonSparse.Paid b) : Paid (cost Row314CommonSparse.cost M) b :=
  fun P inv => replay mp v r inv (known P inv)

theorem margin (mp : 0 < M) (h : M*(level d+2) ≤ 100*U b) :
    M*M*rank d < face U b := by
  have r : rank d < (level d+2)*(level d+2) :=
    (Row314PathRank.range d).2.trans_lt (Row314PathRank.spacing (Nat.lt_succ_self _))
  have e := Nat.mul_lt_mul_of_pos_left r (Nat.mul_pos mp mp)
  calc
    _ < M*M*((level d+2)*(level d+2)) := e
    _ = (M*(level d+2))*(M*(level d+2)) := by ring
    _ ≤ (100*U b+1)*(100*U b+1) :=
      Nat.mul_le_mul (h.trans (Nat.le_succ _)) (h.trans (Nat.le_succ _))

theorem necessary (h : M*M*rank d < face U b) : M*(level d+1) ≤ 100*U b := by
  by_contra! no
  have e := Nat.mul_le_mul no no
  apply (not_le_of_gt h)
  calc
    face U b ≤ (M*(level d+1))*(M*(level d+1)) := e
    _ = M*M*mark (level d) := by unfold mark; ring
    _ ≤ M*M*rank d := Nat.mul_le_mul_left _ (Row314PathRank.range d).1

theorem purchase (su : Distinct U) (mp : 0 < M) (r : b%72=10) (v : Valid b)
    (w : Fits b g) (prev : ∀ F, Below U F b → Below old F b)
    (f : 0 < t) (p : M ≤ t*g) (bill : t*b ≤ U b) : Paid (cost U M) b := by
  apply (Row314MinimumRank.paid_iff v).mpr
  intro a
  obtain ⟨x,d,l,e⟩ := (Row314MinimumRank.active_iff (sep su) Row314PathRank.distinct
    (Nat.mul_pos mp mp)).mp a
  unfold winner at e
  split at e
  next ge =>
    subst x
    obtain ⟨F,inv,low,q,bad⟩ := l.separated
    have limit := Row314PathBuyer.bound w inv (prev F (wallet.mp low)) q bad
    apply (not_lt_of_ge ge)
    apply margin mp
    calc
      _ ≤ t*g*(level d+2) := Nat.mul_le_mul_right _ p
      _ = t*(g*(level d+2)) := mul_assoc ..
      _ ≤ t*(100*b) := Nat.mul_le_mul_left _ limit
      _ = 100*(t*b) := by ring
      _ ≤ 100*U b := Nat.mul_le_mul_left _ bill
  next =>
    subst d
    exact (allowed l.flip.active).1 r

theorem ordinary (w : Fits b g) (r : b%144=82) (v : Valid b) (e : old b=L*b)
    (le : 75 ≤ g) : Paid (cost old (L*75)) b :=
  purchase original_distinct (Nat.mul_pos lp (by decide)) (by omega) v w (fun _ h => h)
    lp (Nat.mul_le_mul_left _ le) e.symm.le

theorem common (w : Fits b g) (r : b%144=82) (v : Valid b) (e : old b=L*b)
    (le : 75 ≤ g) : Paid (cost Row314CommonSparse.cost (1729*L*75)) b := by
  have p := Row314CommonSparse.protected_at (b:=b) (by omega)
  have a : 0 < 1729*L := Nat.mul_pos (by decide) lp
  refine purchase Row314CommonSparse.distinct (Nat.mul_pos a (by decide)) (by omega) v w
    (fun _ h => Row314CommonSparse.earlier p h) a (Nat.mul_le_mul_left _ le) ?_
  rw [p,e,mul_assoc]

theorem original29 (i : ℕ) : Paid (cost old (L*75)) (B i) :=
  ordinary (fit29 i) (by unfold B; omega) ⟨by unfold B; omega,by unfold B; omega⟩
    (price29 i) le_rfl

theorem original40 (i : ℕ) : Paid (cost old (L*75)) (buyer i) :=
  ordinary (fit40 i) (by unfold buyer; omega) ⟨by unfold buyer; omega,by unfold buyer; omega⟩
    (original_buyer i) (by decide)

theorem sparse29 (i : ℕ) : Paid (cost Row314CommonSparse.cost (1729*L*75)) (B i) :=
  common (fit29 i) (by unfold B; omega) ⟨by unfold B; omega,by unfold B; omega⟩
    (price29 i) le_rfl

theorem sparse40 (i : ℕ) : Paid (cost Row314CommonSparse.cost (1729*L*75)) (buyer i) :=
  common (fit40 i) (by unfold buyer; omega) ⟨by unfold buyer; omega,by unfold buyer; omega⟩
    (original_buyer i) (by decide)

def Shift (U : ℕ → ℕ) (M d : ℕ) :=
  ∃ b, Link U b rank d ∧ M*M*rank d < face U b ∧
    Link (face U) b (cost U M) d ∧ Link (cost U M) d rank d

theorem shifted (s : Distinct U) (mp : 0 < M) (w : Link (face U) b (cost U M) d)
    (pay : Paid (cost U M) b) : Link U b rank d ∧ Shift U M d := by
  obtain ⟨y,l,_⟩ := Row314CriticalTransfer.exists_link w.active Row314PathRank.distinct
  rcases lt_or_ge (M*M*rank y) (face U b) with lt|ge
  · obtain ⟨_,f,g⟩ := Row314MinimumRank.move (Nat.mul_pos mp mp) l lt
    have eq := w.unique f (distinct s mp)
    subst y
    exact ⟨unscale l,b,unscale l,lt,w,g⟩
  exact ((Row314MinimumRank.paid_iff w.first).mp pay
    (Row314MinimumRank.keep l ge).2.2.active).elim

theorem shift29 {i : ℕ} (w : Link (face old) (B i) (cost old (L*75)) d) :
    Shift old (L*75) d ∧ 75*d < B i := by
  have h := shifted original_distinct (Nat.mul_pos lp (by decide : 0 < (75:ℕ))) w (original29 i)
  exact ⟨h.2,(Row314PathBuyer.bound29 h.1).2⟩

theorem shift40 {i : ℕ} (w : Link (face old) (buyer i) (cost old (L*75)) d) :
    Shift old (L*75) d ∧ 1024*d < buyer i := by
  have h := shifted original_distinct (Nat.mul_pos lp (by decide : 0 < (75:ℕ))) w (original40 i)
  exact ⟨h.2,(Row314PathBuyer.bound40 h.1).2⟩

def Family (b : ℕ) := (∃ i, b=B i) ∨ (∃ i, b=buyer i)

def Due (U : ℕ → ℕ) (M : ℕ) (G : ℕ → Prop) (d : ℕ) : Prop :=
  (G d ∧ ¬Family d) ∨
    (Rim d ∧ (∃ x, Best x d) ∧ ∃ b, G b ∧ Link U b rank d ∧ M*d < U b ∧
       Link (cost U M) d rank d)

theorem small (mp : 0 < M) (q : Link (face U) b rank d)
    (h : M*M*rank d < face U b) : M*d < U b := by
  have n := necessary h
  have k := (allowed q.flip.active).2
  have lt := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le k) mp
  rw [mul_left_comm M 100] at lt
  change 100*(M*d) < M*(level d+1) at lt
  omega

variable {G : ℕ → Prop}
theorem needed (s : Distinct U) (mp : 0 < M) (priorG : ∀ ⦃x⦄, Active U x → G x)
    (pay : ∀ ⦃x⦄, Family x → Paid (cost U M) x)
    (a : Active (cost U M) d) (low : Below (cost U M) ReachesOne d) : Due U M G d := by
  have z := Nat.mul_pos mp mp
  obtain ⟨x,y,q,e⟩ := (Row314MinimumRank.active_iff (sep s) Row314PathRank.distinct z).mp a
  unfold winner at e
  split at e
  next =>
    subst d
    exact .inl ⟨priorG (actual q.active),fun f => (Row314MinimumRank.paid_iff q.first).mp (pay f) a⟩
  next h =>
    subst d
    have l := lt_of_not_ge h
    have m := Row314MinimumRank.move z q l
    have k := Row314MinimumRank.scaled z m.1 low
    exact .inr ⟨Row314PathRank.active_rim q.flip.active k,
      (Row314PathRank.exact_cases _).mp q.flip.active,x,priorG (actual q.active),
      unscale q,small mp q l,m.2.2⟩

def Remaining (U : ℕ → ℕ) (M : ℕ) (G : ℕ → Prop) :=
  ∀ d, Valid d → Due U M G d → Below (cost U M) ReachesOne d → Q ReachesOne d

theorem criterion (s : Distinct U) (mp : 0 < M)
    (priorG : ∀ ⦃x⦄, Active U x → G x)
    (pay : ∀ ⦃x⦄, Family x → Paid (cost U M) x) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining U M G := by
  constructor
  · intro done d v _ _
    have ok := collatz_of_open_steps done.1 done.2
    have p := v.1
    exact iff_of_true (ok _ p) (ok (9*d-1) (by omega))
  intro solve
  have gates (k : ℕ) : ∀ d, Valid d → cost U M d=k → Q ReachesOne d := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro d v eq
      have low : Below (cost U M) ReachesOne d :=
        fun c p u lt => ih _ (lt.trans_eq eq) c ⟨p,u⟩ rfl
      by_contra no
      have a : Active (cost U M) d := ⟨v,ReachesOne,reachesOne_shortcut_invariant,low,no⟩
      exact no (solve d v (needed s mp priorG pay a low) low)
  apply Row314FilteredPairs.open_steps_iff.mpr
  intro h _ _
  exact gates _ (parent h) ⟨by unfold parent; omega,by unfold parent; omega⟩ rfl

theorem original_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Remaining old (L*75) Row314CommonSparse.Guarded := by
  apply criterion original_distinct (Nat.mul_pos lp (by decide)) (fun _ a => Row314CommonSparse.guarded a)
  rintro x (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact original29 i
  exact original40 i

theorem sparse_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Remaining Row314CommonSparse.cost (1729*L*75) Row314CommonSparse.Needed := by
  apply criterion Row314CommonSparse.distinct (Nat.mul_pos (Nat.mul_pos (by decide) lp) (by decide))
    (fun _ a => Row314CommonSparse.needed a)
  rintro x (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact sparse29 i
  exact sparse40 i

theorem original_bound (l : Link old b rank d) (lt : L*75*d < old b) : 75*d < b := by
  have le : old b ≤ L*b := by
    obtain ⟨_,h|h⟩ := two_original l.active
    · exact h.trans_le (Nat.le_mul_of_pos_left _ lp)
    exact h.le
  rw [mul_assoc] at lt
  exact lt_of_not_ge (fun h => (not_le_of_gt (lt.trans_le le)) (Nat.mul_le_mul_left L h))

#print axioms wallet
#print axioms unscale
#print axioms distinct
#print axioms replay_head
#print axioms replay_common
#print axioms purchase
#print axioms original29
#print axioms original40
#print axioms sparse29
#print axioms sparse40
#print axioms shifted
#print axioms shift29
#print axioms shift40
#print axioms needed
#print axioms original_iff
#print axioms sparse_iff
#print axioms original_bound
end CollatzConjecture.Row314PathJoint
