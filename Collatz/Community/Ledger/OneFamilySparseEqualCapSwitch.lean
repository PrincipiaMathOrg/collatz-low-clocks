import Collatz.Community.Ledger.OriginalSparseComponentSeparation

/-! Switching the least opposite input at a tight original Sparse price. -/
namespace CollatzConjecture.OneFamilySparseEqualCapSwitch

open TriplingOneFamilySparseRequests (Q)
open OriginalSparseFirstFailure (Sparse upper)
open OneFamilyChainEndToEnd (V)

abbrev Invariant (P : ℕ → Prop) := ∀ x, P x ↔ P (shortcutStep x)
abbrev Earlier (b : ℕ) (P : ℕ → Prop) := ∀ c, 0 < c → Sparse c → c < b → Q P c

def LeastAt (P : ℕ → Prop) (m : ℕ) : Prop :=
  0 < m ∧ ¬(P m ↔ P 1) ∧ ∀ y, 0 < y → y < m → (P y ↔ P 1)

/-- An inclusive bound that applies separately to every label with this least input. -/
def Cap (m bound : ℕ) : Prop :=
  ∀ P : ℕ → Prop, Invariant P → LeastAt P m →
    ∃ c, 0 < c ∧ Sparse c ∧ c ≤ bound ∧ ¬Q P c

/-- Indistinguishability by all invariant labels which pay the strictly earlier Sparse edges. -/
def Same (b x y : ℕ) : Prop :=
  ∀ P : ℕ → Prop, Invariant P → Earlier b P → (P x ↔ P y)

private theorem reflAt (b x : ℕ) : Same b x x := fun _ _ _ => Iff.rfl
private theorem symmAt {b x y : ℕ} (h : Same b x y) : Same b y x :=
  fun P hp he => (h P hp he).symm
private theorem transAt {b x y z : ℕ} (h : Same b x y) (k : Same b y z) :
    Same b x z := fun P hp he => (h P hp he).trans (k P hp he)

private theorem transport {b x y z : ℕ} (h : Same b y z) :
    Same b x y ↔ Same b x z := ⟨fun k => transAt k h, fun k => transAt k (symmAt h)⟩

theorem indicator (b x : ℕ) : Invariant (Same b x) ∧ Earlier b (Same b x) := by
  constructor
  · intro y
    apply transport
    exact fun P hp _ => hp y
  · intro c cp sc lt
    apply transport
    exact fun P _ he => he c cp sc lt

/-- The sharp all-label threshold is the first budget at which the component of m
meets a smaller positive input. The successor cutoff includes the buyer at u. -/
theorem cap_iff_smaller {m u : ℕ} (one : 1 < m) :
    Cap m u ↔ ∃ y, 0 < y ∧ y < m ∧ Same (u+1) m y := by
  classical
  constructor
  · intro cap
    by_contra none
    have no {y : ℕ} (py : 0 < y) (lt : y < m) : ¬Same (u+1) m y :=
      fun hit => none ⟨y,py,lt,hit⟩
    have root := no (y := 1) (by decide) one
    have least : LeastAt (Same (u+1) m) m :=
      ⟨by omega, fun h => root (h.mp (reflAt (u+1) m)),
        fun _ py lt => iff_of_false (no py lt) root⟩
    obtain ⟨c,pc,sc,le,fail⟩ := cap _ (indicator (u+1) m).1 least
    exact fail ((indicator (u+1) m).2 c pc sc (by omega))
  · rintro ⟨y,py,lt,hit⟩ P hp hm
    by_contra none
    have he : Earlier (u+1) P := by
      intro c pc sc small
      by_contra fail
      exact none ⟨c,pc,sc,by omega,fail⟩
    exact hm.2.1 ((hit P hp he).trans (hm.2.2 y py lt))

private theorem must_fail {P : ℕ → Prop} {m b : ℕ} (cap : Cap m b)
    (hp : Invariant P) (he : Earlier b P) (hm : LeastAt P m) : ¬Q P b := by
  obtain ⟨c, cp, sc, cb, fail⟩ := cap P hp hm
  rcases lt_or_eq_of_le cb with lt | eq
  · exact False.elim (fail (he c cp sc lt))
  · simpa only [eq] using fail

/-- The switched label has the exact original Below and fails at the same buyer.
The last bound follows by colouring the union of the two strict blocks. -/
def Switched (b m o r : ℕ) : Prop :=
  ∃ n, 1 < n ∧ n < m ∧ Same b r n ∧ LeastAt (Same b r) n ∧
    Invariant (Same b r) ∧ Earlier b (Same b r) ∧
    TriplingAgreementBelowWith V (Same b r) b ∧ ¬Q (Same b r) b ∧
    (¬Same b r o ∧ Same b r r) ∧ (∀ u, Cap n u → b + 144 ≤ u)

private theorem oriented {P : ℕ → Prop} {m b o r : ℕ}
    (hp : Invariant P) (he : Earlier b P) (hm : LeastAt P m) (cap : Cap m b)
    (sb : Sparse b) (arms : (o = b ∧ r = upper b) ∨ (o = upper b ∧ r = b))
    (hit : Same b m o) (miss : ¬Same b m r) :
    Same b r 1 ∨ Switched b m o r := by
  classical
  let M := Same b m
  let N := Same b r
  let U := fun x => M x ∨ N x
  have hr : N r := reflAt b r
  have ho : ¬N o := fun h => miss (transAt hit (symmAt h))
  have exclude {y : ℕ} (py : 0 < y) (lt : y < m) : ¬M y :=
    fun h => hm.2.1 ((h P hp he).trans (hm.2.2 y py lt))
  have m1 : ¬M 1 := fun h => hm.2.1 (h P hp he)
  have uinv : Invariant U := fun y => or_congr ((indicator b m).1 y) ((indicator b r).1 y)
  have uearly : Earlier b U := fun c pc sc lt =>
    or_congr ((indicator b m).2 c pc sc lt) ((indicator b r).2 c pc sc lt)
  have paid : Q U b := by
    have uo : U o := Or.inl hit
    have ur : U r := Or.inr hr
    rcases arms with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨fun _ => ur, fun _ => uo⟩
    · exact ⟨fun _ => uo, fun _ => ur⟩
  by_cases root : N 1
  · exact Or.inl root
  right
  have u1 : ¬U 1 := fun h => h.elim m1 root
  have smaller : ∃ y, 0 < y ∧ y < m ∧ N y := by
    by_contra no
    apply must_fail cap uinv uearly _ paid
    refine ⟨hm.1, fun h => u1 (h.mp (Or.inl (reflAt b m))), ?_⟩
    intro y py lt
    exact iff_of_false (fun h => h.elim (exclude py lt) (fun hy => no ⟨y,py,lt,hy⟩)) u1
  let n := Nat.find smaller
  obtain ⟨pn, nm, hn⟩ := Nat.find_spec smaller
  have least {y : ℕ} (py : 0 < y) (lt : y < n) : ¬N y :=
    fun hy => Nat.find_min smaller lt ⟨py,Nat.lt_trans lt nm,hy⟩
  have one : 1 < n := by
    have ne : n ≠ 1 := fun eq => root (eq ▸ hn)
    omega
  have ln : LeastAt N n :=
    ⟨pn, fun h => root (h.mp hn), fun _ py lt => iff_of_false (least py lt) root⟩
  have lu : LeastAt U n :=
    ⟨pn, fun h => u1 (h.mp (Or.inr hn)), fun _ py lt =>
      iff_of_false (fun h => h.elim (exclude py (Nat.lt_trans lt nm)) (least py lt)) u1⟩
  have bad : ¬Q N b := by
    rcases arms with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact fun h => ho (h.mpr hr)
    · exact fun h => ho (h.mp hr)
  refine ⟨n, one, nm, hn, ln, (indicator b r).1, (indicator b r).2,
    OriginalSparseComponentSeparation.below_of_earlier_labels (indicator b r).1 sb
      (indicator b r).2, bad, ⟨ho,hr⟩, ?_⟩
  intro u cu
  obtain ⟨c,pc,sc,cu',failed⟩ := cu U uinv lu
  have bc : b < c := by
    by_contra h
    rcases lt_or_eq_of_le (Nat.le_of_not_gt h) with lt | eq
    · exact failed (uearly c pc sc lt)
    · exact failed (by simpa only [eq] using paid)
  have cbits := TriplingOneFamilySparseRequests.sparse_profile
    (fuel := Nat.size) (rays := TriplingMersenneSupport.paperRequests) sc
  have bbits := TriplingOneFamilySparseRequests.sparse_profile
    (fuel := Nat.size) (rays := TriplingMersenneSupport.paperRequests) sb
  omega

/-- The component of m attaches to the opposite arm's component at b.
Either the opposite arm is already grounded, or its component indicator
gives a new original least pair with reversed orientation and smaller input. -/
theorem arm_reversal {P : ℕ → Prop} {m b : ℕ}
    (hp : Invariant P) (he : Earlier b P) (hm : LeastAt P m)
    (sb : Sparse b) (cap : Cap m b) :
    ∃ o r, ((o = b ∧ r = upper b) ∨ (o = upper b ∧ r = b)) ∧
      Same b m o ∧ ¬Same b m r ∧ (Same b r 1 ∨ Switched b m o r) := by
  classical
  have one : ¬Same b m 1 := fun h => hm.2.1 (h P hp he)
  have hmin : LeastAt (Same b m) m :=
    ⟨hm.1, fun h => one (h.mp (reflAt b m)), fun y py lt =>
      iff_of_false (fun h => hm.2.1 ((h P hp he).trans (hm.2.2 y py lt))) one⟩
  have fail := must_fail cap (indicator b m).1 (indicator b m).2 hmin
  by_cases lo : Same b m b
  · have hi : ¬Same b m (upper b) := fun h => fail ⟨fun _ => h, fun _ => lo⟩
    have a : (b = b ∧ upper b = upper b) ∨ (b = upper b ∧ upper b = b) := Or.inl ⟨rfl,rfl⟩
    exact ⟨b, upper b, a, lo, hi, oriented hp he hm cap sb a lo hi⟩
  · have hi : Same b m (upper b) := by
      by_contra nh
      exact fail (iff_of_false lo nh)
    have a : (upper b = b ∧ b = upper b) ∨ (upper b = upper b ∧ b = b) := Or.inr ⟨rfl,rfl⟩
    exact ⟨upper b, b, a, hi, lo, oriented hp he hm cap sb a hi lo⟩

#print axioms indicator
#print axioms cap_iff_smaller
#print axioms arm_reversal
end CollatzConjecture.OneFamilySparseEqualCapSwitch
