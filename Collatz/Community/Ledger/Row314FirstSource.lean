import Collatz.Community.Ledger.Row314SourceContact

/-! First source prices for a filtered incidence relation. This builds on
the least live source suggestion in n-885bab7986. Ties at one source are
resolved by the physical parent. All other positive gates are priced too. -/
namespace CollatzConjecture.Row314FirstSource
open Row314SourceContact (Contact Minimum)
open Row314CriticalTransfer (Valid Inv Active Distinct)
open Row314CommonRank (Below)
open OneFamilyRetainedSource (Keep ForwardPaid iterate_unit)
open OneFamilyChainEndToEnd (label_iterate reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)

set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

abbrev Table := ℕ → ℕ → Prop

structure Book (R : Table) (K : ℕ) : Prop where
  positive : 0<K
  bounds : ∀ ⦃n c⦄, R n c → 0<c ∧ c%144=10 ∧ c < K*n
  request : ∀ ⦃P : ℕ → Prop⦄, Inv P → ∀ ⦃n⦄, Minimum P n →
    ∃ c, R n c ∧ ¬Q P c

def Listed (R : Table) (c : ℕ) : Prop := ∃ n, R n c

noncomputable def level (R : Table) (c : ℕ) : ℕ := by
  classical
  exact if h : ∃ n, R n c then Nat.find h else 9*c

noncomputable def rank (R : Table) (K c : ℕ) : ℕ := K*level R c*level R c+c

variable {R T : Table} {P : ℕ → Prop} {K c d n x y : ℕ}

theorem issued (s : Listed R c) : R (level R c) c := by
  classical
  unfold level
  rw [dif_pos (show ∃ n, R n c from s)]
  exact Nat.find_spec (show ∃ n, R n c from s)

theorem least (h : R n c) : level R c≤n := by
  classical
  have ex : ∃ m, R m c := ⟨n,h⟩
  unfold level
  rw [dif_pos ex]
  exact Nat.find_min' ex h

theorem monotone (sub : ∀ ⦃z b⦄, T z b → R z b) (hit : Listed T c) :
    level R c≤level T c := least (sub (issued hit))

theorem off (s : ¬Listed R c) : level R c=9*c := by
  classical
  unfold level
  rw [dif_neg (show ¬∃ n, R n c from s)]

theorem Book.valid (v : Book R K) (s : Listed R c) : Valid c := by
  obtain ⟨p,row,_⟩ := v.bounds (issued s)
  exact ⟨p,by omega⟩

theorem Book.earlier (v : Book R K) (s : Listed R c) (lt : level R c < level R d) :
    rank R K c < rank R K d := by
  have bound := (v.bounds (issued s)).2.2
  unfold rank
  calc K*level R c*level R c+c < K*level R c*level R c+K*level R c :=
         by omega
       _ = K*level R c*(level R c+1) := by ring
       _ ≤ K*level R d*level R d := Nat.mul_le_mul (Nat.mul_le_mul_left K lt.le) lt
       _ ≤ K*level R d*level R d+d := Nat.le_add_right _ _

theorem Book.interval (v : Book R K) (inv : Inv P) (low : Below (rank R K) P c)
    (p : 0<n) (k : Keep n) (lt : n < level R c) : P n ↔ P 1 := by
  by_contra bad
  obtain ⟨m,le,h⟩ := Row314SourceContact.minimum bad p k
  obtain ⟨e,call,no⟩ := v.request inv h
  have s : Listed R e := ⟨m,call⟩
  obtain ⟨ep,adm⟩ := v.valid s
  exact no (low e ep adm (v.earlier s (((least call).trans le).trans_lt lt)))

theorem Book.outside (v : Book R K) (inv : Inv P) (valid : Valid c)
    (absent : ¬Listed R c) (low : Below (rank R K) P c) : Q P c := by
  by_contra bad
  obtain ⟨m,le,h⟩ := Row314SourceContact.two_arms bad valid.1 valid.2
  have pos := valid.1
  exact h.differs (v.interval inv low h.positive h.kept (by rw [off absent]; omega))

/-- Two retained contacts in the paid interval. The arms may take
different numbers of steps. -/
def Paid (R : Table) (c : ℕ) : Prop :=
  ∃ x y : ℕ, 0<x ∧ Keep x ∧ x < level R c ∧ 0<y ∧ Keep y ∧ y < level R c ∧
    ∀ (P : ℕ → Prop), Inv P → (P c ↔ P x) ∧ (P (9*c-1) ↔ P y)

theorem Paid.transport (h : Paid R c) (sub : ∀ ⦃z b⦄, T z b → R z b)
    (s : Listed T c) : Paid T c := by
  obtain ⟨a,b,ap,ak,al,bp,bk,bl,lab⟩ := h
  have le := monotone sub s
  exact ⟨a,b,ap,ak,al.trans_le le,bp,bk,bl.trans_le le,lab⟩

theorem Book.pay (v : Book R K) (inv : Inv P) (low : Below (rank R K) P c)
    (h : Paid R c) : Q P c := by
  obtain ⟨a,b,ap,ak,al,bp,bk,bl,lab⟩ := h
  obtain ⟨l,r⟩ := lab P inv
  exact (l.trans (v.interval inv low ap ak al)).trans (r.trans (v.interval inv low bp bk bl)).symm

theorem Book.forward (v : Book R K) (s : Listed R c)
    (f : ∃ i j : ℕ, 0<shortcutStep^[i] c ∧ K*shortcutStep^[i] c≤c ∧
      0<shortcutStep^[j] (9*c-1) ∧ K*shortcutStep^[j] (9*c-1)≤c) : Paid R c := by
  obtain ⟨i,j,lp,lb,rp,rb⟩ := f
  obtain ⟨_,row,bound⟩ := v.bounds (issued s)
  have before {x : ℕ} (h : K*x≤c) : x < level R c :=
    lt_of_not_ge (fun le => (not_le_of_gt bound) ((Nat.mul_le_mul_left K le).trans h))
  refine ⟨shortcutStep^[i] c,shortcutStep^[j] (9*c-1),lp,
    .inr (.inl (iterate_unit (by omega) i)),before lb,
    rp,.inr (.inl (iterate_unit (by omega) j)),before rb,?_⟩
  exact fun _ p => ⟨label_iterate p i c,label_iterate p j (9*c-1)⟩

theorem Book.active (v : Book R K) (a : Active (rank R K) c) :
    Listed R c ∧ ¬Paid R c := by
  obtain ⟨valid,P,inv,low,no⟩ := a
  have yes : Listed R c := by
    by_contra absent
    exact no (v.outside inv valid absent low)
  exact ⟨yes,fun h => no (v.pay inv low h)⟩

theorem Book.distinct (v : Book R K) : Distinct (rank R K) := by
  intro c d x y eq
  rcases lt_trichotomy (level R c) (level R d) with h|h|h
  · exact (ne_of_lt (v.earlier (v.active x).1 h) eq).elim
  · unfold rank at eq
    rw [h] at eq
    exact Nat.add_left_cancel eq
  exact (ne_of_lt (v.earlier (v.active y).1 h) eq.symm).elim

def Remaining (R : Table) (K : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ c, Listed R c → ¬Paid R c → Below (rank R K) P c → Q P c

theorem Book.all (v : Book R K) (inv : Inv P) (solve : Remaining R K P) :
    ∀ c, Valid c → Q P c := by
  have all (k : ℕ) : ∀ c, Valid c → rank R K c=k → Q P c := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro c valid eq
      have low : Below (rank R K) P c := fun d p a lt => ih _ (lt.trans_eq eq) d ⟨p,a⟩ rfl
      by_contra bad
      obtain ⟨s,offpaid⟩ := v.active ⟨valid,P,inv,low,bad⟩
      exact bad (solve c s offpaid low)
  exact fun c h => all _ c h rfl

theorem Book.open_steps_iff (v : Book R K) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining R K ReachesOne := by
  constructor
  · intro done c s _ _
    have pos := (v.valid s).1
    have all := collatz_of_open_steps done.1 done.2
    exact iff_of_true (all _ pos) (all (9*c-1) (by omega))
  intro solve
  have inv := reachesOne_shortcut_invariant
  have ok := v.all inv solve
  apply open_steps_of_collatz
  intro z zp
  have retained (y : ℕ) (yp : 0<y) (ky : Keep y) : ReachesOne y := by
    by_contra miss
    have one : ReachesOne 1 := ⟨0,rfl⟩
    obtain ⟨m,_,h⟩ := Row314SourceContact.minimum (P:=ReachesOne)
      (fun eq => miss (eq.mpr one)) yp ky
    obtain ⟨d,s,bad⟩ := v.request inv h
    exact bad (ok _ (v.valid ⟨m,s⟩))
  by_cases keep : Keep z
  · exact retained _ zp keep
  have odd : z%2=1 := by
    by_contra no
    exact keep (.inl (by omega))
  have eq := inv z
  rw [OneFamilyRetainedSource.step_odd odd] at eq
  exact eq.mpr (retained _ (by omega) (.inr (.inl (by omega))))

#print axioms Book.interval
#print axioms Book.outside
#print axioms Paid.transport
#print axioms Book.forward
#print axioms Book.distinct
#print axioms Book.open_steps_iff
end CollatzConjecture.Row314FirstSource
