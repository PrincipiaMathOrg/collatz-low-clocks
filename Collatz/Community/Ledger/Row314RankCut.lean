import Collatz.Community.Ledger.Row314MinimumRank
import Collatz.Community.Ledger.Row314PairedFrontier

namespace CollatzConjecture.Row314RankCut
open Row314CriticalTransfer (Inv Active Distinct Valid)
open Row314MinimumRank (Paid paid_iff)
open Row314CriticalOriginal (old original_distinct)
open Row314CommonRank (Below)
open Row314ResidualBuyerRank (rank)
open ThreeLowPairRank (Q)
set_option maxRecDepth 40000
set_option maxHeartbeats 26000000

variable {U V : ℕ → ℕ} {P R : ℕ → Prop} {b c d k j : ℕ}

def Test (U : ℕ → ℕ) (b k : ℕ) (P : ℕ → Prop) : Prop :=
  Inv P ∧ Below U P b ∧ ∀ c, Active U c → c≠b → U c < k → Q P c

theorem shrink (le : j ≤ k) (h : Test U b k P) : Test U b j P :=
  ⟨h.1,h.2.1,fun c a ne lt => h.2.2 c a ne (lt.trans_le le)⟩

def mix (P R : ℕ → Prop) (x : ℕ) : Prop := P x ↔ R x

theorem together (p : Q P d) (r : Q R d) : Q (mix P R) d :=
  iff_congr p r

theorem both (p : ¬Q P d) (r : ¬Q R d) : Q (mix P R) d := by
  unfold Q at *
  unfold mix
  tauto

theorem one_side (p : ¬Q P d) (r : Q R d) : ¬Q (mix P R) d := by
  unfold Q at *
  unfold mix
  tauto

/-- Extend the separating predicate past one more cost. If an active
comparison at that cost fails, toggle its own witness throughout the cut. -/
theorem finite (su : Distinct U) (start : Active U b) (k : ℕ) :
    ∃ P, Test U b k P ∧ ¬Q P b := by
  classical
  induction k with
  | zero =>
    obtain ⟨_,P,inv,l,no⟩ := start
    exact ⟨P,⟨inv,l,fun _ _ _ e => (Nat.not_lt_zero _ e).elim⟩,no⟩
  | succ k ih =>
    obtain ⟨P,t,no⟩ := ih
    by_cases hit : ∃ c, Active U c ∧ c≠b ∧ U c=k ∧ ¬Q P c
    · obtain ⟨c,act,ne,eq,fail⟩ := hit
      have bigger : U b < U c := by
        rcases lt_trichotomy (U b) (U c) with h|h|h
        · exact h
        · exact (ne (su act start h.symm)).elim
        exact (fail (t.2.1 c act.1.1 act.1.2 h)).elim
      have v := start.1
      obtain ⟨R,inv,low,bad⟩ := act.2
      refine ⟨mix P R,⟨fun x => iff_congr (t.1 x) (inv x),?_,?_⟩,
        one_side no (low b v.1 v.2 bigger)⟩
      · intro x p u lt
        exact together (t.2.1 x p u lt) (low x p u (lt.trans bigger))
      intro x ax nx h
      rcases (Nat.lt_succ_iff.mp h).eq_or_lt with same|less
      · have e : x=c := su ax act (same.trans eq.symm)
        rw [e]
        exact both fail bad
      exact together (t.2.2 x ax nx less) (low x ax.1.1 ax.1.2 (less.trans_eq eq.symm))
    refine ⟨P,⟨t.1,t.2.1,?_⟩,no⟩
    intro c act ne h
    rcases (Nat.lt_succ_iff.mp h).eq_or_lt with same|less
    · by_contra fail
      exact hit ⟨c,act,ne,same,fail⟩
    exact t.2.2 c act ne less

/-- Agreement with b follows from some finite initial interval.
A different finite bound may witness each new vertex. -/
def Side (U : ℕ → ℕ) (b y : ℕ) : Prop :=
  ∃ k, ∀ P, Test U b k P → (P b ↔ P y)

theorem transport {x y : ℕ} (k : ℕ)
    (e : ∀ P, Test U b k P → (P x ↔ P y)) :
    Side U b x ↔ Side U b y := by
  constructor
  · rintro ⟨j,h⟩
    exact ⟨max j k,fun P t => (h P (shrink (le_max_left j k) t)).trans
      (e P (shrink (le_max_right j k) t))⟩
  rintro ⟨j,h⟩
  exact ⟨max j k,fun P t => (h P (shrink (le_max_left j k) t)).trans
    (e P (shrink (le_max_right j k) t)).symm⟩

theorem invariant (U : ℕ → ℕ) (b : ℕ) : Inv (Side U b) :=
  fun x => transport 0 (fun _ t => t.1 x)

theorem below (U : ℕ → ℕ) (b : ℕ) : Below U (Side U b) b :=
  fun d p u l => transport 0 (fun _ t => t.2.1 d p u l)

theorem outside (a : Active U c) (ne : c≠b) : Q (Side U b) c :=
  transport (U c+1) (fun _ t => t.2.2 c a ne (Nat.lt_succ_self _))

theorem separated (su : Distinct U) (a : Active U b) : ¬Q (Side U b) b := by
  intro h
  have base : Side U b b := ⟨0,fun _ _ => Iff.rfl⟩
  obtain ⟨k,cut⟩ := h.mp base
  obtain ⟨P,t,no⟩ := finite su a k
  exact no (cut P t)

/-- No assumptions on V. The first disagreement on this particular cut
was paid in U and costs no more than the replaced comparison in V. -/
theorem replacement (su : Distinct U) (a : Active U b) (paid : Paid V b) :
    ∃ c, Active V c ∧ Paid U c ∧ U b ≤ U c ∧ V c ≤ V b ∧ ¬Q (Side U b) c := by
  classical
  have existsK : ∃ k, ∃ c, Valid c ∧ V c=k ∧ ¬Q (Side U b) c :=
    ⟨V b,b,a.1,rfl,separated su a⟩
  obtain ⟨c,v,eq,no⟩ := Nat.find_spec existsK
  have low : Below V (Side U b) c := by
    intro d p u l
    by_contra bad
    exact Nat.find_min existsK (l.trans_eq eq) ⟨d,⟨p,u⟩,rfl,bad⟩
  have move : Active V c := ⟨v,Side U b,invariant U b,low,no⟩
  have ne : c≠b := by
    intro e
    subst c
    exact (paid_iff a.1).mp paid move
  have orig : Paid U c := (paid_iff v).mpr (fun active => no (outside active ne))
  have l : U b ≤ U c := le_of_not_gt (fun h => no (below U b c v.1 v.2 h))
  have r : V c ≤ V b := le_of_not_gt (fun h => separated su a (low b a.1.1 a.1.2 h))
  exact ⟨c,move,orig,l,r,no⟩

def Preserves (U V : ℕ → ℕ) : Prop := ∀ c, Valid c → Paid U c → Paid V c

theorem rigid (su : Distinct U) (keep : Preserves U V) (v : Valid b) :
    Paid U b ↔ Paid V b := by
  refine ⟨keep b v,fun pay => (paid_iff v).mpr ?_⟩
  intro a
  obtain ⟨c,fresh,prior,_⟩ := replacement su a pay
  exact (paid_iff fresh.1).mp (keep c fresh.1 prior) fresh

theorem head (v : Valid b) : Paid old b ↔ Paid rank b := by
  rw [paid_iff v,paid_iff v,Row314CriticalHead.active_iff]

theorem current (keep : Preserves rank V) (v : Valid b) : Paid rank b ↔ Paid V b := by
  have prior : Preserves old V := fun c vc paid => keep c vc ((head vc).mp paid)
  exact (head v).symm.trans (rigid original_distinct prior v)

theorem new_caller (a : Active rank b) (pay : Paid V b) :
    ∃ c, Active V c ∧ Paid rank c ∧ old b ≤ old c ∧ V c ≤ V b := by
  obtain ⟨c,fresh,prior,l,r,_⟩ :=
    replacement original_distinct ((Row314CriticalHead.active_iff b).mpr a) pay
  exact ⟨c,fresh,(head fresh.1).mp prior,l,r⟩

#print axioms finite
#print axioms invariant
#print axioms below
#print axioms outside
#print axioms separated
#print axioms replacement
#print axioms rigid
#print axioms head
#print axioms current
#print axioms new_caller
end CollatzConjecture.Row314RankCut
