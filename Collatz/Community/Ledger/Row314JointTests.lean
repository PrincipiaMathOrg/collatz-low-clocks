import Collatz.Community.Ledger.Row314FiniteWitness
import Collatz.Community.Ledger.Row314FourFortyOne
import Collatz.Community.Ledger.Row314FourTwentyFive
import Collatz.Community.Ledger.Row314SourcePrice

namespace CollatzConjecture.Row314JointTests
open Row314ComparisonExtension (Rule Series Allowed Same Key extend allowed_iff Boundary)
open Row314CriticalTransfer (Inv)
open Row314FiniteWitness (series Complete)
open Row314SparseForward (Four)
open ThreeLowPairRank (Q)

set_option maxRecDepth 60000
set_option maxHeartbeats 24000000

abbrev Filtered := Row314SourcePrice.Tracked

theorem retained {d : ℕ} (h : Filtered d) : TriplingMersenneSupport.S d :=
  (Row314SourcePrice.retains h).2.2

theorem sufficient : Complete Filtered :=
  fun _ inv gates => Row314SourcePrice.tracked.constant inv gates

def test (r : ℕ) : Series :=
  ⟨fun i => 4*(48*i+r)-1,fun i => 64*(48*i+r)-1⟩

def Window (r : ℕ) : Prop :=
  ∀ (P : ℕ → Prop), Inv P → ∀ z, 0<z →
    (∀ i, 48*i+r≤4096*z → (test r).At P i) → (P z ↔ P 1)

theorem first_window : Window 41 := by
  intro P inv z zp early
  apply Row314FourFortyOne.interval inv zp
  intro v _ small sel
  unfold Row314FourFortyOne.Selected at sel
  have e : v=48*(v/48)+41 := by omega
  rw [e]
  exact early _ (by omega)

theorem second_window : Window 25 := by
  intro P inv z zp early
  apply Row314FourTwentyFive.interval inv zp
  intro v _ small sel
  unfold Row314FourTwentyFive.Selected at sel
  have e : v=48*(v/48)+25 := by omega
  rw [e]
  exact early _ (by omega)

variable {R : Rule} {x y d a b r n z : ℕ} {P : ℕ → Prop}

theorem pick (win : Window r) (px : 0<x) (py : 0<y) (apart : ¬Same R x y) :
    ∃! i, Key R x y (test r) i := by
  apply Row314FiniteWitness.unique apart
  intro P ok all
  exact (win _ ok.1 x px (fun i _ => all i)).trans
    (win _ ok.1 y py (fun i _ => all i)).symm

theorem bounds (win : Window r) (inv : Inv P) (gt : 1<z)
    (mem : P z) (least : ∀ v, 0<v → P v → z≤v)
    (early : ∀ i, i < n → (test r).At P i)
    (diff : ¬(test r).At P n) (rp : 0<r) :
    48*n+r≤4096*z ∧ z≤64*(48*n+r)-1 := by
  constructor
  · by_contra h
    have eq := win P inv z (by omega) (fun i low => early i (by omega))
    have := least 1 (by decide) (eq.mp mem)
    omega
  change ¬(P (4*(48*n+r)-1) ↔ P (64*(48*n+r)-1)) at diff
  by_cases hit : P (4*(48*n+r)-1)
  · have := least _ (by omega) hit
    omega
  apply least _ (by omega)
  by_contra no
  exact diff (iff_of_false hit no)

noncomputable def left (R : Rule) (d : ℕ) := extend R (series Filtered) d
noncomputable def mid (R : Rule) (d a : ℕ) := extend (left R d) (test 41) a
noncomputable def total (R : Rule) (d a b : ℕ) := extend (mid R d a) (test 25) b

structure Tests (R : Rule) (x y d a b : ℕ) : Prop where
  filtered : Key R x y (series Filtered) d
  first : Key (left R d) x y (test 41) a
  second : Key (mid R d a) x y (test 25) b

theorem choose (px : 0<x) (py : 0<y) (apart : ¬Same R x y) :
    ∃ d a b, Tests R x y d a b := by
  obtain ⟨d,kd,_⟩ := Row314FiniteWitness.select sufficient px py apart
  obtain ⟨a,ka,_⟩ := pick first_window px py kd.apart
  obtain ⟨b,kb,_⟩ := pick second_window px py ka.apart
  exact ⟨d,a,b,kd,ka,kb⟩

theorem Tests.unique {d' a' b'} (t : Tests R x y d a b) (u : Tests R x y d' a' b') :
    d=d' ∧ a=a' ∧ b=b' := by
  have hd := t.filtered.unique u.filtered
  subst d'
  have ha := t.first.unique u.first
  subst a'
  exact ⟨rfl,rfl,t.second.unique u.second⟩

theorem Tests.member (t : Tests R x y d a b) : Filtered d :=
  Row314FiniteWitness.member t.filtered

theorem Tests.labels (t : Tests R x y d a b) (ok : Allowed (total R d a b) P) :
    Allowed R P ∧ (∀ j, j < d → Filtered j → Q P j) ∧
    (∀ i, i < a → Four P (48*i+41)) ∧ (∀ i, i < b → Four P (48*i+25)) ∧
    ((P x ↔ P y) ↔ Q P d) ∧ ((P x ↔ P y) ↔ Four P (48*a+41)) ∧
    ((P x ↔ P y) ↔ Four P (48*b+25)) := by
  obtain ⟨m,lb⟩ := allowed_iff.mp ok
  obtain ⟨l,la⟩ := allowed_iff.mp m
  obtain ⟨o,ld⟩ := Row314FiniteWitness.before.mp l
  exact ⟨o,ld,la,lb,Row314FiniteWitness.agreement t.filtered l,
    t.first.agreement m,t.second.agreement ok⟩

theorem Tests.prices (t : Tests R x y d a b) (ok : Allowed (total R d a b) P)
    (diff : ¬(P x ↔ P y)) (gt : 1<z) (mem : P z) (least : ∀ v, 0<v → P v → z≤v) :
    48*a+41≤4096*z ∧ z≤64*(48*a+41)-1 ∧
    48*b+25≤4096*z ∧ z≤64*(48*b+25)-1 := by
  obtain ⟨_,_,la,lb,_,eq1,eq2⟩ := t.labels ok
  obtain ⟨up,down⟩ := bounds first_window ok.1 gt mem least (n:=a)
    la (fun h => diff (eq1.mpr h)) (by decide)
  exact ⟨up,down,bounds second_window ok.1 gt mem least (n:=b)
    lb (fun h => diff (eq2.mpr h)) (by decide)⟩

theorem obstruction (px : 0<x) (py : 0<y) (apart : ¬Same R x y) :
    ∃ d a b z, Tests R x y d a b ∧ Boundary (total R d a b) x y z := by
  obtain ⟨d,a,b,t⟩ := choose px py apart
  obtain ⟨z,bound⟩ := Row314ComparisonExtension.boundary px py t.second.apart
  exact ⟨d,a,b,z,t,bound⟩

#print axioms sufficient
#print axioms choose
#print axioms Tests.unique
#print axioms Tests.labels
#print axioms Tests.prices
#print axioms obstruction
end CollatzConjecture.Row314JointTests
