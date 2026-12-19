import Collatz.Ledger.PowerMidpointRecord

/-!
# One representative per unsupported component of a finite price layer

A physical contact may be used in either direction. Direct checks and
contacts to strictly earlier prices support an entire connected component.
The horizon counts odd departures, independently on the two arms.
-/
namespace CollatzConjecture.PowerMidpointTransfer
open PowerMidpointRecord (Within Ready Test)
open PowerMidpointDepth (depth)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 56000000
set_option maxRecDepth 45000

variable {h k l i j n t a b : ℕ}

def mid (i : ℕ) := 2*i+1
def Join (h i j : ℕ) :=
  ∃ s t, shortcutOddCount s (mid i) ≤ h ∧ shortcutOddCount t (mid j) ≤ h ∧
    shortcutStep^[s] (mid i) = shortcutStep^[t] (mid j)
def Offer (h k i : ℕ) :=
  Within (k+h) (mid i) ∨ ∃ l < k, ∃ j, Test l j ∧ Join h i j
inductive Path (h k : ℕ) : ℕ → ℕ → Prop where
  | start {i : ℕ} : Test k i → Path h k i i
  | step {i j v : ℕ} : Path h k i j → Test k v → Join h j v → Path h k i v

def Left (h k i : ℕ) :=
  Test k i ∧ ∀ j, Path h k i j → i ≤ j ∧ ¬Offer h k j

theorem clock (p : Test k i) (s : shortcutOddCount t (mid i) ≤ h) :
    t ≤ depth k + 1 + 2*h := by
  have r:=shortcut_height_mul_two_pow_le_start_mul_four_pow_oddCount (mid i) t
  have q : mid i ≤ 2^(depth k+1) := by
    have:=PowerMidpointRecord.size p.1.1
    rw [pow_succ]
    unfold mid
    omega
  have w : 0 < shortcutStep^[t] (mid i) := by
    have x:=shortcutSlope_mul_le_shortcutIterate t (mid i)
    have y : 0 < shortcutSlope t (mid i)*mid i :=
      Nat.mul_pos (shortcutSlope_pos _ _) (by unfold mid;omega)
    exact Nat.pos_of_mul_pos_left (y.trans_le x)
  have u : 2^t ≤ 2^(depth k+1+2*h) := by
    rw [pow_add,pow_mul]
    exact (Nat.le_mul_of_pos_left _ w).trans (r.trans
      (Nat.mul_le_mul q (Nat.pow_le_pow_right (by decide) s)))
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp u

theorem labels (n t : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep^[t] n) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (invariant _)

theorem Join.labels_eq (c : Join h i j) : ReachesOne (mid i) ↔ ReachesOne (mid j) := by
  obtain ⟨s,t,_,_,p⟩:=c
  rw [labels (mid i) s,labels (mid j) t,p]

theorem Join.flip (c : Join h i j) : Join h j i := by
  obtain ⟨s,t,p,q,e⟩:=c
  exact ⟨t,s,q,p,e.symm⟩

theorem Path.ends (p : Path h k i j) : Test k i ∧ Test k j := by
  induction p with
  | start x => exact ⟨x,x⟩
  | step _ r _ ih => exact ⟨ih.1,r⟩

theorem Path.trans (p : Path h k i j) (q : Path h k j n) : Path h k i n := by
  induction q with
  | start => exact p
  | step _ r c ih => exact .step ih r c

theorem Path.flip (p : Path h k i j) : Path h k j i := by
  induction p with
  | start x => exact .start x
  | step a r c ih => exact (Path.step (.start r) a.ends.2 c.flip).trans ih

theorem Path.labels_eq (p : Path h k i j) : ReachesOne (mid i) ↔ ReachesOne (mid j) := by
  induction p with
  | start => rfl
  | step _ _ c ih => exact ih.trans c.labels_eq

theorem unique (p : Left h k i) (q : Left h k j) (w : Path h k i j) : i=j :=
  le_antisymm (p.2 _ w).1 (q.2 _ w.flip).1

theorem finite (h k : ℕ) : Set.Finite {i | Left h k i} :=
  (PowerMidpointRecord.finite k).subset (fun _ u => u.1)

theorem choose (h : ℕ) (p : Test k i) :
    (∃ j, Path h k i j ∧ Offer h k j) ∨ (∃ j, Path h k i j ∧ Left h k j) := by
  classical
  by_cases s : ∃ j, Path h k i j ∧ Offer h k j
  · exact .inl s
  have e : ∃ j, Path h k i j := ⟨i,.start p⟩
  have a:=Nat.find_spec e
  refine .inr ⟨Nat.find e,a,a.ends.2,?_⟩
  intro j r
  exact ⟨Nat.find_min' e (a.trans r),fun g => s ⟨j,a.trans r,g⟩⟩

theorem solve (p : Test k i)
    (prior : ∀ l < k, ∀ j, Test l j → ReachesOne (mid j))
    (left : ∀ j, Left h k j → ReachesOne (mid j)) : ReachesOne (mid i) := by
  rcases choose h p with ⟨j,c,a|⟨l,b,u,w,s⟩⟩|⟨j,c,a⟩
  · exact c.labels_eq.mpr a.valid
  · exact c.labels_eq.mpr (s.labels_eq.mpr (prior l b u w))
  exact c.labels_eq.mpr (left j a)

theorem open_steps_iff (H : ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ k i, Left (H k) k i → ReachesOne (mid i) := by
  constructor
  · exact fun g _ _ _ => collatz_of_open_steps g.1 g.2 _ (by unfold mid;omega)
  intro f
  apply PowerMidpointRecord.open_steps_iff.mpr
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih => exact fun _ p => solve p ih (f k)

theorem forced (H : ℕ → ℕ) (bad : ¬(NoNontrivialCycle ∧ NoDivergentOrbit)) :
    ∃ k i, Left (H k) k i ∧ ¬ReachesOne (mid i) ∧
      ∀ l < k, ∀ j, Test l j → ReachesOne (mid j) := by
  classical
  have f : ∃ k i, Test k i ∧ ¬ReachesOne (mid i) := by
    obtain ⟨k,i,t,g,_⟩:=PowerMidpointRecord.forced bad
    exact ⟨k,i,t,g⟩
  let k:=Nat.find f
  obtain ⟨i,p,c⟩:=Nat.find_spec f
  have prior : ∀ l < k, ∀ j, Test l j → ReachesOne (mid j) := by
    intro l b j w
    by_contra a
    exact Nat.find_min f b ⟨j,w,a⟩
  by_contra e
  apply c
  apply solve (h:=H k) p prior
  intro j w
  by_contra a
  exact e ⟨k,j,w,a,prior⟩

#print axioms clock
#print axioms labels
#print axioms Join.labels_eq
#print axioms Join.flip
#print axioms Path.ends
#print axioms Path.trans
#print axioms Path.flip
#print axioms Path.labels_eq
#print axioms unique
#print axioms finite
#print axioms choose
#print axioms solve
#print axioms open_steps_iff
#print axioms forced
end CollatzConjecture.PowerMidpointTransfer
