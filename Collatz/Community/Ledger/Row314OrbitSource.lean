import Collatz.Community.Ledger.Row314SourceContact

namespace CollatzConjecture.Row314OrbitSource
open Row314SourceContact (Eligible Contact Minimum data)
open Row314CriticalTransfer (Inv Valid Active Distinct)
open Row314CommonRank (Below)
open OneFamilyRetainedSource (Keep Meet meet_of_collatz q_of_meet)
open OneFamilySourceDescentBypass (RawDescent)
open OneFamilyChainEndToEnd (label_iterate reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)

set_option maxHeartbeats 15000000
set_option maxRecDepth 40000

def Orbit (n x : ℕ) : Prop :=
  ∃ i j : ℕ, shortcutStep^[i] n=shortcutStep^[j] x

def Root (n : ℕ) : Prop := 1 < n ∧ Keep n ∧ ¬RawDescent n

def Touch (n c : ℕ) : Prop := Orbit n c ∨ Orbit n (9*c-1)

variable {n x y k c d : ℕ} {P : ℕ → Prop} {V : ℕ → ℕ}

theorem self (n : ℕ) : Orbit n n := ⟨0,0,rfl⟩

theorem Orbit.rev (h : Orbit n x) : Orbit x n := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨j,i,e.symm⟩

theorem Orbit.labels (h : Orbit n x) (inv : Inv P) : P n ↔ P x := by
  obtain ⟨i,j,e⟩ := h
  have a := label_iterate inv i n
  rw [e] at a
  exact a.trans (label_iterate inv j x).symm

theorem invariant (n : ℕ) : Inv (Orbit n) := by
  intro x
  constructor
  · rintro ⟨i,j,e⟩
    refine ⟨i+1,j,?_⟩
    have clock : shortcutStep^[j+1] x = shortcutStep^[j] (shortcutStep x) := by
      rw [Function.iterate_succ_apply]
    rw [Function.iterate_succ_apply'] at clock
    rw [Function.iterate_succ_apply',e]
    exact clock
  rintro ⟨i,j,e⟩
  exact ⟨i,j+1,by rw [Function.iterate_succ_apply]; exact e⟩

theorem Orbit.chain (h : Orbit n x) (f : Orbit x y) : Orbit n y :=
  (f.labels (invariant n)).mp h

theorem Root.pos (r : Root n) : 0<n := by have := r.1; omega

theorem Root.least (r : Root n) (p : 0<x) (k : Keep x) (h : Orbit n x) : n≤x := by
  obtain ⟨i,j,eq⟩ := h
  exact le_of_not_gt (fun lt => r.2.2 ⟨x,i,j,p,lt,k,eq⟩)

theorem Root.absent (r : Root n) : ¬Orbit n 1 :=
  fun h => (not_le_of_gt r.1) (r.least (by decide) (.inr (.inl (by decide))) h)

theorem Root.minimum (r : Root n) : Minimum (Orbit n) n := by
  refine ⟨r.pos,r.2.1,fun e => r.absent (e.mp (self _)),?_⟩
  exact fun v lt vp k => iff_of_false (fun h => (not_le_of_gt lt) (r.least vp k h)) r.absent

theorem root_of (a : Eligible n) : Root n := by
  obtain ⟨big,_,_,kept,_,_,_,_,_,no⟩ := a
  exact ⟨big,kept,no⟩

theorem Root.unique (r : Root n) (s : Root k) (a : Orbit n x) (b : Orbit k x) : n=k :=
  (r.least s.pos s.2.1 (a.chain b.rev)).antisymm (s.least r.pos r.2.1 (b.chain a.rev))

theorem touched (fail : ¬Q (Orbit n) c) : Touch n c := by
  by_contra no
  exact fail (iff_of_false (fun a => no (.inl a)) (fun b => no (.inr b)))

theorem at_most_two {i j l : ℕ} (ri : Root i) (rj : Root j) (rl : Root l)
    (hi : Touch i c) (hj : Touch j c) (hl : Touch l c) : i=j ∨ i=l ∨ j=l := by
  rcases hi with a|a <;> rcases hj with b|b
  · exact .inl (ri.unique rj a b)
  · rcases hl with d|d
    · exact .inr (.inl (ri.unique rl a d))
    exact .inr (.inr (rj.unique rl b d))
  · rcases hl with d|d
    · exact .inr (.inr (rj.unique rl b d))
    exact .inr (.inl (ri.unique rl a d))
  exact .inl (ri.unique rj a b)

theorem orient (r : Root n) (v : Valid c) (t : Touch n c) :
    n≤9*c-1 ∧ (c<n → Orbit n (9*c-1)) := by
  obtain ⟨cp,adm⟩ := v
  rcases t with a|b
  · have le := r.least cp (.inr (.inl (by omega))) a
    exact ⟨by omega,fun lt => ((not_le_of_gt lt) le).elim⟩
  exact ⟨r.least (by omega) (.inr (.inl (by omega))) b,fun _ => b⟩

theorem no_roots_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀ n, ¬Root n := by
  constructor
  · intro done n r
    obtain ⟨i,e⟩ := (reachesOne_iff_shortcut n).mp (collatz_of_open_steps done.1 done.2 n r.pos)
    exact r.absent ⟨i,0,e⟩
  intro no
  apply open_steps_of_collatz
  intro z pos
  have one : ReachesOne 1 := ⟨0,rfl⟩
  have retained (y : ℕ) (yp : 0<y) (ky : Keep y) : ReachesOne y := by
    by_contra miss
    obtain ⟨m,_,a⟩ := Row314SourceContact.minimum (P:=ReachesOne)
      (fun eq => miss (eq.mpr one)) yp ky
    obtain ⟨d,t,_⟩ := a.request reachesOne_shortcut_invariant
    exact no m (root_of t.1)
  by_cases keep : Keep z
  · exact retained _ pos keep
  have odd : z%2=1 := by
    by_contra notOdd
    exact keep (.inl (by omega))
  have eq := reachesOne_shortcut_invariant z
  rw [OneFamilyRetainedSource.step_odd odd] at eq
  exact eq.mpr (retained _ (by omega) (.inr (.inl (by omega))))

theorem touched_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ n c, Contact n c → Touch n c → Meet c := by
  constructor
  · intro done n c h _
    exact meet_of_collatz (collatz_of_open_steps done.1 done.2) (data h).1
  intro solve
  apply no_roots_iff.mpr
  intro n root
  obtain ⟨d,h,bad⟩ := root.minimum.request (invariant n)
  exact bad (q_of_meet (invariant n) (solve n d h (touched bad)))

structure First (V : ℕ → ℕ) (n c : ℕ) : Prop where
  valid : Valid c
  below : Below V (Orbit n) c
  fails : ¬Q (Orbit n) c

theorem First.active (a : First V n c) : Active V c :=
  ⟨a.valid,Orbit n,invariant n,a.below,a.fails⟩

theorem First.cheapest (a : First V n c) (v : Valid d) (bad : ¬Q (Orbit n) d) :
    V c≤V d := le_of_not_gt (fun lt => bad (a.below d v.1 v.2 lt))

theorem First.unique (a : First V n c) (b : First V n d) (sep : Distinct V) : c=d :=
  sep a.active b.active ((a.cheapest b.valid b.fails).antisymm (b.cheapest a.valid a.fails))

theorem first (V : ℕ → ℕ) (r : Root n) : ∃ c, First V n c := by
  classical
  obtain ⟨d,h,bad⟩ := r.minimum.request (invariant n)
  obtain ⟨dp,row,_⟩ := data h
  have ex : ∃ k, ∃ c, Valid c ∧ V c=k ∧ ¬Q (Orbit n) c :=
    ⟨V d,d,⟨dp,by omega⟩,rfl,bad⟩
  obtain ⟨c,v,eq,no⟩ := Nat.find_spec ex
  refine ⟨c,v,?_,no⟩
  intro e ep adm lt
  by_contra fail
  exact Nat.find_min ex (lt.trans_eq eq) ⟨e,⟨ep,adm⟩,rfl,fail⟩

#print axioms invariant
#print axioms Root.minimum
#print axioms at_most_two
#print axioms no_roots_iff
#print axioms touched_iff
#print axioms First.unique
#print axioms first
end CollatzConjecture.Row314OrbitSource
