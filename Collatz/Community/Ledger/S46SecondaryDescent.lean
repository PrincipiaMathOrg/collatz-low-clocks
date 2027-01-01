import Collatz.Community.Ledger.Row314CriticalTransfer

namespace CollatzConjecture.Row314CriticalTransfer
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 3000000

private theorem cancel_pair {a b c d : Prop} (ab : ¬(a ↔ b)) (cd : ¬(c ↔ d)) :
    ((a ↔ c) ↔ (b ↔ d)) := by
  classical
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp_all

/-- A comparison newly identified by the strict secondary prefix at a link
is represented by a link with a higher primary and lower secondary price. -/
theorem Link.secondary_descent {T V : ℕ → ℕ} {d b r s : ℕ}
    (L : Link T d V b) (dt : Distinct T) (dv : Distinct V)
    (sep : ∃ P, Inv P ∧ Below T P d ∧ ¬(P r ↔ P s))
    (same : Same T d V b r s) :
    ∃ g c, Link T g V c ∧ T d < T g ∧ V c < V b ∧
      ∀ P, Inv P → Below T P g → Below V P c → (Q P g ↔ (P r ↔ P s)) := by
  classical
  let force := fun k : ℕ => ∀ P, Inv P → Below T P d →
    (∀ x, 0<x → x%9=1 → V x<k → Q P x) → (P r ↔ P s)
  have ex : ∃ k, force k := ⟨V b,same⟩
  have pos : Nat.find ex ≠ 0 := by
    intro eq
    obtain ⟨P,inv,lo,bad⟩ := sep
    exact bad (Nat.find_spec ex P inv lo (fun x _ _ h => (show False by omega).elim))
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have lt : k < V b := by
    have le := Nat.find_min' ex (show force (V b) from same)
    omega
  have hit : force k.succ := by rw [← hk]; exact Nat.find_spec ex
  have miss : ¬ force k := Nat.find_min ex (by omega)
  have witness : ∃ P, Inv P ∧ Below T P d ∧
      (∀ x, 0<x → x%9=1 → V x<k → Q P x) ∧ ¬(P r ↔ P s) := by
    by_contra absent
    apply miss
    intro P pi pt pv
    by_contra bad
    exact absent ⟨P,pi,pt,pv,bad⟩
  obtain ⟨R,ri,rt,rv,rs⟩ := witness
  have failed (P : ℕ → Prop) (pi : Inv P) (pt : Below T P d)
      (pv : ∀ x, 0<x → x%9=1 → V x<k → Q P x) (bad : ¬(P r ↔ P s)) :
      ∃ c, Active V c ∧ V c=k ∧ ¬Q P c := by
    by_contra absent
    apply bad (hit P pi pt ?_)
    intro x xp xu cost
    by_cases h : V x<k
    · exact pv x xp xu h
    have eq : V x=k := by omega
    by_contra no
    exact absent ⟨x,⟨⟨xp,xu⟩,P,pi,fun y yp yu yl => pv y yp yu (yl.trans_eq eq),no⟩,eq,no⟩
  obtain ⟨c,ca,ce,rc⟩ := failed R ri rt rv rs
  have low : Below V R c := fun x xp xu hx => rv x xp xu (hx.trans_eq ce)
  have pay (P : ℕ → Prop) (pi : Inv P) (pt : Below T P d) (pv : Below V P c)
      (pc : Q P c) : P r ↔ P s := by
    by_contra no
    obtain ⟨x,xa,xe,bad⟩ := failed P pi pt
      (fun y yp yu yl => pv y yp yu (yl.trans_eq ce.symm)) no
    exact bad ((dv ca xa (ce.trans xe.symm)) ▸ pc)
  obtain ⟨g,G,_⟩ := exists_link ca dt
  have le : T d ≤ T g := by
    by_contra! h
    exact rc (G.reached R ri low (fun x xp xu hx => rt x xp xu (hx.trans_lt h)))
  have strict : T d < T g := by
    refine lt_of_le_of_ne le ?_
    intro eq
    have dg := dt L.active G.flip.active eq
    subst g
    have bc := L.unique G.flip dv
    rw [bc,ce] at lt
    exact (lt_irrefl k) lt
  refine ⟨g,c,G.flip,strict,ce.trans_lt lt,?_⟩
  intro P pi pg pv
  have pt : Below T P d := fun x xp xu hx => pg x xp xu (hx.trans strict)
  apply (G.flip.agreement pi pg pv).trans
  refine ⟨pay P pi pt pv,?_⟩
  intro agree
  by_contra bad
  let F := fun x => (P x ↔ R x)
  have fi : Inv F := fun x => iff_congr (pi x) (ri x)
  have ft : Below T F d := fun x xp xu hx => iff_congr (pt x xp xu hx) (rt x xp xu hx)
  have fv : Below V F c := fun x xp xu hx => iff_congr (pv x xp xu hx) (low x xp xu hx)
  have eq := pay F fi ft fv (cancel_pair bad rc)
  change ((P r ↔ R r) ↔ (P s ↔ R s)) at eq
  have h : (P s ↔ R r) ↔ (P s ↔ R s) := by rwa [agree] at eq
  apply rs
  by_cases ps : P s
  · simpa [ps] using h
  · have neg : ¬R r ↔ ¬R s := by simpa [ps] using h
    exact ⟨fun hr => Classical.byContradiction fun hs => neg.mpr hs hr,
      fun hs => Classical.byContradiction fun hr => neg.mp hr hs⟩

#print axioms Link.secondary_descent
end CollatzConjecture.Row314CriticalTransfer
