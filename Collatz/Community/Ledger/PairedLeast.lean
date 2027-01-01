import Collatz.Community.Ledger.PairedGapTransfer

/-!
# S46. The least secondary comparison and ordinary orbit classes

The construction of below_least adapts the draft in the discussion of
lean-72b4f2c7fc8f. The primary projection is PairedGapTransfer.Sites.
The quotient of the two strict prefixes has a single possibly enlarged
class, namely the ordinary Hit set. All other classes are unchanged.
-/
namespace CollatzConjecture.PairedLeast
open PairedOrbitCover PairedGapTransfer
set_option maxHeartbeats 2500000
set_option maxRecDepth 50000

def Least (D : ℕ → ℕ) (b : ℕ) := ∀ c, Active D c → D b ≤ D c

variable {α : Type} {T D fee : ℕ → ℕ} {d m : α → ℕ} {label : α → ℕ → Prop}
  {U Affordable : α → Prop} {P : ℕ → Prop} {q b x y : ℕ}

theorem below_least (a : Least D b) (i : Stable P) : Below D P b := by
  classical
  by_contra no
  have ex : ∃ k : ℕ, ∃ c, Valid c ∧ ¬Q P c ∧ D c = k ∧ k < D b := by
    by_contra none
    apply no
    intro c pos one lt
    by_contra bad
    exact none ⟨_,c,⟨pos,one⟩,bad,rfl,lt⟩
  obtain ⟨c,w,bad,e,l⟩ := Nat.find_spec ex
  have low : Below D P c := by
    intro z pos one lt
    by_contra bad'
    have le : D z < Nat.find ex := lt.trans_eq e
    exact (Nat.find_min ex le) ⟨z,⟨pos,one⟩,bad',rfl,le.trans l⟩
  exact (Nat.not_le.mpr (e.trans_lt l)) (a c ⟨w,P,i,low,bad⟩)

private theorem stable (x : ℕ) : Stable (Same x) := by
  intro y
  constructor
  · rintro ⟨i,j,e⟩
    exact ⟨i+1,j,by rw [Function.iterate_succ_apply',e,← Function.iterate_succ_apply,
      Function.iterate_succ_apply']⟩
  rintro ⟨i,j,e⟩
  exact ⟨i,j+1,by rw [Function.iterate_succ_apply,e]⟩

private theorem labels (i : Stable P) (e : Same x y) : P x ↔ P y := by
  obtain ⟨a,b,l⟩ := e
  exact invariantLabel_of_meet i l

private theorem self (x : ℕ) : Same x x := ⟨0,0,rfl⟩

/-- This uses neither a link nor the first order. -/
theorem least_iff : Least D b ↔ ∀ c, Valid c → D c < D b → Same c (9*c-1) := by
  constructor
  · intro a c v l
    exact (below_least a (stable c) c v.1 v.2 l).mp (self c)
  rintro h c ⟨v,P,i,_,bad⟩
  exact le_of_not_gt fun l => bad (labels i (h c v l))

variable (r : Costs T fee) (s : Sites T d m label U Affordable)
  (h : ∀ a, U a → Affordable a) (o : 0 < q) (a : Least D b)
include r s h o a

theorem erase_both (i : Stable P) :
    (Below T P (left q) ∧ Below D P b) ↔
      ∀ p, 0 < p → p < q → (P (A p) ↔ P (B p)) := by
  constructor
  · rintro ⟨u,_⟩ p z l
    have w : T (left p) < T (left q) := by
      rw [r.left_eq z,r.left_eq o]
      unfold left
      omega
    exact ((r.first i z).mp (u _ (by unfold left; omega) (by unfold left; omega) w)).symm
  intro pre
  exact ⟨below_left r s h o i (fun p z l => (pre p z l).symm),below_least a i⟩

/-- Membership in the common class gives equal signs under every joint label. -/
theorem hit_iff (i : Stable P) : (Below T P (left q) ∧ Below D P b) ↔
    ∀ n, Hit n q → (P n ↔ P 1) := by
  have sh := ((sharp_iff_cover wide).mpr ((gapA_iff r s).mp h)).1
  rw [erase_both r s h o a i]
  constructor
  · intro pre n hit
    rcases hit with u | ⟨p,z,l,e⟩
    · exact labels i u
    exact (labels i e).trans ((pre p z l).symm.trans (sh q o P i
      (fun j w k => (pre j w k).symm) (A p) (by unfold A; omega) (by unfold A; omega)))
  intro stay p z l
  have v : Hit (A p) q := by
    rcases ((gapA_iff r s).mp h).1 (A p) (by unfold A; omega) with e | ⟨k,w,t,g⟩
    · exact .inl e
    exact .inr ⟨k,w,by unfold A at t; omega,g⟩
  exact (stay _ v).trans (stay _ (.inr ⟨p,z,l,self _⟩)).symm

theorem outside (no : ¬ Hit x q) :
    Below T (Same x) (left q) ∧ Below D (Same x) b := by
  apply (hit_iff r s h o a (stable x)).mpr
  intro n u
  refine iff_of_false (fun e => no ?_) (fun e => no (.inl e))
  rcases u with j | ⟨p,z,l,j⟩
  · exact .inl ((labels (stable x) j).mp e)
  exact .inr ⟨p,z,l,(labels (stable x) j).mp e⟩

theorem identify :
    (∀ P, Stable P → Below T P (left q) → Below D P b → (P x ↔ P y)) ↔
      Same x y ∨ (Hit x q ∧ Hit y q) := by
  constructor
  · intro e
    by_cases u : Hit x q
    · by_cases v : Hit y q
      · exact .inr ⟨u,v⟩
      have f := outside r s h o a v
      obtain ⟨i,j,w⟩ := (e _ (stable y) f.1 f.2).mpr (self y)
      exact .inl ⟨j,i,w.symm⟩
    have f := outside r s h o a u
    exact .inl ((e _ (stable x) f.1 f.2).mp (self x))
  intro e P i u v
  have k := (hit_iff r s h o a i).mp ⟨u,v⟩
  rcases e with j | ⟨g,w⟩
  · exact labels i j
  exact (k _ g).trans (k _ w).symm

/-- The exact predicate Row314CriticalTransfer.Same at these addresses. -/
def Joint (T : ℕ → ℕ) (q : ℕ) (D : ℕ → ℕ) (b x y : ℕ) :=
  ∀ P, Stable P → Below T P (left q) → Below D P b → (P x ↔ P y)

variable (lo : ∀ P, Stable P → (P (left q) ↔ P (B q)))
include lo

private theorem high (i : Stable P) (l : Below T P (left q)) (k : Below D P b) :
    P (9 * left q - 1) ↔ P 1 := by
  have j := (erase_both r s h o a i).mp ⟨l,k⟩
  have sh := ((sharp_iff_cover wide).mpr ((gapA_iff r s).mp h)).1
  have e := sh q o P i (fun p z t => (j p z t).symm) (A q)
    (by unfold A; omega) (by unfold A; omega)
  have g := r.first i o
  unfold Q at g
  rw [lo P i,e] at g
  tauto

private theorem lower_match (no : ¬ Hit (B q) q) :
    Joint T q D b (left q) x ↔ Same (B q) x := by
  constructor
  · intro j
    have u := outside r s h o a no
    exact (j _ (stable _) u.1 u.2).mp ((lo _ (stable _)).mpr (self _))
  exact fun e P i _ _ => (lo P i).trans (labels i e)

private theorem upper_match :
    Joint T q D b (9 * left q - 1) x ↔ Hit x q := by
  constructor
  · intro j
    by_contra no
    have u := outside r s h o a no
    have eq := high r s h o a lo (stable x) u.1 u.2
    exact no (.inl (eq.mp ((j _ (stable _) u.1 u.2).mpr (self x))))
  intro v P i l k
  exact (high r s h o a lo i l k).trans (((hit_iff r s h o a i).mp ⟨l,k⟩) _ v).symm

/-- No separator search. Each alternative gives two ordinary meetings,
and the same witnesses suffice to reconstruct the linked pair. -/
theorem link_iff :
    ((∃ P, Stable P ∧ Below T P (left q) ∧ Below D P b ∧ ¬Q P (left q)) ∧
      ((Joint T q D b (left q) b ∧ Joint T q D b (9 * left q - 1) (9*b-1)) ∨
      (Joint T q D b (left q) (9*b-1) ∧ Joint T q D b (9 * left q - 1) b))) ↔
    (¬ Hit (B q) q ∧ ((Same (B q) b ∧ Hit (9*b-1) q) ∨
      (Same (B q) (9*b-1) ∧ Hit b q))) := by
  have sep : (∃ P, Stable P ∧ Below T P (left q) ∧ Below D P b ∧ ¬Q P (left q)) ↔
      ¬Hit (B q) q := by
    constructor
    · rintro ⟨P,i,l,k,w⟩ e
      exact w (((lo P i).trans (((hit_iff r s h o a i).mp ⟨l,k⟩) _ e)).trans
        (high r s h o a lo i l k).symm)
    intro no
    have u := outside r s h o a no
    refine ⟨_,stable _,u.1,u.2,fun w => no (.inl ?_)⟩
    exact (high r s h o a lo (stable _) u.1 u.2).mp
      (w.mp ((lo _ (stable _)).mpr (self _)))
  rw [sep]
  refine and_congr_right fun no => ?_
  rw [lower_match r s h o a lo no,lower_match r s h o a lo no,
    upper_match r s h o a lo,upper_match r s h o a lo]

#print axioms link_iff
#print axioms least_iff
#print axioms erase_both
#print axioms hit_iff
#print axioms identify
end CollatzConjecture.PairedLeast
