import Collatz.Ledger.PowerBoundarySingle

/-!
# Removing an injective family of shorter tests in a reciprocal sum

If each discarded failure can be charged to a failure at most
(K-1)/K as large and no two discarded failures use the same image,
it suffices to prove summability on the retained family. The factor
applies to finite sums first. No finiteness of the left side is assumed.
-/
namespace CollatzConjecture.PowerBoundaryInject
open Finset
open PowerBoundaryQuartet (mark)
open PowerBoundaryReciprocal (reciprocal positive)
open PowerBoundarySummable (label stable fails)
open PowerBoundaryLinks (Loss)
open PowerPairTransfer (Inv orbit)
open scoped Classical
noncomputable section
set_option maxHeartbeats 56000000
set_option maxRecDepth 72000

variable {A R P : ℕ → Prop} {f : ℕ → ℕ} {K : ℕ}

theorem charge (pos : 0<K) (u v : ℕ) (p : 0<v) (c : K*v+u ≤ K*u)
    (a : A u) (b : A v) :
    (K:ℝ)*reciprocal A u ≤ ((K:ℝ)-1)*reciprocal A v := by
  have q : 0<u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero,Nat.add_zero] at c
    exact (not_lt.mpr c) (Nat.mul_pos pos p)
  have e : (K:ℝ)*v+u ≤ (K:ℝ)*u := by exact_mod_cast c
  simp only [reciprocal,mark,a,b,ite_true,Nat.cast_one]
  field_simp
  linarith

def Shorter (A R : ℕ → Prop) (f : ℕ → ℕ) (K : ℕ) :=
  ∀ u, A u → ¬R u → 0<f u ∧ f u<u ∧ K*f u+u ≤ K*u ∧ A (f u)

def Separate (A R : ℕ → Prop) (f : ℕ → ℕ) :=
  ∀ i j, A i → ¬R i → A j → ¬R j → f i=f j → i=j

theorem budget (pos : 0<K) (short : Shorter A R f K)
    (sep : Separate A R f) (n : ℕ) :
    ∑ i ∈ range n, reciprocal A i ≤ (K:ℝ) * ∑ i ∈ range n, reciprocal R i := by
  let E := (range n).filter (fun i => A i ∧ ¬R i)
  have has {i : ℕ} (a : i∈E) := (mem_filter.mp a).2
  have unique : Set.InjOn f (E:Set ℕ) := by
    intro i hi j hj h
    exact sep i j (has hi).1 (has hi).2 (has hj).1 (has hj).2 h
  have sub : E.image f ⊆ range n := by
    intro y hy
    obtain ⟨i,h,rfl⟩:=mem_image.mp hy
    have a:=short i (has h).1 (has h).2
    exact mem_range.mpr (a.2.1.trans (mem_range.mp (mem_filter.mp h).1))
  have im : ∑ i ∈ E, reciprocal A (f i) ≤ ∑ i ∈ range n, reciprocal A i := by
    rw [←sum_image unique]
    exact sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => positive ..)
  have x : (K:ℝ)*(∑ i ∈ E, reciprocal A i) ≤ ((K:ℝ)-1)*(∑ i ∈ range n, reciprocal A i) := by
    have q : (1:ℝ) ≤ K := by exact_mod_cast pos
    apply le_trans _ (mul_le_mul_of_nonneg_left im (sub_nonneg.mpr q))
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨v,_,c,b⟩:=short i (has hi).1 (has hi).2
    exact charge pos _ _ v c (has hi).1 b
  have y : (∑ i ∈ range n, reciprocal A i) ≤
      (∑ i ∈ range n, reciprocal R i) + ∑ i ∈ E, reciprocal A i := by
    unfold E
    rw [sum_filter,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases a : A i
    · by_cases b : R i
      · simp [reciprocal,mark,a,b]
      rw [ite_eq_left ⟨a,b⟩]
      exact le_add_of_nonneg_left (positive _ _)
    simp [a,reciprocal,mark]
    positivity
  linarith [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) K)]

theorem absorb (pos : 0<K) (short : Shorter A R f K)
    (sep : Separate A R f) (s : Summable (reciprocal R)) :
    Summable (reciprocal A) := by
  apply summable_of_sum_range_le (positive A) (c:=(K:ℝ)*∑' i,reciprocal R i)
  intro n
  exact (budget pos short sep n).trans (mul_le_mul_of_nonneg_left
    (s.sum_le_tsum (range n) (fun _ _ => positive ..)) (by positivity))

theorem exchange (inv : Inv P) (n : ℕ) :
    Loss 729 P (4*n) ↔ Loss 729 P (3*n) := by
  have a:=orbit inv (f:=⟨0,4⟩) (k:=2) (by decide) ⟨1,729⟩ n
  have b:=orbit inv (f:=⟨0,4⟩) (k:=2) (by decide) ⟨2,729⟩ n
  change P (1+729*(0+4*n)) ↔ P (1+2187*n) at a
  change P (2+729*(0+4*n)) ↔ P (2+2187*n) at b
  rw [Nat.zero_add,show 2187*n=729*(3*n) by omega] at a b
  rw [Loss,Loss,a,b,show 0<4*n ↔ 0<3*n by omega]

def keep (r : Bool) (i : ℕ) := fails r i ∧ i%4≠0

theorem reduced (r : Bool) (s : Summable (reciprocal (keep r))) :
    Summable (reciprocal (fails r)) := by
  apply absorb (K:=4) (f:=fun i => 3*(i/4)) (by decide) _ _ s
  · intro i a b
    have q : i%4=0 := by by_contra h;exact b ⟨a,h⟩
    have y : 0 < i := a.1
    dsimp only
    refine ⟨by omega,by omega,by omega,?_⟩
    apply (exchange (stable r) (i/4)).mp
    rwa [show 4*(i/4)=i by omega]
  · intro i j a b c d e
    have q : i%4=0 := by by_contra h;exact b ⟨a,h⟩
    have t : j%4=0 := by by_contra h;exact d ⟨c,h⟩
    change 3*(i/4)=3*(j/4) at e
    omega

theorem open_steps_iff (r : Bool) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Summable (reciprocal (keep r)) := by
  constructor
  · intro h
    have z : reciprocal (keep r)=0 := by
      funext i
      simp [reciprocal,mark,keep,PowerBoundarySummable.constant h r]
    rw [z]
    exact summable_zero
  exact fun s => (PowerBoundarySummable.open_steps_iff r).mpr (reduced r s)

theorem single (r : Bool) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Summable (reciprocal (fun i => 0 < i ∧
      ¬(label r (3*(1+864*i)) → label r (1+864*i)) ∧ i%4≠0)) := by
  rw [open_steps_iff r]
  have e : keep r=(fun i => 0 < i ∧ ¬(label r (3*(1+864*i)) → label r (1+864*i)) ∧ i%4≠0) := by
    funext i
    rw [keep,fails,PowerBoundarySingle.same_loss (stable r),and_assoc]
  rw [e]

#print axioms charge
#print axioms budget
#print axioms absorb
#print axioms exchange
#print axioms reduced
#print axioms open_steps_iff
#print axioms single
end
end CollatzConjecture.PowerBoundaryInject
