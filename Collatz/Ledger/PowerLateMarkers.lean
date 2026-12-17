import Collatz.Ledger.CatalanDimerPartner

/-!
# Two independent clocks in the basins of a cycle or an escaping orbit

A smaller input can be used when its path visits bounded multiples of
arbitrarily late points of the first path at arbitrarily late times.
The multiplier and both clock choices can depend on the horizon.
-/

namespace CollatzConjecture.PowerLateMarkers
open CatalanDimerPartner (Bad Least price)
open Function
set_option maxHeartbeats 4200000
set_option maxRecDepth 56000

def Mark (m n B t : ℕ) :=
  ∃ i j c : ℕ, t ≤ i ∧ t ≤ j ∧ 5 ≤ c ∧ c ≤ B ∧ collatzStep^[j] n=c*collatzStep^[i] m

def Returns (m n B : ℕ) := ∀ t, Mark m n B t

variable {m n B C t : ℕ} {K : Prop → Prop}

theorem late_bound (h : ∀ t, ∃ i, t ≤ i ∧ collatzStep^[i] n ≤ B) : HasBoundedOrbit n := by
  by_contra a
  obtain ⟨j,_,g⟩:=exists_last_visit_of_unbounded (f:=collatzStep) (le_max_left n B)
    ((hasUnboundedOrbit_iff_not_hasBoundedOrbit n).mpr a)
  obtain ⟨i,b,c⟩:=h (j+1)
  have := g i b
  omega

theorem bounded (r : Returns m n C) : HasBoundedOrbit m ↔ HasBoundedOrbit n := by
  constructor
  · rintro ⟨b,h⟩
    apply late_bound (B:=C*b)
    intro k
    obtain ⟨i,j,c,_,t,_,d,g⟩:=r k
    exact ⟨j,t,g.le.trans (Nat.mul_le_mul d (h i))⟩
  rintro ⟨b,h⟩
  apply late_bound (B:=b)
  intro k
  obtain ⟨i,j,c,t,_,p,_,g⟩:=r k
  exact ⟨i,t,(Nat.le_mul_of_pos_left _ (by omega : 0 < c)).trans (g.ge.trans (h j))⟩

theorem stays (p : 0 < m) (r : Returns m n C) : ¬ReachesOne n := by
  rintro ⟨t,h⟩
  obtain ⟨i,j,c,_,l,a,_,f⟩:=r t
  have e : collatzStep^[j] n=collatzStep^[j-t] 1 := by
    rw [← h,← iterate_add_apply,Nat.sub_add_cancel l]
  have b:=Nat.le_mul_of_pos_right c (iterate_collatzStep_pos p i)
  have u:=iterate_one_mem (j-t)
  omega

theorem transfer (v : 0 < n) (h : Bad K m) (r : Returns m n C) : Bad K n := by
  refine ⟨v,stays h.1 r,?_⟩
  rw [← bounded r]
  exact h.2.2

theorem exclude (h : Least K m) (v : 0 < n) (l : price n < price m) (r : Returns m n C) :
    False :=
  l.not_ge (h.2 _ (transfer v h.1 r))

theorem eventually_absent (h : Least K m) (C : ℕ) :
    ∃ N, ∀ t, N ≤ t → ∀ n, 0 < n → price n < price m → ¬Mark m n C t := by
  classical
  have a (n : ℕ) : ∃ b, ∀ t, b ≤ t → 0 < n → price n < price m → ¬Mark m n C t := by
    by_cases y : 0 < n ∧ price n < price m
    · have g : ¬∀ t, Mark m n C t := exclude h y.1 y.2
      obtain ⟨k,b⟩:=not_forall.mp g
      refine ⟨k,fun t l _ _ z => b ?_⟩
      obtain ⟨i,j,c,p,q,v⟩:=z
      exact ⟨i,j,c,l.trans p,l.trans q,v⟩
    exact ⟨0,fun _ _ v l => (y ⟨v,l⟩).elim⟩
  choose b e using a
  refine ⟨∑ n ∈ Finset.range (price m), b n,fun t l n v g => e n t (le_trans ?_ l) v g⟩
  apply Finset.single_le_sum (f:=b) (fun _ _ => Nat.zero_le _)
  apply Finset.mem_range.mpr
  exact lt_of_le_of_lt (by unfold price;split <;> omega : n ≤ price n) g

def Separated (m : ℕ) := ∀ C, ∃ N, ∀ t, N ≤ t → ∀ n, 0 < n → price n < price m → ¬Mark m n C t

def Remaining (K : Prop → Prop) :=
  ∃ m t : ℕ, Least K m ∧ Separated m ∧
    (collatzStep^[t] m % 8 = 5 ∨ collatzStep^[t] m % 8 = 7) ∧
    ∀ j < t, collatzStep^[j] m % 8 ≠ 5 ∧ collatzStep^[j] m % 8 ≠ 7

theorem exact_remaining (K : Prop → Prop) :
    CatalanDimerPartner.Remaining K ↔ Remaining K := by
  constructor
  · rintro ⟨x,t,h,g⟩
    exact ⟨x,t,h,eventually_absent h,g⟩
  rintro ⟨x,t,h,_,g⟩
  exact ⟨x,t,h,g⟩

theorem cycles : NoNontrivialCycle ↔ ¬Remaining (fun b => b) :=
  CatalanDimerPartner.noNontrivialCycle_iff.trans (not_congr (exact_remaining _))

theorem escape : NoDivergentOrbit ↔ ¬Remaining (fun b => ¬b) :=
  CatalanDimerPartner.noDivergentOrbit_iff.trans (not_congr (exact_remaining _))

#print axioms late_bound
#print axioms bounded
#print axioms stays
#print axioms transfer
#print axioms exclude
#print axioms eventually_absent
#print axioms exact_remaining
#print axioms cycles
#print axioms escape
end CollatzConjecture.PowerLateMarkers
