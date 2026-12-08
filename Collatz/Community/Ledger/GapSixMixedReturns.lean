import Collatz.Community.Ledger.TriplingInitialInterval38

/-! Two decreasing thirteen-step returns on comparisons at distance six
may be taken in any order. The second return interchanges the two arms. -/
namespace CollatzConjecture.GapSixMixedReturns
open Function

inductive Return : ℕ → ℕ → Prop where
  | three (t : ℕ) : Return (897+8192*t) (722+6561*t)
  | two (t : ℕ) : Return (4533+8192*t) (3638+6561*t)

inductive Itinerary : ℕ → ℕ → ℕ → Prop where
  | stop (y : ℕ) : Itinerary 0 y y
  | step {k y r x} : Return y r → Itinerary k r x → Itinerary (k+1) y x

private theorem label {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (k y : ℕ) :
    P y ↔ P (shortcutStep^[k] y) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply'];exact ih.trans (hp _)

private theorem row {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (a k p b t : ℕ) (v : shortcutStep^[k] a=b) (s : shortcutSlope k a=p) :
    P (a+2^k*t) ↔ P (b+p*t) := by
  have h:=label hp k (a+2^k*t)
  rwa [shortcutIterate_add_pow,v,s] at h

theorem returnComparison {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {y r : ℕ} (hr : Return y r) : (P y ↔ P (y+6)) ↔ (P r ↔ P (r+6)) := by
  cases hr with
  | three t =>
    have a:=row hp 897 13 6561 722 t (by decide) (by decide)
    have b:=row hp 903 13 6561 728 t (by decide) (by decide)
    change P (897+8192*t) ↔ P (722+6561*t) at a
    change P (903+8192*t) ↔ P (728+6561*t) at b
    rw [show 897+8192*t+6=903+8192*t by omega,show 722+6561*t+6=728+6561*t by omega,a,b]
  | two t =>
    have a:=row hp 4533 13 6561 3644 t (by decide) (by decide)
    have b:=row hp 4539 13 6561 3638 t (by decide) (by decide)
    change P (4533+8192*t) ↔ P (3644+6561*t) at a
    change P (4539+8192*t) ↔ P (3638+6561*t) at b
    rw [show 4533+8192*t+6=4539+8192*t by omega,show 3638+6561*t+6=3644+6561*t by omega,a,b]
    exact iff_comm

theorem returnDecreases {y r : ℕ} (hr : Return y r) :
    0<r ∧ r<y ∧ 26*(r+6)≤21*(y+6) := by cases hr <;> omega

theorem itineraryComparison {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {k y x : ℕ} (it : Itinerary k y x) : (P y ↔ P (y+6)) ↔ (P x ↔ P (x+6)) := by
  induction it with
  | stop => rfl
  | step h _ ih => exact (returnComparison hp h).trans ih

theorem itineraryEstimate {k y x : ℕ} (it : Itinerary k y x) :
    26^k*(x+6)≤21^k*(y+6) ∧ (0<y → 0<x) := by
  induction it with
  | stop => simp
  | @step k y r x h _ ih =>
    have ⟨pos,_,small⟩:=returnDecreases h
    refine ⟨?_,fun _=>ih.2 pos⟩
    calc
      _ = 26*(26^k*(x+6)) := by rw [pow_succ];ring
      _ ≤ 26*(21^k*(r+6)) := Nat.mul_le_mul_left _ ih.1
      _ = 21^k*(26*(r+6)) := by ring
      _ ≤ 21^k*(21*(y+6)) := Nat.mul_le_mul_left _ small
      _ = _ := by rw [pow_succ];ring

private theorem ratio {k : ℕ} (hk : 27≤k) : 305*21^k≤26^k := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le hk
  rw [pow_add,pow_add,←Nat.mul_assoc]
  exact Nat.mul_le_mul (by decide : 305*21^27≤26^27)
    (Nat.pow_le_pow_left (by decide : 21≤26) n)

theorem ordinaryExit {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {k y : ℕ} (t : ℕ) (it : Itinerary k y (69+256*t)) : P y ↔ P (y+6) := by
  apply (itineraryComparison hp it).mpr
  have l:=row hp 69 8 27 8 t (by decide) (by decide)
  have r:=row hp 75 8 27 8 t (by decide) (by decide)
  rw [show 69+256*t+6=75+256*t by omega]
  exact l.trans r.symm

/-- At 27 returns in any order the upper endpoint satisfies the common
price bound. Every positive lower endpoint is funded at the same parent. -/
theorem terminalPrice {k y x : ℕ} (it : Itinerary k y x) (hk : 27≤k) :
    304*(x+6)≤y := by
  have rel : 21^k*(305*(x+6))≤21^k*(y+6) := calc
    _ = (305*21^k)*(x+6) := by ring
    _ ≤ 26^k*(x+6) := Nat.mul_le_mul_right _ (ratio hk)
    _ ≤ _ := (itineraryEstimate it).1
  have := Nat.le_of_mul_le_mul_left rel (by positivity : 0<21^k)
  omega

theorem fundedExit {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k y x B : ℕ} (it : Itinerary k y x)
    (hk : 27≤k) (hy : 0<y) (budget : y<8*B)
    (below : TriplingAgreementBelowWith W P B) : P y ↔ P (y+6) := by
  have small:=terminalPrice it hk
  have hx:=(itineraryEstimate it).2 hy
  have rank: B≤W B := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have a:=TriplingInitialInterval38.initial_interval hp hw below hx (by omega)
  have b:=TriplingInitialInterval38.initial_interval hp hw below (show 0<x+6 by omega) (by omega)
  exact (itineraryComparison hp it).mpr (a.trans b.symm)

#print axioms returnComparison
#print axioms itineraryEstimate
#print axioms ordinaryExit
#print axioms fundedExit
end CollatzConjecture.GapSixMixedReturns
