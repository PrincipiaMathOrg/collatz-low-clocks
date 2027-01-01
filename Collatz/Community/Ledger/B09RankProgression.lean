import Collatz.Community.Ledger.B09RankInterval

/-! One progression suffices for the three direct tests. This changes
the upper limit on A, so it does not delete U and B from an induction
at the old price. The finite descent criterion is exact. -/
namespace CollatzConjecture.B09RankProgression
open AdjacentSmoothTransport B09BottomDescent B09RunRank B09RankInterval
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

/-- A at x=6k, including the small cases. -/
def A (P : ℕ → Prop) (V : ℕ) :=
  ∀ k, 0<k → 8*k-3≤V → (P (54*k-19) ↔ P 1)

def Cheap (v z : ℕ) :=
  0<z ∧ (3*z+3<4*v ∨ (z%3=1 ∧ 2*z+1<3*v))

def Descent (P : ℕ → Prop) (V : ℕ) :=
  ∀ k, 0<k → 8*k-3≤V → ∃ z, Cheap (8*k-3) z ∧ (P (54*k-19) ↔ P z)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem identify {k : ℕ} (pos : 0<k) :
    P (54*k-19) ↔ P (3*(8*k-3)) := by
  have e := beforeA inv (x:=6*k) (by omega)
  rwa [show 9*(6*k)-19=54*k-19 by omega,
    show 4*(6*k)-9=3*(8*k-3) by omega] at e

theorem ofThrough {V : ℕ} (t : Through P V) : A P V := by
  intro k p h
  rw [identify inv p,t _ (by omega) h]
  exact B09RankInterval.interval inv t (by omega) (Or.inl (by omega))

omit inv in
theorem ofA {V : ℕ} (a : A P V) : Descent P V := by
  intro k p h
  exact ⟨1,by unfold Cheap;omega,a k p h⟩

theorem ofDescent {V : ℕ} (d : Descent P V) : Through P V := by
  by_contra fail
  obtain ⟨v,b,l,pr,_,_,_,_,bad⟩ := B09RankInterval.first inv fail
  obtain ⟨k,p,rfl⟩ : ∃ k, 0<k ∧ v=8*k-3 := ⟨(v+3)/8,by omega,by omega⟩
  obtain ⟨z,⟨pos,fee⟩,link⟩ := d k p l
  have one := B09RankInterval.interval inv pr pos (by omega)
  exact bad ((identify inv p).symm.trans (link.trans one))

theorem exactRange (V : ℕ) :
    (Through P V ↔ A P V) ∧ (A P V ↔ Descent P V) :=
  ⟨⟨ofThrough inv,fun a => ofDescent inv (ofA a)⟩,
    ⟨ofA,fun d => ofThrough inv (ofDescent inv d)⟩⟩

/-- U needs A only through the index (x-2)/4. -/
theorem u {x : ℕ} (hx : 118≤x) (bit : x%4=2) (a : A P (2*x-7)) :
    P (3*x-11) ↔ P 1 :=
  B09RankInterval.interval inv ((exactRange inv _).1.mpr a) (by omega) (Or.inr (by omega))

/-- B needs A only through the index (3x-1)/4. -/
theorem b {x : ℕ} (hx : 118≤x) (bit : x%4=3) (a : A P (6*x-5)) :
    P (9*x-8) ↔ P 1 :=
  B09RankInterval.interval inv ((exactRange inv _).1.mpr a) (by omega) (Or.inr (by omega))

theorem direct {L : ℕ} (a : A P ((L-140)/28)) : B09DirectRank.Tests P L := by
  intro x y r row h le
  cases row with
  | u bit tri => exact u inv h bit (fun k p l => a k p (by omega))
  | b bit => exact b inv h bit (fun k p l => a k p (by omega))
  | a bit tri =>
    rw [show 9*x-19=54*(x/6)-19 by omega]
    exact a (x/6) (by omega) (by omega)

/-- With no upper limit this single progression is equivalent to
every positive integer having the label of 1. -/
theorem all_iff :
    (∀ n, 0<n → (P n ↔ P 1)) ↔ (∀ k, 0<k → (P (54*k-19) ↔ P 1)) := by
  constructor
  · exact fun h k p => h _ (by omega)
  intro h n p
  have a : A P (n+1) := fun k pk _ => h k pk
  exact B09RankInterval.interval inv ((exactRange inv _).1.mpr a) p (Or.inl (by omega))

#print axioms identify
#print axioms ofThrough
#print axioms ofA
#print axioms ofDescent
#print axioms exactRange
#print axioms u
#print axioms b
#print axioms direct
#print axioms all_iff
end CollatzConjecture.B09RankProgression
