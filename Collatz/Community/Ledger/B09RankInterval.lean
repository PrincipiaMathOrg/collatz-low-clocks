import Collatz.Community.Ledger.B09RunRank

/-! An interval from tripling at 5 mod 8 alone. There is no assumption
of earlier bottom comparisons, a starting interval, or a minimum j.
The two estimates for general inputs and inputs congruent to one
modulo three are used together in the induction. -/
namespace CollatzConjecture.B09RankInterval
open AdjacentSmoothTransport B09BottomDescent B09RunRank
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6000

def Through (P : ℕ → Prop) (V : ℕ) : Prop :=
  ∀ v, v%8=5 → v≤V → (P (3*v) ↔ P v)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem companion {n : ℕ} (odd : n%2=1) :
    (P n ↔ P (n/2)) ∨ (Single n ∧ (P n ↔ P (2*n+1))) := by
  rcases fork inv odd with e|⟨s,e⟩
  · exact Or.inl e
  exact Or.inr ⟨s,e.trans (odd_label inv (by omega) (by omega)).symm⟩

private theorem even {n : ℕ} (ev : n%2=0) : P n ↔ P (n/2) := by
  simpa only [shortcutStep_of_mod_two_eq_zero ev] using inv n

private theorem down {n : ℕ} (m : n%4=1) : P n ↔ P ((3*n+1)/4) :=
  (odd_label inv (y:=2*((3*n+1)/4)) (by omega) (by omega)).trans (double_label inv _)

/-- If the odd input m is 1 mod 3, the longer side of the fork
is precisely the triple of a smaller input, congruent to 5 mod 8.
The interval paying for the two possible exits can stop short of m. -/
theorem unit {V m a : ℕ} (t : Through P V) (m4 : m%4=3) (m3 : m%3=1)
    (fit : 2*m+1<3*(V+1)) (le : 2*m+1<3*a)
    (prior : ∀ z, 0<z → z<a → (P z ↔ P 1)) : P m ↔ P 1 := by
  rcases companion inv (by omega : m%2=1) with e|⟨_,e⟩
  · exact e.trans (prior _ (by omega) (by omega))
  let v := (2*m+1)/3
  have h : v%8=5 ∧ 2*m+1=3*v := by unfold v;omega
  rw [e,h.2,t v h.1 (by omega)]
  exact prior _ (by omega) (by omega)

/-- No assumption besides the single tripling progression is used.
The second disjunct in the price is essential at an odd B input. -/
theorem interval {V n : ℕ} (t : Through P V) (pos : 0<n)
    (fee : 3*n+3<4*(V+1) ∨ (n%3=1 ∧ 2*n+1<3*(V+1))) : P n ↔ P 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases start : n=1
    · rw [start]
    have small (z : ℕ) (hz : 0<z) (le : 4*z≤3*n+1) : P z ↔ P 1 :=
      ih z (by omega) hz (Or.inl (by omega))
    by_cases ev : n%2=0
    · exact (even inv ev).trans (small _ (by omega) (by omega))
    by_cases one : n%4=1
    · exact (down inv one).trans (small _ (by omega) (by omega))
    by_cases tr : n%3=1
    · apply unit inv t (by omega) tr (by omega) (a:=(2*n+1)/3+1) (by omega)
      intro z p l
      exact small z p (by omega)
    have fit : 3*n+3<4*(V+1) := by omega
    have prior (z : ℕ) (p : 0<z) (l : z<n) : P z ↔ P 1 :=
      ih z l p (Or.inl (by omega))
    by_cases tri : n%3=2
    · have e := odd_label inv (x:=(2*n-1)/3) (y:=n) (by omega) (by omega)
      exact e.symm.trans (prior _ (by omega) (by omega))
    by_cases seven : n%8=7
    · have e := t (n/3) (by omega) (by omega)
      rw [show 3*(n/3)=n by omega] at e
      exact e.trans (prior _ (by omega) (by omega))
    obtain ⟨u,hu⟩ : ∃ u, n=8*u+3 := ⟨n/8,by omega⟩
    have e : P n ↔ P (9*u+4) := by
      rw [odd_label inv (x:=n) (y:=12*u+5) (by omega) (by omega),
        odd_label inv (x:=12*u+5) (y:=2*(9*u+4)) (by omega) (by omega),double_label inv]
    refine e.trans ?_
    by_cases evenM : (9*u+4)%2=0
    · exact (even inv evenM).trans (prior _ (by omega) (by omega))
    by_cases oneM : (9*u+4)%4=1
    · exact (down inv oneM).trans (prior _ (by omega) (by omega))
    exact unit inv t (by omega) (by omega) (by omega) (by omega) prior

theorem first {V : ℕ} (fail : ¬Through P V) :
    ∃ v, v%8=5 ∧ v≤V ∧ Through P (v-1) ∧
      (∀ n, 0<n → 3*n+3<4*v → (P n ↔ P 1)) ∧
      (P (v-1) ↔ P 1) ∧ (P v ↔ P 1) ∧ (P (v+1) ↔ P 1) ∧ ¬(P (3*v) ↔ P 1) := by
  classical
  have ex : ∃ v, v%8=5 ∧ v≤V ∧ ¬(P (3*v) ↔ P v) := by
    by_contra! h
    exact fail h
  let v := Nat.find ex
  obtain ⟨bit,le,ne⟩ := (show v%8=5 ∧ v≤V ∧ ¬(P (3*v) ↔ P v) from Nat.find_spec ex)
  have pr : Through P (v-1) := by
    intro w b l
    by_contra h
    have : v≤w := Nat.find_min' ex ⟨b,by omega,h⟩
    omega
  have ok : ∀ n, 0<n → 3*n+3<4*v → (P n ↔ P 1) := by
    intro n p h
    have z : 3*n+3<4*(v-1+1) ∨ n%3=1 ∧ 2*n+1<3*(v-1+1) := by omega
    exact interval inv pr p z
  have mid := interval inv pr (by omega : 0<v) (by omega)
  refine ⟨v,bit,le,pr,ok,?_,mid,?_,fun a => ne (a.trans mid.symm)⟩
  · exact interval inv pr (by omega) (by omega)
  · rw [even inv (by omega : (v+1)%2=0)]
    exact interval inv pr (by omega) (by omega)

#print axioms companion
#print axioms unit
#print axioms interval
#print axioms first
end CollatzConjecture.B09RankInterval
