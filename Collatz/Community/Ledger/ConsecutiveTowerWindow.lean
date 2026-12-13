import Collatz.Community.Ledger.PhysicalBinaryRank
import Collatz.Community.Ledger.DeepTowerJumpTwo
import Mathlib.Data.Nat.Factorization.Basic

/-!
# A directed successor rule at the two original ranks

The query at t joins the consecutive integers 72t+16 and 72t+17.
The physical binary price replaces the factors of three in 4t+1 by twos.
Both ranked formulations retain the project's Below and covered predicate.
Taking the complement of an invariant label supplies the reverse implication.
The directed successor rule remains open.
-/

namespace CollatzConjecture.ConsecutiveTowerWindow

open PhysicalBinaryRank
open TriplingOneFamilySparseRequests (Q)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyChainEndToEnd (V)

/-- The physical index of the consecutive pair with parameter t. -/
def price (t : ℕ) : ℕ :=
  let s := (4*t+1).factorization 3
  2^s*((4*t+1)/3^s)

theorem price_eq {s w t : ℕ} (form : 4*t+1=3^s*w) (unit : w%3≠0) :
    price t=2^s*w := by
  have wp : 0<w := by by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at unit
  have nd : ¬3 ∣ w := fun h => unit (Nat.mod_eq_zero_of_dvd h)
  have fac : (4*t+1).factorization 3=s := by
    rw [form,Nat.factorization_mul (by positivity) wp.ne',Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_three,Nat.factorization_eq_zero_of_not_dvd nd,Nat.add_zero]
  unfold price
  simp only [fac]
  rw [form,Nat.mul_div_cancel_left _ (by positivity)]

/-- All consecutive pairs in the progression have an original unit index. -/
theorem index_exists (t : ℕ) :
    ∃ s w : ℕ, Odd w ∧ w%3≠0 ∧ 4*t+1=3^s*w ∧ price t=2^s*w := by
  obtain ⟨s,w,unit,form⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (show 4*t+1≠0 by omega) 3 (by decide)
  have wu : w%3≠0 := fun r => unit (Nat.dvd_of_mod_eq_zero r)
  have ow : Odd w := by
    apply Nat.odd_iff.mpr
    by_contra! notOdd
    have hw : w%2=0 := by omega
    have m : (4*t+1)%2=0 := by rw [form,Nat.mul_mod,hw]; simp
    omega
  exact ⟨s,w,ow,wu,form,price_eq form wu⟩

/-- One shortcut on each consecutive input produces the corresponding
canonical tower arm. -/
theorem tower_iff_successor {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {s w t : ℕ} (form : 4*t+1=3^s*w) :
    Tower P s w ↔ (P (72*t+16) ↔ P (72*t+17)) := by
  have c : 3^(s+2)*w=36*t+9 := by
    calc 3^(s+2)*w=9*(3^s*w) := by rw [pow_add];ring
         _ = _ := by rw [←form];ring
  have c' : 3^(s+3)*w=108*t+27 := by
    calc 3^(s+3)*w=3*(3^(s+2)*w) := by rw [show s+3=s+2+1 by omega,pow_succ];ring
         _ = _ := by rw [c];ring
  have a : shortcutStep (72*t+16)=3^(s+2)*w-1 := by
    rw [TowerJumpIsCollatz.ss_even _ (by omega),c];omega
  have b : shortcutStep (72*t+17)=3^(s+3)*w-1 := by
    rw [TowerJumpIsCollatz.ss_odd _ (by omega),c'];omega
  exact iff_congr (a ▸ (inv (72*t+16))).symm (b ▸ (inv (72*t+17))).symm

def Successors (P : ℕ → Prop) (den cap : ℕ) (covered : ℕ → Prop) : Prop :=
  ∀ t, den*price t≤cap → ¬covered (price t) → (P (72*t+16) ↔ P (72*t+17))

def Directed (P : ℕ → Prop) (den cap : ℕ) (covered : ℕ → Prop) : Prop :=
  ∀ t, den*price t≤cap → ¬covered (price t) → P (72*t+16) → P (72*t+17)

theorem unit_iff_successors {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (den cap : ℕ) (covered : ℕ → Prop) :
    UnitWindow P den cap covered ↔ Successors P den cap covered := by
  constructor
  · intro h t fee fresh
    obtain ⟨s,w,ow,wu,form,ep⟩ := index_exists t
    exact (tower_iff_successor inv form).mp
      (h s w ow wu (by rw [←form];omega) (ep ▸ fee) (ep ▸ fresh))
  · intro h s w _ wu near fee fresh
    let t := (3^s*w)/4
    have form : 4*t+1=3^s*w := by dsimp [t];omega
    have ep := price_eq form wu
    exact (tower_iff_successor inv form).mpr (h t (by rwa [ep]) (by rwa [ep]))

private theorem directed_pair {P : ℕ → Prop} {d cap : ℕ} {covered : ℕ → Prop}
    (fwd : Directed P d cap covered) (neg : Directed (fun n => ¬P n) d cap covered) :
    Successors P d cap covered := by
  classical
  intro t fee fresh
  exact ⟨fwd t fee fresh,fun h => by_contra (fun h' => neg t fee fresh h' h)⟩

private theorem below_complement {P : ℕ → Prop} {v : ℕ → ℕ} {B : ℕ}
    (h : TriplingAgreementBelowWith v P B) : TriplingAgreementBelowWith v (fun n => ¬P n) B :=
  fun c pos phase fee => not_congr (h c pos phase fee)

def SparseDirected : Prop :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0<B → S B → Residual4 B →
    TriplingAgreementBelowWith V P B →
      Directed P 2 B (fun u => 196609*(8*u-1)≤B ∨ EarlierSparse B u)

def ThreeDirected : Prop :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, TriplingNineStackedThree.Bottom B →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
      Directed P (threeDen B) (threeCap B) (threeCovered B)

theorem sparse_units_iff_directed : SparseUnitTest ↔ SparseDirected := by
  constructor
  · intro h P inv B pos live r4 below t fee fresh
    exact ((unit_iff_successors inv _ _ _).mp (h P inv B pos live r4 below) t fee fresh).mp
  · intro h P inv B pos live r4 below
    apply (unit_iff_successors inv _ _ _).mpr
    exact directed_pair (h P inv B pos live r4 below)
      (h (fun n => ¬P n) (fun n => not_congr (inv n)) B pos live r4 (below_complement below))

theorem three_units_iff_directed : ThreeUnitTest ↔ ThreeDirected := by
  constructor
  · intro h P inv B bot below t fee fresh
    exact ((unit_iff_successors inv _ _ _).mp (h P inv B bot below) t fee fresh).mp
  · intro h P inv B bot below
    apply (unit_iff_successors inv _ _ _).mpr
    exact directed_pair (h P inv B bot below)
      (h (fun n => ¬P n) (fun n => not_congr (inv n)) B bot (below_complement below))

theorem collatz_iff_sparse_directed :
    (∀ n, 0<n → ReachesOne n) ↔ SparseDirected :=
  collatz_iff_sparse_units.trans sparse_units_iff_directed

theorem collatz_iff_three_directed :
    (∀ n, 0<n → ReachesOne n) ↔ ThreeDirected :=
  collatz_iff_three_units.trans three_units_iff_directed

/-- The unranked ReachesOne implication alone suffices at every t. -/
theorem collatz_iff_successor :
    (∀ n, 0<n → ReachesOne n) ↔ ∀ t : ℕ, ReachesOne (72*t+16) → ReachesOne (72*t+17) := by
  constructor
  · exact fun all t _ => all _ (by omega)
  · intro h
    apply DeepTowerJumpTwo.collatz_iff_nine_progression.mpr
    intro t lo
    have inv := OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
    have half (x : ℕ) : ReachesOne (2*x) ↔ ReachesOne x := by
      simpa only [TowerJumpIsCollatz.ss_even _ (show (2*x)%2=0 by omega),
        show 2*x/2=x by omega] using inv (2*x)
    have a : ReachesOne (72*t+16) := by
      rw [show 72*t+16=2*(2*(2*(9*t+2))) by ring,half,half,half]
      exact lo
    have step (x y : ℕ) (e : shortcutStep x=y) : ReachesOne x → ReachesOne y :=
      e ▸ (inv x).mp
    exact step _ _ (by rw [TowerJumpIsCollatz.ss_odd _ (by omega)];omega)
      (step (12*(9*t+2)+2) (6*(9*t+2)+1)
        (by rw [TowerJumpIsCollatz.ss_even _ (by omega)];omega)
        (step (72*t+17) _ (by rw [TowerJumpIsCollatz.ss_odd _ (by omega)];omega) (h t a)))

#print axioms unit_iff_successors
#print axioms collatz_iff_sparse_directed
#print axioms collatz_iff_three_directed
#print axioms collatz_iff_successor

end CollatzConjecture.ConsecutiveTowerWindow
