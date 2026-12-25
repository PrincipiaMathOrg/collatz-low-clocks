import Collatz.Community.Ledger.B09ThinCore

/-! An explicit representative for the label of any point in Room,
under Thin alone. It is found without looking at the label. -/
namespace CollatzConjecture.B09FirstHop
open B09ThinCore
open AdjacentSmoothTransport B09BottomDescent B09FixedHop B09RankInterval B09AfterHop
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

def point (n : ℕ) : ℕ :=
  if _h : 1<n then
    if (hop n).2=0 then point (hop n).1 else (hop n).2
  else 0
termination_by n
decreasing_by exact (bounds _h).2.1

def Good (v : ℕ) := v=0 ∨ v%8=5

def Test (P : ℕ → Prop) (v : ℕ) := v%8=5 → (P (3*v) ↔ P v)

theorem zero (P : ℕ → Prop) : Test P 0 := by simp [Test]

theorem bound (n : ℕ) : Good (point n) ∧ 4*point n≤3*n+3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [point]
    split_ifs with h w
    · have lt := (bounds h).2.1
      have a := ih _ lt
      exact ⟨a.1,by omega⟩
    · have g := (bounds h).2.2 w
      exact ⟨Or.inr g.1,g.2.1⟩
    · exact ⟨Or.inl rfl,by omega⟩

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem sound {V : ℕ} (t : Thin P V) (n : ℕ) (pos : 0<n) (fee : Room V n) :
    (P n ↔ P 1) ↔ Test P (point n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [point]
    split_ifs with h w
    · have a := align inv h
      have b := advance fee
      unfold Align at a
      rw [ite_eq_left w] at a b
      rw [a];exact ih _ (bounds h).2.1 (bounds h).1 b
    · have a := align inv h
      have b := advance fee
      unfold Align at a
      rw [ite_eq_right w] at a b
      have u := ((bounds h).2.2 w).1
      have y := a.2.trans (low_thin inv t (bounds h).1 b)
      unfold Test
      rw [a.1,y,show ((hop n).2%8=5) = True from eq_true u,true_implies]
    · rw [show n=1 by omega]
      exact iff_of_true Iff.rfl (zero P)

theorem pair {V m n : ℕ} (t : Thin P V) (pm : 0 < m) (pn : 0<n)
    (fm : Room V m) (fn : Room V n) :
    (P m ↔ P n) ↔ (Test P (point m) ↔ Test P (point n)) := by
  rw [←sound inv t m pm fm,←sound inv t n pn fn]
  generalize P m=A
  generalize P n=B
  generalize P 1=C
  tauto

/-- If a discrepancy survives, both the indicated point and the
original label witness the failure. -/
theorem failure {V n : ℕ} (t : Through P V) (pos : 0<n)
    (fee : Room V n) (bad : ¬(P n ↔ P 1)) :
    V<point n ∧ (point n)%8=5 ∧ 4*point n≤3*n+3 ∧ ¬(P (3*point n) ↔ P (point n)) := by
  have e : ¬Test P (point n) := fun h => bad ((sound inv (ofThrough t) n pos fee).mpr h)
  unfold Test at e
  have a : (point n)%8=5 := by by_contra z;exact e (fun h => False.elim (z h))
  exact ⟨Nat.lt_of_not_ge (fun d => e (fun b => t _ b d)),a,(bound n).2,fun h => e (fun _ => h)⟩

#print axioms zero
#print axioms bound
#print axioms sound
#print axioms pair
#print axioms failure
end CollatzConjecture.B09FirstHop
