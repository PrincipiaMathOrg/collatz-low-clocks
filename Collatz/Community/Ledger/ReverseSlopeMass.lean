import Collatz.Community.Ledger.PairedSignedOddMinima
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform upper measure for reverse words starting on a progression
whose stride is prime to three. Words are actual shortcut trajectories.
Only the number of odd departures is bounded. -/
namespace CollatzConjecture.ReverseSlopeMass
open Function NegBarrier

private theorem last (j y : ℕ) :
    odds shortcutStep (j+1) y =
      odds shortcutStep j y + (shortcutStep^[j] y)%2 := by
  induction j generalizing y with
  | zero => simp [odds]
  | succ j ih =>
    rw [odds,ih,show odds shortcutStep (j+1) y = odds shortcutStep j (shortcutStep y) + y%2 by rfl,iterate_succ_apply]
    omega

/-- A reverse path using k or fewer odd steps and ending at relative
slope at most one, with initial slope p/q. -/
def Dip (k x p q : ℕ) : Prop :=
  ∃ y j, shortcutStep^[j] y=x ∧ odds shortcutStep j y ≤ k ∧
    p*2^j ≤ q*3^(odds shortcutStep j y)

private def Short (n k x p q : ℕ) : Prop :=
  ∃ y j, j ≤ n ∧ shortcutStep^[j] y=x ∧ odds shortcutStep j y ≤ k ∧
    p*2^j ≤ q*3^(odds shortcutStep j y)

private theorem first_move {n k x p q : ℕ} (high : q < p)
    (h : Short (n+1) k x p q) :
    Short n k (2*x) (2*p) q ∨
      (0 < k ∧ x%3=2 ∧ Short n (k-1) ((2*x-1)/3) (2*p) (3*q)) := by
  obtain ⟨y,j,le,e,b,r⟩ := h
  cases j with
  | zero => simp [odds] at r; omega
  | succ j =>
    rw [iterate_succ_apply'] at e
    rw [last] at b r
    rw [pow_succ' 2 j,←mul_assoc,mul_comm p 2] at r
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[j] y) with u | u
    · rw [shortcutStep_of_mod_two_eq_zero u] at e
      rw [u] at b r
      exact Or.inl ⟨y,j,by omega,by omega,b,r⟩
    · rw [shortcutStep_of_mod_two_eq_one u] at e
      rw [u] at b r
      rw [pow_succ',←mul_assoc q,mul_comm q 3] at r
      exact Or.inr ⟨by omega,by omega,y,j,by omega,by omega,by omega,r⟩

private theorem same_digit {a b i j : ℕ} (unit : b%3 ≠ 0)
    (hi : (a+b*i)%3=2) (hj : (a+b*j)%3=2) : i%3=j%3 := by
  rw [Nat.add_mod,Nat.mul_mod] at hi hj
  rcases (show b%3=1 ∨ b%3=2 by omega) with h|h <;>
    rw [h] at hi hj <;> omega

private theorem after_odd (a b i : ℕ) :
    (2*(a+b*i)-1)/3 = (2*(a+b*(i%3))-1)/3+2*b*(i/3) ∨ a+b*(i%3)=0 := by
  by_cases z : a+b*(i%3)=0
  · exact Or.inr z
  left
  have e : a+b*i = a+b*(i%3)+3*(b*(i/3)) := by
    calc
      _ = a+b*(i%3+3*(i/3)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [e,mul_assoc 2 b]
  omega

open Classical in
private noncomputable def hits (n k a b p q : ℕ) :=
  (Finset.range (3^k)).filter (fun i => Short n k (a+b*i) p q)


private theorem split_count {n k a b p q : ℕ} (unit : b%3 ≠ 0) (high : q < p) :
    ∃ c, (hits (n+1) (k+1) a b p q).card ≤
      (hits n (k+1) (2*a) (2*b) (2*p) q).card + (hits n k c (2*b) (2*p) (3*q)).card := by
  classical
  let allhits := hits (n+1) (k+1) a b p q
  let ev := hits n (k+1) (2*a) (2*b) (2*p) q
  let rest := allhits \ ev
  have edge (i : ℕ) (h : i ∈ rest) :
      i < 3^(k+1) ∧ (a+b*i)%3=2 ∧ Short n k ((2*(a+b*i)-1)/3) (2*p) (3*q) := by
    obtain ⟨e,d⟩ := Finset.mem_sdiff.mp h
    obtain ⟨l,w⟩ := Finset.mem_filter.mp e
    rcases first_move high w with same | ⟨_,modi,next⟩
    · rw [mul_add,← mul_assoc] at same
      exact (d (Finset.mem_filter.mpr ⟨l,same⟩)).elim
    · exact ⟨Finset.mem_range.mp l, modi,next⟩
  have sub : allhits ⊆ ev ∪ rest := by
    intro i hi
    by_cases h : i ∈ ev
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  by_cases ex : rest.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp ex,Finset.card_empty,add_zero] at bound
    exact ⟨0, bound.trans (Nat.le_add_right _ _)⟩
  obtain ⟨i0,mem⟩ := ex
  let c := (2*(a+b*(i0%3))-1)/3
  refine ⟨c,bound.trans (Nat.add_le_add_left ?_ _)⟩
  apply Finset.card_le_card_of_injOn (fun i => i/3)
  · intro i hi
    obtain ⟨l,m,t⟩ := edge i hi
    rw [pow_succ] at l
    have r := same_digit unit m (edge i0 mem).2.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),?_⟩
    rcases after_odd a b i with e | z
    · rwa [e,r] at t
    · have u : (a+b*(i%3))%3=2 := by
        rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]
        rwa [Nat.add_mod,Nat.mul_mod] at m
      rw [z] at u
      contradiction
  · intro i hi j hj eq
    have r := same_digit unit (edge i hi).2.1 (edge j hj).2.1
    dsimp at eq
    omega

private theorem short_bound (n k a b p q : ℕ) (unit : b%3 ≠ 0) :
    (hits n k a b p q).card * p^2 ≤ 3^k*q^2 := by
  classical
  induction n generalizing k a b p q with
  | zero =>
    by_cases hi : p ≤ q
    · have h : (hits 0 k a b p q).card ≤ 3^k := by
        classical
        unfold hits
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
      exact Nat.mul_le_mul h (Nat.pow_le_pow_left hi _)
    have empty : hits 0 k a b p q = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i h
      obtain ⟨_,y,j,le,_,_,e⟩ := Finset.mem_filter.mp h
      have j0 : j=0 := by omega
      subst j
      simp [odds] at e
      omega
    simp [empty]
  | succ n ih =>
    by_cases hi : p ≤ q
    · have h : (hits (n+1) k a b p q).card ≤ 3^k := by
        classical
        unfold hits
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
      exact Nat.mul_le_mul h (Nat.pow_le_pow_left hi _)
    cases k with
    | zero =>
      have empty : hits (n+1) 0 a b p q = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i h
        obtain ⟨_,y,j,_,_,le,e⟩ := Finset.mem_filter.mp h
        rw [Nat.eq_zero_of_le_zero le,pow_zero,mul_one] at e
        have := Nat.le_mul_of_pos_right p (by positivity : 0 < 2^j)
        omega
      simp [empty]
    | succ k =>
      have u : 2*b%3 ≠ 0 := by omega
      obtain ⟨c,e⟩ := split_count (n:=n) (k:=k) (a:=a) unit (lt_of_not_ge hi)
      have l := ih (k+1) (2*a) (2*b) (2*p) q u
      have r := ih k c (2*b) (2*p) (3*q) u
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
      calc
        _ = (hits (n+1) (k+1) a b p q).card*(2*p)^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right ((2*p)^2) e
        _ ≤ 3^(k+1)*q^2 + 3^k*(3*q)^2 := by rw [add_mul]; exact Nat.add_le_add l r
        _ = _ := by rw [pow_succ]; ring

open Classical in
noncomputable def bad (k a b p q : ℕ) : Finset ℕ :=
  (Finset.range (3^k)).filter (fun i => Dip k (a+b*i) p q)

/-- At relative slope p/q, on an arithmetic progression of stride
coprime to three, at most a fraction (q/p)^2 of the 3^k parameters
admit any reverse path attaining relative slope at most one and
using at most k odd moves. No bound on even moves is imposed. -/
theorem mass (k a b p q : ℕ) (unit : b%3 ≠ 0) :
    (bad k a b p q).card * p^2 ≤ 3^k*q^2 := by
  classical
  let s := bad k a b p q
  have ex : ∀ i, ∃ n, i ∈ s → Short n k (a+b*i) p q := by
    intro i
    by_cases h : i ∈ s
    · obtain ⟨_,y,j,e,d,l⟩ := Finset.mem_filter.mp h
      exact ⟨j,fun _ => ⟨y,j,le_rfl,e,d,l⟩⟩
    · exact ⟨0,fun z => (h z).elim⟩
  choose f hf using ex
  have cover : s ⊆ hits (s.sup f) k a b p q := by
    intro i hi
    obtain ⟨y,j,l,e,d,h⟩ := hf i hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,y,j,l.trans (Finset.le_sup hi),e,d,h⟩
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card cover)).trans (short_bound _ _ _ _ _ _ unit)

#print axioms mass
end CollatzConjecture.ReverseSlopeMass

/-! A smaller visitor with bounded odd count at any early clock
also has bounded total length and a necessary slope inequality. -/

namespace CollatzConjecture.BoundaryVisitor
open Function NegBarrier

private theorem one (x : ℕ) :
    3^(x%2)*x ≤ 2*shortcutStep x ∧
    (∀ n : ℕ, 2*(shortcutStep x+2^n) ≤ 3^(x%2)*(x+2^(n+1))) ∧
    shortcutStep x ≤ 2^(x%2)*x := by
  rcases Nat.mod_two_eq_zero_or_one x with e | e
  · rw [shortcutStep_of_mod_two_eq_zero e,e,pow_zero,pow_zero]
    refine ⟨by omega,fun n => ?_,by omega⟩
    rw [pow_succ]; omega
  · rw [shortcutStep_of_mod_two_eq_one e,e,pow_one,pow_one]
    refine ⟨by omega,fun n => ?_,by omega⟩
    have hh : 0 < 2^n := by positivity
    rw [pow_succ]; omega

theorem estimates (x n : ℕ) :
    3^(odds shortcutStep n x)*x ≤ 2^n*shortcutStep^[n] x ∧
    2^n*shortcutStep^[n] x < 3^(odds shortcutStep n x)*(x+2^n) ∧
    shortcutStep^[n] x ≤ 2^(odds shortcutStep n x)*x := by
  induction n generalizing x with
  | zero => simp [odds]
  | succ n ih =>
    obtain ⟨lo,hi,price⟩ := ih (shortcutStep x)
    obtain ⟨a,b,c⟩ := one x
    rw [iterate_succ_apply,odds,pow_add 3,pow_add 2 (odds shortcutStep n (shortcutStep x)),
        pow_succ' 2 n,mul_assoc 2 (2^n)]
    refine ⟨?_,?_,?_⟩
    · rw [mul_assoc]
      exact (Nat.mul_le_mul_left _ a).trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ lo)
    · refine (Nat.mul_lt_mul_of_pos_left hi (by decide : 0 < 2)).trans_le ?_
      rw [mul_left_comm,mul_assoc _ _ (x+_)]
      simpa only [pow_succ' 2 n] using Nat.mul_le_mul_left (3^(odds shortcutStep n (shortcutStep x))) (b n)
    · rw [mul_assoc]
      exact price.trans (Nat.mul_le_mul_left _ c)

private theorem arithmetic {P Q x y z : ℕ} (gap : Q*(Q+1) < x)
    (le : y ≤ x) (hz : z ≤ P)
    (ineq : P*x < Q*(y+z)) : P ≤ Q := by
  by_contra! lt
  have lb : P ≤ (P-Q)*(Q+1) := by
    have h := Nat.mul_le_mul_right Q (show 1 ≤ P-Q by omega)
    rw [mul_add,mul_one]
    omega
  have h : Q*z < (P-Q)*x := by
    calc
      Q*z ≤ Q*((P-Q)*(Q+1)) := Nat.mul_le_mul_left _ (hz.trans lb)
      _ = (P-Q)*(Q*(Q+1)) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left gap (by omega)
  rw [Nat.sub_mul] at h
  have hx := Nat.mul_le_mul_left Q le
  rw [mul_add] at ineq
  omega

/-- If a smaller input reaches the i-th iterate using at most J odd
departures, its unrestricted clock has a finite bound. The comparable
multiplier inequality excludes every inverse slope greater than one. -/
theorem early {x y i j J : ℕ} (small : y ≤ x) (limit : odds shortcutStep j y ≤ J)
    (big : (2^i*3^J)*(2^i*3^J+1) < x) (meet : shortcutStep^[i] x = shortcutStep^[j] y) :
    2^j*3^(odds shortcutStep i x) ≤ 2^i*3^(odds shortcutStep j y) ∧ j ≤ i+2*J := by
  have l := (estimates x i).1
  have h := (estimates y j).2.1
  rw [meet] at l
  have b := Nat.mul_le_mul_left (2^i) (Nat.pow_le_pow_right (by decide : 0 < 3) limit)
  have stop := lt_of_le_of_lt (Nat.mul_le_mul b (Nat.add_le_add_right b 1)) big
  have base : 2^j ≤ 2^j*3^(odds shortcutStep i x) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have ratio : 2^j*3^(odds shortcutStep i x) ≤ 2^i*3^(odds shortcutStep j y) := by
    apply arithmetic stop small base
    rw [mul_assoc,mul_assoc (2^i)]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left (2^j) l)
    rw [mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left h (by positivity)
  refine ⟨ratio,?_⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add,pow_mul]
  exact base.trans (ratio.trans (b.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _))))

theorem late {x y i j J : ℕ} (small : y < x) (limit : odds shortcutStep j y ≤ J)
    (large : 2^J*x ≤ shortcutStep^[i] x) :
    shortcutStep^[i] x ≠ shortcutStep^[j] y := by
  have h := (estimates y j).2.2
  have k := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0 < 2) limit)
  exact (lt_of_le_of_lt (h.trans k)
    ((Nat.mul_lt_mul_of_pos_left small (by positivity : 0 < 2^J)).trans_le large)).ne'


/-- A direct height formulation. No bound on j or on its even
departures is supplied. -/
theorem height {x y i j J H : ℕ} (small : y < x)
    (limit : odds shortcutStep j y ≤ J) (lower : 2^H ≤ x)
    (budget : 100000*J ≤ H) (positive : 100 ≤ H)
    (first : i ≤ 11+H/4) (meet : shortcutStep^[i] x = shortcutStep^[j] y) :
    2^j*3^(odds shortcutStep i x) ≤ 2^i*3^(odds shortcutStep j y) ∧
      j ≤ i+2*J := by
  apply early small.le limit _ meet
  let Q := 2^i*3^J
  have bound : Q ≤ 2^(i+2*J) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _)
  have pos : 0 < Q := by unfold Q; positivity
  calc
    Q*(Q+1) ≤ Q*(2*Q) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 2^(i+2*J)*(2*2^(i+2*J)) := Nat.mul_le_mul bound (Nat.mul_le_mul_left _ bound)
    _ = 2^(i+2*J+(i+2*J+1)) := by rw [pow_add 2 (i+2*J) (i+2*J+1),pow_succ' 2 (i+2*J)]
    _ < 2^H := Nat.pow_lt_pow_right (by decide) (by omega)
    _ ≤ x := lower

#print axioms height
#print axioms early
#print axioms late
end CollatzConjecture.BoundaryVisitor
