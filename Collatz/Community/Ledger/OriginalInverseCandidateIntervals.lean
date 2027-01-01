import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Ledger.SignedShortcutClock
import Collatz.Community.Ledger.TowerJumpIsCollatz

/-! The original bounded inverse test reduces to one short interval of
ordinary starting values per clock after normalization at the last paid point. -/
namespace CollatzConjecture.OriginalInverseCandidateIntervals

open Function
open TowerJumpIsCollatz (ss_even ss_odd)
open TriplingShortAncestorResidual (search search_iff)

private theorem step_le_double (x : ℕ) : shortcutStep x ≤ 2*x := by
  by_cases even : x%2=0
  · rw [ss_even _ even]
    omega
  · rw [ss_odd _ (by omega)]
    omega

/-- Integer affine upper bound along a segment that stays at or above its
positive starting value. -/
theorem upper_affine {j y : ℕ} (positive : 0 < y) (short : j ≤ y)
    (floor : ∀ i ≤ j, y ≤ shortcutStep^[i] y) :
    2^(j+1)*shortcutStep^[j] y ≤ 3^(shortcutOddCount j y)*(2*y+j) := by
  induction j with
  | zero =>
    change 2*y ≤ 1*(2*y+0)
    omega
  | succ j ih =>
    let x := shortcutStep^[j] y
    let a := shortcutOddCount j y
    have pre : 2^(j+1)*x ≤ 3^a*(2*y+j) :=
      ih (by omega) (fun i hi => floor i (by omega))
    have above : y ≤ x := floor j (by omega)
    have budget : 2^(j+1) ≤ 3^a*3 := by
      apply Nat.le_of_mul_le_mul_right _ positive
      calc
        2^(j+1)*y ≤ 2^(j+1)*x := Nat.mul_le_mul_left _ above
        _ ≤ 3^a*(2*y+j) := pre
        _ ≤ 3^a*(3*y) := Nat.mul_le_mul_left _ (by omega)
        _ = (3^a*3)*y := by ring
    have count : shortcutOddCount 1 x=if Even x then 0 else 1 := by
      change 0+(if Even x then 0 else 1)=_
      exact Nat.zero_add _
    rw [show j+1+1=(j+1)+1 by omega,pow_succ,iterate_succ_apply',shortcutOddCount_add]
    change (2^(j+1)*2)*shortcutStep x ≤ 3^(a+shortcutOddCount 1 x)*(2*y+(j+1))
    rw [count]
    by_cases even : Even x
    · rw [if_pos even,Nat.add_zero]
      have parity : x%2=0 := Nat.even_iff.mp even
      have step : 2*shortcutStep x=x := by rw [ss_even _ parity]; omega
      rw [mul_assoc,step]
      exact pre.trans (Nat.mul_le_mul_left _ (by omega))
    · rw [if_neg even,pow_succ,mul_assoc]
      have step : 2*shortcutStep x=3*x+1 := by
        have odd : x%2=1 := by have := Nat.even_iff.not.mp even; omega
        rw [ss_odd _ odd]
        omega
      rw [step]
      calc
        2^(j+1)*(3*x+1) = 3*(2^(j+1)*x)+2^(j+1) := by ring
        _ ≤ 3*(3^a*(2*y+j))+3^a*3 := Nat.add_le_add (Nat.mul_le_mul_left _ pre) budget
        _ = (3^a*3)*(2*y+(j+1)) := by ring

private theorem last_paid {B Z x j : ℕ} (large : 0 < B) (base : B ≤ Z)
    (fee : 196609*x ≤ B) (arrives : shortcutStep^[j] x=Z) :
    ∃ y m, 0 < m ∧ m ≤ j ∧ 196609*y ≤ B ∧ B < 2*196609*y ∧
      shortcutStep^[m] y=Z ∧ (∀ i ≤ m, y ≤ shortcutStep^[i] y) := by
  let available (i : ℕ) := 196609*shortcutStep^[i] x ≤ B
  let t := Nat.findGreatest available j
  let y := shortcutStep^[t] x
  let m := j-t
  have t_le : t ≤ j := Nat.findGreatest_le j
  have last : available t := Nat.findGreatest_spec (Nat.zero_le j) (show available 0 from fee)
  have bound {i : ℕ} (before : t < i) (small : i ≤ j) : ¬available i :=
    (Nat.findGreatest_eq_iff.mp (rfl : Nat.findGreatest available j=t)).2.2 before small
  have terminal : ¬available j := by dsimp [available]; rw [arrives]; omega
  have earlier : t < j := by by_contra! eq; have eq' : t=j := t_le.antisymm eq; exact terminal (eq' ▸ last)
  have paid : 196609*y ≤ B := last
  have next : B < 196609*shortcutStep y := by
    have fail := bound (Nat.lt_succ_self t) (by omega : t+1 ≤ j)
    change ¬(196609*shortcutStep^[t+1] x ≤ B) at fail
    rw [iterate_succ_apply'] at fail
    exact Nat.lt_of_not_ge fail
  have double : B < 2*196609*y := by
    have h := Nat.mul_le_mul_left 196609 (step_le_double y)
    omega
  have add (i : ℕ) : shortcutStep^[i] y=shortcutStep^[i+t] x := by
    dsimp [y]
    rw [iterate_add_apply]
  refine ⟨y,m,by dsimp [m]; omega,by dsimp [m]; omega,paid,double,?_,?_⟩
  · simpa only [add,Nat.sub_add_cancel t_le,m] using arrives
  · intro i within
    by_cases zero : i=0
    · subst i; exact le_rfl
    · have fail := bound (show t < i+t by omega) (show i+t ≤ j by dsimp [m] at within; omega)
      change ¬(196609*shortcutStep^[i+t] x ≤ B) at fail
      rw [←add] at fail
      omega

/-- A candidate gives the unique possible leading odd count at this clock,
and lies in the exact integer band of possible final affordable starts. -/
def Candidate (B Z j a y : ℕ) : Prop :=
  let q := (2^j*Z)/3^a
  a ≤ j ∧ 0 < y ∧ 196609*y ≤ B ∧ q-j ≤ y ∧ y ≤ q ∧
    2*196609*(2^j*Z) < 3*(3^a*B) ∧ 3^a*B < 2*196609*(2^j*Z)

theorem unique_odd_count {B Z j a b y z : ℕ} (l : Candidate B Z j a y)
    (r : Candidate B Z j b z) : a=b := by
  have conflict {c d : ℕ} (order : c < d)
      (lo : 2*196609*(2^j*Z) < 3*(3^c*B))
      (hi : 3^d*B < 2*196609*(2^j*Z)) : False := by
    have grows : 3^c*3 ≤ (3:ℕ)^d := by
      rw [←pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h := Nat.mul_le_mul_right B grows
    have eq : (3^c*3)*B=3*(3^c*B) := by ring
    omega
  obtain ⟨_,_,_,_,_,al,au⟩ := l
  obtain ⟨_,_,_,_,_,bl,bu⟩ := r
  rcases lt_trichotomy a b with h | h | h
  · exact (conflict h al bu).elim
  · exact h
  · exact (conflict h bl au).elim

/-- At most one odd count and at most `j+1` starts need checking at clock `j`. -/
theorem search_iff_intervals {B Z n : ℕ} (large : 2*196609*n < B) (base : B ≤ Z) :
    search B n Z = true ↔
    ∃ j ≤ n, 0 < j ∧ ∃ a y, Candidate B Z j a y ∧ shortcutStep^[j] y=Z := by
  rw [search_iff]
  constructor
  · rintro ⟨x,k,_,fee,k_le,arrives⟩
    obtain ⟨y,j,j_pos,j_le,yp,twice,path,floor⟩ := last_paid (by omega) base fee arrives
    let a := shortcutOddCount j y
    have eta : j < y := by omega
    have upper := upper_affine (by omega : 0 < y) eta.le floor
    rw [path] at upper
    change 2^(j+1)*Z ≤ 3^a*(2*y+j) at upper
    have lower := shortcutSlope_mul_le_shortcutIterate j y
    rw [shortcutSlope_eq_three_pow,path] at lower
    change 3^a*y ≤ 2^j*Z at lower
    have three_pos : 0 < (3:ℕ)^a := by positivity
    have radius : 2^j*Z ≤ 3^a*(y+j) := by
      have w := upper.trans (Nat.mul_le_mul_left (3^a) (show 2*y+j ≤ 2*(y+j) by omega))
      rw [pow_succ] at w
      have l : 2^j*2*Z=2*(2^j*Z) := by ring
      have r : 3^a*(2*(y+j))=2*(3^a*(y+j)) := by ring
      rw [l,r] at w
      omega
    have near₁ : (2^j*Z)/3^a ≤ y+j := by
      apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul three_pos).mpr
      have step : 3^a*(y+j)<3^a*(y+j+1) := Nat.mul_lt_mul_of_pos_left (by omega) three_pos
      exact radius.trans_lt (by simpa only [mul_comm] using step)
    have near₂ : y ≤ (2^j*Z)/3^a :=
      (Nat.le_div_iff_mul_le three_pos).mpr (by simpa only [mul_comm] using lower)
    have from_below : 2*196609*(2^j*Z) < 3*(3^a*B) := by
      calc
        2*196609*(2^j*Z) = 196609*(2^(j+1)*Z) := by rw [pow_succ]; ring
        _ ≤ 196609*(3^a*(2*y+j)) := Nat.mul_le_mul_left _ upper
        _ < 196609*(3^a*(3*y)) := by
          exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega) three_pos) (by decide)
        _ = (3*3^a)*(196609*y) := by ring
        _ ≤ (3*3^a)*B := Nat.mul_le_mul_left _ yp
        _ = 3*(3^a*B) := by ring
    have from_above : 3^a*B < 2*196609*(2^j*Z) := by
      calc
        3^a*B < 3^a*(2*196609*y) := Nat.mul_lt_mul_of_pos_left twice three_pos
        _ = (2*196609)*(3^a*y) := by ring
        _ ≤ 2*196609*(2^j*Z) := Nat.mul_le_mul_left _ lower
    exact ⟨j,j_le.trans k_le,j_pos,a,y,
      ⟨shortcutOddCount_le _ _,by omega,yp,by omega,near₂,from_below,from_above⟩,path⟩
  · rintro ⟨j,j_le,_,a,y,h,path⟩
    exact ⟨y,j,h.2.1,h.2.2.1,j_le,path⟩

#print axioms upper_affine
#print axioms unique_odd_count
#print axioms search_iff_intervals
end CollatzConjecture.OriginalInverseCandidateIntervals
