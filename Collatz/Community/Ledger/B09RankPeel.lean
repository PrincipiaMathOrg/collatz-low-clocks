import Collatz.Community.Ledger.B09DirectRank

/-! A single exit for U, A and B at every odd-run length. The only
induction hypothesis is B09DirectRank.Tests P (r-1). In particular
no use is made of Earlier in the larger grammar. -/
namespace CollatzConjecture.B09RankPeel
open AdjacentSmoothTransport B09BottomDescent B09DirectRank
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000

/-- For A use the two-step predecessor, for U and B use the test value. -/
inductive Start : ℕ → ℕ → ℕ → Prop
  | u {x : ℕ} (high : 118≤x) (bit : x%4=2) (trit : x%3=0 ∨ x%9=5) :
      Start (3*x-11) (3*x-11) (98*x)
  | a {x : ℕ} (high : 118≤x) (bit : x%2=0) (trit : x%3=0) :
      Start (9*x-19) (4*x-9) (148*x)
  | b {x : ℕ} (high : 118≤x) (bit : x%4=3) :
      Start (9*x-8) (9*x-8) (168*x)

theorem prices {y n r : ℕ} (s : Start y n r) :
    3≤n ∧ n%4=3 ∧ n%3≠2 ∧ 37*((n-1)/2)+333<r ∧ r≤37*n+333 := by
  cases s <;> omega

theorem split (a : ℕ) (ha : 0<a) : ∃ d q : ℕ, a=2^d*q ∧ q%2=1 := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases even : a%2=0
    · obtain ⟨d,q,eq,odd⟩ := ih (a/2) (by omega) (by omega)
      exact ⟨d+1,q,by rw [pow_succ',Nat.mul_assoc,←eq];omega,odd⟩
    exact ⟨0,a,by simp,by omega⟩

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem source {y n r : ℕ} (s : Start y n r) : P y ↔ P n := by
  cases s with
  | u | b => rfl
  | @a x _ _ _ =>
    symm
    exact (odd_label inv (y:=6*x-13) (by omega) (by omega)).trans
      (odd_label inv (by omega) (by omega))

private theorem pair {u : ℕ} (last : u%4=3) :
    P (3*u-1) ↔ P (u-1) := by
  have e : shortcutStep (shortcutStep (3*u-1)) =
      shortcutStep (shortcutStep (u-1)) := by
    simp only [shortcutStep,Nat.even_iff];split_ifs <;> omega
  exact ((inv _).trans (inv _)).trans
    ((iff_of_eq (congrArg P e)).trans ((inv _).trans (inv _)).symm)

/-- The normalized odd core selects a direction. -/
theorem halve {n d q : ℕ} (eq : n+1=2^(d+1)*q) (end1 : (3^(d+1)*q)%4=1) :
    P n ↔ P ((n-1)/2) := by
  rw [pow_succ',Nat.mul_assoc] at eq end1
  have e := pair inv (u:=3^d*q) (by clear * - end1;omega)
  rw [show (n-1)/2=2^d*q-1 by clear * - eq;omega,
      show n=2^(d+1)*q-1 by rw [←show n+1=2^(d+1)*q by rw [pow_succ',Nat.mul_assoc,←eq]];omega,
      shortcutLabel_two_pow_mul_sub_one inv,shortcutLabel_two_pow_mul_sub_one inv,
      pow_succ',Nat.mul_assoc]
  exact e

theorem longer {n d q : ℕ} (eq : n+1=2^d*q) (end3 : (3^d*q)%4=3) :
    P n ↔ P (2*n+1) := by
  rw [show 2*n+1=2^(d+1)*q-1 by rw [pow_succ',Nat.mul_assoc,←eq];omega,
      show n=2^d*q-1 by omega,shortcutLabel_two_pow_mul_sub_one inv,
      shortcutLabel_two_pow_mul_sub_one inv,pow_succ',Nat.mul_assoc]
  exact (pair inv end3).symm

variable {H : ℕ} (paid : Paid P H) (base : 2048*1100<H)
include paid base

theorem exit {y n r d q : ℕ} (s : Start y n r) (prev : Tests P (r-1))
    (eq : n+1=2^(d+1)*q) (end1 : (3^(d+1)*q)%4=1) : P y ↔ P 1 := by
  obtain ⟨p,_,_,h,_⟩ := prices s
  exact (source inv s).trans ((halve inv eq end1).trans
    (cover inv paid base prev (by clear * - p;omega) (by clear * - h;omega)))

/-- No failure is lost by retaining only starts with exactly one
halving after the first full run of odd inputs. -/
theorem first {L : ℕ} (fail : ¬ Tests P L) :
    ∃ y n r d q : ℕ, Start y n r ∧ r≤L ∧ Tests P (r-1) ∧
      n+1=2^(d+2)*q ∧ q%2=1 ∧ (3^(d+2)*q)%4=3 ∧
      (P n ↔ P (2*n+1)) ∧ ¬(P n ↔ P 1) := by
  obtain ⟨x,y,r,row,hx,le,bad,prev,_⟩ := B09DirectRank.first inv paid base fail
  obtain ⟨n,s⟩ : ∃ n, Start y n r := by
    cases row with
    | u a b => exact ⟨_,Start.u hx a b⟩
    | a a b => exact ⟨_,Start.a hx a b⟩
    | b a => exact ⟨_,Start.b hx a⟩
  have bit := (prices s).2.1
  obtain ⟨d,q,e,o⟩ := split ((n+1)/4) (by omega)
  have f : n+1=2^(d+2)*q := by rw [pow_add, Nat.mul_comm (2^d),Nat.mul_assoc,←e];omega
  have end3 : (3^(d+2)*q)%4=3 := by
    have p : (3^(d+2)*q)%2=1 := by
      rw [Nat.mul_mod,Nat.pow_mod];simp [o]
    by_contra ne
    exact bad (exit inv paid base s prev (d:=d+1) f (by change (3^(d+2)*q)%4=1;clear * - ne p;omega))
  exact ⟨y,n,r,d,q,s,le,prev,f,o,end3,longer inv f end3,fun k => bad ((source inv s).trans k)⟩

#print axioms prices
#print axioms split
#print axioms source
#print axioms halve
#print axioms longer
#print axioms exit
#print axioms first
end CollatzConjecture.B09RankPeel
