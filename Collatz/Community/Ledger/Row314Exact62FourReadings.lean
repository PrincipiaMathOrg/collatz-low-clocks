import Collatz.Community.Ledger.Row314Exact62CouponSwitch
import Mathlib.Tactic.Ring

namespace CollatzConjecture.Row314Exact62FourReadings

open Row314SmallerTransfers (Meets)

/-- The exceptional integer shapes in the three-square theorem. -/
def excluded (n : ℕ) : Prop := ∃ a b : ℕ, n = 4^a * (8*b+7)

private theorem four_cancel (n : ℕ) : excluded (4*n) ↔ excluded n := by
  constructor
  · rintro ⟨a,b,hit⟩
    cases a with
    | zero => simp only [pow_zero,one_mul] at hit; omega
    | succ a =>
      refine ⟨a,b,?_⟩
      rw [pow_succ] at hit
      have eq : 4 * n = 4 * (4 ^ a * (8*b+7)) := by rw [hit]; ring
      omega
  · rintro ⟨a,b,rfl⟩
    exact ⟨a+1,b,by rw [pow_succ]; ring⟩

private theorem odd_test {n : ℕ} (h : n % 4 ≠ 0) : excluded n ↔ n%8=7 := by
  constructor
  · rintro ⟨a,b,rfl⟩
    cases a with
    | zero => simp
    | succ a =>
      rw [pow_succ] at h
      have eq : 4^a*4*(8*b+7)=4*(4^a*(8*b+7)) := by ring
      rw [eq] at h
      omega
  · intro v
    exact ⟨0,n/8,by simp; omega⟩

/-- All four physical-degree coefficients are positive precisely when these four
three-square exceptional shapes are absent. -/
def four (W : ℕ) : Prop :=
  ¬excluded (7*W) ∧ ¬excluded (3*W) ∧ ¬excluded (2*W) ∧ ¬excluded (10*W)

private theorem scale (W : ℕ) : four (4*W) ↔ four W := by
  simp only [four, show 7*(4*W)=4*(7*W) by omega, show 3*(4*W)=4*(3*W) by omega,
    show 2*(4*W)=4*(2*W) by omega, show 10*(4*W)=4*(10*W) by omega, four_cancel]

/-- The coefficient sign test at every possible opening length. -/
theorem sign_iff (a w : ℕ) (odd : w%2=1) :
    four (2^a*w) ↔ (3^a*w)%4=3 := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rcases a with _ | a
    · simp only [pow_zero,one_mul,four]
      rw [odd_test (by omega),odd_test (by omega),odd_test (by omega),odd_test (by omega)]
      omega
    · rcases a with _ | a
      · change four (2*w) ↔ (3*w)%4=3
        unfold four
        rw [show 2*(2*w)=4*w by omega,show 10*(2*w)=4*(5*w) by omega,four_cancel,four_cancel]
        rw [odd_test (by omega),odd_test (by omega),odd_test (by omega),odd_test (by omega)]
        omega
      · have h := ih a (by omega)
        rw [show 2^(a+2)*w=4*(2^a*w) by rw [pow_add]; ring,scale,h]
        rw [show 3^(a+2)*w=9*(3^a*w) by rw [pow_add]; ring]
        omega

private theorem step_even (n : ℕ) : shortcutStep (2*n)=n := by
  have even : Even (2*n) := ⟨n,by omega⟩
  simp [shortcutStep,even]

private theorem step_odd (n : ℕ) : shortcutStep (2*n+1)=3*n+2 := by
  have odd : ¬Even (2*n+1) := by rintro ⟨r,hr⟩; omega
  simp [shortcutStep,odd]
  omega

private theorem odd_prefix (a w : ℕ) (pos : 0 < w) :
    shortcutStep^[a] (2^a*w-1)=3^a*w-1 := by
  induction a generalizing w with
  | zero => simp
  | succ a ih =>
    have p : 0 < 2^a*w := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) pos
    have start : 2^(a+1)*w-1=2*(2^a*w-1)+1 := by
      rw [show 2^(a+1)*w = 2*(2^a*w) by rw [pow_succ]; ring]; omega
    have next : 3*(2^a*w-1)+2=2^a*(3*w)-1 := by
      rw [show 2^a*(3*w)=3*(2^a*w) by ring]; omega
    rw [Function.iterate_succ_apply,start,step_odd,next,ih (3*w) (by omega)]
    rw [show 3^(a+1)*w=3^a*(3*w) by rw [pow_succ]; ring]

private theorem two_more (v : ℕ) (phase : v%4=3) :
    shortcutStep^[2] (v-1)=shortcutStep^[2] (3*v-1) := by
  obtain ⟨k,rfl⟩ : ∃ k, v=4*k+3 := ⟨v/4,by omega⟩
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
  rw [show 4*k+3-1=2*(2*k+1) by omega,step_even,step_odd,
    show 3*(4*k+3)-1=2*(2*(3*k+2)) by omega,step_even,step_even]

/-- The four positive readings attach the expanded upper rail at a finite ordinary clock. -/
theorem expand_contact (a w : ℕ) (odd : w%2=1) (positive : four (2^a*w)) :
    Meets (2^a*w-1) (3*(2^a*w)-1) := by
  refine ⟨2+a,2+a,?_⟩
  have pos : 0 < w := by omega
  rw [Function.iterate_add_apply,Function.iterate_add_apply,
    show 3*(2^a*w)=2^a*(3*w) by ring,odd_prefix a w pos,odd_prefix a (3*w) (by omega),
    show 3^a*(3*w)=3*(3^a*w) by ring]
  exact two_more _ ((sign_iff a w odd).mp positive)

/-- A vanishing reading attaches the contracted upper rail when W is divisible by 3. -/
theorem contract_contact (a u : ℕ) (odd : u%2=1) (zero : ¬four (2^a*(3*u))) :
    Meets (2^a*(3*u)-1) (2^a*u-1) := by
  have tripleOdd : (3*u)%2=1 := by omega
  have phase : (3^a*(3*u))%4 ≠ 3 := fun h => zero ((sign_iff _ _ tripleOdd).mpr h)
  rw [show 3^a*(3*u)=3*(3^a*u) by ring] at phase
  have allOdd : ∀ n : ℕ, (3^n)%2=1 := by
    intro n
    induction n with
    | zero => decide
    | succ a ih => rw [pow_succ,Nat.mul_mod,ih]
  have vuOdd : (3^a*u)%2=1 := by rw [Nat.mul_mod,allOdd a,odd]
  have hit := expand_contact a u odd ((sign_iff _ _ odd).mpr (by omega))
  obtain ⟨i,j,eqn⟩ := hit
  exact ⟨j,i,by rw [show 2^a*(3*u)=3*(2^a*u) by ring]; exact eqn.symm⟩

private theorem split_positive (n : ℕ) (pos : 0 < n) :
    ∃ a u : ℕ, n = 2^a * u ∧ u%2=1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases even : n%2=0
    · obtain ⟨a,u,decomp,odd⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨a+1,u,?_,odd⟩
      rw [show 2^(a+1)*u=2*(2^a*u) by rw [pow_succ]; ring,←decomp]
      omega
    · exact ⟨0,n,by simp,by omega⟩

open Row314Exact62CouponCore

/-- At the original upper head the three-square exceptional shapes choose the
specific attached receiver, for every binary cofactor. -/
theorem selected_contact (t : ℕ) :
    (four (upper t + 1) → Meets (upper t) (receiver .expanded t)) ∧
    (¬four (upper t + 1) → Meets (upper t) (receiver .contracted t)) := by
  let v := (upper t + 1)/3
  have div : upper t + 1 = 3*v := by dsimp [v,upper]; omega
  have pos : 0 < v := by dsimp [v,upper]; omega
  obtain ⟨a,u,decomp,odd⟩ := split_positive v pos
  have triple : upper t + 1 = 2^a*(3*u) := by rw [div,decomp]; ring
  have first : upper t = 2^a*(3*u)-1 := by omega
  constructor
  · intro h
    rw [triple] at h
    have meet := expand_contact a (3*u) (by omega) h
    change Meets (upper t) (3*(upper t+1)-1)
    rw [triple,first]
    exact meet
  · intro h
    rw [triple] at h
    have meet := contract_contact a u odd h
    change Meets (upper t) (v-1)
    rw [decomp,first]
    exact meet

#print axioms selected_contact
#print axioms sign_iff
#print axioms expand_contact
#print axioms contract_contact
end CollatzConjecture.Row314Exact62FourReadings
